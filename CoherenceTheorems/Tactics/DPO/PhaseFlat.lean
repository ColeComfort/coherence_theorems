/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.FlatHypergraph
public import CoherenceTheorems.Rewriting.PhaseDPO

/-!
# Flat Computable Phase-Decorated Open Hypergraphs, Witness Verifiers, and `PhaseHypExpr` AST

Pure Lean reflective kernel for phase-decorated open hypergraphs (`PhaseFrobInPROP G P`) over an
arbitrary commutative monoid `(G : Type) [AddCommMonoid G]`, with zero `[DecidableEq G]`, zero
`Lean` meta imports, and zero `native_decide`:

* **Symbolic Phase Bags (`PhaseBag := List ℕ`)**: sorted multisets of phase-atom indices with
  `insertSorted`, `mergeSorted`, `sortBag`, `removeOneSorted`, `bagSub?`, `fiberBag`, `PhaseEnv`,
  and semantic evaluation `evalPhaseBag` proved homomorphic into any `[AddCommMonoid G]`.
* **`FlatPhaseHyp`**: proof-free list-backed phase-decorated open hypergraph extending
  `FlatOpenHyp` with per-vertex sorted `PhaseBag`s, computable PROP + phase operations proved sound
  against `evalPhase`.
* **Kernel-reducible `Bool` witness verifiers**: `checkPhaseIso`, `FlatPhaseDPOIStepWitness`,
  `checkPhaseDPOIStep`, and `checkPhaseDPOIChain`, proved sound against `evalPhase_respects_iso`,
  `PhaseDPORewriting.PhaseDPOIStep`, and `PhaseDPORewriting.PhaseDPOIStar`.
* **`PhaseHypExpr`**: reified PROP + phase-Frobenius + generator AST with top-level soundness
  theorems `PhaseHypExpr.sound_iso`, `PhaseHypExpr.sound_iso_of_eq`,
  `PhaseHypExpr.sound_dpoiChain`, `PhaseHypExpr.sound_dpoiChain_of_eq`, reification combinators,
  and `P.Obj` bridge lemmas.
-/

@[expose] public section

namespace CoherenceTheorems

universe u

/-! ### Symbolic Phase Bags (`PhaseBag`) and Environments (`PhaseEnv`) -/

/-- A symbolic phase bag represented as a sorted list of phase-atom indices in `ℕ`.
The empty list `[]` denotes `0 : G`, `[i]` denotes `pEnv i`, and merging two bags corresponds to
addition in any `[AddCommMonoid G]` (requiring no `[DecidableEq G]`). -/
abbrev PhaseBag := List ℕ

/-- Insert a phase-atom index `x` into a sorted `PhaseBag`, preserving ascending order. -/
def insertSorted (x : ℕ) : PhaseBag → PhaseBag
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

/-- Merge two `PhaseBag`s by inserting each atom of the first into the second.
If the second bag is sorted, the result is sorted. -/
def mergeSorted : PhaseBag → PhaseBag → PhaseBag
  | [], ys => ys
  | x :: xs, ys => insertSorted x (mergeSorted xs ys)

/-- Normalize an arbitrary list of phase-atom indices into a canonical sorted `PhaseBag`. -/
def sortBag (b : PhaseBag) : PhaseBag :=
  mergeSorted b []

/-- Remove one occurrence of `x` from a sorted `PhaseBag`, returning `none` if absent. -/
def removeOneSorted (x : ℕ) : PhaseBag → Option PhaseBag
  | [] => none
  | y :: ys =>
    if x == y then some ys
    else if y < x then (removeOneSorted x ys).map (y :: ·)
    else none

/-- Sorted multiset difference `bagSub? whole sub`: returns `some rem` iff `sub` is a sub-multiset
of the sorted bag `whole`, in which case `mergeSorted sub rem = whole`. -/
def bagSub? : PhaseBag → PhaseBag → Option PhaseBag
  | whole, [] => some whole
  | whole, x :: xs =>
    match removeOneSorted x whole with
    | none => none
    | some whole' => bagSub? whole' xs

/-- Merge all phase bags `bags[i]` whose mapped vertex `vMap[i]` equals `v`. -/
def fiberBag (vMap : List ℕ) (bags : List PhaseBag) (v : ℕ) : PhaseBag :=
  (vMap.zip bags).foldl (fun acc p => if p.1 == v then mergeSorted acc p.2 else acc) []

/-- Vector of `k` symbolic phase atoms in `G`. -/
inductive PhaseEnv (G : Type) : ℕ → Type
  | nil : PhaseEnv G 0
  | cons {k : ℕ} (g : G) (rest : PhaseEnv G k) : PhaseEnv G (k + 1)

namespace PhaseEnv

/-- Look up the `i`-th phase atom in a `PhaseEnv`, returning `0` if out of bounds. -/
def get {G : Type} [Zero G] : {k : ℕ} → PhaseEnv G k → ℕ → G
  | 0, .nil, _ => 0
  | _ + 1, .cons g _, 0 => g
  | _ + 1, .cons _ rest, n + 1 => rest.get n

/-- Look up the `i`-th phase atom in a `PhaseEnv` at `Fin k`. -/
def getFin {G : Type} : {k : ℕ} → PhaseEnv G k → Fin k → G
  | 0, .nil, i => i.elim0
  | _ + 1, .cons g _, ⟨0, _⟩ => g
  | _ + 1, .cons _ rest, ⟨n + 1, h⟩ => rest.getFin ⟨n, Nat.lt_of_succ_lt_succ h⟩

end PhaseEnv

/-- Evaluate a symbolic `PhaseBag` in any `[AddCommMonoid G]` under environment `pEnv : ℕ → G`. -/
def evalPhaseBag {G : Type} [AddCommMonoid G] (pEnv : ℕ → G) (b : PhaseBag) : G :=
  (b.map pEnv).sum

@[simp]
theorem evalPhaseBag_nil {G : Type} [AddCommMonoid G] (pEnv : ℕ → G) :
    evalPhaseBag pEnv [] = 0 := rfl

@[simp]
theorem evalPhaseBag_singleton {G : Type} [AddCommMonoid G] (pEnv : ℕ → G) (i : ℕ) :
    evalPhaseBag pEnv [i] = pEnv i := by
  simp [evalPhaseBag]

theorem evalPhaseBag_insertSorted {G : Type} [AddCommMonoid G] (pEnv : ℕ → G)
    (x : ℕ) (b : PhaseBag) :
    evalPhaseBag pEnv (insertSorted x b) = pEnv x + evalPhaseBag pEnv b := by
  induction b with
  | nil => simp [insertSorted, evalPhaseBag]
  | cons y ys ih =>
    dsimp only [insertSorted]
    split_ifs
    · simp [evalPhaseBag]
    · simp only [evalPhaseBag, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, add_left_comm]

theorem evalPhaseBag_mergeSorted {G : Type} [AddCommMonoid G] (pEnv : ℕ → G)
    (b₁ b₂ : PhaseBag) :
    evalPhaseBag pEnv (mergeSorted b₁ b₂) = evalPhaseBag pEnv b₁ + evalPhaseBag pEnv b₂ := by
  induction b₁ with
  | nil => simp [mergeSorted, evalPhaseBag]
  | cons x xs ih =>
    rw [mergeSorted, evalPhaseBag_insertSorted, ih]
    simp [evalPhaseBag, add_assoc]

theorem evalPhaseBag_sortBag {G : Type} [AddCommMonoid G] (pEnv : ℕ → G) (b : PhaseBag) :
    evalPhaseBag pEnv (sortBag b) = evalPhaseBag pEnv b := by
  rw [sortBag, evalPhaseBag_mergeSorted, evalPhaseBag_nil, add_zero]

theorem evalPhaseBag_foldl_mergeSorted {G : Type} [AddCommMonoid G] (pEnv : ℕ → G)
    {α : Type*} (f : α → PhaseBag) (l : List α) (init : PhaseBag) :
    evalPhaseBag pEnv (l.foldl (fun acc a => mergeSorted acc (f a)) init) =
      evalPhaseBag pEnv init + (l.map (fun a => evalPhaseBag pEnv (f a))).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (mergeSorted init (f a)), evalPhaseBag_mergeSorted, add_assoc]

theorem evalPhaseBag_foldl_mergeSorted_ite {G : Type} [AddCommMonoid G] (pEnv : ℕ → G)
    {α : Type*} (p : α → Bool) (f : α → PhaseBag) (l : List α) (init : PhaseBag) :
    evalPhaseBag pEnv
        (l.foldl (fun acc a => if p a then mergeSorted acc (f a) else acc) init) =
      evalPhaseBag pEnv init +
        (l.map (fun a => if p a then evalPhaseBag pEnv (f a) else 0)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      exact ih init
    · simp only [↓reduceIte]
      rw [ih (mergeSorted init (f a)), evalPhaseBag_mergeSorted, add_assoc]

private theorem sum_map_finRange {G : Type} [AddCommMonoid G] :
    ∀ {n : ℕ} (g : Fin n → G), ((List.finRange n).map g).sum = ∑ i : Fin n, g i
  | 0, _ => by simp
  | n + 1, g => by
    rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
    exact congrArg (g 0 + ·) (sum_map_finRange (fun i : Fin n => g i.succ))

/-- `evalPhaseBag` of `fiberBag` equals `fiberSum` over `Fin`. -/
theorem evalPhaseBag_fiberBag {G : Type} [AddCommMonoid G] (pEnv : ℕ → G)
    {n W : ℕ} (vMap : List ℕ) (bags : List PhaseBag)
    (hvLen : vMap.length = n) (hbLen : bags.length = n)
    (f : Fin n → Fin W) (hf : ∀ i : Fin n, (f i).val = vMap[i.val]'(by omega))
    (y : Fin W) :
    evalPhaseBag pEnv (fiberBag vMap bags y.val) =
      fiberSum f (fun i => evalPhaseBag pEnv (bags[i.val]'(by omega))) y := by
  have hzip : vMap.zip bags =
      (List.finRange n).map (fun i : Fin n =>
        (vMap[i.val]'(by omega), bags[i.val]'(by omega))) := by
    apply List.ext_getElem
    · simp [hvLen, hbLen]
    · intro k h1 h2
      simp only [List.getElem_zip, List.getElem_map, List.getElem_finRange, Fin.val_cast]
  unfold fiberBag
  rw [evalPhaseBag_foldl_mergeSorted_ite, evalPhaseBag_nil, zero_add, hzip, List.map_map]
  have hmap : ((List.finRange n).map
      ((fun a : ℕ × PhaseBag => if (a.1 == y.val) = true then evalPhaseBag pEnv a.2 else 0) ∘
        fun i : Fin n => (vMap[i.val]'(by omega), bags[i.val]'(by omega)))).sum =
      ((List.finRange n).map (fun i : Fin n =>
        if f i = y then evalPhaseBag pEnv (bags[i.val]'(by omega)) else 0)).sum := by
    congr 1
    apply List.map_congr_left
    intro i _
    dsimp only [Function.comp_apply]
    have heq : (vMap[i.val]'(by omega) == y.val) = decide (f i = y) := by
      rw [← hf i]
      by_cases h : f i = y
      · simp [h]
      · have hne : (f i).val ≠ y.val := fun hv => h (Fin.ext hv)
        simp [h, hne]
    rw [heq]
    by_cases h : f i = y <;> simp [h]
  rw [hmap, sum_map_finRange, ← Finset.sum_filter]
  rfl

/-! ### Sortedness & `bagSub?` Correctness -/

theorem sorted_insertSorted (x : ℕ) :
    ∀ {b : PhaseBag}, b.Pairwise (· ≤ ·) → (insertSorted x b).Pairwise (· ≤ ·)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, h => by
    dsimp only [insertSorted]
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp h
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact Nat.le_trans hxy (hy z hz')
    · refine List.pairwise_cons.mpr ⟨?_, sorted_insertSorted x hys⟩
      intro z hz
      have hmem : z = x ∨ z ∈ ys := by
        clear hy hys h
        induction ys with
        | nil =>
          simp only [insertSorted, List.mem_singleton] at hz
          exact Or.inl hz
        | cons w ws ih =>
          dsimp only [insertSorted] at hz
          split_ifs at hz
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl rfl
            · exact Or.inr hz'
          · rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ih hz' with rfl | h'
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem _ h')
      rcases hmem with rfl | hz'
      · omega
      · exact hy z hz'

theorem sorted_mergeSorted (b₁ : PhaseBag) {b₂ : PhaseBag} (h₂ : b₂.Pairwise (· ≤ ·)) :
    (mergeSorted b₁ b₂).Pairwise (· ≤ ·) := by
  induction b₁ with
  | nil => exact h₂
  | cons x xs ih => exact sorted_insertSorted x ih

theorem sorted_sortBag (b : PhaseBag) : (sortBag b).Pairwise (· ≤ ·) :=
  sorted_mergeSorted b List.Pairwise.nil

theorem removeOneSorted_spec (x : ℕ) :
    ∀ {whole rem : PhaseBag}, whole.Pairwise (· ≤ ·) →
      removeOneSorted x whole = some rem →
      rem.Pairwise (· ≤ ·) ∧ insertSorted x rem = whole
  | [], _, _, h => by simp [removeOneSorted] at h
  | y :: ys, rem, hsort, h => by
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hsort
    dsimp only [removeOneSorted] at h
    by_cases hxy : x == y
    · simp only [hxy, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hx : x = y := beq_iff_eq.mp hxy
      subst hx
      refine ⟨hys, ?_⟩
      cases ys with
      | nil => rfl
      | cons z zs =>
        have hxz : x ≤ z := hy z (List.mem_cons_self ..)
        simp [insertSorted, hxz]
    · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hyx : y < x
      · simp only [hyx, ↓reduceIte] at h
        cases hrm : removeOneSorted x ys with
        | none => simp [hrm] at h
        | some rem' =>
          simp only [hrm, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨hrem'Sort, hrem'Ins⟩ := removeOneSorted_spec x hys hrm
          have hnotle : ¬ (x ≤ y) := by omega
          refine ⟨List.pairwise_cons.mpr ⟨?_, hrem'Sort⟩, ?_⟩
          · intro z hz
            have hzy : z ∈ ys := by
              rw [← hrem'Ins]
              clear hy hys hrem'Sort hrem'Ins hrm
              induction rem' with
              | nil => cases hz
              | cons w ws ih =>
                dsimp only [insertSorted]
                split_ifs
                · exact List.mem_cons_of_mem _ hz
                · rcases List.mem_cons.mp hz with rfl | hz'
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (ih hz')
            exact hy z hzy
          · simp [insertSorted, hnotle, hrem'Ins]
      · simp only [hyx, ↓reduceIte, reduceCtorEq] at h

/-- If `whole` is sorted and `bagSub? whole sub = some rem`, then `rem` is sorted and
`mergeSorted sub rem = whole`. -/
theorem mergeSorted_of_bagSub? :
    ∀ {whole sub rem : PhaseBag}, whole.Pairwise (· ≤ ·) →
      bagSub? whole sub = some rem →
      rem.Pairwise (· ≤ ·) ∧ mergeSorted sub rem = whole
  | whole, [], rem, hsort, h => by
    simp only [bagSub?, Option.some.injEq] at h
    subst h
    exact ⟨hsort, rfl⟩
  | whole, x :: xs, rem, hsort, h => by
    dsimp only [bagSub?] at h
    cases hrm : removeOneSorted x whole with
    | none => simp [hrm] at h
    | some whole' =>
      simp only [hrm] at h
      obtain ⟨hsort', hins⟩ := removeOneSorted_spec x hsort hrm
      obtain ⟨hremSort, hmerge⟩ := mergeSorted_of_bagSub? hsort' h
      exact ⟨hremSort, by simp only [mergeSorted, hmerge, hins]⟩

/-! ### Flat Phase-Decorated Open Hypergraphs (`FlatPhaseHyp`) -/

/-- A proof-free list-backed phase-decorated open hypergraph extending `FlatOpenHyp` with one
symbolic sorted `PhaseBag` per vertex. -/
structure FlatPhaseHyp extends FlatOpenHyp where
  phases : List PhaseBag
  deriving DecidableEq, Repr

instance : Inhabited FlatPhaseHyp := ⟨{
  toFlatOpenHyp := default
  phases := []
}⟩

namespace FlatPhaseHyp

/-- Alias for the underlying unphased `FlatOpenHyp`. -/
abbrev toFlat (G : FlatPhaseHyp) : FlatOpenHyp :=
  G.toFlatOpenHyp

/-- Well-formedness predicate for a `FlatPhaseHyp` over `sig`. -/
structure Valid (sig : FlatSig) (G : FlatPhaseHyp) : Prop where
  flat_valid : G.toFlatOpenHyp.Valid sig
  phases_len : G.phases.length = G.numV

/-- Computable `Bool` validity check for a `FlatPhaseHyp`. -/
def checkValid (sig : FlatSig) (G : FlatPhaseHyp) : Bool :=
  G.toFlatOpenHyp.checkValid sig && (G.phases.length == G.numV)

theorem valid_of_checkValid {sig : FlatSig} {G : FlatPhaseHyp}
    (h : G.checkValid sig = true) : G.Valid sig := by
  simp only [checkValid, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨FlatOpenHyp.valid_of_checkValid h.1, h.2⟩

/-- Convert a valid `FlatPhaseHyp` to a `PhaseRawOpenHypergraph` at its own arities. -/
def toPhaseRaw {M : Type} [AddCommMonoid M] {sig : FlatSig} (G : FlatPhaseHyp) (hG : G.Valid sig)
    (pEnv : ℕ → M) : PhaseRawOpenHypergraph M sig.toPROPSig G.inArity G.outArity where
  toRawOpenHypergraph := G.toFlatOpenHyp.toRaw hG.flat_valid
  phase v := evalPhaseBag pEnv (G.phases[v.val]'(hG.phases_len.symm ▸ v.isLt))

/-- Convert a valid `FlatPhaseHyp` to a `PhaseRawOpenHypergraph` at explicit arities `(p, q)`. -/
def toPhaseRawAt {M : Type} [AddCommMonoid M] {sig : FlatSig} {p q : ℕ} (G : FlatPhaseHyp)
    (hp : G.inArity = p) (hq : G.outArity = q) (hG : G.Valid sig) (pEnv : ℕ → M) :
    PhaseRawOpenHypergraph M sig.toPROPSig p q where
  toRawOpenHypergraph := G.toFlatOpenHyp.toRawAt hp hq hG.flat_valid
  phase v := evalPhaseBag pEnv (G.phases[v.val]'(hG.phases_len.symm ▸ v.isLt))

theorem evalPhase_toPhaseRawAt_eq {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) {p q : ℕ} (G : FlatPhaseHyp)
    (hp : G.inArity = p) (hq : G.outArity = q) (hG : G.Valid sig) :
    evalPhase F (sig.toInterp env) (G.toPhaseRawAt hp hq hG pEnv) =
      homCast hp hq (evalPhase F (sig.toInterp env) (G.toPhaseRaw hG pEnv)) := by
  subst hp; subst hq; rfl

/-! ### Computable PROP + Phase Operations on `FlatPhaseHyp` -/

/-- Identity phase-decorated open hypergraph on `n` wires (zero phases). -/
def idHyp (n : ℕ) : FlatPhaseHyp where
  toFlatOpenHyp := FlatOpenHyp.idHyp n
  phases := List.replicate n []

/-- Braiding phase-decorated open hypergraph `m + n ⟶ n + m` (zero phases). -/
def braidHyp (m n : ℕ) : FlatPhaseHyp where
  toFlatOpenHyp := FlatOpenHyp.braidHyp m n
  phases := List.replicate (m + n) []

/-- Single-vertex phase spider of symbolic phase `bag` with `m` inputs and `n` outputs. -/
def spiderHyp (bag : PhaseBag) (m n : ℕ) : FlatPhaseHyp where
  toFlatOpenHyp := FlatOpenHyp.spiderHyp m n
  phases := [sortBag bag]

/-- 1-to-1 phase gate `phase bag = spiderHyp bag 1 1`. -/
def phaseHyp (bag : PhaseBag) : FlatPhaseHyp :=
  spiderHyp bag 1 1

/-- Frobenius multiplication `2 ⟶ 1` (zero phase). -/
def frobMulHyp : FlatPhaseHyp := spiderHyp [] 2 1

/-- Frobenius unit `0 ⟶ 1` (zero phase). -/
def frobUnitHyp : FlatPhaseHyp := spiderHyp [] 0 1

/-- Frobenius comultiplication `1 ⟶ 2` (zero phase). -/
def frobComulHyp : FlatPhaseHyp := spiderHyp [] 1 2

/-- Frobenius counit `1 ⟶ 0` (zero phase). -/
def frobCounitHyp : FlatPhaseHyp := spiderHyp [] 1 0

/-- Compact-closed Frobenius cup `0 ⟶ 2` (zero phase). -/
def cupHyp : FlatPhaseHyp := spiderHyp [] 0 2

/-- Compact-closed Frobenius cap `2 ⟶ 0` (zero phase). -/
def capHyp : FlatPhaseHyp := spiderHyp [] 2 0

/-- Single-hyperedge phase-decorated open hypergraph for generator `idx` in `sig` (zero phases). -/
def genHyp (sig : FlatSig) (idx : ℕ) : FlatPhaseHyp :=
  let g := FlatOpenHyp.genHyp sig idx
  { toFlatOpenHyp := g
    phases := List.replicate g.numV [] }

/-- Parallel tensor product `G₁ ⊗ G₂` by disjoint union and phase concatenation. -/
def tensorHyp (G₁ G₂ : FlatPhaseHyp) : FlatPhaseHyp where
  toFlatOpenHyp := FlatOpenHyp.tensorHyp G₁.toFlatOpenHyp G₂.toFlatOpenHyp
  phases := G₁.phases ++ G₂.phases

/-- Sequential composition `G₁ ≫ G₂` by vertex pushout (`DPOFlat.coeqVerts`) and fiberwise phase
bag merging via `mergeSorted`. -/
def compHyp (G₁ G₂ : FlatPhaseHyp) : FlatPhaseHyp :=
  let pairs := G₁.outMap.zip (G₂.inMap.map (· + G₁.numV))
  let res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  let q := res.2
  let allEdges := G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)
  let allPhases := G₁.phases ++ G₂.phases
  { inArity := G₁.inArity
    outArity := G₂.outArity
    numV := res.1
    edges := allEdges.map (FlatOpenHyp.mapEdgeVerts q)
    inMap := G₁.inMap.map (fun v => q.getD v 0)
    outMap := G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0)
    phases := (List.range res.1).map (fun v => fiberBag q allPhases v) }

/-! ### Validity & Semantic Soundness of Computable Operations -/

private theorem evalPhase_eq_of_zero_phases {M : Type} [AddCommMonoid M] {S : PROPSignature.{0}}
    {P : PROP.{u}} (F : PhaseFrobInPROP M P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m n : ℕ} {A B : PhaseRawOpenHypergraph M S m n}
    (hA : ∀ v, A.phase v = 0) (hB : ∀ v, B.phase v = 0)
    (hEq : OpenHypergraph.mk A.toRawOpenHypergraph = OpenHypergraph.mk B.toRawOpenHypergraph) :
    evalPhase F interp A = evalPhase F interp B := by
  obtain ⟨φ, hl, hr⟩ := OpenHypergraph.exact hEq
  exact evalPhase_respects_iso F interp ⟨⟨φ, fun v => (hB _).trans (hA _).symm⟩, hl, hr⟩

theorem valid_idHyp (sig : FlatSig) (n : ℕ) : (idHyp n).Valid sig where
  flat_valid := FlatOpenHyp.valid_idHyp sig n
  phases_len := List.length_replicate

theorem evalPhase_idHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) (n : ℕ) :
    evalPhase F (sig.toInterp env) ((idHyp n).toPhaseRaw (valid_idHyp sig n) pEnv) = P.id n := by
  refine (evalPhase_eq_of_zero_phases F (sig.toInterp env) (B := phaseId n)
    (fun v => by simp [toPhaseRaw, idHyp]) (fun _ => rfl) ?_).trans
    (evalPhase_id F (sig.toInterp env) n)
  exact FlatOpenHyp.toOpen_idHyp sig n

theorem valid_braidHyp (sig : FlatSig) (m n : ℕ) : (braidHyp m n).Valid sig where
  flat_valid := FlatOpenHyp.valid_braidHyp sig m n
  phases_len := List.length_replicate

theorem evalPhase_braidHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) (m n : ℕ) :
    evalPhase F (sig.toInterp env) ((braidHyp m n).toPhaseRaw (valid_braidHyp sig m n) pEnv) =
      P.braid m n := by
  refine (evalPhase_eq_of_zero_phases F (sig.toInterp env) (B := phaseBraid m n)
    (fun v => by simp [toPhaseRaw, braidHyp]) (fun _ => rfl) ?_).trans
    (evalPhase_braid F (sig.toInterp env) m n)
  exact FlatOpenHyp.toOpen_braidHyp sig m n

theorem valid_spiderHyp (sig : FlatSig) (bag : PhaseBag) (m n : ℕ) :
    (spiderHyp bag m n).Valid sig where
  flat_valid := FlatOpenHyp.valid_spiderHyp sig m n
  phases_len := rfl

theorem evalPhase_spiderHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) (bag : PhaseBag) (m n : ℕ) :
    evalPhase F (sig.toInterp env)
        ((spiderHyp bag m n).toPhaseRaw (valid_spiderHyp sig bag m n) pEnv) =
      F.spider (evalPhaseBag pEnv bag) m n := by
  refine (evalPhase_respects_iso F (sig.toInterp env)
    (B := phaseSpider (evalPhaseBag pEnv bag) m n) ?_).trans
    (evalPhase_spider F (sig.toInterp env) (evalPhaseBag pEnv bag) m n)
  refine ⟨{
    vEquiv := Equiv.refl _
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0
    phase_eq := fun v => by
      have hv : v.val = 0 := by
        have hlt : v.val < 1 := v.isLt
        omega
      change evalPhaseBag pEnv bag = evalPhaseBag pEnv ([sortBag bag][v.val]'(by simp [hv]))
      simp only [hv, List.getElem_cons_zero]
      exact (evalPhaseBag_sortBag pEnv bag).symm },
    fun i => by apply Fin.ext; simp [toPhaseRaw, FlatOpenHyp.toRaw, spiderHyp,
      FlatOpenHyp.spiderHyp],
    fun j => by apply Fin.ext; simp [toPhaseRaw, FlatOpenHyp.toRaw, spiderHyp,
      FlatOpenHyp.spiderHyp]⟩

theorem valid_phaseHyp (sig : FlatSig) (bag : PhaseBag) : (phaseHyp bag).Valid sig :=
  valid_spiderHyp sig bag 1 1

theorem evalPhase_phaseHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) (bag : PhaseBag) :
    evalPhase F (sig.toInterp env) ((phaseHyp bag).toPhaseRaw (valid_phaseHyp sig bag) pEnv) =
      F.phase (evalPhaseBag pEnv bag) :=
  (evalPhase_spiderHyp F env pEnv bag 1 1).trans (PhaseFrobInPROP.spider_one_one F _)

theorem valid_frobMulHyp (sig : FlatSig) : frobMulHyp.Valid sig :=
  valid_spiderHyp sig [] 2 1

theorem evalPhase_frobMulHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (frobMulHyp.toPhaseRaw (valid_frobMulHyp sig) pEnv) = F.μ := by
  dsimp only [frobMulHyp, valid_frobMulHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  exact SpecialCommFrobInPROP.spider_two_one F.toSpecialCommFrobInPROP

theorem valid_frobUnitHyp (sig : FlatSig) : frobUnitHyp.Valid sig :=
  valid_spiderHyp sig [] 0 1

theorem evalPhase_frobUnitHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (frobUnitHyp.toPhaseRaw (valid_frobUnitHyp sig) pEnv) = F.η := by
  dsimp only [frobUnitHyp, valid_frobUnitHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider
  rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]; rfl

theorem valid_frobComulHyp (sig : FlatSig) : frobComulHyp.Valid sig :=
  valid_spiderHyp sig [] 1 2

theorem evalPhase_frobComulHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (frobComulHyp.toPhaseRaw (valid_frobComulHyp sig) pEnv) =
      F.δ := by
  dsimp only [frobComulHyp, valid_frobComulHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  exact SpecialCommFrobInPROP.spider_one_two F.toSpecialCommFrobInPROP

theorem valid_frobCounitHyp (sig : FlatSig) : frobCounitHyp.Valid sig :=
  valid_spiderHyp sig [] 1 0

theorem evalPhase_frobCounitHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (frobCounitHyp.toPhaseRaw (valid_frobCounitHyp sig) pEnv) =
      F.ε := by
  dsimp only [frobCounitHyp, valid_frobCounitHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider
  rw [CommMonInPROP.mergeN_one, P.id_comp]; rfl

theorem valid_cupHyp (sig : FlatSig) : cupHyp.Valid sig :=
  valid_spiderHyp sig [] 0 2

theorem evalPhase_cupHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (cupHyp.toPhaseRaw (valid_cupHyp sig) pEnv) =
      F.toSelfDualPROP.cup := by
  dsimp only [cupHyp, valid_cupHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider SpecialCommFrobInPROP.toSelfDualPROP
  rw [CommMonInPROP.mergeN_zero, SpecialCommFrobInPROP.splitN_two]; rfl

theorem valid_capHyp (sig : FlatSig) : capHyp.Valid sig :=
  valid_spiderHyp sig [] 2 0

theorem evalPhase_capHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) :
    evalPhase F (sig.toInterp env) (capHyp.toPhaseRaw (valid_capHyp sig) pEnv) =
      F.toSelfDualPROP.cap := by
  dsimp only [capHyp, valid_capHyp]
  rw [evalPhase_spiderHyp, evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider SpecialCommFrobInPROP.toSelfDualPROP
  rw [CommMonInPROP.mergeN_two, SpecialCommFrobInPROP.splitN_zero]; rfl

theorem valid_genHyp (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).Valid sig where
  flat_valid := FlatOpenHyp.valid_genHyp sig idx
  phases_len := List.length_replicate

theorem genHyp_inArity (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).inArity = (sig.get idx).1 :=
  FlatOpenHyp.genHyp_inArity sig idx

theorem genHyp_outArity (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).outArity = (sig.get idx).2 :=
  FlatOpenHyp.genHyp_outArity sig idx

theorem evalPhase_genHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) (idx : Fin sig.length) :
    evalPhase F (sig.toInterp env)
        ((genHyp sig idx.val).toPhaseRawAt (genHyp_inArity sig idx) (genHyp_outArity sig idx)
          (valid_genHyp sig idx) pEnv) = env idx := by
  refine (evalPhase_eq_of_zero_phases F (sig.toInterp env) (B := phaseOfGen (sig.genOf idx))
    (fun v => by simp [toPhaseRawAt, genHyp]) (fun _ => rfl) ?_).trans ?_
  · exact (FlatOpenHyp.mk_toRawAt_eq (FlatOpenHyp.genHyp sig idx.val)
      (genHyp_inArity sig idx) (genHyp_outArity sig idx) (FlatOpenHyp.valid_genHyp sig idx)).trans
      (FlatOpenHyp.toOpen_genHyp sig idx)
  · exact (evalPhase_ofGen F (sig.toInterp env) (sig.genOf idx)).trans
      (FlatSig.toInterp_genOf env idx)

theorem valid_tensorHyp {sig : FlatSig} {G₁ G₂ : FlatPhaseHyp}
    (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) : (tensorHyp G₁ G₂).Valid sig where
  flat_valid := FlatOpenHyp.valid_tensorHyp h₁.flat_valid h₂.flat_valid
  phases_len := by simp [tensorHyp, FlatOpenHyp.tensorHyp, h₁.phases_len, h₂.phases_len]

theorem evalPhase_tensorHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) {G₁ G₂ : FlatPhaseHyp} (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) :
    evalPhase F (sig.toInterp env)
        ((tensorHyp G₁ G₂).toPhaseRaw (valid_tensorHyp h₁ h₂) pEnv) =
      P.tensor
        (evalPhase F (sig.toInterp env) (G₁.toPhaseRaw h₁ pEnv))
        (evalPhase F (sig.toInterp env) (G₂.toPhaseRaw h₂ pEnv)) := by
  refine (evalPhase_respects_iso F (sig.toInterp env)
    (B := phaseTensor (G₁.toPhaseRaw h₁ pEnv) (G₂.toPhaseRaw h₂ pEnv)) ?_).trans
    (evalPhase_tensor F (sig.toInterp env) (G₁.toPhaseRaw h₁ pEnv) (G₂.toPhaseRaw h₂ pEnv))
  have h1 := h₁.flat_valid
  have h2 := h₂.flat_valid
  have ht := (valid_tensorHyp h₁ h₂).flat_valid
  have heEq : (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).length =
      G₁.edges.length + G₂.edges.length := by simp
  let eE : Fin ((tensorHyp G₁ G₂).toPhaseRaw (valid_tensorHyp h₁ h₂) pEnv).G.E ≃
      Fin (phaseTensor (G₁.toPhaseRaw h₁ pEnv) (G₂.toPhaseRaw h₂ pEnv)).G.E := finCongr heEq
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  refine ⟨{
    vEquiv := Equiv.refl _
    eEquiv := eE
    lbl_eq := fun e => by
      dsimp only [phaseTensor, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
        FinHypergraph.disjUnionLbl]
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).length :=
        e.isLt
      split_ifs with hlt
      · apply FlatOpenHyp.sigLabel_eq_of_eq
        have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        trans (G₁.edges[e.val]'hlt').label
        · congr 1
        · exact (congrArg FlatEdge.label (List.getElem_append_left hlt')).symm
      · apply FlatOpenHyp.sigLabel_eq_of_eq
        have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        trans (G₂.edges[e.val - G₁.edges.length]'h2e).label
        · congr 1
        · trans ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).label
          · rw [List.getElem_append_right hge, List.getElem_map]; rfl
          · rfl
    src_eq := fun e i => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).length :=
        e.isLt
      dsimp only [phaseTensor, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
        FinHypergraph.disjUnionSrc]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
          have hv := h1.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt =
              G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
          have hi0 : i.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]; simpa [heq] using hi0
        trans (G₁.edges[e.val]'hlt').src[i.val]'hi
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).src[
              i.val]'(by rw [List.getElem_append_left hlt']; exact hi)
          · simp only [List.getElem_append_left hlt']
          · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2e).src.length := by
          have hv := h2.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt =
              FlatOpenHyp.shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e) := by
            rw [List.getElem_append_right hge, List.getElem_map]
          have hi0 : i.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]; simpa [heq, FlatOpenHyp.shiftEdge] using hi0
        trans G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).src[
              i.val]'(by
            rw [List.getElem_append_right hge, List.getElem_map]
            simp [FlatOpenHyp.shiftEdge, hi])
          · simp only [List.getElem_append_right hge, List.getElem_map, FlatOpenHyp.shiftEdge]
            omega
          · rfl
    tgt_eq := fun e j => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).length :=
        e.isLt
      dsimp only [phaseTensor, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
        FinHypergraph.disjUnionTgt]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
          have hv := h1.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt =
              G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
          have hj0 : j.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]; simpa [heq] using hj0
        trans (G₁.edges[e.val]'hlt').tgt[j.val]'hj
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).tgt[
              j.val]'(by rw [List.getElem_append_left hlt']; exact hj)
          · simp only [List.getElem_append_left hlt']
          · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2e).tgt.length := by
          have hv := h2.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt =
              FlatOpenHyp.shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e) := by
            rw [List.getElem_append_right hge, List.getElem_map]
          have hj0 : j.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]; simpa [heq, FlatOpenHyp.shiftEdge] using hj0
        trans G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV))[e.val]'heLt).tgt[
              j.val]'(by
            rw [List.getElem_append_right hge, List.getElem_map]
            simp [FlatOpenHyp.shiftEdge, hj])
          · simp only [List.getElem_append_right hge, List.getElem_map, FlatOpenHyp.shiftEdge]
            omega
          · rfl
    phase_eq := fun v => by
      have hp1 := h₁.phases_len
      have hp2 := h₂.phases_len
      refine Fin.addCases (m := (G₁.toPhaseRaw h₁ pEnv).G.V)
        (n := (G₂.toPhaseRaw h₂ pEnv).G.V) (fun a => ?_) (fun b => ?_) v
      · change Fin.addCases (G₁.toPhaseRaw h₁ pEnv).phase (G₂.toPhaseRaw h₂ pEnv).phase
            (Fin.castAdd (G₂.toPhaseRaw h₂ pEnv).G.V a) =
          evalPhaseBag pEnv ((G₁.phases ++ G₂.phases)[a.val]'(by
            have ha : a.val < G₁.numV := a.isLt; simp [hp1, hp2]; omega))
        rw [Fin.addCases_left]
        change evalPhaseBag pEnv (G₁.phases[a.val]'(by
            have ha : a.val < G₁.numV := a.isLt; omega)) = _
        congr 1
        have ha : a.val < G₁.phases.length := by have : a.val < G₁.numV := a.isLt; omega
        exact (List.getElem_append_left ha).symm
      · change Fin.addCases (G₁.toPhaseRaw h₁ pEnv).phase (G₂.toPhaseRaw h₂ pEnv).phase
            (Fin.natAdd (G₁.toPhaseRaw h₁ pEnv).G.V b) =
          evalPhaseBag pEnv ((G₁.phases ++ G₂.phases)[G₁.numV + b.val]'(by
            have hb : b.val < G₂.numV := b.isLt; simp [hp1, hp2]; omega))
        rw [Fin.addCases_right]
        change evalPhaseBag pEnv (G₂.phases[b.val]'(by
            have hb : b.val < G₂.numV := b.isLt; omega)) = _
        congr 1
        have hge : G₁.phases.length ≤ G₁.numV + b.val := by omega
        rw [List.getElem_append_right hge]
        congr 1; omega },
    fun i => by
      apply Fin.ext
      have hi : i.val < (G₁.inMap ++ G₂.inMap.map (· + G₁.numV)).length := by
        have := h1.inMap_len; have := h2.inMap_len; simp; omega
      trans (G₁.inMap ++ G₂.inMap.map (· + G₁.numV))[i.val]'hi
      · rfl
      · rw [List.getElem_append]
        trans (finFunTensor (G₁.toFlatOpenHyp.toRaw h1).left
            (G₂.toFlatOpenHyp.toRaw h2).left i).val
        · rw [finFunTensor_apply_val]
          have hin1 := h1.inMap_len
          split_ifs with hlt hlt'
          · rfl
          · omega
          · omega
          · simp only [List.getElem_map, FlatOpenHyp.toRaw, FlatOpenHyp.toFinHypergraph, hin1]
            omega
        · rfl,
    fun j => by
      apply Fin.ext
      have hj : j.val < (G₁.outMap ++ G₂.outMap.map (· + G₁.numV)).length := by
        have := h1.outMap_len; have := h2.outMap_len; simp; omega
      trans (G₁.outMap ++ G₂.outMap.map (· + G₁.numV))[j.val]'hj
      · rfl
      · rw [List.getElem_append]
        trans (finFunTensor (G₁.toFlatOpenHyp.toRaw h1).right
            (G₂.toFlatOpenHyp.toRaw h2).right j).val
        · rw [finFunTensor_apply_val]
          have hout1 := h1.outMap_len
          split_ifs with hlt hlt'
          · rfl
          · omega
          · omega
          · simp only [List.getElem_map, FlatOpenHyp.toRaw, FlatOpenHyp.toFinHypergraph, hout1]
            omega
        · rfl⟩

theorem valid_and_evalPhase_compHyp {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) {G₁ G₂ : FlatPhaseHyp}
    (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) (hmid : G₁.outArity = G₂.inArity) :
    ∃ hcomp : (compHyp G₁ G₂).Valid sig,
      evalPhase F (sig.toInterp env) ((compHyp G₁ G₂).toPhaseRaw hcomp pEnv) =
        P.comp
          (homCast rfl hmid (evalPhase F (sig.toInterp env) (G₁.toPhaseRaw h₁ pEnv)))
          (evalPhase F (sig.toInterp env) (G₂.toPhaseRaw h₂ pEnv)) := by
  have h1 := h₁.flat_valid
  have h2 := h₂.flat_valid
  obtain ⟨hqlen, hqlt, hpoV⟩ := DPOFlat.coeqVerts_isPushout
    G₁.outMap G₂.inMap (h1.outMap_len.trans hmid) h2.inMap_len h1.outMap_lt h2.inMap_lt
  set pairs := G₁.outMap.zip (G₂.inMap.map (· + G₁.numV))
  set res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  set q := res.2
  have hqget : ∀ x (hx : x < G₁.numV + G₂.numV), q.getD x 0 = q[x]'(by omega) :=
    fun x hx => DPOFlat.getD_eq_getElem q x 0 (by omega)
  obtain ⟨hflatComp, _⟩ := FlatOpenHyp.valid_and_toOpen_compHyp h1 h2 hmid
  have hcomp : (compHyp G₁ G₂).Valid sig :=
    ⟨hflatComp, by simp [compHyp]⟩
  refine ⟨hcomp, ?_⟩
  let A := G₁.toPhaseRawAt rfl hmid h₁ pEnv
  let B := G₂.toPhaseRaw h₂ pEnv
  have hAeval : homCast rfl hmid (evalPhase F (sig.toInterp env) (G₁.toPhaseRaw h₁ pEnv)) =
      evalPhase F (sig.toInterp env) A :=
    (evalPhase_toPhaseRawAt_eq F env pEnv G₁ rfl hmid h₁).symm
  rw [hAeval, ← evalPhase_comp F (sig.toInterp env) A B]
  apply evalPhase_respects_iso F (sig.toInterp env)
  let q₁ : Fin A.G.V → Fin res.1 :=
    fun a => ⟨q[a.val]'(by have := a.isLt; dsimp only [A, toPhaseRawAt, FlatOpenHyp.toRawAt,
      FlatOpenHyp.toFinHypergraph] at this; omega), hqlt _ (List.getElem_mem _)⟩
  let q₂ : Fin B.G.V → Fin res.1 :=
    fun b => ⟨q[G₁.numV + b.val]'(by have := b.isLt; dsimp only [B, toPhaseRaw, FlatOpenHyp.toRaw,
      FlatOpenHyp.toFinHypergraph] at this; omega), hqlt _ (List.getElem_mem _)⟩
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout A.G B.G A.right B.left q₁ q₂ hpoV
  obtain ⟨ψ, hψ₁, hψ₂⟩ := DPORewriting.isoPushoutDiscrete hsq
  have heLen : ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
      (FlatOpenHyp.mapEdgeVerts q)).length = A.G.E + B.G.E := by
    simp [A, B, toPhaseRawAt, toPhaseRaw, FlatOpenHyp.toRawAt, FlatOpenHyp.toRaw,
      FlatOpenHyp.toFinHypergraph]
  let P0 := (A.G.disjUnion B.G).mapVertices (Fin.addCases q₁ q₂)
  let eE : Fin ((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).G.E ≃ Fin P0.E := finCongr heLen
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  let iso₁ : HypergraphIso ((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).G P0 :=
    { vEquiv := Equiv.refl _
      eEquiv := eE
      lbl_eq := fun e => by
        dsimp only [P0, FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionLbl]
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
            (FlatOpenHyp.mapEdgeVerts q)).length := e.isLt
        split_ifs with hlt
        · apply FlatOpenHyp.sigLabel_eq_of_eq
          have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          trans (G₁.edges[e.val]'hlt').label
          · congr 1
          · trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label
            · rw [List.getElem_map, List.getElem_append_left hlt']; rfl
            · rfl
        · apply FlatOpenHyp.sigLabel_eq_of_eq
          have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            have := heLt; simp only [List.length_map, List.length_append] at this; omega
          trans (G₂.edges[e.val - G₁.edges.length]'h2e).label
          · congr 1
          · trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label
            · rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]; rfl
            · rfl
      src_eq := fun e i => by
        apply Fin.ext
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
            (FlatOpenHyp.mapEdgeVerts q)).length := e.isLt
        dsimp only [P0, FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionSrc]
        split_ifs with hlt
        · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          have hv := h1.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
            have heq : ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt =
                FlatOpenHyp.mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
              rw [List.getElem_map, List.getElem_append_left hlt']
            have hi0 : i.val < (sig.get ⟨(((G₁.edges ++
                G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label,
                (hflatComp.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
            rw [hv.src_len]; simp only [heq, FlatOpenHyp.mapEdgeVerts] at hi0; exact hi0
          have hiA : i.val < ((A.G).lbl ⟨e.val, hlt'⟩).dom := by
            change i.val < (sig.get ⟨(G₁.edges[e.val]'hlt').label, _⟩).1
            rw [← hv.src_len]; exact hi
          have hylt : (G₁.edges[e.val]'hlt').src[i.val]'hi < G₁.numV + G₂.numV := by
            have := hv.src_lt _ (List.getElem_mem hi); omega
          let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
          trans (q12 (Fin.castAdd B.G.V ((A.G).src ⟨e.val, hlt'⟩ ⟨i.val, hiA⟩))).val
          · rfl
          · dsimp only [q12]; rw [Fin.addCases_left]
            trans q[(G₁.edges[e.val]'hlt').src[i.val]'hi]'(by omega)
            · rfl
            · rw [← hqget _ hylt]
              trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                  (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).src[i.val]'(by
                rw [List.getElem_map, List.getElem_append_left hlt']
                simp [FlatOpenHyp.mapEdgeVerts, hi])
              · simp only [List.getElem_map, List.getElem_append_left hlt',
                  FlatOpenHyp.mapEdgeVerts]
              · rfl
        · have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            have := heLt; simp only [List.length_map, List.length_append] at this; omega
          have hv := h2.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2e).src.length := by
            have heq : ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt =
                FlatOpenHyp.mapEdgeVerts q (FlatOpenHyp.shiftEdge G₁.numV
                  (G₂.edges[e.val - G₁.edges.length]'h2e)) := by
              rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
            have hi0 : i.val < (sig.get ⟨(((G₁.edges ++
                G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label,
                (hflatComp.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
            rw [hv.src_len]
            simp only [heq, FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge] at hi0; exact hi0
          have hiB : i.val < ((B.G).lbl ⟨e.val - G₁.edges.length, h2e⟩).dom := by
            change i.val < (sig.get ⟨(G₂.edges[e.val - G₁.edges.length]'h2e).label, _⟩).1
            rw [← hv.src_len]; exact hi
          have hylt : (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV <
              G₁.numV + G₂.numV := by
            have := hv.src_lt _ (List.getElem_mem hi); omega
          let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
          trans (q12 (Fin.natAdd A.G.V
              ((B.G).src ⟨e.val - G₁.edges.length, h2e⟩ ⟨i.val, hiB⟩))).val
          · rfl
          · dsimp only [q12]; rw [Fin.addCases_right]
            trans q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi]'(by omega)
            · rfl
            · have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi =
                  (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV :=
                Nat.add_comm ..
              trans q[(G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV]'(by omega)
              · congr 1
              · rw [← hqget _ hylt]
                trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                    (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).src[i.val]'(by
                  rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
                  simp [FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge, hi])
                · simp only [List.getElem_map, List.getElem_append_right hge,
                    FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge]
                · rfl
      tgt_eq := fun e j => by
        apply Fin.ext
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
            (FlatOpenHyp.mapEdgeVerts q)).length := e.isLt
        dsimp only [P0, FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionTgt]
        split_ifs with hlt
        · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          have hv := h1.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
            have heq : ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt =
                FlatOpenHyp.mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
              rw [List.getElem_map, List.getElem_append_left hlt']
            have hj0 : j.val < (sig.get ⟨(((G₁.edges ++
                G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label,
                (hflatComp.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
            rw [hv.tgt_len]; simp only [heq, FlatOpenHyp.mapEdgeVerts] at hj0; exact hj0
          have hjA : j.val < ((A.G).lbl ⟨e.val, hlt'⟩).cod := by
            change j.val < (sig.get ⟨(G₁.edges[e.val]'hlt').label, _⟩).2
            rw [← hv.tgt_len]; exact hj
          have hylt : (G₁.edges[e.val]'hlt').tgt[j.val]'hj < G₁.numV + G₂.numV := by
            have := hv.tgt_lt _ (List.getElem_mem hj); omega
          let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
          trans (q12 (Fin.castAdd B.G.V ((A.G).tgt ⟨e.val, hlt'⟩ ⟨j.val, hjA⟩))).val
          · rfl
          · dsimp only [q12]; rw [Fin.addCases_left]
            trans q[(G₁.edges[e.val]'hlt').tgt[j.val]'hj]'(by omega)
            · rfl
            · rw [← hqget _ hylt]
              trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                  (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).tgt[j.val]'(by
                rw [List.getElem_map, List.getElem_append_left hlt']
                simp [FlatOpenHyp.mapEdgeVerts, hj])
              · simp only [List.getElem_map, List.getElem_append_left hlt',
                  FlatOpenHyp.mapEdgeVerts]
              · rfl
        · have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            have := heLt; simp only [List.length_map, List.length_append] at this; omega
          have hv := h2.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2e).tgt.length := by
            have heq : ((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt =
                FlatOpenHyp.mapEdgeVerts q (FlatOpenHyp.shiftEdge G₁.numV
                  (G₂.edges[e.val - G₁.edges.length]'h2e)) := by
              rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
            have hj0 : j.val < (sig.get ⟨(((G₁.edges ++
                G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).label,
                (hflatComp.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
            rw [hv.tgt_len]
            simp only [heq, FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge] at hj0; exact hj0
          have hjB : j.val < ((B.G).lbl ⟨e.val - G₁.edges.length, h2e⟩).cod := by
            change j.val < (sig.get ⟨(G₂.edges[e.val - G₁.edges.length]'h2e).label, _⟩).2
            rw [← hv.tgt_len]; exact hj
          have hylt : (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV <
              G₁.numV + G₂.numV := by
            have := hv.tgt_lt _ (List.getElem_mem hj); omega
          let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
          trans (q12 (Fin.natAdd A.G.V
              ((B.G).tgt ⟨e.val - G₁.edges.length, h2e⟩ ⟨j.val, hjB⟩))).val
          · rfl
          · dsimp only [q12]; rw [Fin.addCases_right]
            trans q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj]'(by omega)
            · rfl
            · have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj =
                  (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV :=
                Nat.add_comm ..
              trans q[(G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV]'(by omega)
              · congr 1
              · rw [← hqget _ hylt]
                trans (((G₁.edges ++ G₂.edges.map (FlatOpenHyp.shiftEdge G₁.numV)).map
                    (FlatOpenHyp.mapEdgeVerts q))[e.val]'heLt).tgt[j.val]'(by
                  rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
                  simp [FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge, hj])
                · simp only [List.getElem_map, List.getElem_append_right hge,
                    FlatOpenHyp.mapEdgeVerts, FlatOpenHyp.shiftEdge]
                · rfl }
  have hψ₁v : ∀ a : Fin A.G.V,
      ψ.vEquiv ((FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap a) = q₁ a := by
    intro a
    have h := congrArg (fun hh => hh.vMap a) hψ₁
    simpa [HypergraphHom.comp, HypergraphIso.toHom, FinHypergraph.disjInl,
      FinHypergraph.mapVerticesHom, Fin.addCases_left] using h
  have hψ₂v : ∀ b : Fin B.G.V,
      ψ.vEquiv ((FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap b) = q₂ b := by
    intro b
    have h := congrArg (fun hh => hh.vMap b) hψ₂
    simpa [HypergraphHom.comp, HypergraphIso.toHom, FinHypergraph.disjInr,
      FinHypergraph.mapVerticesHom, Fin.addCases_right] using h
  have hψSymm_q₁ : ∀ a : Fin A.G.V,
      ψ.vEquiv.symm (q₁ a) = (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap a := by
    intro a; rw [← hψ₁v a, Equiv.symm_apply_apply]
  have hψSymm_q₂ : ∀ b : Fin B.G.V,
      ψ.vEquiv.symm (q₂ b) = (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap b := by
    intro b; rw [← hψ₂v b, Equiv.symm_apply_apply]
  have hfnEq : (Fin.addCases
        (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap
        (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap) =
      ψ.vEquiv.symm ∘ Fin.addCases q₁ q₂ := by
    funext x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · simp only [Fin.addCases_left, Function.comp_apply, hψSymm_q₁]
    · simp only [Fin.addCases_right, Function.comp_apply, hψSymm_q₂]
  have hphaseEq : ∀ v : Fin ((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).G.V,
      (phaseComp A B).phase ((iso₁.trans ψ.symm).vEquiv v) =
        ((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).phase v := by
    intro v
    let v' : Fin res.1 := v
    change (phaseComp A B).phase (ψ.vEquiv.symm v') =
      evalPhaseBag pEnv (((List.range res.1).map
        (fun w => fiberBag q (G₁.phases ++ G₂.phases) w))[v'.val]'(by simp))
    rw [List.getElem_map, List.getElem_range]
    dsimp only [phaseComp]
    rw [hfnEq, ← fiberSum_comp, fiberSum_equiv, Equiv.symm_symm, Equiv.apply_symm_apply]
    have hqLenAB : q.length = A.G.V + B.G.V := hqlen
    have hphLenAB : (G₁.phases ++ G₂.phases).length = A.G.V + B.G.V := by
      change (G₁.phases ++ G₂.phases).length = G₁.numV + G₂.numV
      simp [h₁.phases_len, h₂.phases_len]
    let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
    have hqFn : ∀ i : Fin (A.G.V + B.G.V),
        (q12 i).val = q[i.val]'(hqLenAB.symm ▸ i.isLt) := by
      intro i
      refine Fin.addCases (m := A.G.V) (n := B.G.V) (fun a => ?_) (fun b => ?_) i
      · dsimp only [q12]; rw [Fin.addCases_left]; rfl
      · dsimp only [q12]; rw [Fin.addCases_right]; rfl
    have hfb := evalPhaseBag_fiberBag pEnv q (G₁.phases ++ G₂.phases) (n := A.G.V + B.G.V)
      hqLenAB hphLenAB q12 hqFn v'
    rw [hfb]
    congr 1
    funext i
    have hp1 := h₁.phases_len
    refine Fin.addCases (m := A.G.V) (n := B.G.V) (fun a => ?_) (fun b => ?_) i
    · rw [Fin.addCases_left]
      have haLt : a.val < G₁.numV := a.isLt
      change evalPhaseBag pEnv (G₁.phases[a.val]'(by omega)) =
        evalPhaseBag pEnv ((G₁.phases ++ G₂.phases)[a.val]'(by
          have := h₂.phases_len; simp [hp1]; omega))
      congr 1
      have ha : a.val < G₁.phases.length := by omega
      exact (List.getElem_append_left ha).symm
    · rw [Fin.addCases_right]
      have hbLt : b.val < G₂.numV := b.isLt
      change evalPhaseBag pEnv (G₂.phases[b.val]'(by
          have := h₂.phases_len; omega)) =
        evalPhaseBag pEnv ((G₁.phases ++ G₂.phases)[G₁.numV + b.val]'(by
          have := h₂.phases_len; simp [hp1]; omega))
      congr 1
      have hge : G₁.phases.length ≤ G₁.numV + b.val := by omega
      rw [List.getElem_append_right hge]
      congr 1; omega
  refine ⟨{ toHypergraphIso := iso₁.trans ψ.symm, phase_eq := hphaseEq }, fun i => ?_, fun j => ?_⟩
  · change ψ.vEquiv.symm (((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).left i) =
      (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap (A.left i)
    rw [← hψSymm_q₁ (A.left i)]
    congr 1
    apply Fin.ext
    have hiLt : i.val < G₁.inArity := i.isLt
    have hi : i.val < (G₁.inMap.map (fun v => q.getD v 0)).length := by
      have := h1.inMap_len; simp; omega
    trans (G₁.inMap.map (fun v => q.getD v 0))[i.val]'hi
    · rfl
    · rw [List.getElem_map]
      have hi' : i.val < G₁.inMap.length := by have := h1.inMap_len; omega
      have hylt : G₁.inMap[i.val]'hi' < G₁.numV + G₂.numV := by
        have := h1.inMap_lt _ (List.getElem_mem hi'); omega
      exact hqget _ hylt
  · change ψ.vEquiv.symm (((compHyp G₁ G₂).toPhaseRaw hcomp pEnv).right j) =
      (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap (B.right j)
    rw [← hψSymm_q₂ (B.right j)]
    congr 1
    apply Fin.ext
    have hjLt : j.val < G₂.outArity := j.isLt
    have hj : j.val < (G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0)).length := by
      have := h2.outMap_len; simp; omega
    trans (G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0))[j.val]'hj
    · rfl
    · rw [List.getElem_map]
      have hj' : j.val < G₂.outMap.length := by have := h2.outMap_len; omega
      have hylt : G₂.outMap[j.val]'hj' + G₁.numV < G₁.numV + G₂.numV := by
        have := h2.outMap_lt _ (List.getElem_mem hj'); omega
      rw [hqget _ hylt]
      dsimp only [q₂, B, toPhaseRaw, FlatOpenHyp.toRaw]
      congr 1; omega

end FlatPhaseHyp

/-! ### Kernel-Reducible Phase Witness Verifiers (`Bool`) -/

/-- Witness for a single phase-decorated DPOI rewrite step `G ⇒ nextHyp`.
Wraps an underlying unphased `FlatDPOIStepWitness` together with context vertex phase bags
`phasesC` and target vertex phase bags `phasesNext`. -/
structure FlatPhaseDPOIStepWitness where
  step : FlatDPOIStepWitness
  phasesC : List PhaseBag
  phasesNext : List PhaseBag
  deriving DecidableEq, Repr

/-- Target `FlatPhaseHyp` reached by a `FlatPhaseDPOIStepWitness`. -/
def FlatPhaseDPOIStepWitness.nextHyp (w : FlatPhaseDPOIStepWitness) : FlatPhaseHyp where
  toFlatOpenHyp := w.step.next
  phases := w.phasesNext

/-- Context `FlatPhaseHyp` of a `FlatPhaseDPOIStepWitness`. -/
def FlatPhaseDPOIStepWitness.contextHyp (w : FlatPhaseDPOIStepWitness) : FlatPhaseHyp where
  toFlatOpenHyp := w.step.C
  phases := w.phasesC

/-- Kernel-reducible `Bool` check that `w` is a boundary- and phase-preserving isomorphism
`G₁ ≅ G₂`. -/
def checkPhaseIso (G₁ G₂ : FlatPhaseHyp) (w : FlatIsoWitness) : Bool :=
  checkIso G₁.toFlat G₂.toFlat w &&
  (G₁.phases.length == G₁.numV) &&
  (G₂.phases.length == G₂.numV) &&
  (List.range G₁.numV).all (fun v =>
    G₂.phases.getD (w.vFwd.getD v G₂.numV) [] == G₁.phases.getD v [])

theorem checkPhaseIso_inArity {G₁ G₂ : FlatPhaseHyp} {w : FlatIsoWitness}
    (h : checkPhaseIso G₁ G₂ w = true) : G₁.inArity = G₂.inArity := by
  simp only [checkPhaseIso, Bool.and_eq_true] at h
  exact checkIso_inArity h.1.1.1

theorem checkPhaseIso_outArity {G₁ G₂ : FlatPhaseHyp} {w : FlatIsoWitness}
    (h : checkPhaseIso G₁ G₂ w = true) : G₁.outArity = G₂.outArity := by
  simp only [checkPhaseIso, Bool.and_eq_true] at h
  exact checkIso_outArity h.1.1.1

/-- Soundness of `checkPhaseIso`: verified witnesses imply equality under `evalPhase`. -/
theorem evalPhase_eq_of_checkPhaseIso {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (pEnv : ℕ → M) {p q : ℕ} {G₁ G₂ : FlatPhaseHyp} {w : FlatIsoWitness}
    (hp₁ : G₁.inArity = p) (hq₁ : G₁.outArity = q) (h₁ : G₁.Valid sig)
    (hp₂ : G₂.inArity = p) (hq₂ : G₂.outArity = q) (h₂ : G₂.Valid sig)
    (hiso : checkPhaseIso G₁ G₂ w = true) :
    evalPhase F (sig.toInterp env) (G₁.toPhaseRawAt hp₁ hq₁ h₁ pEnv) =
      evalPhase F (sig.toInterp env) (G₂.toPhaseRawAt hp₂ hq₂ h₂ pEnv) := by
  simp only [checkPhaseIso, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hiso
  obtain ⟨⟨⟨hisoFlat, _⟩, _⟩, hphaseOk⟩ := hiso
  simp only [checkIso, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hisoFlat
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hvFwd⟩, hvInv⟩, _⟩, _⟩, _⟩,
    heFwd⟩, heInv⟩, hinOk⟩, houtOk⟩, hedgeOk⟩ := hisoFlat
  let vEquiv : Fin G₁.numV ≃ Fin G₂.numV :=
    { toFun := fun x => ⟨w.vFwd.getD x.val G₂.numV, (hvFwd x.val (List.mem_range.mpr x.isLt)).1⟩
      invFun := fun y => ⟨w.vInv.getD y.val G₁.numV, (hvInv y.val (List.mem_range.mpr y.isLt)).1⟩
      left_inv := fun x => Fin.ext (hvFwd x.val (List.mem_range.mpr x.isLt)).2
      right_inv := fun y => Fin.ext (hvInv y.val (List.mem_range.mpr y.isLt)).2 }
  let eEquiv : Fin G₁.edges.length ≃ Fin G₂.edges.length :=
    { toFun := fun i => ⟨w.eFwd.getD i.val G₂.edges.length,
        (heFwd i.val (List.mem_range.mpr i.isLt)).1⟩
      invFun := fun j => ⟨w.eInv.getD j.val G₁.edges.length,
        (heInv j.val (List.mem_range.mpr j.isLt)).1⟩
      left_inv := fun i => Fin.ext (heFwd i.val (List.mem_range.mpr i.isLt)).2
      right_inv := fun j => Fin.ext (heInv j.val (List.mem_range.mpr j.isLt)).2 }
  have hEdgeSpec : ∀ e : Fin G₁.edges.length,
      (G₂.edges[(eEquiv e).val]).label = (G₁.edges[e.val]).label ∧
      (G₁.edges[e.val]).src.map (fun v => w.vFwd.getD v G₂.numV) =
        (G₂.edges[(eEquiv e).val]).src ∧
      (G₁.edges[e.val]).tgt.map (fun v => w.vFwd.getD v G₂.numV) =
        (G₂.edges[(eEquiv e).val]).tgt := by
    intro e
    have hspec := hedgeOk e.val (List.mem_range.mpr e.isLt)
    have h1 := DPOFlat.getD_eq_getElem G₁.edges e.val default e.isLt
    have h2 := DPOFlat.getD_eq_getElem G₂.edges (eEquiv e).val default (eEquiv e).isLt
    dsimp only [eEquiv, Equiv.coe_fn_mk] at h2 ⊢
    rw [h1, h2] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  apply evalPhase_respects_iso F (sig.toInterp env)
  refine ⟨{
    vEquiv := vEquiv
    eEquiv := eEquiv
    lbl_eq := fun e => FlatOpenHyp.sigLabel_eq_of_eq (hEdgeSpec e).1 _ _
    src_eq := fun e i => by
      have hsrc := (hEdgeSpec ⟨e.val, e.isLt⟩).2.1
      apply Fin.ext
      dsimp only [FlatPhaseHyp.toPhaseRawAt, FlatOpenHyp.toRawAt, FlatOpenHyp.toFinHypergraph,
        vEquiv, Equiv.coe_fn_mk, Fin.val_cast]
      have hi : i.val < (G₁.edges[e.val]'(e.isLt)).src.length := by
        have := (h₁.flat_valid.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)).src_len
        have := i.isLt; dsimp only [FlatPhaseHyp.toPhaseRawAt, FlatOpenHyp.toRawAt,
          FlatOpenHyp.toFinHypergraph] at this; omega
      have hget := congrArg (fun l : List ℕ => l.getD i.val G₂.numV) hsrc
      rw [DPOFlat.getD_eq_getElem _ i.val G₂.numV (by simp only [List.length_map]; exact hi),
        List.getElem_map,
        DPOFlat.getD_eq_getElem _ i.val G₂.numV (by rw [← hsrc, List.length_map]; exact hi)]
        at hget
      exact hget.symm
    tgt_eq := fun e j => by
      have htgt := (hEdgeSpec ⟨e.val, e.isLt⟩).2.2
      apply Fin.ext
      dsimp only [FlatPhaseHyp.toPhaseRawAt, FlatOpenHyp.toRawAt, FlatOpenHyp.toFinHypergraph,
        vEquiv, Equiv.coe_fn_mk, Fin.val_cast]
      have hj : j.val < (G₁.edges[e.val]'(e.isLt)).tgt.length := by
        have := (h₁.flat_valid.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)).tgt_len
        have := j.isLt; dsimp only [FlatPhaseHyp.toPhaseRawAt, FlatOpenHyp.toRawAt,
          FlatOpenHyp.toFinHypergraph] at this; omega
      have hget := congrArg (fun l : List ℕ => l.getD j.val G₂.numV) htgt
      rw [DPOFlat.getD_eq_getElem _ j.val G₂.numV (by simp only [List.length_map]; exact hj),
        List.getElem_map,
        DPOFlat.getD_eq_getElem _ j.val G₂.numV (by rw [← htgt, List.length_map]; exact hj)]
        at hget
      exact hget.symm
    phase_eq := fun v => by
      have hv := hphaseOk v.val (List.mem_range.mpr v.isLt)
      have hv1 : G₁.phases.getD v.val [] = G₁.phases[v.val]'(h₁.phases_len.symm ▸ v.isLt) :=
        DPOFlat.getD_eq_getElem G₁.phases v.val [] (h₁.phases_len.symm ▸ v.isLt)
      have hv2 : G₂.phases.getD (vEquiv v).val [] =
          G₂.phases[(vEquiv v).val]'(h₂.phases_len.symm ▸ (vEquiv v).isLt) :=
        DPOFlat.getD_eq_getElem G₂.phases (vEquiv v).val [] (h₂.phases_len.symm ▸ (vEquiv v).isLt)
      dsimp only [vEquiv, Equiv.coe_fn_mk] at hv2
      rw [hv1, hv2] at hv
      exact congrArg (evalPhaseBag pEnv) hv },
    fun i => by
      apply Fin.ext
      have hi : i.val < (G₁.inMap.zip G₂.inMap).length := by
        have h1 := h₁.flat_valid.inMap_len; have h2 := h₂.flat_valid.inMap_len
        simp only [List.length_zip, h1, h2]; omega
      have hmem := List.getElem_mem hi
      rw [List.getElem_zip] at hmem
      exact hinOk _ hmem,
    fun j => by
      apply Fin.ext
      have hj : j.val < (G₁.outMap.zip G₂.outMap).length := by
        have h1 := h₁.flat_valid.outMap_len; have h2 := h₂.flat_valid.outMap_len
        simp only [List.length_zip, h1, h2]; omega
      have hmem := List.getElem_mem hj
      rw [List.getElem_zip] at hmem
      exact houtOk _ hmem⟩

/-- Kernel-reducible `Bool` check that `w` is a valid phase-decorated DPOI rewrite step `G ⇒ H`
using one of `rules` (forward if `w.step.rev = false`, backward if `w.step.rev = true`). -/
def checkPhaseDPOIStep (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (G H : FlatPhaseHyp) (w : FlatPhaseDPOIStepWitness) : Bool :=
  if hidx : w.step.ruleIdx < rules.length then
    let pair := rules[w.step.ruleIdx]
    let L := if w.step.rev then pair.2 else pair.1
    let R := if w.step.rev then pair.1 else pair.2
    let flatRules := rules.map fun p => (p.1.toFlatOpenHyp, p.2.toFlatOpenHyp)
    checkDPOIStep sig flatRules G.toFlatOpenHyp H.toFlatOpenHyp w.step &&
    (w.phasesC.length == w.step.C.numV) &&
    (G.phases.length == G.numV) &&
    (H.phases.length == H.numV) &&
    (L.phases.length == L.numV) &&
    (R.phases.length == R.numV) &&
    (List.range G.numV).all (fun v =>
      G.phases.getD v [] ==
        mergeSorted (fiberBag w.step.m.vMap L.phases v)
          (fiberBag w.step.cG.vMap w.phasesC v)) &&
    (List.range H.numV).all (fun v =>
      H.phases.getD v [] ==
        mergeSorted (fiberBag w.step.n.vMap R.phases v)
          (fiberBag w.step.cH.vMap w.phasesC v))
  else
    false

/-- Kernel-reducible `Bool` check for a multi-step phase-decorated DPOI chain `G ⇒* H`. -/
def checkPhaseDPOIChain (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp)) :
    FlatPhaseHyp → FlatPhaseHyp → List FlatPhaseDPOIStepWitness → Bool
  | G, H, [] => G == H
  | G, H, [s] => checkPhaseDPOIStep sig rules G H s
  | G, H, s :: s' :: rest =>
    checkPhaseDPOIStep sig rules G s.nextHyp s &&
      checkPhaseDPOIChain sig rules s.nextHyp H (s' :: rest)

/-- Build the bidirectional `Set (PhaseDPORule M sig.toPROPSig)` associated with a validated list
of flat phase rule pairs and phase environment `pEnv`. -/
def flatPhaseRuleSet {M : Type} [AddCommMonoid M] {sig : FlatSig} (pEnv : ℕ → M)
    (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (hrules : ∀ p ∈ rules,
      p.1.Valid sig ∧ p.2.Valid sig ∧ p.1.inArity = p.2.inArity ∧ p.1.outArity = p.2.outArity) :
    Set (PhaseDPORewriting.PhaseDPORule M sig.toPROPSig) :=
  { r | ∃ (i : Fin rules.length) (rev : Bool),
      let p := rules[i.val]
      let hp := hrules p (List.getElem_mem _)
      if rev then
        r = { m := p.2.inArity, n := p.2.outArity,
              lhs := p.2.toPhaseRaw hp.2.1 pEnv,
              rhs := p.1.toPhaseRawAt hp.2.2.1 hp.2.2.2 hp.1 pEnv }
      else
        r = { m := p.1.inArity, n := p.1.outArity,
              lhs := p.1.toPhaseRaw hp.1 pEnv,
              rhs := p.2.toPhaseRawAt hp.2.2.1.symm hp.2.2.2.symm hp.2.1 pEnv } }

private theorem phaseAddCases_eq_append {sig : FlatSig} {m n : ℕ} (X : FlatOpenHyp)
    (hm : X.inArity = m) (hn : X.outArity = n) (hX : X.Valid sig) :
    Fin.addCases (X.toRawAt hm hn hX).left (X.toRawAt hm hn hX).right =
      fun x : Fin (m + n) =>
        ⟨(X.inMap ++ X.outMap)[x.val]'(by
          have := hX.inMap_len; have := hX.outMap_len; simp; omega),
         by
          have hmem : (X.inMap ++ X.outMap)[x.val]'(by
              have := hX.inMap_len; have := hX.outMap_len; simp; omega) ∈ X.inMap ++ X.outMap :=
            List.getElem_mem _
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hX.inMap_lt _ h1
          · exact hX.outMap_lt _ h2⟩ := by
  funext x
  apply Fin.ext
  have hin := hX.inMap_len
  refine Fin.addCases (fun a => ?_) (fun b => ?_) x
  · simp only [Fin.addCases_left, FlatOpenHyp.toRawAt, Fin.val_castAdd]
    rw [List.getElem_append_left (by omega)]
  · simp only [Fin.addCases_right, FlatOpenHyp.toRawAt, Fin.val_natAdd]
    rw [List.getElem_append_right (by omega)]
    simp [hin, hm]

private theorem mem_flatPhaseRuleSet {M : Type} [AddCommMonoid M] {sig : FlatSig} (pEnv : ℕ → M)
    {rules : List (FlatPhaseHyp × FlatPhaseHyp)}
    (hrules : ∀ r ∈ rules,
      r.1.Valid sig ∧ r.2.Valid sig ∧ r.1.inArity = r.2.inArity ∧ r.1.outArity = r.2.outArity)
    (i : Fin rules.length) (rev : Bool)
    (hL : (if rev then rules[i.val].2 else rules[i.val].1).Valid sig)
    (hR : (if rev then rules[i.val].1 else rules[i.val].2).Valid sig)
    (hIn : (if rev then rules[i.val].1 else rules[i.val].2).inArity =
      (if rev then rules[i.val].2 else rules[i.val].1).inArity)
    (hOut : (if rev then rules[i.val].1 else rules[i.val].2).outArity =
      (if rev then rules[i.val].2 else rules[i.val].1).outArity) :
    ({ m := (if rev then rules[i.val].2 else rules[i.val].1).inArity
       n := (if rev then rules[i.val].2 else rules[i.val].1).outArity
       lhs := (if rev then rules[i.val].2 else rules[i.val].1).toPhaseRaw hL pEnv
       rhs := (if rev then rules[i.val].1 else rules[i.val].2).toPhaseRawAt hIn hOut hR pEnv } :
      PhaseDPORewriting.PhaseDPORule M sig.toPROPSig) ∈ flatPhaseRuleSet pEnv rules hrules := by
  refine ⟨i, rev, ?_⟩
  cases rev <;> rfl

/-- Soundness of `checkPhaseDPOIStep`: produces a `PhaseDPORewriting.PhaseDPOIStepOnSet` witness. -/
theorem phaseDpoiStep_of_checkPhaseDPOIStep {M : Type} [AddCommMonoid M] {sig : FlatSig}
    {p q : ℕ} (pEnv : ℕ → M) {rules : List (FlatPhaseHyp × FlatPhaseHyp)}
    (hrules : ∀ r ∈ rules,
      r.1.Valid sig ∧ r.2.Valid sig ∧ r.1.inArity = r.2.inArity ∧ r.1.outArity = r.2.outArity)
    {G H : FlatPhaseHyp} {w : FlatPhaseDPOIStepWitness}
    (hpG : G.inArity = p) (hqG : G.outArity = q) (hG : G.Valid sig)
    (hstep : checkPhaseDPOIStep sig rules G H w = true) :
    ∃ (hpH : H.inArity = p) (hqH : H.outArity = q) (hH : H.Valid sig),
      PhaseDPORewriting.PhaseDPOIStepOnSet (flatPhaseRuleSet pEnv rules hrules)
        (G.toPhaseRawAt hpG hqG hG pEnv) (H.toPhaseRawAt hpH hqH hH pEnv) := by
  unfold checkPhaseDPOIStep at hstep
  by_cases hidx : w.step.ruleIdx < rules.length
  · simp only [hidx, ↓reduceDIte] at hstep
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hstep
    obtain ⟨⟨⟨⟨⟨⟨⟨hflatStep, hphCLen⟩, hphGLen⟩, hphHLen⟩, hphLLen⟩, hphRLen⟩,
      hphL⟩, hphR⟩ := hstep
    set pair := rules[w.step.ruleIdx]
    have hpair := hrules pair (List.getElem_mem _)
    set L := if w.step.rev then pair.2 else pair.1
    set R := if w.step.rev then pair.1 else pair.2
    have hLvalid : L.Valid sig := by
      dsimp only [L]; split_ifs
      · exact hpair.2.1
      · exact hpair.1
    have hRvalid : R.Valid sig := by
      dsimp only [R]; split_ifs
      · exact hpair.1
      · exact hpair.2.1
    have hidxFlat : w.step.ruleIdx <
        (rules.map fun p => (p.1.toFlatOpenHyp, p.2.toFlatOpenHyp)).length := by
      simp [hidx]
    unfold checkDPOIStep at hflatStep
    simp only [hidxFlat, ↓reduceDIte, List.getElem_map] at hflatStep
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hflatStep
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLRin, hLRout⟩, hGHin⟩, hGHout⟩, hCin⟩, hCout⟩,
      hCvalB⟩, hHvalB⟩, hiClen⟩, hiClt⟩, hpoL⟩, hpoR⟩,
      hCGL⟩, hCGR⟩, hCHL⟩, hCHR⟩ := hflatStep
    have hC := FlatOpenHyp.valid_of_checkValid hCvalB
    have hHflat := FlatOpenHyp.valid_of_checkValid hHvalB
    have hH : H.Valid sig := ⟨hHflat, hphHLen⟩
    have hpH : H.inArity = p := hGHin.symm.trans hpG
    have hqH : H.outArity = q := hGHout.symm.trans hqG
    have hpC : w.step.C.inArity = p := hCin.trans hpG
    have hqC : w.step.C.outArity = q := hCout.trans hqG
    have hLflatEq : (if w.step.rev then pair.2.toFlatOpenHyp else pair.1.toFlatOpenHyp) =
        L.toFlatOpenHyp := by
      dsimp only [L]; cases w.step.rev <;> rfl
    have hRflatEq : (if w.step.rev then pair.1.toFlatOpenHyp else pair.2.toFlatOpenHyp) =
        R.toFlatOpenHyp := by
      dsimp only [R]; cases w.step.rev <;> rfl
    rw [hLflatEq] at hLRin hLRout hiClen hpoL hpoR
    rw [hRflatEq] at hLRin hLRout hpoR
    have hRin : R.inArity = L.inArity := hLRin.symm
    have hRout : R.outArity = L.outArity := hLRout.symm
    refine ⟨hpH, hqH, hH, ?_⟩
    let rule : PhaseDPORewriting.PhaseDPORule M sig.toPROPSig :=
      { m := L.inArity, n := L.outArity,
        lhs := L.toPhaseRaw hLvalid pEnv,
        rhs := R.toPhaseRawAt hRin hRout hRvalid pEnv }
    have hruleMem : rule ∈ flatPhaseRuleSet pEnv rules hrules :=
      mem_flatPhaseRuleSet pEnv hrules ⟨w.step.ruleIdx, hidx⟩ w.step.rev hLvalid hRvalid hRin hRout
    have hmL_chk : checkHom L.toFlatOpenHyp G.toFlatOpenHyp w.step.m = true := by
      unfold checkDiscretePushout at hpoL; simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.1
    have hcL_chk : checkHom w.step.C G.toFlatOpenHyp w.step.cG = true := by
      unfold checkDiscretePushout at hpoL; simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.2
    have hmR_chk : checkHom R.toFlatOpenHyp H.toFlatOpenHyp w.step.n = true := by
      unfold checkDiscretePushout at hpoR; simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.1
    have hcR_chk : checkHom w.step.C H.toFlatOpenHyp w.step.cH = true := by
      unfold checkDiscretePushout at hpoR; simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.2
    have hpoL_sq := isPushoutSquare_of_checkDiscretePushout hLvalid.flat_valid hC hG.flat_valid hpoL
      (by simp [hLvalid.flat_valid.inMap_len, hLvalid.flat_valid.outMap_len]) hiClen
      (fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                      · exact hLvalid.flat_valid.inMap_lt v h1
                      · exact hLvalid.flat_valid.outMap_lt v h2)
      hiClt hmL_chk hcL_chk
    have hpoR_sq := isPushoutSquare_of_checkDiscretePushout hRvalid.flat_valid hC hH.flat_valid hpoR
      (by simp [hRvalid.flat_valid.inMap_len, hRvalid.flat_valid.outMap_len, hLRin, hLRout])
      (by simpa [hLRin, hLRout] using hiClen)
      (fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                      · exact hRvalid.flat_valid.inMap_lt v h1
                      · exact hRvalid.flat_valid.outMap_lt v h2)
      hiClt hmR_chk hcR_chk
    have haddL := phaseAddCases_eq_append L.toFlatOpenHyp rfl rfl hLvalid.flat_valid
    have haddR := phaseAddCases_eq_append R.toFlatOpenHyp hRin hRout hRvalid.flat_valid
    have hmLvLen : w.step.m.vMap.length = L.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hmL_chk; exact hmL_chk.1.1.1.1
    have hcGvLen : w.step.cG.vMap.length = w.step.C.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcL_chk; exact hcL_chk.1.1.1.1
    have hmRvLen : w.step.n.vMap.length = R.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hmR_chk; exact hmR_chk.1.1.1.1
    have hcHvLen : w.step.cH.vMap.length = w.step.C.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcR_chk; exact hcR_chk.1.1.1.1
    let toDPOI : DPORewriting.DPOIStep
        ⟨rule.m, rule.n, rule.lhs.toRawOpenHypergraph, rule.rhs.toRawOpenHypergraph⟩
        (G.toPhaseRawAt hpG hqG hG pEnv).toRawOpenHypergraph
        (H.toPhaseRawAt hpH hqH hH pEnv).toRawOpenHypergraph :=
      { C := w.step.C.toFinHypergraph hC
        iC := fun x =>
          ⟨w.step.iC[x.val]'(by have : x.val < L.inArity + L.outArity := x.isLt; omega),
            hiClt _ (List.getElem_mem _)⟩
        jC_left := (w.step.C.toRawAt hpC hqC hC).left
        jC_right := (w.step.C.toRawAt hpC hqC hC).right
        mL := toHypergraphHom_of_checkHom hmL_chk hLvalid.flat_valid hG.flat_valid
        cL := toHypergraphHom_of_checkHom hcL_chk hC hG.flat_valid
        mR := toHypergraphHom_of_checkHom hmR_chk hRvalid.flat_valid hH.flat_valid
        cR := toHypergraphHom_of_checkHom hcR_chk hC hH.flat_valid
        leftPushout := by
          change FinHypergraph.IsPushoutSquare
            (FinHypergraph.discreteHom (Fin.addCases
              (L.toFlatOpenHyp.toRawAt rfl rfl hLvalid.flat_valid).left
              (L.toFlatOpenHyp.toRawAt rfl rfl hLvalid.flat_valid).right)) _ _ _
          rw [haddL]; exact hpoL_sq
        rightPushout := by
          change FinHypergraph.IsPushoutSquare
            (FinHypergraph.discreteHom (Fin.addCases
              (R.toFlatOpenHyp.toRawAt hRin hRout hRvalid.flat_valid).left
              (R.toFlatOpenHyp.toRawAt hRin hRout hRvalid.flat_valid).right)) _ _ _
          rw [haddR]; exact hpoR_sq
        left_outer_L := fun x => by
          apply Fin.ext
          have hx : x.val < (w.step.C.inMap.zip G.inMap).length := by
            simp [hC.inMap_len, hG.flat_valid.inMap_len, hpC, hpG]
          have hmem := List.getElem_mem hx
          rw [List.getElem_zip] at hmem
          have h1 := hCGL _ hmem
          have hv : w.step.C.inMap[x.val]'(by have := hC.inMap_len; omega) < w.step.C.numV :=
            hC.inMap_lt _ (List.getElem_mem _)
          rw [DPOFlat.getD_eq_getElem w.step.cG.vMap _ G.numV (by omega)] at h1
          exact h1
        right_outer_L := fun y => by
          apply Fin.ext
          have hy : y.val < (w.step.C.outMap.zip G.outMap).length := by
            simp [hC.outMap_len, hG.flat_valid.outMap_len, hqC, hqG]
          have hmem := List.getElem_mem hy
          rw [List.getElem_zip] at hmem
          have h1 := hCGR _ hmem
          have hv : w.step.C.outMap[y.val]'(by have := hC.outMap_len; omega) < w.step.C.numV :=
            hC.outMap_lt _ (List.getElem_mem _)
          rw [DPOFlat.getD_eq_getElem w.step.cG.vMap _ G.numV (by omega)] at h1
          exact h1
        left_outer_R := fun x => by
          apply Fin.ext
          have hx : x.val < (w.step.C.inMap.zip H.inMap).length := by
            simp [hC.inMap_len, hH.flat_valid.inMap_len, hpC, hpH]
          have hmem := List.getElem_mem hx
          rw [List.getElem_zip] at hmem
          have h1 := hCHL _ hmem
          have hv : w.step.C.inMap[x.val]'(by have := hC.inMap_len; omega) < w.step.C.numV :=
            hC.inMap_lt _ (List.getElem_mem _)
          rw [DPOFlat.getD_eq_getElem w.step.cH.vMap _ H.numV (by omega)] at h1
          exact h1
        right_outer_R := fun y => by
          apply Fin.ext
          have hy : y.val < (w.step.C.outMap.zip H.outMap).length := by
            simp [hC.outMap_len, hH.flat_valid.outMap_len, hqC, hqH]
          have hmem := List.getElem_mem hy
          rw [List.getElem_zip] at hmem
          have h1 := hCHR _ hmem
          have hv : w.step.C.outMap[y.val]'(by have := hC.outMap_len; omega) < w.step.C.numV :=
            hC.outMap_lt _ (List.getElem_mem _)
          rw [DPOFlat.getD_eq_getElem w.step.cH.vMap _ H.numV (by omega)] at h1
          exact h1 }
    let phaseC : Fin toDPOI.C.V → M :=
      fun c => evalPhaseBag pEnv (w.phasesC[c.val]'(by
        have := c.isLt; dsimp only [toDPOI, FlatOpenHyp.toFinHypergraph] at this; omega))
    refine ⟨rule, hruleMem, ⟨{
      toDPOIStep := toDPOI
      phaseC := phaseC
      left_phase := fun v => by
        have hv := hphL v.val (List.mem_range.mpr v.isLt)
        have hget : G.phases.getD v.val [] = G.phases[v.val]'(hG.phases_len.symm ▸ v.isLt) :=
          DPOFlat.getD_eq_getElem G.phases v.val [] (hG.phases_len.symm ▸ v.isLt)
        rw [hget] at hv
        have hev := congrArg (evalPhaseBag pEnv) hv
        rw [evalPhaseBag_mergeSorted] at hev
        have hfbL := evalPhaseBag_fiberBag pEnv w.step.m.vMap L.phases hmLvLen hphLLen
          toDPOI.mL.vMap (fun _ => rfl) v
        have hfbC := evalPhaseBag_fiberBag pEnv w.step.cG.vMap w.phasesC hcGvLen hphCLen
          toDPOI.cL.vMap (fun _ => rfl) v
        rw [hfbL, hfbC] at hev
        exact hev
      right_phase := fun v => by
        have hv := hphR v.val (List.mem_range.mpr v.isLt)
        have hget : H.phases.getD v.val [] = H.phases[v.val]'(hH.phases_len.symm ▸ v.isLt) :=
          DPOFlat.getD_eq_getElem H.phases v.val [] (hH.phases_len.symm ▸ v.isLt)
        rw [hget] at hv
        have hev := congrArg (evalPhaseBag pEnv) hv
        rw [evalPhaseBag_mergeSorted] at hev
        have hfbR := evalPhaseBag_fiberBag pEnv w.step.n.vMap R.phases hmRvLen hphRLen
          toDPOI.mR.vMap (fun _ => rfl) v
        have hfbC := evalPhaseBag_fiberBag pEnv w.step.cH.vMap w.phasesC hcHvLen hphCLen
          toDPOI.cR.vMap (fun _ => rfl) v
        rw [hfbR, hfbC] at hev
        exact hev }⟩⟩
  · simp only [hidx, ↓reduceDIte, Bool.false_eq_true] at hstep

/-- Soundness of `checkPhaseDPOIChain`: connects a verified witness chain directly to
`PhaseDPORewriting.PhaseDPOIStar`. -/
theorem phaseDpoiStar_of_checkPhaseDPOIChain {M : Type} [AddCommMonoid M] {sig : FlatSig}
    {p q : ℕ} (pEnv : ℕ → M) {rules : List (FlatPhaseHyp × FlatPhaseHyp)}
    (hrules : ∀ r ∈ rules,
      r.1.Valid sig ∧ r.2.Valid sig ∧ r.1.inArity = r.2.inArity ∧ r.1.outArity = r.2.outArity) :
    ∀ (steps : List FlatPhaseDPOIStepWitness) {G H : FlatPhaseHyp}
      (hpG : G.inArity = p) (hqG : G.outArity = q) (hG : G.Valid sig)
      (hpH : H.inArity = p) (hqH : H.outArity = q) (hH : H.Valid sig),
      checkPhaseDPOIChain sig rules G H steps = true →
      PhaseDPORewriting.PhaseDPOIStar (flatPhaseRuleSet pEnv rules hrules)
        (G.toPhaseRawAt hpG hqG hG pEnv) (H.toPhaseRawAt hpH hqH hH pEnv)
  | [], G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    simp only [checkPhaseDPOIChain, beq_iff_eq] at hchk
    subst hchk
    exact Relation.ReflTransGen.refl
  | [s], G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    obtain ⟨_, _, _, hstep⟩ := phaseDpoiStep_of_checkPhaseDPOIStep pEnv hrules hpG hqG hG hchk
    exact Relation.ReflTransGen.single hstep
  | s :: s' :: rest, G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    simp only [checkPhaseDPOIChain, Bool.and_eq_true] at hchk
    obtain ⟨hpN, hqN, hN, hstep⟩ :=
      phaseDpoiStep_of_checkPhaseDPOIStep pEnv hrules hpG hqG hG hchk.1
    have hrest :=
      phaseDpoiStar_of_checkPhaseDPOIChain pEnv hrules (s' :: rest) hpN hqN hN hpH hqH hH hchk.2
    exact Relation.ReflTransGen.head hstep hrest

/-! ### Reified `PhaseHypExpr` AST and Top-Level Soundness Theorems -/

/-- Reified syntax tree for PROP + phase-Frobenius + arbitrary-generator diagrams. -/
inductive PhaseHypExpr (sig : FlatSig) : ℕ → ℕ → Type
  | id (n : ℕ) : PhaseHypExpr sig n n
  | comp {m k n : ℕ} (f : PhaseHypExpr sig m k) (g : PhaseHypExpr sig k n) : PhaseHypExpr sig m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : PhaseHypExpr sig m₁ n₁) (g : PhaseHypExpr sig m₂ n₂) :
      PhaseHypExpr sig (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : PhaseHypExpr sig (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : PhaseHypExpr sig m₁ n₁) :
      PhaseHypExpr sig m₂ n₂
  | μ : PhaseHypExpr sig 2 1
  | η : PhaseHypExpr sig 0 1
  | δ : PhaseHypExpr sig 1 2
  | ε : PhaseHypExpr sig 1 0
  | cup : PhaseHypExpr sig 0 2
  | cap : PhaseHypExpr sig 2 0
  | spider (bag : PhaseBag) (m n : ℕ) : PhaseHypExpr sig m n
  | phase (bag : PhaseBag) : PhaseHypExpr sig 1 1
  | gen (idx : Fin sig.length) : PhaseHypExpr sig (sig.get idx).1 (sig.get idx).2

/-- A reified phase-decorated rewrite rule `(lhs, rhs)` of common arity `(m, n)` over `sig`. -/
structure ReifiedPhaseRule (sig : FlatSig) where
  m : ℕ
  n : ℕ
  lhs : PhaseHypExpr sig m n
  rhs : PhaseHypExpr sig m n

namespace PhaseHypExpr

/-- Interpret a `PhaseHypExpr sig m n` in any PROP `P` equipped with `F : PhaseFrobInPROP M P`,
symbolic phase environment `pEnv : ℕ → M`, and generator environment `env`. -/
def denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    {m n : ℕ} → PhaseHypExpr sig m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote F pEnv env) (g.denote F pEnv env)
  | _, _, .tensor f g => P.tensor (f.denote F pEnv env) (g.denote F pEnv env)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote F pEnv env)
  | _, _, .μ => F.μ
  | _, _, .η => F.η
  | _, _, .δ => F.δ
  | _, _, .ε => F.ε
  | _, _, .cup => F.toSelfDualPROP.cup
  | _, _, .cap => F.toSelfDualPROP.cap
  | _, _, .spider bag m n => F.spider (evalPhaseBag pEnv bag) m n
  | _, _, .phase bag => F.phase (evalPhaseBag pEnv bag)
  | _, _, .gen idx => env idx

/-- Fast computable evaluator `PhaseHypExpr sig m n → FlatPhaseHyp`. -/
def eval {sig : FlatSig} : {m n : ℕ} → PhaseHypExpr sig m n → FlatPhaseHyp
  | _, _, .id n => FlatPhaseHyp.idHyp n
  | _, _, .comp f g => FlatPhaseHyp.compHyp f.eval g.eval
  | _, _, .tensor f g => FlatPhaseHyp.tensorHyp f.eval g.eval
  | _, _, .braid m n => FlatPhaseHyp.braidHyp m n
  | _, _, .cast _ _ f => f.eval
  | _, _, .μ => FlatPhaseHyp.frobMulHyp
  | _, _, .η => FlatPhaseHyp.frobUnitHyp
  | _, _, .δ => FlatPhaseHyp.frobComulHyp
  | _, _, .ε => FlatPhaseHyp.frobCounitHyp
  | _, _, .cup => FlatPhaseHyp.cupHyp
  | _, _, .cap => FlatPhaseHyp.capHyp
  | _, _, .spider bag m n => FlatPhaseHyp.spiderHyp bag m n
  | _, _, .phase bag => FlatPhaseHyp.phaseHyp bag
  | _, _, .gen idx => FlatPhaseHyp.genHyp sig idx.val

private theorem homCast_comp_eq {P : PROP.{u}} {a b c d m k n : ℕ}
    (ha : a = m) (hb : b = k) (hc : c = k) (hd : d = n)
    (mf : P.Hom a b) (mg : P.Hom c d) :
    P.comp (homCast ha hb mf) (homCast hc hd mg) =
      homCast ha hd (P.comp (homCast rfl (hb.trans hc.symm) mf) mg) := by
  subst ha; subst hb; subst hc; subst hd; rfl

private theorem homCast_tensor_eq {P : PROP.{u}} {a b c d m₁ n₁ m₂ n₂ : ℕ}
    (ha : a = m₁) (hb : b = n₁) (hc : c = m₂) (hd : d = n₂)
    (mf : P.Hom a b) (mg : P.Hom c d) :
    P.tensor (homCast ha hb mf) (homCast hc hd mg) =
      homCast (congrArg₂ (· + ·) ha hc) (congrArg₂ (· + ·) hb hd) (P.tensor mf mg) := by
  subst ha; subst hb; subst hc; subst hd; rfl

/-- Every `PhaseHypExpr.eval` is well-formed and denotes the same morphism via
`evalPhase F (sig.toInterp env)`. -/
theorem eval_valid_and_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    ∀ {m n : ℕ} (e : PhaseHypExpr sig m n),
      ∃ (hm : e.eval.inArity = m) (hn : e.eval.outArity = n) (h : e.eval.Valid sig),
        e.denote F pEnv env =
          evalPhase F (sig.toInterp env) (e.eval.toPhaseRawAt hm hn h pEnv)
  | _, _, .id n =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_idHyp sig n, (FlatPhaseHyp.evalPhase_idHyp F env pEnv n).symm⟩
  | m, n, .comp f g => by
    dsimp only [denote, eval]
    obtain ⟨hmf, hnf, hf, hdf⟩ := eval_valid_and_denote F pEnv env f
    obtain ⟨hmg, hng, hg, hdg⟩ := eval_valid_and_denote F pEnv env g
    have hmid : f.eval.outArity = g.eval.inArity := hnf.trans hmg.symm
    obtain ⟨hcomp, hevalComp⟩ := FlatPhaseHyp.valid_and_evalPhase_compHyp F env pEnv hf hg hmid
    have hmc : (FlatPhaseHyp.compHyp f.eval g.eval).inArity = m := hmf
    have hnc : (FlatPhaseHyp.compHyp f.eval g.eval).outArity = n := hng
    refine ⟨hmc, hnc, hcomp, ?_⟩
    rw [FlatPhaseHyp.evalPhase_toPhaseRawAt_eq, hevalComp, hdf, hdg,
      FlatPhaseHyp.evalPhase_toPhaseRawAt_eq, FlatPhaseHyp.evalPhase_toPhaseRawAt_eq]
    exact homCast_comp_eq hmf hnf hmg hng _ _
  | _, _, .tensor (m₁ := m₁) (n₁ := n₁) (m₂ := m₂) (n₂ := n₂) f g => by
    dsimp only [denote, eval]
    obtain ⟨hmf, hnf, hf, hdf⟩ := eval_valid_and_denote F pEnv env f
    obtain ⟨hmg, hng, hg, hdg⟩ := eval_valid_and_denote F pEnv env g
    have hmt : (FlatPhaseHyp.tensorHyp f.eval g.eval).inArity = m₁ + m₂ :=
      congrArg₂ (· + ·) hmf hmg
    have hnt : (FlatPhaseHyp.tensorHyp f.eval g.eval).outArity = n₁ + n₂ :=
      congrArg₂ (· + ·) hnf hng
    refine ⟨hmt, hnt, FlatPhaseHyp.valid_tensorHyp hf hg, ?_⟩
    rw [FlatPhaseHyp.evalPhase_toPhaseRawAt_eq, FlatPhaseHyp.evalPhase_tensorHyp, hdf, hdg,
      FlatPhaseHyp.evalPhase_toPhaseRawAt_eq, FlatPhaseHyp.evalPhase_toPhaseRawAt_eq]
    exact homCast_tensor_eq hmf hnf hmg hng _ _
  | _, _, .braid m n =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_braidHyp sig m n,
      (FlatPhaseHyp.evalPhase_braidHyp F env pEnv m n).symm⟩
  | _, _, .cast hm hn f => by
    subst hm; subst hn
    exact eval_valid_and_denote F pEnv env f
  | _, _, .μ =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_frobMulHyp sig,
      (FlatPhaseHyp.evalPhase_frobMulHyp F env pEnv).symm⟩
  | _, _, .η =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_frobUnitHyp sig,
      (FlatPhaseHyp.evalPhase_frobUnitHyp F env pEnv).symm⟩
  | _, _, .δ =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_frobComulHyp sig,
      (FlatPhaseHyp.evalPhase_frobComulHyp F env pEnv).symm⟩
  | _, _, .ε =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_frobCounitHyp sig,
      (FlatPhaseHyp.evalPhase_frobCounitHyp F env pEnv).symm⟩
  | _, _, .cup =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_cupHyp sig,
      (FlatPhaseHyp.evalPhase_cupHyp F env pEnv).symm⟩
  | _, _, .cap =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_capHyp sig,
      (FlatPhaseHyp.evalPhase_capHyp F env pEnv).symm⟩
  | _, _, .spider bag m n =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_spiderHyp sig bag m n,
      (FlatPhaseHyp.evalPhase_spiderHyp F env pEnv bag m n).symm⟩
  | _, _, .phase bag =>
    ⟨rfl, rfl, FlatPhaseHyp.valid_phaseHyp sig bag,
      (FlatPhaseHyp.evalPhase_phaseHyp F env pEnv bag).symm⟩
  | _, _, .gen idx =>
    ⟨FlatPhaseHyp.genHyp_inArity sig idx, FlatPhaseHyp.genHyp_outArity sig idx,
      FlatPhaseHyp.valid_genHyp sig idx,
      (FlatPhaseHyp.evalPhase_genHyp F env pEnv idx).symm⟩

/-- **Phase Hypergraph Isomorphism Soundness** (zero `native_decide`, zero `[DecidableEq M]`):
if `checkPhaseIso e₁.eval e₂.eval w` reduces to `true` in the kernel, then
`e₁.denote F pEnv env = e₂.denote F pEnv env`. -/
theorem sound_iso {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} (e₁ e₂ : PhaseHypExpr sig m n) (w : FlatIsoWitness)
    (hiso : checkPhaseIso e₁.eval e₂.eval w = true) :
    e₁.denote F pEnv env = e₂.denote F pEnv env := by
  obtain ⟨hm₁, hn₁, h₁, hd₁⟩ := eval_valid_and_denote F pEnv env e₁
  obtain ⟨hm₂, hn₂, h₂, hd₂⟩ := eval_valid_and_denote F pEnv env e₂
  rw [hd₁, hd₂]
  exact evalPhase_eq_of_checkPhaseIso F env pEnv hm₁ hn₁ h₁ hm₂ hn₂ h₂ hiso

/-- Inductive witness that every reified phase rule in a list holds in `(P, F, pEnv, env)`. -/
inductive PhaseRulesHold {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    List (ReifiedPhaseRule sig) → Prop
  | nil : PhaseRulesHold F pEnv env []
  | cons {r : ReifiedPhaseRule sig} {rs : List (ReifiedPhaseRule sig)}
      (h : r.lhs.denote F pEnv env = r.rhs.denote F pEnv env)
      (rest : PhaseRulesHold F pEnv env rs) :
      PhaseRulesHold F pEnv env (r :: rs)

theorem PhaseRulesHold.forall_mem {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    {F : PhaseFrobInPROP M P} {sig : FlatSig} {pEnv : ℕ → M}
    {env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2}
    {rules : List (ReifiedPhaseRule sig)} (h : PhaseRulesHold F pEnv env rules) :
    ∀ r ∈ rules, r.lhs.denote F pEnv env = r.rhs.denote F pEnv env := by
  induction h with
  | nil => intro _ hr; cases hr
  | cons hr _ ih =>
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact hr
    · exact ih r' hmem

private theorem evalPhase_rule_eq {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {A B : FlatPhaseHyp}
    (hmA : A.inArity = m) (hnA : A.outArity = n) (hA : A.Valid sig)
    (hmB : B.inArity = m) (hnB : B.outArity = n) (hB : B.Valid sig)
    (hIn : B.inArity = A.inArity) (hOut : B.outArity = A.outArity)
    (heq : evalPhase F (sig.toInterp env) (A.toPhaseRawAt hmA hnA hA pEnv) =
           evalPhase F (sig.toInterp env) (B.toPhaseRawAt hmB hnB hB pEnv)) :
    evalPhase F (sig.toInterp env) (A.toPhaseRaw hA pEnv) =
    evalPhase F (sig.toInterp env) (B.toPhaseRawAt hIn hOut hB pEnv) := by
  rw [FlatPhaseHyp.evalPhase_toPhaseRawAt_eq, FlatPhaseHyp.evalPhase_toPhaseRawAt_eq] at heq
  rw [FlatPhaseHyp.evalPhase_toPhaseRawAt_eq]
  have h1 := congrArg (homCast hmA.symm hnA.symm) heq
  simp only [homCast_trans, homCast_rfl] at h1
  exact h1

/-- **Phase DPOI Chain Soundness** (zero `native_decide`, zero `[DecidableEq M]`): if every rule
in `rules` holds in `(P, F, pEnv, env)` and `checkPhaseDPOIChain` reduces to `true` in the kernel,
then `e₁.denote F pEnv env = e₂.denote F pEnv env`. -/
theorem sound_dpoiChain {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} (rules : List (ReifiedPhaseRule sig))
    (hrules : ∀ r ∈ rules, r.lhs.denote F pEnv env = r.rhs.denote F pEnv env)
    (e₁ e₂ : PhaseHypExpr sig m n) (steps : List FlatPhaseDPOIStepWitness)
    (hchk : checkPhaseDPOIChain sig (rules.map fun r => (r.lhs.eval, r.rhs.eval))
      e₁.eval e₂.eval steps = true) :
    e₁.denote F pEnv env = e₂.denote F pEnv env := by
  obtain ⟨hm₁, hn₁, h₁, hd₁⟩ := eval_valid_and_denote F pEnv env e₁
  obtain ⟨hm₂, hn₂, h₂, hd₂⟩ := eval_valid_and_denote F pEnv env e₂
  let ruleHyps := rules.map fun r => (r.lhs.eval, r.rhs.eval)
  have hvalidRules : ∀ p ∈ ruleHyps,
      p.1.Valid sig ∧ p.2.Valid sig ∧ p.1.inArity = p.2.inArity ∧ p.1.outArity = p.2.outArity := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hmL, hnL, hL, _⟩ := eval_valid_and_denote F pEnv env r.lhs
    obtain ⟨hmR, hnR, hR, _⟩ := eval_valid_and_denote F pEnv env r.rhs
    exact ⟨hL, hR, hmL.trans hmR.symm, hnL.trans hnR.symm⟩
  have hstar :=
    phaseDpoiStar_of_checkPhaseDPOIChain pEnv hvalidRules steps hm₁ hn₁ h₁ hm₂ hn₂ h₂ hchk
  have hsoundRules : ∀ r ∈ flatPhaseRuleSet pEnv ruleHyps hvalidRules,
      evalPhase F (sig.toInterp env) r.lhs = evalPhase F (sig.toInterp env) r.rhs := by
    rintro r ⟨i, rev, hr⟩
    have hi : i.val < rules.length := by simpa [ruleHyps] using i.isLt
    set rr := rules[i.val]
    have hrrHold : rr.lhs.denote F pEnv env = rr.rhs.denote F pEnv env :=
      hrules rr (List.getElem_mem _)
    obtain ⟨hmL, hnL, hL, hdL⟩ := eval_valid_and_denote F pEnv env rr.lhs
    obtain ⟨hmR, hnR, hR, hdR⟩ := eval_valid_and_denote F pEnv env rr.rhs
    have hrawEq : evalPhase F (sig.toInterp env) (rr.lhs.eval.toPhaseRawAt hmL hnL hL pEnv) =
        evalPhase F (sig.toInterp env) (rr.rhs.eval.toPhaseRawAt hmR hnR hR pEnv) := by
      rw [← hdL, ← hdR]; exact hrrHold
    have hpElem : ruleHyps[i.val] = (rr.lhs.eval, rr.rhs.eval) := by
      simp [ruleHyps, rr]
    have hpair : ∀ (p : FlatPhaseHyp × FlatPhaseHyp), p = (rr.lhs.eval, rr.rhs.eval) →
        ∀ (h1 : p.1.Valid sig) (h2 : p.2.Valid sig)
          (hIn : p.1.inArity = p.2.inArity) (hOut : p.1.outArity = p.2.outArity),
        evalPhase F (sig.toInterp env) (p.1.toPhaseRaw h1 pEnv) =
          evalPhase F (sig.toInterp env) (p.2.toPhaseRawAt hIn.symm hOut.symm h2 pEnv) ∧
        evalPhase F (sig.toInterp env) (p.2.toPhaseRaw h2 pEnv) =
          evalPhase F (sig.toInterp env) (p.1.toPhaseRawAt hIn hOut h1 pEnv) := by
      rintro _ rfl h1 h2 hIn hOut
      exact ⟨evalPhase_rule_eq F pEnv env hmL hnL h1 hmR hnR h2 hIn.symm hOut.symm hrawEq,
             evalPhase_rule_eq F pEnv env hmR hnR h2 hmL hnL h1 hIn hOut hrawEq.symm⟩
    let hp := hvalidRules ruleHyps[i.val] (List.getElem_mem _)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
    · simp only [↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
  rw [hd₁, hd₂]
  exact PhaseDPORewriting.phase_dpoiStar_sound F (sig.toInterp env) _ hsoundRules hstar

/-! ### Reification Proof Combinators -/

theorem sound_iso_of_eq {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} (e₁ e₂ : PhaseHypExpr sig m n)
    (h₁ : lhs = e₁.denote F pEnv env) (h₂ : rhs = e₂.denote F pEnv env)
    (w : FlatIsoWitness) (hiso : checkPhaseIso e₁.eval e₂.eval w = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_iso F pEnv env e₁ e₂ w hiso

theorem sound_dpoiChain_of_eq {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} (rules : List (ReifiedPhaseRule sig))
    (hrules : PhaseRulesHold F pEnv env rules) (e₁ e₂ : PhaseHypExpr sig m n)
    (h₁ : lhs = e₁.denote F pEnv env) (h₂ : rhs = e₂.denote F pEnv env)
    (steps : List FlatPhaseDPOIStepWitness)
    (hchk : checkPhaseDPOIChain sig (rules.map fun r => (r.lhs.eval, r.rhs.eval))
      e₁.eval e₂.eval steps = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_dpoiChain F pEnv env rules hrules.forall_mem e₁ e₂ steps hchk

theorem rule_eq_of_reify {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} {el er : PhaseHypExpr sig m n}
    (hl : lhs = el.denote F pEnv env) (hr : rhs = er.denote F pEnv env) (h : lhs = rhs) :
    el.denote F pEnv env = er.denote F pEnv env := by
  rw [← hl, ← hr]; exact h

theorem comp_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m k n : ℕ} {f : P.Hom m k} {g : P.Hom k n}
    {ef : PhaseHypExpr sig m k} {eg : PhaseHypExpr sig k n}
    (hf : f = ef.denote F pEnv env) (hg : g = eg.denote F pEnv env) :
    P.comp f g = (PhaseHypExpr.comp ef eg).denote F pEnv env := by
  rw [hf, hg]; rfl

theorem tensor_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m₁ n₁ m₂ n₂ : ℕ} {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : PhaseHypExpr sig m₁ n₁} {eg : PhaseHypExpr sig m₂ n₂}
    (hf : f = ef.denote F pEnv env) (hg : g = eg.denote F pEnv env) :
    P.tensor f g = (PhaseHypExpr.tensor ef eg).denote F pEnv env := by
  rw [hf, hg]; rfl

theorem cast_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : PhaseHypExpr sig m₁ n₁} (hf : f = ef.denote F pEnv env) :
    homCast hm hn f = (PhaseHypExpr.cast hm hn ef).denote F pEnv env := by
  rw [hf]; rfl

theorem phaseBag_zero {M : Type} [AddCommMonoid M] (pEnv : ℕ → M) :
    (0 : M) = evalPhaseBag pEnv [] :=
  (evalPhaseBag_nil pEnv).symm

theorem phaseBag_atom {M : Type} [AddCommMonoid M] (pEnv : ℕ → M) (i : ℕ) :
    pEnv i = evalPhaseBag pEnv [i] :=
  (evalPhaseBag_singleton pEnv i).symm

theorem phaseBag_add {M : Type} [AddCommMonoid M] (pEnv : ℕ → M)
    {g₁ g₂ : M} {b₁ b₂ : PhaseBag}
    (h₁ : g₁ = evalPhaseBag pEnv b₁) (h₂ : g₂ = evalPhaseBag pEnv b₂) :
    g₁ + g₂ = evalPhaseBag pEnv (mergeSorted b₁ b₂) := by
  rw [h₁, h₂, evalPhaseBag_mergeSorted]

theorem phase_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {g : M} {bag : PhaseBag} (hg : g = evalPhaseBag pEnv bag) :
    F.phase g = (PhaseHypExpr.phase (sig := sig) bag).denote F pEnv env := by
  rw [hg]; rfl

theorem spider_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {g : M} {bag : PhaseBag} (m n : ℕ) (hg : g = evalPhaseBag pEnv bag) :
    F.spider g m n = (PhaseHypExpr.spider (sig := sig) bag m n).denote F pEnv env := by
  rw [hg]; rfl

theorem unphased_spider_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (m n : ℕ) :
    F.toSpecialCommFrobInPROP.spider m n =
      (PhaseHypExpr.spider (sig := sig) [] m n).denote F pEnv env := by
  change F.toSpecialCommFrobInPROP.spider m n = F.spider (evalPhaseBag pEnv []) m n
  rw [evalPhaseBag_nil, PhaseFrobInPROP.spider_zero_phase]

theorem bone_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    F.toSpecialCommFrobInPROP.bone =
      (PhaseHypExpr.spider (sig := sig) [] 0 0).denote F pEnv env :=
  unphased_spider_eq_denote F pEnv env 0 0

theorem phaseBone_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {g : M} {bag : PhaseBag} (hg : g = evalPhaseBag pEnv bag) :
    F.bone g = (PhaseHypExpr.spider (sig := sig) bag 0 0).denote F pEnv env :=
  spider_congr F pEnv env 0 0 hg

theorem phase_zero_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    F.phase 0 = (PhaseHypExpr.phase (sig := sig) []).denote F pEnv env := rfl

theorem phase_add_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {g₁ g₂ : M} {b₁ b₂ : PhaseBag}
    (h₁ : g₁ = evalPhaseBag pEnv b₁) (h₂ : g₂ = evalPhaseBag pEnv b₂) :
    F.phase (g₁ + g₂) =
      (PhaseHypExpr.phase (sig := sig) (mergeSorted b₁ b₂)).denote F pEnv env :=
  phase_congr F pEnv env (phaseBag_add pEnv h₁ h₂)

theorem mergeN_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (m : ℕ) :
    CommMonInPROP.mergeN F.toCommMonInPROP m =
      (PhaseHypExpr.spider (sig := sig) [] m 1).denote F pEnv env := by
  rw [← unphased_spider_eq_denote F pEnv env m 1]
  unfold SpecialCommFrobInPROP.spider
  rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]

theorem splitN_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (n : ℕ) :
    SpecialCommFrobInPROP.splitN F.toCommComonInPROP n =
      (PhaseHypExpr.spider (sig := sig) [] 1 n).denote F pEnv env := by
  rw [← unphased_spider_eq_denote F pEnv env 1 n]
  unfold SpecialCommFrobInPROP.spider
  rw [CommMonInPROP.mergeN_one, P.id_comp]

section ObjBridge

open CategoryTheory MonoidalCategory BraidedCategory

theorem eqToHom_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {X Y : P.Obj} (h : X = Y) :
    (eqToHom h : P.Hom X.val Y.val) =
      (PhaseHypExpr.cast (sig := sig) (congrArg PROP.Obj.val h).symm rfl
        (PhaseHypExpr.id Y.val)).denote F pEnv env := by
  subst h; rfl

theorem associator_hom_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X Y Z : P.Obj) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      (PhaseHypExpr.cast (sig := sig) (Nat.add_assoc X.val Y.val Z.val).symm rfl
        (PhaseHypExpr.id (X.val + (Y.val + Z.val)))).denote F pEnv env := by
  rw [PROP.associator_eqToIso]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val))

theorem associator_inv_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X Y Z : P.Obj) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      (PhaseHypExpr.cast (sig := sig) (Nat.add_assoc X.val Y.val Z.val) rfl
        (PhaseHypExpr.id (X.val + Y.val + Z.val))).denote F pEnv env := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm

theorem leftUnitor_hom_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      (PhaseHypExpr.cast (sig := sig) (Nat.zero_add X.val).symm rfl
        (PhaseHypExpr.id X.val)).denote F pEnv env := by
  rw [PROP.leftUnitor_eqToIso]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.zero_add X.val))

theorem leftUnitor_inv_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      (PhaseHypExpr.cast (sig := sig) (Nat.zero_add X.val) rfl
        (PhaseHypExpr.id (0 + X.val))).denote F pEnv env := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.zero_add X.val)).symm

theorem rightUnitor_hom_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      (PhaseHypExpr.cast (sig := sig) (Nat.add_zero X.val).symm rfl
        (PhaseHypExpr.id X.val)).denote F pEnv env := by
  rw [PROP.rightUnitor_eqToIso]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.add_zero X.val))

theorem rightUnitor_inv_eq_denote {M : Type} [AddCommMonoid M] {P : PROP.{u}}
    (F : PhaseFrobInPROP M P) {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      (PhaseHypExpr.cast (sig := sig) (Nat.add_zero X.val) rfl
        (PhaseHypExpr.id (X.val + 0))).denote F pEnv env := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F pEnv env (PROP.obj_ext P (Nat.add_zero X.val)).symm

theorem whiskerLeft_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) {Y Z : P.Obj} {f : Y ⟶ Z} {ef : PhaseHypExpr sig Y.val Z.val}
    (hf : (f : P.Hom Y.val Z.val) = ef.denote F pEnv env) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) =
      (PhaseHypExpr.tensor (PhaseHypExpr.id X.val) ef).denote F pEnv env := by
  change P.tensor (P.id X.val) f = P.tensor (P.id X.val) (ef.denote F pEnv env)
  rw [hf]

theorem whiskerRight_congr {M : Type} [AddCommMonoid M] {P : PROP.{u}} (F : PhaseFrobInPROP M P)
    {sig : FlatSig} (pEnv : ℕ → M)
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {X Y : P.Obj} {f : X ⟶ Y} (Z : P.Obj) {ef : PhaseHypExpr sig X.val Y.val}
    (hf : (f : P.Hom X.val Y.val) = ef.denote F pEnv env) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) =
      (PhaseHypExpr.tensor ef (PhaseHypExpr.id Z.val)).denote F pEnv env := by
  change P.tensor f (P.id Z.val) = P.tensor (ef.denote F pEnv env) (P.id Z.val)
  rw [hf]

end ObjBridge

end PhaseHypExpr

end CoherenceTheorems
