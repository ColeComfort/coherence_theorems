/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Rewriting.DPO

/-!
# Flat Computable Open Hypergraphs, Witness Verifiers, and `HypExpr` AST

Pure Lean reflective kernel for the BGKSZ DPOI tactic suite (`dpo_iso`, `dpo_matches`, `dpo_prove`)
with zero `Lean` meta imports and zero `native_decide`:

* `FlatSig`: dynamic `k`-generator signature `List (ℕ × ℕ)` mapped to a `PROPSignature.{0}` via
  `FlatSig.toPROPSig`, with generator environment vector `GenEnv`.
* `FlatEdge`, `FlatOpenHyp`: proof-free list-backed open hypergraphs with computable PROP
  operations (`idHyp`, `braidHyp`, `spiderHyp`, `frobMulHyp`, `frobUnitHyp`, `frobComulHyp`,
  `frobCounitHyp`, `cupHyp`, `capHyp`, `genHyp`, `tensorHyp`, `compHyp`) proved sound against
  `OpenHypergraphPROP`.
* Kernel-reducible `Bool` witness verifiers (`checkIso`, `checkHom`, `checkDiscretePushout`,
  `checkDPOIStep`, `checkDPOIChain`) proved sound against `OpenHypergraph`, `IsPushoutSquare`,
  `DPORewriting.DPOIStep`, and `DPORewriting.DPOIStar`.
* `HypExpr`: reified PROP + Frobenius + generator AST with top-level soundness theorems
  `HypExpr.sound_iso`, `HypExpr.sound_dpoiChain`, and `P.Obj` reification proof combinators.
-/

@[expose] public section

namespace CoherenceTheorems

universe u

/-! ### Dynamic Signatures (`FlatSig`) and Generator Environments -/

/-- A dynamic finite PROP signature: entry `i` gives `(inArity, outArity)` of generator `i`. -/
abbrev FlatSig := List (ℕ × ℕ)

namespace FlatSig

/-- Convert a `FlatSig` into a `PROPSignature.{0}` whose generators of arity `(m, n)` are
indices `i : Fin sig.length` with `sig.get i = (m, n)`. -/
def toPROPSig (sig : FlatSig) : PROPSignature.{0} where
  Gen m n := { i : Fin sig.length // sig.get i = (m, n) }

/-- Canonical generator element of `sig.toPROPSig` at index `i`. -/
def genOf (sig : FlatSig) (i : Fin sig.length) :
    sig.toPROPSig.Gen (sig.get i).1 (sig.get i).2 :=
  ⟨i, rfl⟩

/-- Convert a generator environment `env` on `Fin sig.length` into an interpretation of
`sig.toPROPSig` in `P`. -/
def toInterp {P : PROP.{u}} {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} (g : sig.toPROPSig.Gen m n) : P.Hom m n :=
  homCast (congrArg Prod.fst g.2) (congrArg Prod.snd g.2) (env g.1)

@[simp]
theorem toInterp_genOf {P : PROP.{u}} {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (i : Fin sig.length) :
    toInterp env (sig.genOf i) = env i := rfl

end FlatSig

/-- Heterogeneously typed list of generator morphisms in `P` matching a `FlatSig`. -/
inductive GenEnv (P : PROP.{u}) : FlatSig → Type u
  | nil : GenEnv P []
  | cons {m n : ℕ} {sig : FlatSig} (g : P.Hom m n) (rest : GenEnv P sig) :
      GenEnv P ((m, n) :: sig)

namespace GenEnv

/-- Lookup the `i`-th generator morphism in a `GenEnv`. -/
def get {P : PROP.{u}} : {sig : FlatSig} → GenEnv P sig →
    (i : Fin sig.length) → P.Hom (sig.get i).1 (sig.get i).2
  | [], .nil, i => i.elim0
  | _ :: _, .cons g _, ⟨0, _⟩ => g
  | _ :: _, .cons _ rest, ⟨k + 1, h⟩ => rest.get ⟨k, Nat.lt_of_succ_lt_succ h⟩

end GenEnv

/-! ### List Helpers -/

namespace DPOFlat

theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

/-- Find the first index of `x` in `l`, or `none`. -/
def listIdxOfAux (x : ℕ) : ℕ → List ℕ → Option ℕ
  | _, [] => none
  | i, a :: as => if a == x then some i else listIdxOfAux x (i + 1) as

/-- Index of the first occurrence of `x` in `l`, if any. -/
def listIdxOf? (l : List ℕ) (x : ℕ) : Option ℕ :=
  listIdxOfAux x 0 l

/-- Parallel lookup: return `vals[i]` for the first `i` where `keys[i] == k`, else `d`. -/
def lookupParallel : List ℕ → List ℕ → ℕ → ℕ → ℕ
  | key :: ks, val :: vs, k, d => if key == k then val else lookupParallel ks vs k d
  | _, _, _, d => d

/-! ### Computable Vertex Coequalizer (`coeqVerts`) -/

/-- Non-dependent single-vertex contraction step mapping `hi ↦ lo` and shifting `> hi` down by 1. -/
def stepNat (lo hi x : ℕ) : ℕ :=
  if x < hi then x else if x = hi then lo else x - 1

theorem stepNat_lt {a' lo hi x : ℕ} (hlo : lo < a') (hhi : hi < a' + 1) (hx : x < a' + 1) :
    stepNat lo hi x < a' := by
  unfold stepNat
  split_ifs <;> omega

/-- Universal property of a single-pair contraction `stepNat lo hi : Fin (a' + 1) → Fin a'`. -/
theorem stepNat_coeq {a' : ℕ} (lo hi : Fin (a' + 1)) (hlt : lo.val < hi.val) :
    let hlo : lo.val < a' := by omega
    let f : Fin (a' + 1) → Fin a' :=
      fun x => ⟨stepNat lo.val hi.val x.val, stepNat_lt hlo hi.isLt x.isLt⟩
    f lo = f hi ∧
    ∀ {s : ℕ} (h : Fin (a' + 1) → Fin s), h lo = h hi →
      ∃! h' : Fin a' → Fin s, ∀ x : Fin (a' + 1), h' (f x) = h x := by
  intro hlo f
  have hflo : f lo = ⟨lo.val, hlo⟩ := by
    apply Fin.ext; dsimp only [f, stepNat]; simp [hlt]
  have hfhi : f hi = ⟨lo.val, hlo⟩ := by
    apply Fin.ext; dsimp only [f, stepNat]; simp
  refine ⟨hflo.trans hfhi.symm, ?_⟩
  intro s h hlohi
  let h' : Fin a' → Fin s := fun z =>
    if hz : z.val < hi.val then h ⟨z.val, by omega⟩
    else h ⟨z.val + 1, by omega⟩
  refine ⟨h', ?_, ?_⟩
  · intro x
    dsimp only [h', f, stepNat]
    by_cases hx1 : x.val < hi.val
    · simp only [hx1, ↓reduceIte, ↓reduceDIte]
    · by_cases hx2 : x.val = hi.val
      · simp only [hx1, ↓reduceIte]
        simp only [hx2, ↓reduceIte, hlt, ↓reduceDIte]
        exact hlohi.trans (congrArg h (Fin.ext hx2.symm))
      · have hx3 : ¬ (x.val - 1 < hi.val) := by omega
        simp only [hx1, hx2, hx3, ↓reduceIte, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  · intro h'' hh''
    funext z
    by_cases hz : z.val < hi.val
    · have hfz : f ⟨z.val, by omega⟩ = z := by
        apply Fin.ext; dsimp only [f, stepNat]; simp [hz]
      have h1 := hh'' ⟨z.val, by omega⟩
      rw [hfz] at h1
      dsimp only [h']; simp only [hz, ↓reduceDIte]; exact h1
    · have hfz : f ⟨z.val + 1, by omega⟩ = z := by
        apply Fin.ext; dsimp only [f, stepNat]
        have h1 : ¬ (z.val + 1 < hi.val) := by omega
        have h2 : ¬ (z.val + 1 = hi.val) := by omega
        simp only [h1, h2, ↓reduceIte]; omega
      have h1 := hh'' ⟨z.val + 1, by omega⟩
      rw [hfz] at h1
      dsimp only [h']; simp only [hz, ↓reduceDIte]; exact h1

/-- Fuel-bounded iterative vertex coequalizer on a flat representative table `q : List ℕ`. -/
def coeqVertsAux : ℕ → List (ℕ × ℕ) → ℕ → List ℕ → ℕ × List ℕ
  | 0, _, curV, q => (curV, q)
  | _, [], curV, q => (curV, q)
  | fuel + 1, (u, v) :: rest, curV, q =>
    let u' := q.getD u 0
    let v' := q.getD v 0
    if u' < v' then
      coeqVertsAux fuel rest (curV - 1) (q.map (stepNat u' v'))
    else if v' < u' then
      coeqVertsAux fuel rest (curV - 1) (q.map (stepNat v' u'))
    else
      coeqVertsAux fuel rest curV q

/-- Compute `(W, q)` where `q : List ℕ` has length `n`, entries `< W`, and is the canonical
coequalizer `Fin n → Fin W` identifying each `(u, v) ∈ pairs`. -/
def coeqVerts (n : ℕ) (pairs : List (ℕ × ℕ)) : ℕ × List ℕ :=
  coeqVertsAux pairs.length pairs n (List.range n)

private def CoeqAuxProp (n : ℕ) (pairs : List (ℕ × ℕ)) (curV : ℕ) (q : List ℕ)
    (hqlen : q.length = n) (hqlt : ∀ x ∈ q, x < curV)
    (hpairs : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n) (res : ℕ × List ℕ) : Prop :=
  ∃ (hlen : res.2.length = n) (hlt : ∀ x ∈ res.2, x < res.1) (r : Fin curV → Fin res.1),
    (∀ i : Fin n,
      res.2[i.val]'(hlen.symm ▸ i.isLt) =
        (r ⟨q[i.val]'(hqlen.symm ▸ i.isLt), hqlt _ (List.getElem_mem _)⟩).val) ∧
    (∀ p (hp : p ∈ pairs),
      r ⟨q[p.1]'(by have := (hpairs p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ =
      r ⟨q[p.2]'(by have := (hpairs p hp).2; omega), hqlt _ (List.getElem_mem _)⟩) ∧
    (∀ {s : ℕ} (h : Fin curV → Fin s),
      (∀ p (hp : p ∈ pairs),
        h ⟨q[p.1]'(by have := (hpairs p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ =
        h ⟨q[p.2]'(by have := (hpairs p hp).2; omega), hqlt _ (List.getElem_mem _)⟩) →
      ∃! h' : Fin res.1 → Fin s, ∀ y : Fin curV, h' (r y) = h y)

private theorem coeqVertsAux_spec_aux (n : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (fuel : ℕ) (_hfuel : pairs.length ≤ fuel)
      (curV : ℕ) (q : List ℕ) (hqlen : q.length = n) (hqlt : ∀ x ∈ q, x < curV)
      (hpairs : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n),
      CoeqAuxProp n pairs curV q hqlen hqlt hpairs (coeqVertsAux fuel pairs curV q)
  | [], fuel, _, curV, q, hqlen, hqlt, _ => by
    cases fuel <;>
      exact ⟨hqlen, hqlt, id, fun _ => rfl, (fun _ hp => nomatch hp),
        fun h _ => ⟨h, fun _ => rfl, fun _ hh => funext hh⟩⟩
  | (u, v) :: rest, 0, hfuel, _, _, _, _, _ => by
    simp only [List.length_cons] at hfuel; omega
  | (u, v) :: rest, fuel + 1, hfuel, curV, q, hqlen, hqlt, hpairs => by
    have hfuel' : rest.length ≤ fuel := by simp only [List.length_cons] at hfuel; omega
    have huv : u < n ∧ v < n := hpairs (u, v) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 < n ∧ p.2 < n :=
      fun p hp => hpairs p (List.mem_cons_of_mem _ hp)
    have hu' : q.getD u 0 = q[u]'(by omega) := getD_eq_getElem q u 0 (by omega)
    have hv' : q.getD v 0 = q[v]'(by omega) := getD_eq_getElem q v 0 (by omega)
    have huLt : q[u]'(by omega) < curV := hqlt _ (List.getElem_mem _)
    have hvLt : q[v]'(by omega) < curV := hqlt _ (List.getElem_mem _)
    by_cases hlt : q[u]'(by omega) < q[v]'(by omega)
    · cases curV with
      | zero => omega
      | succ a' =>
        have hlo : q[u]'(by omega) < a' := by omega
        let f : Fin (a' + 1) → Fin a' := fun y =>
          ⟨stepNat (q[u]'(by omega)) (q[v]'(by omega)) y.val, stepNat_lt hlo hvLt y.isLt⟩
        have hstep := stepNat_coeq (a' := a') ⟨q[u]'(by omega), huLt⟩ ⟨q[v]'(by omega), hvLt⟩ hlt
        let q₁ := q.map (stepNat (q[u]'(by omega)) (q[v]'(by omega)))
        have hq₁len : q₁.length = n := by simp [q₁, hqlen]
        have hq₁lt : ∀ x ∈ q₁, x < a' := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact stepNat_lt hlo hvLt (hqlt y hy)
        have hres : coeqVertsAux (fuel + 1) ((u, v) :: rest) (a' + 1) q =
            coeqVertsAux fuel rest a' q₁ := by
          simp only [coeqVertsAux, q₁, hu', hv', hlt, ↓reduceIte]; rfl
        rw [hres]
        obtain ⟨hlen', hlt', r₁, hq₁eq, hr₁comm, hr₁univ⟩ :=
          coeqVertsAux_spec_aux n rest fuel hfuel' a' q₁ hq₁len hq₁lt hrest
        refine ⟨hlen', hlt', r₁ ∘ f, ?_, ?_, ?_⟩
        · intro i
          have hi := hq₁eq i
          simp only [q₁, List.getElem_map] at hi
          exact hi
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact congrArg r₁ hstep.1
          · have h1 := hr₁comm p hpr
            simp only [q₁, List.getElem_map] at h1
            exact h1
        · intro s h hh
          have hhuv : h ⟨q[u]'(by omega), huLt⟩ = h ⟨q[v]'(by omega), hvLt⟩ :=
            hh (u, v) (List.mem_cons_self ..)
          obtain ⟨h₁, hh₁, huniq₁⟩ := hstep.2 h hhuv
          have hh₁rest : ∀ p (hp : p ∈ rest),
              h₁ ⟨q₁[p.1]'(by have := (hrest p hp).1; omega), hq₁lt _ (List.getElem_mem _)⟩ =
              h₁ ⟨q₁[p.2]'(by have := (hrest p hp).2; omega), hq₁lt _ (List.getElem_mem _)⟩ := by
            intro p hp
            have hp1 : (⟨q₁[p.1]'(by have := (hrest p hp).1; omega),
                hq₁lt _ (List.getElem_mem _)⟩ : Fin a') =
                f ⟨q[p.1]'(by have := (hrest p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ := by
              apply Fin.ext; simp [q₁, f]
            have hp2 : (⟨q₁[p.2]'(by have := (hrest p hp).2; omega),
                hq₁lt _ (List.getElem_mem _)⟩ : Fin a') =
                f ⟨q[p.2]'(by have := (hrest p hp).2; omega), hqlt _ (List.getElem_mem _)⟩ := by
              apply Fin.ext; simp [q₁, f]
            rw [hp1, hp2, hh₁, hh₁]
            exact hh p (List.mem_cons_of_mem _ hp)
          obtain ⟨h₂, hh₂, huniq₂⟩ := hr₁univ h₁ hh₁rest
          refine ⟨h₂, fun y => (hh₂ (f y)).trans (hh₁ y), ?_⟩
          intro h' hh'
          have h1 : h' ∘ r₁ = h₁ := huniq₁ (h' ∘ r₁) (fun y => hh' y)
          exact huniq₂ h' (fun z => congrFun h1 z)
    · by_cases hgt : q[v]'(by omega) < q[u]'(by omega)
      · cases curV with
        | zero => omega
        | succ a' =>
          have hlo : q[v]'(by omega) < a' := by omega
          let f : Fin (a' + 1) → Fin a' := fun y =>
            ⟨stepNat (q[v]'(by omega)) (q[u]'(by omega)) y.val, stepNat_lt hlo huLt y.isLt⟩
          have hstep := stepNat_coeq (a' := a') ⟨q[v]'(by omega), hvLt⟩ ⟨q[u]'(by omega), huLt⟩ hgt
          let q₁ := q.map (stepNat (q[v]'(by omega)) (q[u]'(by omega)))
          have hq₁len : q₁.length = n := by simp [q₁, hqlen]
          have hq₁lt : ∀ x ∈ q₁, x < a' := by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact stepNat_lt hlo huLt (hqlt y hy)
          have hres : coeqVertsAux (fuel + 1) ((u, v) :: rest) (a' + 1) q =
              coeqVertsAux fuel rest a' q₁ := by
            simp only [coeqVertsAux, q₁, hu', hv', hlt, hgt, ↓reduceIte]; rfl
          rw [hres]
          obtain ⟨hlen', hlt', r₁, hq₁eq, hr₁comm, hr₁univ⟩ :=
            coeqVertsAux_spec_aux n rest fuel hfuel' a' q₁ hq₁len hq₁lt hrest
          refine ⟨hlen', hlt', r₁ ∘ f, ?_, ?_, ?_⟩
          · intro i
            have hi := hq₁eq i
            simp only [q₁, List.getElem_map] at hi
            exact hi
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hpr
            · exact (congrArg r₁ hstep.1).symm
            · have h1 := hr₁comm p hpr
              simp only [q₁, List.getElem_map] at h1
              exact h1
          · intro s h hh
            have hhvu : h ⟨q[v]'(by omega), hvLt⟩ = h ⟨q[u]'(by omega), huLt⟩ :=
              (hh (u, v) (List.mem_cons_self ..)).symm
            obtain ⟨h₁, hh₁, huniq₁⟩ := hstep.2 h hhvu
            have hh₁rest : ∀ p (hp : p ∈ rest),
                h₁ ⟨q₁[p.1]'(by have := (hrest p hp).1; omega), hq₁lt _ (List.getElem_mem _)⟩ =
                h₁ ⟨q₁[p.2]'(by have := (hrest p hp).2; omega), hq₁lt _ (List.getElem_mem _)⟩ := by
              intro p hp
              have hp1 : (⟨q₁[p.1]'(by have := (hrest p hp).1; omega),
                  hq₁lt _ (List.getElem_mem _)⟩ : Fin a') =
                  f ⟨q[p.1]'(by have := (hrest p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ := by
                apply Fin.ext; simp [q₁, f]
              have hp2 : (⟨q₁[p.2]'(by have := (hrest p hp).2; omega),
                  hq₁lt _ (List.getElem_mem _)⟩ : Fin a') =
                  f ⟨q[p.2]'(by have := (hrest p hp).2; omega), hqlt _ (List.getElem_mem _)⟩ := by
                apply Fin.ext; simp [q₁, f]
              rw [hp1, hp2, hh₁, hh₁]
              exact hh p (List.mem_cons_of_mem _ hp)
            obtain ⟨h₂, hh₂, huniq₂⟩ := hr₁univ h₁ hh₁rest
            refine ⟨h₂, fun y => (hh₂ (f y)).trans (hh₁ y), ?_⟩
            intro h' hh'
            have h1 : h' ∘ r₁ = h₁ := huniq₁ (h' ∘ r₁) (fun y => hh' y)
            exact huniq₂ h' (fun z => congrFun h1 z)
      · have hres : coeqVertsAux (fuel + 1) ((u, v) :: rest) curV q =
            coeqVertsAux fuel rest curV q := by
          simp only [coeqVertsAux, hu', hv', hlt, hgt, ↓reduceIte]
        rw [hres]
        have heq : q[u]'(by omega) = q[v]'(by omega) := by omega
        obtain ⟨hlen', hlt', r₁, hq₁eq, hr₁comm, hr₁univ⟩ :=
          coeqVertsAux_spec_aux n rest fuel hfuel' curV q hqlen hqlt hrest
        refine ⟨hlen', hlt', r₁, hq₁eq, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hpr
          · exact congrArg r₁ (Fin.ext heq)
          · exact hr₁comm p hpr
        · intro s h hh
          exact hr₁univ h (fun p hp => hh p (List.mem_cons_of_mem _ hp))

/-- Auxiliary specification for `coeqVertsAux`: outputs a valid table factoring through a
coequalizer `r : Fin curV → Fin W` of the images of `pairs` under `q`. -/
theorem coeqVertsAux_spec (n : ℕ) :
    ∀ (pairs : List (ℕ × ℕ)) (fuel : ℕ) (_hfuel : pairs.length ≤ fuel)
      (curV : ℕ) (q : List ℕ) (hqlen : q.length = n) (hqlt : ∀ x ∈ q, x < curV)
      (hpairs : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n),
      let res := coeqVertsAux fuel pairs curV q
      ∃ (hlen : res.2.length = n) (_ : ∀ x ∈ res.2, x < res.1) (r : Fin curV → Fin res.1),
        (∀ i : Fin n,
          res.2[i.val]'(hlen.symm ▸ i.isLt) =
            (r ⟨q[i.val]'(hqlen.symm ▸ i.isLt), hqlt _ (List.getElem_mem _)⟩).val) ∧
        (∀ p (hp : p ∈ pairs),
          r ⟨q[p.1]'(by have := (hpairs p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ =
          r ⟨q[p.2]'(by have := (hpairs p hp).2; omega), hqlt _ (List.getElem_mem _)⟩) ∧
        (∀ {s : ℕ} (h : Fin curV → Fin s),
          (∀ p (hp : p ∈ pairs),
            h ⟨q[p.1]'(by have := (hpairs p hp).1; omega), hqlt _ (List.getElem_mem _)⟩ =
            h ⟨q[p.2]'(by have := (hpairs p hp).2; omega), hqlt _ (List.getElem_mem _)⟩) →
          ∃! h' : Fin res.1 → Fin s, ∀ y : Fin curV, h' (r y) = h y) :=
  coeqVertsAux_spec_aux n

/-- Specification of `coeqVerts n pairs`: produces a valid length-`n` table representing the
exact coequalizer `Fin n → Fin W` of `pairs`. -/
theorem coeqVerts_spec (n : ℕ) (pairs : List (ℕ × ℕ))
    (hpairs : ∀ p ∈ pairs, p.1 < n ∧ p.2 < n) :
    let res := coeqVerts n pairs
    ∃ (hlen : res.2.length = n) (hlt : ∀ x ∈ res.2, x < res.1),
      let qFn : Fin n → Fin res.1 :=
        fun i => ⟨res.2[i.val]'(by omega), hlt _ (List.getElem_mem _)⟩
      (∀ p (hp : p ∈ pairs),
        qFn ⟨p.1, (hpairs p hp).1⟩ = qFn ⟨p.2, (hpairs p hp).2⟩) ∧
      (∀ {s : ℕ} (h : Fin n → Fin s),
        (∀ p (hp : p ∈ pairs), h ⟨p.1, (hpairs p hp).1⟩ = h ⟨p.2, (hpairs p hp).2⟩) →
        ∃! h' : Fin res.1 → Fin s, ∀ x : Fin n, h' (qFn x) = h x) := by
  dsimp only [coeqVerts]
  have hrange_len : (List.range n).length = n := List.length_range
  have hrange_lt : ∀ x ∈ List.range n, x < n := fun _ hx => List.mem_range.mp hx
  obtain ⟨hlen, hlt, r, hreq, hrcomm, hruniv⟩ :=
    coeqVertsAux_spec n pairs pairs.length le_rfl n (List.range n) hrange_len hrange_lt hpairs
  refine ⟨hlen, hlt, ?_, ?_⟩
  · intro p hp
    apply Fin.ext
    have h1 := hreq ⟨p.1, (hpairs p hp).1⟩
    have h2 := hreq ⟨p.2, (hpairs p hp).2⟩
    have hc := congrArg Fin.val (hrcomm p hp)
    exact h1.trans (hc.trans h2.symm)
  · intro s h hh
    have hh' : ∀ p (hp : p ∈ pairs),
        h ⟨(List.range n)[p.1]'(by have := (hpairs p hp).1; omega),
          hrange_lt _ (List.getElem_mem _)⟩ =
        h ⟨(List.range n)[p.2]'(by have := (hpairs p hp).2; omega),
          hrange_lt _ (List.getElem_mem _)⟩ := by
      intro p hp
      have hr1 : (⟨(List.range n)[p.1]'(by have := (hpairs p hp).1; omega),
          hrange_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨p.1, (hpairs p hp).1⟩ :=
        Fin.ext (List.getElem_range _)
      have hr2 : (⟨(List.range n)[p.2]'(by have := (hpairs p hp).2; omega),
          hrange_lt _ (List.getElem_mem _)⟩ : Fin n) = ⟨p.2, (hpairs p hp).2⟩ :=
        Fin.ext (List.getElem_range _)
      rw [hr1, hr2]
      exact hh p hp
    obtain ⟨h', hh'eq, hh'uniq⟩ := hruniv h hh'
    have hqeq : ∀ x : Fin n,
        (⟨(coeqVertsAux pairs.length pairs n (List.range n)).2[x.val]'(by omega),
          hlt _ (List.getElem_mem _)⟩ :
          Fin (coeqVertsAux pairs.length pairs n (List.range n)).1) = r x := by
      intro x
      apply Fin.ext
      have hx := hreq x
      have hrx : (⟨(List.range n)[x.val]'(by omega),
          hrange_lt _ (List.getElem_mem _)⟩ : Fin n) = x := Fin.ext (List.getElem_range _)
      rwa [hrx] at hx
    refine ⟨h', fun x => ?_, ?_⟩
    · change h' ⟨(coeqVertsAux pairs.length pairs n (List.range n)).2[x.val]'(by omega),
          hlt _ (List.getElem_mem _)⟩ = h x
      rw [hqeq x]
      exact hh'eq x
    · intro g hg
      exact hh'uniq g (fun x => by rw [← hqeq x]; exact hg x)

/-- Specialization of `coeqVerts` to a finite pushout of `(f₁, f₂)` on `Fin V₁` and `Fin V₂`. -/
theorem coeqVerts_isPushout {k V₁ V₂ : ℕ} (f₁ f₂ : List ℕ)
    (hf₁len : f₁.length = k) (hf₂len : f₂.length = k)
    (hf₁lt : ∀ x ∈ f₁, x < V₁) (hf₂lt : ∀ x ∈ f₂, x < V₂) :
    let pairs := f₁.zip (f₂.map (· + V₁))
    let res := coeqVerts (V₁ + V₂) pairs
    ∃ (hlen : res.2.length = V₁ + V₂) (hlt : ∀ x ∈ res.2, x < res.1),
      let f₁Fn : Fin k → Fin V₁ :=
        fun i => ⟨f₁[i.val]'(by omega), hf₁lt _ (List.getElem_mem _)⟩
      let f₂Fn : Fin k → Fin V₂ :=
        fun i => ⟨f₂[i.val]'(by omega), hf₂lt _ (List.getElem_mem _)⟩
      let v₁ : Fin V₁ → Fin res.1 :=
        fun a => ⟨res.2[a.val]'(by omega), hlt _ (List.getElem_mem _)⟩
      let v₂ : Fin V₂ → Fin res.1 :=
        fun b => ⟨res.2[V₁ + b.val]'(by omega), hlt _ (List.getElem_mem _)⟩
      IsPushout f₁Fn f₂Fn v₁ v₂ := by
  intro pairs res
  have hpairs : ∀ p ∈ pairs, p.1 < V₁ + V₂ ∧ p.2 < V₁ + V₂ := by
    intro p hp
    have hmem := List.of_mem_zip hp
    have h1 := hf₁lt p.1 hmem.1
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp hmem.2
    have h2 := hf₂lt y hy
    omega
  obtain ⟨hlen, hlt, hcomm, huniv⟩ := coeqVerts_spec (V₁ + V₂) pairs hpairs
  refine ⟨hlen, hlt, ?_, ?_⟩
  · intro i
    have hi : i.val < pairs.length := by simp [pairs, hf₁len, hf₂len]
    have hmem : pairs[i.val] ∈ pairs := List.getElem_mem hi
    have hc := hcomm pairs[i.val] hmem
    have hzip : pairs[i.val] = (f₁[i.val]'(by omega), f₂[i.val]'(by omega) + V₁) := by
      simp [pairs, List.getElem_zip]
    apply Fin.ext
    have hval := congrArg Fin.val hc
    simp only [hzip] at hval
    have hadd : V₁ + f₂[i.val]'(by omega) = f₂[i.val]'(by omega) + V₁ := Nat.add_comm ..
    simpa only [hadd] using hval
  · intro s u v huv
    let uv : Fin (V₁ + V₂) → Fin s := Fin.addCases u v
    have hadd : ∀ p (hp : p ∈ pairs),
        uv ⟨p.1, (hpairs p hp).1⟩ = uv ⟨p.2, (hpairs p hp).2⟩ := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      have hi' : i < k := by
        simp only [pairs, List.length_zip, List.length_map, hf₁len, hf₂len, min_self] at hi
        exact hi
      have hzip : pairs[i] = (f₁[i]'(by omega), f₂[i]'(by omega) + V₁) := by
        simp [pairs, List.getElem_zip]
      have h1 : (⟨pairs[i].1, (hpairs _ hp).1⟩ : Fin (V₁ + V₂)) =
          Fin.castAdd V₂ ⟨f₁[i]'(by omega), hf₁lt _ (List.getElem_mem _)⟩ := by
        apply Fin.ext; simp [hzip]
      have h2 : (⟨pairs[i].2, (hpairs _ hp).2⟩ : Fin (V₁ + V₂)) =
          Fin.natAdd V₁ ⟨f₂[i]'(by omega), hf₂lt _ (List.getElem_mem _)⟩ := by
        apply Fin.ext; simp [hzip]; omega
      rw [h1, h2]
      dsimp only [uv]
      rw [Fin.addCases_left, Fin.addCases_right]
      exact huv ⟨i, hi'⟩
    obtain ⟨h', hh', huniq⟩ := huniv uv hadd
    refine ⟨h', ⟨?_, ?_⟩, ?_⟩
    · intro a
      have ha := hh' (Fin.castAdd V₂ a)
      dsimp only [uv] at ha
      rw [Fin.addCases_left] at ha
      exact ha
    · intro b
      have hb := hh' (Fin.natAdd V₁ b)
      dsimp only [uv] at hb
      rw [Fin.addCases_right] at hb
      exact hb
    · intro g ⟨hl, hr⟩
      apply huniq g
      intro x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · dsimp only [uv]; rw [Fin.addCases_left]; exact hl a
      · dsimp only [uv]; rw [Fin.addCases_right]; exact hr b

/-- Transport a finite set pushout `IsPushout` along a bijection `e : Fin W ≃ Fin W'`. -/
theorem isPushout_postEquiv {k V₁ V₂ W W' : ℕ}
    {f₁ : Fin k → Fin V₁} {f₂ : Fin k → Fin V₂}
    {v₁ : Fin V₁ → Fin W} {v₂ : Fin V₂ → Fin W}
    (hpo : IsPushout f₁ f₂ v₁ v₂) (e : Fin W ≃ Fin W') :
    IsPushout f₁ f₂ (e ∘ v₁) (e ∘ v₂) where
  comm x := congrArg e (hpo.comm x)
  universal u v huv := by
    obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal u v huv
    refine ⟨h ∘ e.symm, ⟨fun a => by simp [hl], fun b => by simp [hr]⟩, ?_⟩
    intro g ⟨hgl, hgr⟩
    have hge : g ∘ e = h := huniq (g ∘ e) ⟨hgl, hgr⟩
    funext w
    simpa using congrFun hge (e.symm w)

end DPOFlat

/-! ### Flat Open Hypergraphs (`FlatEdge`, `FlatOpenHyp`) -/

/-- A proof-free list-backed hyperedge with generator index `label` and ordered wire endpoints. -/
structure FlatEdge where
  label : ℕ
  src : List ℕ
  tgt : List ℕ
  deriving DecidableEq, Repr

instance : Inhabited FlatEdge := ⟨{ label := 0, src := [], tgt := [] }⟩

/-- A proof-free list-backed open hypergraph with boundary arities `(inArity, outArity)`. -/
structure FlatOpenHyp where
  inArity : ℕ
  outArity : ℕ
  numV : ℕ
  edges : List FlatEdge
  inMap : List ℕ
  outMap : List ℕ
  deriving DecidableEq, Repr

instance : Inhabited FlatOpenHyp := ⟨{
  inArity := 0, outArity := 0, numV := 0, edges := [], inMap := [], outMap := []
}⟩

namespace FlatEdge

/-- Well-formedness predicate for a `FlatEdge` over `sig` with vertex bound `numV`. -/
structure Valid (sig : FlatSig) (numV : ℕ) (e : FlatEdge) : Prop where
  label_lt : e.label < sig.length
  src_len : e.src.length = (sig.get ⟨e.label, label_lt⟩).1
  tgt_len : e.tgt.length = (sig.get ⟨e.label, label_lt⟩).2
  src_lt : ∀ v ∈ e.src, v < numV
  tgt_lt : ∀ v ∈ e.tgt, v < numV

/-- Computable `Bool` validity check for a `FlatEdge`. -/
def checkValid (sig : FlatSig) (numV : ℕ) (e : FlatEdge) : Bool :=
  if h : e.label < sig.length then
    let ar := sig.get ⟨e.label, h⟩
    (e.src.length == ar.1) &&
    (e.tgt.length == ar.2) &&
    e.src.all (fun v => decide (v < numV)) &&
    e.tgt.all (fun v => decide (v < numV))
  else
    false

theorem valid_of_checkValid {sig : FlatSig} {numV : ℕ} {e : FlatEdge}
    (h : e.checkValid sig numV = true) : e.Valid sig numV := by
  unfold checkValid at h
  split_ifs at h with hlt
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨hlt, h.1.1.1, h.1.1.2, h.1.2, h.2⟩

end FlatEdge

namespace FlatOpenHyp

theorem sigLabel_eq_of_eq {sig : FlatSig} {l₁ l₂ : ℕ}
    (h : l₁ = l₂) (h1 : l₁ < sig.length) (h2 : l₂ < sig.length) :
    (⟨(sig.get ⟨l₁, h1⟩).1, (sig.get ⟨l₁, h1⟩).2, ⟨⟨l₁, h1⟩, rfl⟩⟩ : SigLabel sig.toPROPSig) =
    ⟨(sig.get ⟨l₂, h2⟩).1, (sig.get ⟨l₂, h2⟩).2, ⟨⟨l₂, h2⟩, rfl⟩⟩ := by
  subst h; rfl

theorem homCast_mk_prop {S : PROPSignature.{0}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A : RawOpenHypergraph S m₁ n₁) :
    homCast (Hom := (OpenHypergraphPROP S).Hom) hm hn (OpenHypergraph.mk A) =
      OpenHypergraph.mk (homCast (Hom := RawOpenHypergraph S) hm hn A) := by
  subst hm; subst hn; rfl

/-- Well-formedness predicate for a `FlatOpenHyp` over `sig`. -/
structure Valid (sig : FlatSig) (G : FlatOpenHyp) : Prop where
  inMap_len : G.inMap.length = G.inArity
  outMap_len : G.outMap.length = G.outArity
  inMap_lt : ∀ v ∈ G.inMap, v < G.numV
  outMap_lt : ∀ v ∈ G.outMap, v < G.numV
  edges_valid : ∀ e ∈ G.edges, e.Valid sig G.numV

/-- Computable `Bool` validity check for a `FlatOpenHyp`. -/
def checkValid (sig : FlatSig) (G : FlatOpenHyp) : Bool :=
  (G.inMap.length == G.inArity) &&
  (G.outMap.length == G.outArity) &&
  G.inMap.all (fun v => decide (v < G.numV)) &&
  G.outMap.all (fun v => decide (v < G.numV)) &&
  G.edges.all (FlatEdge.checkValid sig G.numV)

theorem valid_of_checkValid {sig : FlatSig} {G : FlatOpenHyp}
    (h : G.checkValid sig = true) : G.Valid sig := by
  simp only [checkValid, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2,
    fun e he => FlatEdge.valid_of_checkValid (h.2 e he)⟩

/-- Underlying `FinHypergraph sig.toPROPSig` of a valid `FlatOpenHyp`. -/
def toFinHypergraph {sig : FlatSig} (G : FlatOpenHyp) (hG : G.Valid sig) :
    FinHypergraph sig.toPROPSig where
  V := G.numV
  E := G.edges.length
  lbl e :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let idx : Fin sig.length := ⟨fe.label, he.label_lt⟩
    ⟨(sig.get idx).1, (sig.get idx).2, ⟨idx, rfl⟩⟩
  src e i :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let hi : i.val < (sig.get ⟨fe.label, he.label_lt⟩).1 := i.isLt
    ⟨fe.src[i.val]'(he.src_len.symm ▸ hi), he.src_lt _ (List.getElem_mem _)⟩
  tgt e j :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let hj : j.val < (sig.get ⟨fe.label, he.label_lt⟩).2 := j.isLt
    ⟨fe.tgt[j.val]'(he.tgt_len.symm ▸ hj), he.tgt_lt _ (List.getElem_mem _)⟩

/-- Convert a valid `FlatOpenHyp` to a `RawOpenHypergraph sig.toPROPSig G.inArity G.outArity`. -/
def toRaw {sig : FlatSig} (G : FlatOpenHyp) (hG : G.Valid sig) :
    RawOpenHypergraph sig.toPROPSig G.inArity G.outArity where
  G := G.toFinHypergraph hG
  left i := ⟨G.inMap[i.val]'(hG.inMap_len.symm ▸ i.isLt), hG.inMap_lt _ (List.getElem_mem _)⟩
  right j := ⟨G.outMap[j.val]'(hG.outMap_len.symm ▸ j.isLt), hG.outMap_lt _ (List.getElem_mem _)⟩

/-- Convert a valid `FlatOpenHyp` to a `RawOpenHypergraph` at explicit arities `(p, q)`. -/
def toRawAt {sig : FlatSig} {p q : ℕ} (G : FlatOpenHyp) (hp : G.inArity = p) (hq : G.outArity = q)
    (hG : G.Valid sig) : RawOpenHypergraph sig.toPROPSig p q where
  G := G.toFinHypergraph hG
  left i := ⟨G.inMap[i.val]'(by have := hG.inMap_len; omega), hG.inMap_lt _ (List.getElem_mem _)⟩
  right j :=
    ⟨G.outMap[j.val]'(by have := hG.outMap_len; omega), hG.outMap_lt _ (List.getElem_mem _)⟩

/-- Convert a valid `FlatOpenHyp` to an `(OpenHypergraphPROP sig.toPROPSig).Hom`. -/
def toOpen {sig : FlatSig} (G : FlatOpenHyp) (hG : G.Valid sig) :
    (OpenHypergraphPROP sig.toPROPSig).Hom G.inArity G.outArity :=
  OpenHypergraph.mk (G.toRaw hG)

theorem mk_toRawAt_eq {sig : FlatSig} {p q : ℕ} (G : FlatOpenHyp)
    (hp : G.inArity = p) (hq : G.outArity = q) (hG : G.Valid sig) :
    (OpenHypergraph.mk (G.toRawAt hp hq hG) : (OpenHypergraphPROP sig.toPROPSig).Hom p q) =
      homCast (Hom := (OpenHypergraphPROP sig.toPROPSig).Hom) hp hq (G.toOpen hG) := by
  subst hp; subst hq; rfl

/-! ### Computable PROP Operations on `FlatOpenHyp` -/

/-- Identity open hypergraph on `n` wires. -/
def idHyp (n : ℕ) : FlatOpenHyp where
  inArity := n
  outArity := n
  numV := n
  edges := []
  inMap := List.range n
  outMap := List.range n

/-- Braiding open hypergraph `m + n ⟶ n + m`. -/
def braidHyp (m n : ℕ) : FlatOpenHyp where
  inArity := m + n
  outArity := n + m
  numV := m + n
  edges := []
  inMap := List.range (m + n)
  outMap := (List.range n).map (· + m) ++ List.range m

/-- Unphased `(m, n)` Frobenius spider open hypergraph (single vertex, `0` hyperedges). -/
def spiderHyp (m n : ℕ) : FlatOpenHyp where
  inArity := m
  outArity := n
  numV := 1
  edges := []
  inMap := List.replicate m 0
  outMap := List.replicate n 0

/-- Frobenius multiplication `2 ⟶ 1`. -/
def frobMulHyp : FlatOpenHyp := spiderHyp 2 1

/-- Frobenius unit `0 ⟶ 1`. -/
def frobUnitHyp : FlatOpenHyp := spiderHyp 0 1

/-- Frobenius comultiplication `1 ⟶ 2`. -/
def frobComulHyp : FlatOpenHyp := spiderHyp 1 2

/-- Frobenius counit `1 ⟶ 0`. -/
def frobCounitHyp : FlatOpenHyp := spiderHyp 1 0

/-- Compact-closed Frobenius cup `0 ⟶ 2`. -/
def cupHyp : FlatOpenHyp := spiderHyp 0 2

/-- Compact-closed Frobenius cap `2 ⟶ 0`. -/
def capHyp : FlatOpenHyp := spiderHyp 2 0

/-- Single-hyperedge open hypergraph for generator `idx` in `sig`. -/
def genHyp (sig : FlatSig) (idx : ℕ) : FlatOpenHyp :=
  let ar := sig.getD idx (0, 0)
  { inArity := ar.1
    outArity := ar.2
    numV := ar.1 + ar.2
    edges := [{ label := idx, src := List.range ar.1, tgt := (List.range ar.2).map (· + ar.1) }]
    inMap := List.range ar.1
    outMap := (List.range ar.2).map (· + ar.1) }

/-- Shift all vertex indices of a `FlatEdge` by `off`. -/
def shiftEdge (off : ℕ) (e : FlatEdge) : FlatEdge :=
  { label := e.label, src := e.src.map (· + off), tgt := e.tgt.map (· + off) }

/-- Remap all vertex indices of a `FlatEdge` through a flat table `q`. -/
def mapEdgeVerts (q : List ℕ) (e : FlatEdge) : FlatEdge :=
  { label := e.label
    src := e.src.map (fun v => q.getD v 0)
    tgt := e.tgt.map (fun v => q.getD v 0) }

/-- Parallel tensor product `G₁ ⊗ G₂` by disjoint union. -/
def tensorHyp (G₁ G₂ : FlatOpenHyp) : FlatOpenHyp where
  inArity := G₁.inArity + G₂.inArity
  outArity := G₁.outArity + G₂.outArity
  numV := G₁.numV + G₂.numV
  edges := G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)
  inMap := G₁.inMap ++ G₂.inMap.map (· + G₁.numV)
  outMap := G₁.outMap ++ G₂.outMap.map (· + G₁.numV)

/-- Sequential composition `G₁ ≫ G₂` by merging `G₁.outMap` and `G₂.inMap` via `coeqVerts`. -/
def compHyp (G₁ G₂ : FlatOpenHyp) : FlatOpenHyp :=
  let pairs := G₁.outMap.zip (G₂.inMap.map (· + G₁.numV))
  let res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  let q := res.2
  let allEdges := G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)
  { inArity := G₁.inArity
    outArity := G₂.outArity
    numV := res.1
    edges := allEdges.map (mapEdgeVerts q)
    inMap := G₁.inMap.map (fun v => q.getD v 0)
    outMap := G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0) }

/-! ### Validity & Soundness of Computable PROP Operations -/

theorem valid_idHyp (sig : FlatSig) (n : ℕ) : (idHyp n).Valid sig where
  inMap_len := List.length_range
  outMap_len := List.length_range
  inMap_lt _ hx := List.mem_range.mp hx
  outMap_lt _ hx := List.mem_range.mp hx
  edges_valid _ hx := nomatch hx

theorem toOpen_idHyp (sig : FlatSig) (n : ℕ) :
    (idHyp n).toOpen (valid_idHyp sig n) = (OpenHypergraphPROP sig.toPROPSig).id n := by
  refine OpenHypergraph.sound ⟨{
    vEquiv := Equiv.refl _
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext; exact List.getElem_range _
  · apply Fin.ext; exact List.getElem_range _

theorem valid_braidHyp (sig : FlatSig) (m n : ℕ) : (braidHyp m n).Valid sig where
  inMap_len := List.length_range
  outMap_len := by simp [braidHyp]
  inMap_lt _ hx := List.mem_range.mp hx
  outMap_lt x hx := by
    simp only [braidHyp, List.mem_append, List.mem_map, List.mem_range] at hx
    dsimp only [braidHyp]
    rcases hx with ⟨y, hy, rfl⟩ | hx <;> omega
  edges_valid _ hx := nomatch hx

theorem toOpen_braidHyp (sig : FlatSig) (m n : ℕ) :
    (braidHyp m n).toOpen (valid_braidHyp sig m n) =
      (OpenHypergraphPROP sig.toPROPSig).braid m n := by
  refine OpenHypergraph.sound ⟨{
    vEquiv := Equiv.refl _
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext; exact List.getElem_range _
  · apply Fin.ext
    have hj : j.val < ((List.range n).map (· + m) ++ List.range m).length := by
      have : j.val < n + m := j.isLt; simp; omega
    trans ((List.range n).map (· + m) ++ List.range m)[j.val]'hj
    · rfl
    · rw [List.getElem_append]
      simp only [List.length_map, List.length_range]
      let j' : Fin (n + m) := ⟨j.val, j.isLt⟩
      trans (finEquivBraid n m j').val
      · simp only [finEquivBraid_apply_val, j']
        split_ifs with hlt
        · simp only [List.getElem_map, List.getElem_range]; omega
        · simp only [List.getElem_range]
      · rfl

theorem valid_spiderHyp (sig : FlatSig) (m n : ℕ) : (spiderHyp m n).Valid sig where
  inMap_len := List.length_replicate
  outMap_len := List.length_replicate
  inMap_lt _ hx := by dsimp only [spiderHyp]; rw [(List.mem_replicate.mp hx).2]; omega
  outMap_lt _ hx := by dsimp only [spiderHyp]; rw [(List.mem_replicate.mp hx).2]; omega
  edges_valid _ hx := nomatch hx

theorem toOpen_spiderHyp (sig : FlatSig) (m n : ℕ) :
    (spiderHyp m n).toOpen (valid_spiderHyp sig m n) =
      (OpenHypergraphPROP.ofCospanFunctor sig.toPROPSig).map
        (CospanFinSetPROP.spiderCospan m n) := by
  rw [CospanFinSetPROP.spiderCospan, OpenHypergraphPROP.ofCospanFunctor_ofCospan]
  refine OpenHypergraph.sound ⟨{
    vEquiv := Equiv.refl _
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext; simp [toRaw, spiderHyp]
  · apply Fin.ext; simp [toRaw, spiderHyp]

theorem valid_genHyp (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).Valid sig := by
  have har : sig.getD idx.val (0, 0) = sig.get idx := by
    rw [DPOFlat.getD_eq_getElem sig idx.val (0, 0) idx.isLt]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [genHyp]
  · simp [genHyp]
  · intro v hv
    simp only [genHyp, List.mem_range] at hv
    dsimp only [genHyp]; omega
  · intro v hv
    simp only [genHyp, List.mem_map, List.mem_range] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    dsimp only [genHyp]; omega
  · intro e he
    simp only [genHyp, List.mem_singleton] at he
    subst he
    refine ⟨idx.isLt, ?_, ?_, ?_, ?_⟩
    · simp only [List.length_range, har]
    · simp only [List.length_map, List.length_range, har]
    · intro v hv; simp only [List.mem_range] at hv; dsimp only [genHyp]; omega
    · intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨y, hy, rfl⟩ := hv; dsimp only [genHyp]; omega

theorem genHyp_inArity (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).inArity = (sig.get idx).1 := by
  dsimp only [genHyp]
  rw [DPOFlat.getD_eq_getElem sig idx.val (0, 0) idx.isLt]
  rfl

theorem genHyp_outArity (sig : FlatSig) (idx : Fin sig.length) :
    (genHyp sig idx.val).outArity = (sig.get idx).2 := by
  dsimp only [genHyp]
  rw [DPOFlat.getD_eq_getElem sig idx.val (0, 0) idx.isLt]
  rfl

theorem toOpen_genHyp (sig : FlatSig) (idx : Fin sig.length) :
    homCast (Hom := (OpenHypergraphPROP sig.toPROPSig).Hom)
      (genHyp_inArity sig idx) (genHyp_outArity sig idx)
      ((genHyp sig idx.val).toOpen (valid_genHyp sig idx)) =
    OpenHypergraphPROP.ofGen (S := sig.toPROPSig) (sig.genOf idx) := by
  have har : sig.getD idx.val (0, 0) = sig.get idx := by
    rw [DPOFlat.getD_eq_getElem sig idx.val (0, 0) idx.isLt]; rfl
  rw [toOpen, homCast_mk_prop, RawOpenHypergraph.homCast_raw]
  dsimp only [OpenHypergraphPROP.ofGen]
  have hvEq : (genHyp sig idx.val).numV = (sig.get idx).1 + (sig.get idx).2 := by
    dsimp only [genHyp]; rw [har]
  refine OpenHypergraph.sound ⟨{
    vEquiv := finCongr hvEq
    eEquiv := Equiv.refl _
    lbl_eq := fun e => by
      have he0 : e.val = 0 := by have : e.val < 1 := e.isLt; omega
      apply sigLabel_eq_of_eq
      dsimp only [toRaw, toFinHypergraph, genHyp]
      simp only [he0, List.getElem_cons_zero]
    src_eq := fun e i => by
      have he0 : e.val = 0 := by have : e.val < 1 := e.isLt; omega
      apply Fin.ext
      have hi : i.val < (sig.getD idx.val (0, 0)).1 := by
        have h1 : i.val < (sig.get idx).1 := by
          have := i.isLt
          dsimp only [toRaw, toFinHypergraph, genHyp] at this
          simp only [he0, List.getElem_cons_zero] at this
          exact this
        rw [har]; exact h1
      trans i.val
      · rfl
      · trans (List.range (sig.getD idx.val (0, 0)).1)[i.val]'(by
            simp only [List.length_range]; exact hi)
        · exact (List.getElem_range _).symm
        · dsimp only [toRaw, toFinHypergraph, genHyp]
          simp only [he0, List.getElem_cons_zero]; rfl
    tgt_eq := fun e j => by
      have he0 : e.val = 0 := by have : e.val < 1 := e.isLt; omega
      apply Fin.ext
      have hj : j.val < (sig.getD idx.val (0, 0)).2 := by
        have h1 : j.val < (sig.get idx).2 := by
          have := j.isLt
          dsimp only [toRaw, toFinHypergraph, genHyp] at this
          simp only [he0, List.getElem_cons_zero] at this
          exact this
        rw [har]; exact h1
      trans (sig.get idx).1 + j.val
      · rfl
      · trans ((List.range (sig.getD idx.val (0, 0)).2).map
            (· + (sig.getD idx.val (0, 0)).1))[j.val]'(by
            simp only [List.length_map, List.length_range]; exact hj)
        · rw [List.getElem_map, List.getElem_range _, har]; omega
        · dsimp only [toRaw, toFinHypergraph, genHyp]
          simp only [he0, List.getElem_cons_zero]; rfl }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    have hi : i.val < (sig.getD idx.val (0, 0)).1 := by rw [har]; exact i.isLt
    trans (List.range (sig.getD idx.val (0, 0)).1)[i.val]'(by
        simp only [List.length_range]; exact hi)
    · rfl
    · rw [List.getElem_range _]; rfl
  · apply Fin.ext
    have hj : j.val < (sig.getD idx.val (0, 0)).2 := by rw [har]; exact j.isLt
    trans ((List.range (sig.getD idx.val (0, 0)).2).map
        (· + (sig.getD idx.val (0, 0)).1))[j.val]'(by
        simp only [List.length_map, List.length_range]; exact hj)
    · rfl
    · rw [List.getElem_map, List.getElem_range _, har]
      trans (sig.get idx).1 + j.val
      · omega
      · rfl

theorem valid_tensorHyp {sig : FlatSig} {G₁ G₂ : FlatOpenHyp}
    (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) : (tensorHyp G₁ G₂).Valid sig := by
  refine ⟨by simp [tensorHyp, h₁.inMap_len, h₂.inMap_len],
    by simp [tensorHyp, h₁.outMap_len, h₂.outMap_len], ?_, ?_, ?_⟩
  · intro x hx
    simp only [tensorHyp, List.mem_append, List.mem_map] at hx
    dsimp only [tensorHyp]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := h₁.inMap_lt x hx; omega
    · have := h₂.inMap_lt y hy; omega
  · intro x hx
    simp only [tensorHyp, List.mem_append, List.mem_map] at hx
    dsimp only [tensorHyp]
    rcases hx with hx | ⟨y, hy, rfl⟩
    · have := h₁.outMap_lt x hx; omega
    · have := h₂.outMap_lt y hy; omega
  · intro e he
    simp only [tensorHyp, List.mem_append, List.mem_map] at he
    dsimp only [tensorHyp]
    rcases he with he | ⟨e', he', rfl⟩
    · have hv := h₁.edges_valid e he
      exact ⟨hv.label_lt, hv.src_len, hv.tgt_len,
        fun v hvs => by have := hv.src_lt v hvs; omega,
        fun v hvt => by have := hv.tgt_lt v hvt; omega⟩
    · have hv := h₂.edges_valid e' he'
      refine ⟨hv.label_lt, by simp [shiftEdge, hv.src_len], by simp [shiftEdge, hv.tgt_len], ?_, ?_⟩
      · intro v hvs
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvs
        have := hv.src_lt y hy; omega
      · intro v hvt
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvt
        have := hv.tgt_lt y hy; omega

theorem toOpen_tensorHyp {sig : FlatSig} {G₁ G₂ : FlatOpenHyp}
    (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) :
    (tensorHyp G₁ G₂).toOpen (valid_tensorHyp h₁ h₂) =
      (OpenHypergraphPROP sig.toPROPSig).tensor (G₁.toOpen h₁) (G₂.toOpen h₂) := by
  have hmT : (tensorHyp G₁ G₂).inArity = G₁.inArity + G₂.inArity := rfl
  have hnT : (tensorHyp G₁ G₂).outArity = G₁.outArity + G₂.outArity := rfl
  change OpenHypergraph.mk ((tensorHyp G₁ G₂).toRawAt hmT hnT (valid_tensorHyp h₁ h₂)) =
    OpenHypergraph.mk ((G₁.toRaw h₁).tensor (G₂.toRaw h₂))
  have heEq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length =
      G₁.edges.length + G₂.edges.length := by simp
  let eE : Fin ((tensorHyp G₁ G₂).toRawAt hmT hnT (valid_tensorHyp h₁ h₂)).G.E ≃
      Fin ((G₁.toRaw h₁).tensor (G₂.toRaw h₂)).G.E := finCongr heEq
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  refine OpenHypergraph.sound ⟨{
    vEquiv := Equiv.refl _
    eEquiv := eE
    lbl_eq := fun e => by
      dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion, FinHypergraph.disjUnionLbl]
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      split_ifs with hlt
      · apply sigLabel_eq_of_eq
        have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        trans (G₁.edges[e.val]'hlt').label
        · congr 1
        · exact (congrArg FlatEdge.label (List.getElem_append_left hlt')).symm
      · apply sigLabel_eq_of_eq
        have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        trans (G₂.edges[e.val - G₁.edges.length]'h2).label
        · congr 1
        · trans ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label
          · rw [List.getElem_append_right hge, List.getElem_map]; rfl
          · rfl
    src_eq := fun e i => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion, FinHypergraph.disjUnionSrc]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
              G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
          have hi0 : i.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              ((valid_tensorHyp h₁ h₂).edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]
          simpa [heq] using hi0
        trans (G₁.edges[e.val]'hlt').src[i.val]'hi
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).src[i.val]'(by
            rw [List.getElem_append_left hlt']; exact hi)
          · simp only [List.getElem_append_left hlt']
          · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2).src.length := by
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2) (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
              shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2) := by
            rw [List.getElem_append_right hge, List.getElem_map]
          have hi0 : i.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              ((valid_tensorHyp h₁ h₂).edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]
          simpa [heq, shiftEdge] using hi0
        trans G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).src[i.val]'(by
            rw [List.getElem_append_right hge, List.getElem_map]; simp [shiftEdge, hi])
          · simp only [List.getElem_append_right hge, List.getElem_map, shiftEdge]; omega
          · rfl
    tgt_eq := fun e j => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion, FinHypergraph.disjUnionTgt]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
              G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
          have hj0 : j.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              ((valid_tensorHyp h₁ h₂).edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]
          simpa [heq] using hj0
        trans (G₁.edges[e.val]'hlt').tgt[j.val]'hj
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).tgt[j.val]'(by
            rw [List.getElem_append_left hlt']; exact hj)
          · simp only [List.getElem_append_left hlt']
          · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_append, List.length_map] at this; omega
        have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2).tgt.length := by
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2) (List.getElem_mem _)
          have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
              shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2) := by
            rw [List.getElem_append_right hge, List.getElem_map]
          have hj0 : j.val < (sig.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              ((valid_tensorHyp h₁ h₂).edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]
          simpa [heq, shiftEdge] using hj0
        trans G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj
        · rfl
        · trans ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).tgt[j.val]'(by
            rw [List.getElem_append_right hge, List.getElem_map]; simp [shiftEdge, hj])
          · simp only [List.getElem_append_right hge, List.getElem_map, shiftEdge]; omega
          · rfl }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    have hi : i.val < (G₁.inMap ++ G₂.inMap.map (· + G₁.numV)).length := by
      have := h₁.inMap_len; have := h₂.inMap_len; simp; omega
    trans (G₁.inMap ++ G₂.inMap.map (· + G₁.numV))[i.val]'hi
    · rfl
    · rw [List.getElem_append]
      trans (finFunTensor (G₁.toRaw h₁).left (G₂.toRaw h₂).left i).val
      · rw [finFunTensor_apply_val]
        have hin1 := h₁.inMap_len
        split_ifs with hlt hlt'
        · rfl
        · omega
        · omega
        · simp only [List.getElem_map, toRaw, toFinHypergraph, hin1]; omega
      · rfl
  · apply Fin.ext
    have hj : j.val < (G₁.outMap ++ G₂.outMap.map (· + G₁.numV)).length := by
      have := h₁.outMap_len; have := h₂.outMap_len; simp; omega
    trans (G₁.outMap ++ G₂.outMap.map (· + G₁.numV))[j.val]'hj
    · rfl
    · rw [List.getElem_append]
      trans (finFunTensor (G₁.toRaw h₁).right (G₂.toRaw h₂).right j).val
      · rw [finFunTensor_apply_val]
        have hout1 := h₁.outMap_len
        split_ifs with hlt hlt'
        · rfl
        · omega
        · omega
        · simp only [List.getElem_map, toRaw, toFinHypergraph, hout1]; omega
      · rfl

theorem valid_and_toOpen_compHyp {sig : FlatSig} {G₁ G₂ : FlatOpenHyp}
    (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) (hmid : G₁.outArity = G₂.inArity) :
    ∃ hcomp : (compHyp G₁ G₂).Valid sig,
      (compHyp G₁ G₂).toOpen hcomp =
        (OpenHypergraphPROP sig.toPROPSig).comp
          (homCast (Hom := (OpenHypergraphPROP sig.toPROPSig).Hom) rfl hmid (G₁.toOpen h₁))
          (G₂.toOpen h₂) := by
  obtain ⟨hqlen, hqlt, hpoV⟩ := DPOFlat.coeqVerts_isPushout
    G₁.outMap G₂.inMap (h₁.outMap_len.trans hmid) h₂.inMap_len h₁.outMap_lt h₂.inMap_lt
  set pairs := G₁.outMap.zip (G₂.inMap.map (· + G₁.numV))
  set res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  set q := res.2
  have hqget : ∀ x (hx : x < G₁.numV + G₂.numV), q.getD x 0 = q[x]'(by omega) :=
    fun x hx => DPOFlat.getD_eq_getElem q x 0 (by omega)
  have hcomp : (compHyp G₁ G₂).Valid sig := by
    refine ⟨by simp [compHyp, h₁.inMap_len], by simp [compHyp, h₂.outMap_len], ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hylt : y < G₁.numV + G₂.numV := by have := h₁.inMap_lt y hy; omega
      rw [hqget y hylt]
      exact hqlt _ (List.getElem_mem _)
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have hylt : y + G₁.numV < G₁.numV + G₂.numV := by have := h₂.outMap_lt y hy; omega
      rw [hqget (y + G₁.numV) hylt]
      exact hqlt _ (List.getElem_mem _)
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      have he'valid : e'.Valid sig (G₁.numV + G₂.numV) := by
        simp only [List.mem_append, List.mem_map] at he'
        rcases he' with he' | ⟨e'', he'', rfl⟩
        · have hv := h₁.edges_valid e' he'
          exact ⟨hv.label_lt, hv.src_len, hv.tgt_len,
            fun v hvs => by have := hv.src_lt v hvs; omega,
            fun v hvt => by have := hv.tgt_lt v hvt; omega⟩
        · have hv := h₂.edges_valid e'' he''
          refine ⟨hv.label_lt, by simp [shiftEdge, hv.src_len], by simp [shiftEdge, hv.tgt_len],
            ?_, ?_⟩
          · intro v hvs
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvs
            have := hv.src_lt y hy; omega
          · intro v hvt
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvt
            have := hv.tgt_lt y hy; omega
      refine ⟨he'valid.label_lt, by simp [mapEdgeVerts, he'valid.src_len],
        by simp [mapEdgeVerts, he'valid.tgt_len], ?_, ?_⟩
      · intro v hvs
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvs
        have hylt := he'valid.src_lt y hy
        rw [hqget y hylt]; exact hqlt _ (List.getElem_mem _)
      · intro v hvt
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvt
        have hylt := he'valid.tgt_lt y hy
        rw [hqget y hylt]; exact hqlt _ (List.getElem_mem _)
  refine ⟨hcomp, ?_⟩
  let A := G₁.toRawAt rfl hmid h₁
  let B := G₂.toRaw h₂
  have hmC : (compHyp G₁ G₂).inArity = G₁.inArity := rfl
  have hnC : (compHyp G₁ G₂).outArity = G₂.outArity := rfl
  have hLhs : (compHyp G₁ G₂).toOpen hcomp =
      OpenHypergraph.mk ((compHyp G₁ G₂).toRawAt hmC hnC hcomp) := rfl
  have hRhs : (OpenHypergraphPROP sig.toPROPSig).comp
      (homCast (Hom := (OpenHypergraphPROP sig.toPROPSig).Hom) rfl hmid (G₁.toOpen h₁))
      (G₂.toOpen h₂) = OpenHypergraph.mk (A.comp B) := by
    rw [← mk_toRawAt_eq G₁ rfl hmid h₁, toOpen, OpenHypergraphPROP.comp_mk]
  rw [hLhs, hRhs]
  let q₁ : Fin A.G.V → Fin res.1 :=
    fun a => ⟨q[a.val]'(by have := a.isLt; dsimp only [A, toRawAt, toFinHypergraph] at this; omega),
      hqlt _ (List.getElem_mem _)⟩
  let q₂ : Fin B.G.V → Fin res.1 :=
    fun b => ⟨q[G₁.numV + b.val]'(by
      have := b.isLt; dsimp only [B, toRaw, toFinHypergraph] at this; omega),
      hqlt _ (List.getElem_mem _)⟩
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout A.G B.G A.right B.left q₁ q₂ hpoV
  have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare A B _ _ _ hsq
  refine OpenHypergraph.sound (RawOpenHypergraph.Equiv.trans ?_ hEq)
  have heLen : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q)).length =
      A.G.E + B.G.E := by
    simp [A, B, toRawAt, toRaw, toFinHypergraph]
  let eE : Fin ((compHyp G₁ G₂).toRawAt hmC hnC hcomp).G.E ≃
      Fin ((A.G.disjUnion B.G).mapVertices (Fin.addCases q₁ q₂)).E := finCongr heLen
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  refine ⟨{
    vEquiv := Equiv.refl _
    eEquiv := eE
    lbl_eq := fun e => by
      dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion, FinHypergraph.disjUnionLbl]
      have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
          (mapEdgeVerts q)).length := e.isLt
      split_ifs with hlt
      · apply sigLabel_eq_of_eq
        have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        trans (G₁.edges[e.val]'hlt').label
        · congr 1
        · trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt).label
          · rw [List.getElem_map, List.getElem_append_left hlt']; rfl
          · rfl
      · apply sigLabel_eq_of_eq
        have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_map, List.length_append] at this; omega
        trans (G₂.edges[e.val - G₁.edges.length]'h2).label
        · congr 1
        · trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt).label
          · rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]; rfl
          · rfl
    src_eq := fun e i => by
      apply Fin.ext
      have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
          (mapEdgeVerts q)).length := e.isLt
      dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion, FinHypergraph.disjUnionSrc]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
        have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
          have heq : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt = mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
            rw [List.getElem_map, List.getElem_append_left hlt']
          have hi0 : i.val < (sig.get ⟨(((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).label,
              (hcomp.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]
          simp only [heq, mapEdgeVerts] at hi0; exact hi0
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
            trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
                heLt).src[i.val]'(by
              rw [List.getElem_map, List.getElem_append_left hlt']; simp [mapEdgeVerts, hi])
            · simp only [List.getElem_map, List.getElem_append_left hlt', mapEdgeVerts]
            · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_map, List.length_append] at this; omega
        have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2) (List.getElem_mem _)
        have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2).src.length := by
          have heq : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt = mapEdgeVerts q (shiftEdge G₁.numV
                (G₂.edges[e.val - G₁.edges.length]'h2)) := by
            rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
          have hi0 : i.val < (sig.get ⟨(((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).label,
              (hcomp.edges_valid _ (List.getElem_mem _)).label_lt⟩).1 := i.isLt
          rw [hv.src_len]
          simp only [heq, mapEdgeVerts, shiftEdge] at hi0; exact hi0
        have hiB : i.val < ((B.G).lbl ⟨e.val - G₁.edges.length, h2⟩).dom := by
          change i.val < (sig.get ⟨(G₂.edges[e.val - G₁.edges.length]'h2).label, _⟩).1
          rw [← hv.src_len]; exact hi
        have hylt : (G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi + G₁.numV <
            G₁.numV + G₂.numV := by
          have := hv.src_lt _ (List.getElem_mem hi); omega
        let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
        trans (q12 (Fin.natAdd A.G.V
            ((B.G).src ⟨e.val - G₁.edges.length, h2⟩ ⟨i.val, hiB⟩))).val
        · rfl
        · dsimp only [q12]; rw [Fin.addCases_right]
          trans q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi]'(by omega)
          · rfl
          · have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi =
                (G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi + G₁.numV := Nat.add_comm ..
            trans q[(G₂.edges[e.val - G₁.edges.length]'h2).src[i.val]'hi + G₁.numV]'(by omega)
            · congr 1
            · rw [← hqget _ hylt]
              trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
                  heLt).src[i.val]'(by
                rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
                simp [mapEdgeVerts, shiftEdge, hi])
              · simp only [List.getElem_map, List.getElem_append_right hge, mapEdgeVerts, shiftEdge]
              · rfl
    tgt_eq := fun e j => by
      apply Fin.ext
      have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
          (mapEdgeVerts q)).length := e.isLt
      dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion, FinHypergraph.disjUnionTgt]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
        have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
          have heq : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt = mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
            rw [List.getElem_map, List.getElem_append_left hlt']
          have hj0 : j.val < (sig.get ⟨(((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).label,
              (hcomp.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]
          simp only [heq, mapEdgeVerts] at hj0; exact hj0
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
            trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
                heLt).tgt[j.val]'(by
              rw [List.getElem_map, List.getElem_append_left hlt']; simp [mapEdgeVerts, hj])
            · simp only [List.getElem_map, List.getElem_append_left hlt', mapEdgeVerts]
            · rfl
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2 : e.val - G₁.edges.length < G₂.edges.length := by
          have := heLt; simp only [List.length_map, List.length_append] at this; omega
        have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2) (List.getElem_mem _)
        have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2).tgt.length := by
          have heq : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
              heLt = mapEdgeVerts q (shiftEdge G₁.numV
                (G₂.edges[e.val - G₁.edges.length]'h2)) := by
            rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
          have hj0 : j.val < (sig.get ⟨(((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).label,
              (hcomp.edges_valid _ (List.getElem_mem _)).label_lt⟩).2 := j.isLt
          rw [hv.tgt_len]
          simp only [heq, mapEdgeVerts, shiftEdge] at hj0; exact hj0
        have hjB : j.val < ((B.G).lbl ⟨e.val - G₁.edges.length, h2⟩).cod := by
          change j.val < (sig.get ⟨(G₂.edges[e.val - G₁.edges.length]'h2).label, _⟩).2
          rw [← hv.tgt_len]; exact hj
        have hylt : (G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj + G₁.numV <
            G₁.numV + G₂.numV := by
          have := hv.tgt_lt _ (List.getElem_mem hj); omega
        let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
        trans (q12 (Fin.natAdd A.G.V
            ((B.G).tgt ⟨e.val - G₁.edges.length, h2⟩ ⟨j.val, hjB⟩))).val
        · rfl
        · dsimp only [q12]; rw [Fin.addCases_right]
          trans q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj]'(by omega)
          · rfl
          · have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj =
                (G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj + G₁.numV := Nat.add_comm ..
            trans q[(G₂.edges[e.val - G₁.edges.length]'h2).tgt[j.val]'hj + G₁.numV]'(by omega)
            · congr 1
            · rw [← hqget _ hylt]
              trans (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q))[e.val]'
                  heLt).tgt[j.val]'(by
                rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
                simp [mapEdgeVerts, shiftEdge, hj])
              · simp only [List.getElem_map, List.getElem_append_right hge, mapEdgeVerts, shiftEdge]
              · rfl }, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    have hi : i.val < (G₁.inMap.map (fun v => q.getD v 0)).length := by
      have := h₁.inMap_len; simp; omega
    trans (G₁.inMap.map (fun v => q.getD v 0))[i.val]'hi
    · rfl
    · rw [List.getElem_map]
      have hi' : i.val < G₁.inMap.length := by have := h₁.inMap_len; omega
      have hylt : G₁.inMap[i.val]'hi' < G₁.numV + G₂.numV := by
        have := h₁.inMap_lt _ (List.getElem_mem hi'); omega
      trans q[G₁.inMap[i.val]'hi']'(by omega)
      · exact hqget _ hylt
      · let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
        change _ = (q12 (Fin.castAdd B.G.V (A.left i))).val
        dsimp only [q12]
        rw [Fin.addCases_left]
        rfl
  · apply Fin.ext
    have hj : j.val < (G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0)).length := by
      have := h₂.outMap_len; simp; omega
    trans (G₂.outMap.map (fun v => q.getD (v + G₁.numV) 0))[j.val]'hj
    · rfl
    · rw [List.getElem_map]
      have hj' : j.val < G₂.outMap.length := by have := h₂.outMap_len; omega
      have hylt : G₂.outMap[j.val]'hj' + G₁.numV < G₁.numV + G₂.numV := by
        have := h₂.outMap_lt _ (List.getElem_mem hj'); omega
      trans q[G₂.outMap[j.val]'hj' + G₁.numV]'(by omega)
      · exact hqget _ hylt
      · let q12 : Fin (A.G.V + B.G.V) → Fin res.1 := Fin.addCases q₁ q₂
        change _ = (q12 (Fin.natAdd A.G.V (B.right j))).val
        dsimp only [q12]
        rw [Fin.addCases_right]
        dsimp only [q₂, B, toRaw]
        congr 1; omega

end FlatOpenHyp

/-! ### Kernel-Reducible Witness Verifiers (`Bool`) -/

/-- Witness for a boundary-preserving hypergraph isomorphism `G₁ ≅ G₂`. -/
structure FlatIsoWitness where
  vFwd : List ℕ
  vInv : List ℕ
  eFwd : List ℕ
  eInv : List ℕ
  deriving DecidableEq, Repr

/-- Witness for a hypergraph homomorphism `A → B`. -/
structure FlatHomWitness where
  vMap : List ℕ
  eMap : List ℕ
  deriving DecidableEq, Repr

/-- Witness for a single DPOI rewrite step `G ⇒ next` using rule `ruleIdx` (oriented by `rev`). -/
structure FlatDPOIStepWitness where
  ruleIdx : ℕ
  rev : Bool
  C : FlatOpenHyp
  iC : List ℕ
  m : FlatHomWitness
  cG : FlatHomWitness
  n : FlatHomWitness
  cH : FlatHomWitness
  next : FlatOpenHyp
  deriving DecidableEq, Repr

/-- Kernel-reducible `Bool` check that `w` is a boundary-preserving isomorphism `G₁ ≅ G₂`. -/
def checkIso (G₁ G₂ : FlatOpenHyp) (w : FlatIsoWitness) : Bool :=
  (G₁.inArity == G₂.inArity) &&
  (G₁.outArity == G₂.outArity) &&
  (G₁.numV == G₂.numV) &&
  (w.vFwd.length == G₁.numV) &&
  (w.vInv.length == G₂.numV) &&
  (List.range G₁.numV).all (fun x =>
    let y := w.vFwd.getD x G₂.numV
    decide (y < G₂.numV) && (w.vInv.getD y G₁.numV == x)) &&
  (List.range G₂.numV).all (fun y =>
    let x := w.vInv.getD y G₁.numV
    decide (x < G₁.numV) && (w.vFwd.getD x G₂.numV == y)) &&
  (G₁.edges.length == G₂.edges.length) &&
  (w.eFwd.length == G₁.edges.length) &&
  (w.eInv.length == G₂.edges.length) &&
  (List.range G₁.edges.length).all (fun i =>
    let j := w.eFwd.getD i G₂.edges.length
    decide (j < G₂.edges.length) && (w.eInv.getD j G₁.edges.length == i)) &&
  (List.range G₂.edges.length).all (fun j =>
    let i := w.eInv.getD j G₁.edges.length
    decide (i < G₁.edges.length) && (w.eFwd.getD i G₂.edges.length == j)) &&
  (G₁.inMap.zip G₂.inMap).all (fun p => w.vFwd.getD p.1 G₂.numV == p.2) &&
  (G₁.outMap.zip G₂.outMap).all (fun p => w.vFwd.getD p.1 G₂.numV == p.2) &&
  (List.range G₁.edges.length).all (fun i =>
    let j := w.eFwd.getD i G₂.edges.length
    let e₁ := G₁.edges.getD i default
    let e₂ := G₂.edges.getD j default
    (e₂.label == e₁.label) &&
    (e₁.src.map (fun v => w.vFwd.getD v G₂.numV) == e₂.src) &&
    (e₁.tgt.map (fun v => w.vFwd.getD v G₂.numV) == e₂.tgt))

theorem checkIso_inArity {G₁ G₂ : FlatOpenHyp} {w : FlatIsoWitness}
    (h : checkIso G₁ G₂ w = true) : G₁.inArity = G₂.inArity := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1

theorem checkIso_outArity {G₁ G₂ : FlatOpenHyp} {w : FlatIsoWitness}
    (h : checkIso G₁ G₂ w = true) : G₁.outArity = G₂.outArity := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- Soundness of `checkIso`: verified witnesses imply equality of `OpenHypergraph`s. -/
theorem toOpen_eq_of_checkIso {sig : FlatSig} {G₁ G₂ : FlatOpenHyp} {w : FlatIsoWitness}
    (hiso : checkIso G₁ G₂ w = true) (h₁ : G₁.Valid sig) (h₂ : G₂.Valid sig) :
    homCast (checkIso_inArity hiso) (checkIso_outArity hiso) (G₁.toOpen h₁) = G₂.toOpen h₂ := by
  have hIn := checkIso_inArity hiso
  have hOut := checkIso_outArity hiso
  simp only [checkIso, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hiso
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hvFwd⟩, hvInv⟩, _⟩, _⟩, _⟩,
    heFwd⟩, heInv⟩, hinOk⟩, houtOk⟩, hedgeOk⟩ := hiso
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
    have h1 : G₁.edges.getD e.val default = G₁.edges[e.val] :=
      DPOFlat.getD_eq_getElem G₁.edges e.val default e.isLt
    have h2 : G₂.edges.getD (eEquiv e).val default = G₂.edges[(eEquiv e).val] :=
      DPOFlat.getD_eq_getElem G₂.edges (eEquiv e).val default (eEquiv e).isLt
    dsimp only [eEquiv, Equiv.coe_fn_mk] at h2 ⊢
    rw [h1, h2] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  let iso : HypergraphIso (G₁.toFinHypergraph h₁) (G₂.toFinHypergraph h₂) :=
    { vEquiv := vEquiv
      eEquiv := eEquiv
      lbl_eq := fun e =>
        FlatOpenHyp.sigLabel_eq_of_eq (hEdgeSpec e).1 _ _
      src_eq := fun e i => by
        have hsrc : (G₁.edges[e.val]'(e.isLt)).src.map (fun v => w.vFwd.getD v G₂.numV) =
            (G₂.edges[(eEquiv ⟨e.val, e.isLt⟩).val]).src :=
          (hEdgeSpec ⟨e.val, e.isLt⟩).2.1
        apply Fin.ext
        dsimp only [FlatOpenHyp.toFinHypergraph, vEquiv, Equiv.coe_fn_mk, Fin.val_cast]
        have hi : i.val < (G₁.edges[e.val]'(e.isLt)).src.length := by
          have := (h₁.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)).src_len
          have := i.isLt; dsimp only [FlatOpenHyp.toFinHypergraph] at this; omega
        have hget := congrArg (fun l : List ℕ => l.getD i.val G₂.numV) hsrc
        rw [DPOFlat.getD_eq_getElem _ i.val G₂.numV (by simp only [List.length_map]; exact hi),
          List.getElem_map,
          DPOFlat.getD_eq_getElem _ i.val G₂.numV (by rw [← hsrc, List.length_map]; exact hi)]
          at hget
        exact hget.symm
      tgt_eq := fun e j => by
        have htgt : (G₁.edges[e.val]'(e.isLt)).tgt.map (fun v => w.vFwd.getD v G₂.numV) =
            (G₂.edges[(eEquiv ⟨e.val, e.isLt⟩).val]).tgt :=
          (hEdgeSpec ⟨e.val, e.isLt⟩).2.2
        apply Fin.ext
        dsimp only [FlatOpenHyp.toFinHypergraph, vEquiv, Equiv.coe_fn_mk, Fin.val_cast]
        have hj : j.val < (G₁.edges[e.val]'(e.isLt)).tgt.length := by
          have := (h₁.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)).tgt_len
          have := j.isLt; dsimp only [FlatOpenHyp.toFinHypergraph] at this; omega
        have hget := congrArg (fun l : List ℕ => l.getD j.val G₂.numV) htgt
        rw [DPOFlat.getD_eq_getElem _ j.val G₂.numV (by simp only [List.length_map]; exact hj),
          List.getElem_map,
          DPOFlat.getD_eq_getElem _ j.val G₂.numV (by rw [← htgt, List.length_map]; exact hj)]
          at hget
        exact hget.symm }
  rw [FlatOpenHyp.toOpen, FlatOpenHyp.toOpen, FlatOpenHyp.homCast_mk_prop,
    RawOpenHypergraph.homCast_raw]
  refine OpenHypergraph.sound ⟨iso, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    have hi : i.val < (G₁.inMap.zip G₂.inMap).length := by
      simp [h₁.inMap_len, h₂.inMap_len, hIn]
    have hmem := List.getElem_mem hi
    rw [List.getElem_zip] at hmem
    exact hinOk _ hmem
  · apply Fin.ext
    have hj : j.val < (G₁.outMap.zip G₂.outMap).length := by
      simp [h₁.outMap_len, h₂.outMap_len, hOut]
    have hmem := List.getElem_mem hj
    rw [List.getElem_zip] at hmem
    exact houtOk _ hmem

/-- Kernel-reducible `Bool` check that `f` is a valid hypergraph homomorphism `A → B`. -/
def checkHom (A B : FlatOpenHyp) (f : FlatHomWitness) : Bool :=
  (f.vMap.length == A.numV) &&
  f.vMap.all (fun y => decide (y < B.numV)) &&
  (f.eMap.length == A.edges.length) &&
  f.eMap.all (fun j => decide (j < B.edges.length)) &&
  (List.range A.edges.length).all (fun i =>
    let j := f.eMap.getD i B.edges.length
    let e₁ := A.edges.getD i default
    let e₂ := B.edges.getD j default
    (e₂.label == e₁.label) &&
    (e₁.src.map (fun v => f.vMap.getD v B.numV) == e₂.src) &&
    (e₁.tgt.map (fun v => f.vMap.getD v B.numV) == e₂.tgt))

/-- Construct a `HypergraphHom` from a verified `FlatHomWitness`. -/
def toHypergraphHom_of_checkHom {sig : FlatSig} {A B : FlatOpenHyp} {f : FlatHomWitness}
    (hf : checkHom A B f = true) (hA : A.Valid sig) (hB : B.Valid sig) :
    HypergraphHom (A.toFinHypergraph hA) (B.toFinHypergraph hB) := by
  simp only [checkHom, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨hvLen, hvLt⟩, heLen⟩, heLt⟩, hedgeOk⟩ := hf
  have hV : ∀ x : Fin A.numV, f.vMap[x.val]'(by omega) < B.numV :=
    fun x => hvLt _ (List.getElem_mem _)
  have hE : ∀ i : Fin A.edges.length, f.eMap[i.val]'(by omega) < B.edges.length :=
    fun i => heLt _ (List.getElem_mem _)
  have hEdgeSpec : ∀ e : Fin A.edges.length,
      let j := f.eMap[e.val]'(by omega)
      (B.edges[j]'(hE e)).label = (A.edges[e.val]).label ∧
      (A.edges[e.val]).src.map (fun v => f.vMap.getD v B.numV) = (B.edges[j]'(hE e)).src ∧
      (A.edges[e.val]).tgt.map (fun v => f.vMap.getD v B.numV) = (B.edges[j]'(hE e)).tgt := by
    intro e
    have hspec := hedgeOk e.val (List.mem_range.mpr e.isLt)
    have hj : f.eMap.getD e.val B.edges.length = f.eMap[e.val]'(by omega) :=
      DPOFlat.getD_eq_getElem f.eMap e.val B.edges.length (by omega)
    have h1 : A.edges.getD e.val default = A.edges[e.val] :=
      DPOFlat.getD_eq_getElem A.edges e.val default e.isLt
    have h2 : B.edges.getD (f.eMap[e.val]'(by omega)) default =
        B.edges[f.eMap[e.val]'(by omega)]'(hE e) :=
      DPOFlat.getD_eq_getElem B.edges _ default (hE e)
    rw [hj, h1, h2] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  exact
    { vMap := fun x =>
        ⟨f.vMap[x.val]'(by have : x.val < A.numV := x.isLt; omega), hV ⟨x.val, x.isLt⟩⟩
      eMap := fun e =>
        ⟨f.eMap[e.val]'(by have : e.val < A.edges.length := e.isLt; omega), hE ⟨e.val, e.isLt⟩⟩
      lbl_eq := fun e =>
        FlatOpenHyp.sigLabel_eq_of_eq (hEdgeSpec ⟨e.val, e.isLt⟩).1 _ _
      src_eq := fun e i => by
        have hsrc : (A.edges[e.val]'(e.isLt)).src.map (fun v => f.vMap.getD v B.numV) =
            (B.edges[f.eMap[e.val]'(by have : e.val < A.edges.length := e.isLt; omega)]'
              (hE ⟨e.val, e.isLt⟩)).src :=
          (hEdgeSpec ⟨e.val, e.isLt⟩).2.1
        apply Fin.ext
        dsimp only [FlatOpenHyp.toFinHypergraph, Fin.val_cast]
        have hi : i.val < (A.edges[e.val]'(e.isLt)).src.length := by
          have := (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).src_len
          have := i.isLt; dsimp only [FlatOpenHyp.toFinHypergraph] at this; omega
        have hget := congrArg (fun l : List ℕ => l.getD i.val B.numV) hsrc
        rw [DPOFlat.getD_eq_getElem _ i.val B.numV (by simp [hi]),
          List.getElem_map, DPOFlat.getD_eq_getElem _ i.val B.numV (by rw [← hsrc]; simp [hi])]
          at hget
        have hvt : (A.edges[e.val]'(e.isLt)).src[i.val] < A.numV :=
          (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).src_lt _
            (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem f.vMap _ B.numV (by omega)] at hget
        exact hget.symm
      tgt_eq := fun e j => by
        have htgt : (A.edges[e.val]'(e.isLt)).tgt.map (fun v => f.vMap.getD v B.numV) =
            (B.edges[f.eMap[e.val]'(by have : e.val < A.edges.length := e.isLt; omega)]'
              (hE ⟨e.val, e.isLt⟩)).tgt :=
          (hEdgeSpec ⟨e.val, e.isLt⟩).2.2
        apply Fin.ext
        dsimp only [FlatOpenHyp.toFinHypergraph, Fin.val_cast]
        have hj : j.val < (A.edges[e.val]'(e.isLt)).tgt.length := by
          have := (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).tgt_len
          have := j.isLt; dsimp only [FlatOpenHyp.toFinHypergraph] at this; omega
        have hget := congrArg (fun l : List ℕ => l.getD j.val B.numV) htgt
        rw [DPOFlat.getD_eq_getElem _ j.val B.numV (by simp [hj]),
          List.getElem_map, DPOFlat.getD_eq_getElem _ j.val B.numV (by rw [← htgt]; simp [hj])]
          at hget
        have hvt : (A.edges[e.val]'(e.isLt)).tgt[j.val] < A.numV :=
          (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).tgt_lt _
            (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem f.vMap _ B.numV (by omega)] at hget
        exact hget.symm }

/-- Kernel-reducible `Bool` check that `L ← discrete(I_n) → C ⇒ G` via `(m, cG)` is a valid
categorical pushout square `IsPushoutSquare`. -/
def checkDiscretePushout (I_n : ℕ) (L C G : FlatOpenHyp) (iL iC : List ℕ)
    (m cG : FlatHomWitness) : Bool :=
  checkHom L G m &&
  checkHom C G cG &&
  (iL.length == I_n) &&
  (iC.length == I_n) &&
  iL.all (fun v => decide (v < L.numV)) &&
  iC.all (fun v => decide (v < C.numV)) &&
  let pairs := iL.zip (iC.map (· + L.numV))
  let res := DPOFlat.coeqVerts (L.numV + C.numV) pairs
  let W := res.1
  let q := res.2
  let allV := m.vMap ++ cG.vMap
  let phiV := (List.range W).map (fun w => DPOFlat.lookupParallel q allV w G.numV)
  let phiVInv := (List.range G.numV).map (fun v => DPOFlat.lookupParallel allV q v W)
  let allE := m.eMap ++ cG.eMap
  let invE :=
    (List.range G.edges.length).map (fun j => (DPOFlat.listIdxOf? allE j).getD allE.length)
  (W == G.numV) &&
  (List.range W).all (fun w =>
    let v := phiV.getD w G.numV
    decide (v < G.numV) && (phiVInv.getD v W == w)) &&
  (List.range G.numV).all (fun v =>
    let w := phiVInv.getD v W
    decide (w < W) && (phiV.getD w G.numV == v)) &&
  (q.zip allV).all (fun p => phiV.getD p.1 G.numV == p.2) &&
  (L.edges.length + C.edges.length == G.edges.length) &&
  (List.range allE.length).all (fun i =>
    let j := allE.getD i G.edges.length
    decide (j < G.edges.length) && (invE.getD j allE.length == i)) &&
  (List.range G.edges.length).all (fun j =>
    let i := invE.getD j allE.length
    decide (i < allE.length) && (allE.getD i G.edges.length == j))

/-- Soundness of `checkDiscretePushout`: a verified square is a categorical `IsPushoutSquare`. -/
theorem isPushoutSquare_of_checkDiscretePushout {sig : FlatSig} {I_n : ℕ}
    {L C G : FlatOpenHyp} {iL iC : List ℕ} {m cG : FlatHomWitness}
    (hL : L.Valid sig) (hC : C.Valid sig) (hG : G.Valid sig)
    (hpo : checkDiscretePushout I_n L C G iL iC m cG = true)
    (hiLlen : iL.length = I_n) (hiClen : iC.length = I_n)
    (hiLlt : ∀ v ∈ iL, v < L.numV) (hiClt : ∀ v ∈ iC, v < C.numV)
    (hm : checkHom L G m = true) (hcG : checkHom C G cG = true) :
    let fL : Fin I_n → Fin L.numV := fun x => ⟨iL[x.val]'(by omega), hiLlt _ (List.getElem_mem _)⟩
    let fC : Fin I_n → Fin C.numV := fun x => ⟨iC[x.val]'(by omega), hiClt _ (List.getElem_mem _)⟩
    FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom fL) (FinHypergraph.discreteHom fC)
      (toHypergraphHom_of_checkHom hm hL hG) (toHypergraphHom_of_checkHom hcG hC hG) := by
  intro fL fC
  have hmVlen : m.vMap.length = L.numV := by
    simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.1.1.1
  have hmElen : m.eMap.length = L.edges.length := by
    simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.1.2
  have hcVlen : cG.vMap.length = C.numV := by
    simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcG; exact hcG.1.1.1.1
  have hcElen : cG.eMap.length = C.edges.length := by
    simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcG; exact hcG.1.1.2
  unfold checkDiscretePushout at hpo
  dsimp only at hpo
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpo
  obtain ⟨_, ⟨⟨⟨⟨⟨⟨_, hphiFwd⟩, hphiInv⟩, hqZip⟩, heSum⟩, heFwd⟩, heInv⟩⟩ := hpo
  obtain ⟨hqlen, hqlt, hpoCoeq⟩ := DPOFlat.coeqVerts_isPushout
    iL iC hiLlen hiClen hiLlt hiClt
  set pairs := iL.zip (iC.map (· + L.numV))
  set res := DPOFlat.coeqVerts (L.numV + C.numV) pairs
  set W := res.1
  set q := res.2
  set allV := m.vMap ++ cG.vMap
  set phiV := (List.range W).map (fun w => DPOFlat.lookupParallel q allV w G.numV)
  set phiVInv := (List.range G.numV).map (fun v => DPOFlat.lookupParallel allV q v W)
  set allE := m.eMap ++ cG.eMap
  set invE := (List.range G.edges.length).map
    (fun j => (DPOFlat.listIdxOf? allE j).getD allE.length)
  let eV : Fin W ≃ Fin G.numV :=
    { toFun := fun w => ⟨phiV.getD w.val G.numV, (hphiFwd w.val (List.mem_range.mpr w.isLt)).1⟩
      invFun := fun v => ⟨phiVInv.getD v.val W, (hphiInv v.val (List.mem_range.mpr v.isLt)).1⟩
      left_inv := fun w => Fin.ext (hphiFwd w.val (List.mem_range.mpr w.isLt)).2
      right_inv := fun v => Fin.ext (hphiInv v.val (List.mem_range.mpr v.isLt)).2 }
  let mH := toHypergraphHom_of_checkHom hm hL hG
  let cH := toHypergraphHom_of_checkHom hcG hC hG
  have hpoV0 := DPOFlat.isPushout_postEquiv hpoCoeq eV
  have hv₁eq : (eV ∘ fun a : Fin L.numV =>
      (⟨q[a.val]'(by omega), hqlt _ (List.getElem_mem _)⟩ : Fin W)) = mH.vMap := by
    funext a
    apply Fin.ext
    have ha : a.val < (q.zip allV).length := by simp [allV, hqlen, hmVlen, hcVlen]; omega
    have hmem := List.getElem_mem ha
    rw [List.getElem_zip] at hmem
    have h1 := hqZip _ hmem
    have h2 : allV[a.val]'(by simp [allV, hmVlen, hcVlen]; omega) = m.vMap[a.val]'(by omega) :=
      List.getElem_append_left (by omega)
    simpa [eV, mH, toHypergraphHom_of_checkHom, h2] using h1
  have hv₂eq : (eV ∘ fun b : Fin C.numV =>
      (⟨q[L.numV + b.val]'(by omega), hqlt _ (List.getElem_mem _)⟩ : Fin W)) = cH.vMap := by
    funext b
    apply Fin.ext
    have hb : L.numV + b.val < (q.zip allV).length := by simp [allV, hqlen, hmVlen, hcVlen]
    have hmem := List.getElem_mem hb
    rw [List.getElem_zip] at hmem
    have h1 := hqZip _ hmem
    have h2 : allV[L.numV + b.val]'(by simp [allV, hmVlen, hcVlen]) =
        cG.vMap[b.val]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      simp [hmVlen]
    simpa [eV, cH, toHypergraphHom_of_checkHom, h2] using h1
  have hpoV : IsPushout fL fC mH.vMap cH.vMap := by
    rw [← hv₁eq, ← hv₂eq]; exact hpoV0
  have hsqP := FinHypergraph.isPushoutSquare_of_vertex_pushout
    (L.toFinHypergraph hL) (C.toFinHypergraph hC) fL fC mH.vMap cH.vMap hpoV
  have hallELen : allE.length = L.edges.length + C.edges.length := by
    simp [allE, hmElen, hcElen]
  let eAdd : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E) →
      Fin (G.toFinHypergraph hG).E :=
    Fin.addCases mH.eMap cH.eMap
  have hallEAdd : ∀ x : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E),
      (eAdd x).val = allE.getD x.val G.edges.length := by
    intro x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · have ha : a.val < L.edges.length := a.isLt
      dsimp only [eAdd]
      rw [Fin.addCases_left, Fin.val_castAdd,
        DPOFlat.getD_eq_getElem allE a.val G.edges.length (by omega),
        List.getElem_append_left (by omega)]
      rfl
    · have hb : b.val < C.edges.length := b.isLt
      dsimp only [eAdd]
      rw [Fin.addCases_right, Fin.val_natAdd,
        DPOFlat.getD_eq_getElem allE ((L.toFinHypergraph hL).E + b.val) G.edges.length
          (by change L.edges.length + b.val < allE.length; omega)]
      have hge : m.eMap.length ≤ (L.toFinHypergraph hL).E + b.val := by
        change m.eMap.length ≤ L.edges.length + b.val; omega
      rw [List.getElem_append_right hge]
      simp [hmElen, cH, toHypergraphHom_of_checkHom, FlatOpenHyp.toFinHypergraph]
  let eEquiv : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E) ≃
      Fin (G.toFinHypergraph hG).E :=
    { toFun := eAdd
      invFun := fun j => ⟨invE.getD j.val allE.length, by
        have hj : j.val < G.edges.length := j.isLt
        have := (heInv j.val (List.mem_range.mpr hj)).1
        change invE.getD j.val allE.length < L.edges.length + C.edges.length; omega⟩
      left_inv := fun x => by
        apply Fin.ext
        change invE.getD (eAdd x).val allE.length = x.val
        rw [hallEAdd x]
        have hx : x.val < allE.length := by
          have : x.val < L.edges.length + C.edges.length := x.isLt; omega
        exact (heFwd x.val (List.mem_range.mpr hx)).2
      right_inv := fun j => by
        apply Fin.ext
        rw [hallEAdd]
        have hj : j.val < G.edges.length := j.isLt
        exact (heInv j.val (List.mem_range.mpr hj)).2 }
  let P := ((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVertices
    (Fin.addCases mH.vMap cH.vMap)
  let iso : HypergraphIso P (G.toFinHypergraph hG) :=
    { vEquiv := Equiv.refl _
      eEquiv := eEquiv
      lbl_eq := fun e => by
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · change (G.toFinHypergraph hG).lbl (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) =
            FinHypergraph.disjUnionLbl (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁)
          dsimp only [eAdd]
          rw [Fin.addCases_left, FinHypergraph.disjUnion_lbl_castAdd, mH.lbl_eq]
        · change (G.toFinHypergraph hG).lbl (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) =
            FinHypergraph.disjUnionLbl (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂)
          dsimp only [eAdd]
          rw [Fin.addCases_right, FinHypergraph.disjUnion_lbl_natAdd, cH.lbl_eq]
      src_eq := fun e i => by
        revert i
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro i
          change (G.toFinHypergraph hG).src (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) _ =
            Fin.addCases mH.vMap cH.vMap (FinHypergraph.disjUnionSrc
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁) i)
          conv_rhs => rw [FinHypergraph.disjUnionSrc_castAdd, Fin.addCases_left, ← mH.src_eq,
            Fin.cast_cast]
          exact FinHypergraph.src_congr (Fin.addCases_left e₁) _ _ i
        · intro i
          change (G.toFinHypergraph hG).src (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) _ =
            Fin.addCases mH.vMap cH.vMap (FinHypergraph.disjUnionSrc
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂) i)
          conv_rhs => rw [FinHypergraph.disjUnionSrc_natAdd, Fin.addCases_right, ← cH.src_eq,
            Fin.cast_cast]
          exact FinHypergraph.src_congr (Fin.addCases_right e₂) _ _ i
      tgt_eq := fun e j => by
        revert j
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro j
          change (G.toFinHypergraph hG).tgt (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) _ =
            Fin.addCases mH.vMap cH.vMap (FinHypergraph.disjUnionTgt
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁) j)
          conv_rhs => rw [FinHypergraph.disjUnionTgt_castAdd, Fin.addCases_left, ← mH.tgt_eq,
            Fin.cast_cast]
          exact FinHypergraph.tgt_congr (Fin.addCases_left e₁) _ _ j
        · intro j
          change (G.toFinHypergraph hG).tgt (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) _ =
            Fin.addCases mH.vMap cH.vMap (FinHypergraph.disjUnionTgt
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂) j)
          conv_rhs => rw [FinHypergraph.disjUnionTgt_natAdd, Fin.addCases_right, ← cH.tgt_eq,
            Fin.cast_cast]
          exact FinHypergraph.tgt_congr (Fin.addCases_right e₂) _ _ j }
  have hsqG := hsqP.postIso iso
  have hlEq : ((FinHypergraph.disjInl (L.toFinHypergraph hL) (C.toFinHypergraph hC)).comp
      (((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVerticesHom
        (Fin.addCases mH.vMap cH.vMap))).comp iso.toHom = mH := by
    apply HypergraphHom.ext <;> funext x
    · change Fin.addCases mH.vMap cH.vMap (Fin.castAdd (C.toFinHypergraph hC).V x) = mH.vMap x
      exact Fin.addCases_left x
    · change eAdd (Fin.castAdd (C.toFinHypergraph hC).E x) = mH.eMap x
      exact Fin.addCases_left x
  have hrEq : ((FinHypergraph.disjInr (L.toFinHypergraph hL) (C.toFinHypergraph hC)).comp
      (((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVerticesHom
        (Fin.addCases mH.vMap cH.vMap))).comp iso.toHom = cH := by
    apply HypergraphHom.ext <;> funext x
    · change Fin.addCases mH.vMap cH.vMap (Fin.natAdd (L.toFinHypergraph hL).V x) = cH.vMap x
      exact Fin.addCases_right x
    · change eAdd (Fin.natAdd (L.toFinHypergraph hL).E x) = cH.eMap x
      exact Fin.addCases_right x
  rwa [hlEq, hrEq] at hsqG

/-- Kernel-reducible `Bool` check that `step` is a valid DPOI rewrite step `G ⇒ H` using
one of `rules` (forward if `step.rev = false`, backward if `step.rev = true`). -/
def checkDPOIStep (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (G H : FlatOpenHyp) (step : FlatDPOIStepWitness) : Bool :=
  if hidx : step.ruleIdx < rules.length then
    let pair := rules[step.ruleIdx]
    let L := if step.rev then pair.2 else pair.1
    let R := if step.rev then pair.1 else pair.2
    let I_n := L.inArity + L.outArity
    (L.inArity == R.inArity) &&
    (L.outArity == R.outArity) &&
    (G.inArity == H.inArity) &&
    (G.outArity == H.outArity) &&
    (step.C.inArity == G.inArity) &&
    (step.C.outArity == G.outArity) &&
    step.C.checkValid sig &&
    H.checkValid sig &&
    (step.iC.length == I_n) &&
    step.iC.all (fun v => decide (v < step.C.numV)) &&
    checkDiscretePushout I_n L step.C G (L.inMap ++ L.outMap) step.iC step.m step.cG &&
    checkDiscretePushout I_n R step.C H (R.inMap ++ R.outMap) step.iC step.n step.cH &&
    (step.C.inMap.zip G.inMap).all (fun p => step.cG.vMap.getD p.1 G.numV == p.2) &&
    (step.C.outMap.zip G.outMap).all (fun p => step.cG.vMap.getD p.1 G.numV == p.2) &&
    (step.C.inMap.zip H.inMap).all (fun p => step.cH.vMap.getD p.1 H.numV == p.2) &&
    (step.C.outMap.zip H.outMap).all (fun p => step.cH.vMap.getD p.1 H.numV == p.2)
  else
    false

/-- Kernel-reducible `Bool` check for a multi-step DPOI chain `G ⇒* H`. -/
def checkDPOIChain (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp)) :
    FlatOpenHyp → FlatOpenHyp → List FlatDPOIStepWitness → Bool
  | G, H, [] => G == H
  | G, H, [s] => checkDPOIStep sig rules G H s
  | G, H, s :: s' :: rest =>
    checkDPOIStep sig rules G s.next s && checkDPOIChain sig rules s.next H (s' :: rest)

/-- Build the bidirectional `Set (DPORule sig.toPROPSig)` associated with a validated list of
flat rule pairs. -/
def flatRuleSet {sig : FlatSig} (rules : List (FlatOpenHyp × FlatOpenHyp))
    (hrules : ∀ p ∈ rules,
      p.1.Valid sig ∧ p.2.Valid sig ∧ p.1.inArity = p.2.inArity ∧ p.1.outArity = p.2.outArity) :
    Set (DPORewriting.DPORule sig.toPROPSig) :=
  { r | ∃ (i : Fin rules.length) (rev : Bool),
      let p := rules[i.val]
      let hp := hrules p (List.getElem_mem _)
      if rev then
        r = { m := p.2.inArity, n := p.2.outArity,
              lhs := p.2.toRaw hp.2.1,
              rhs := p.1.toRawAt hp.2.2.1 hp.2.2.2 hp.1 }
      else
        r = { m := p.1.inArity, n := p.1.outArity,
              lhs := p.1.toRaw hp.1,
              rhs := p.2.toRawAt hp.2.2.1.symm hp.2.2.2.symm hp.2.1 } }

private theorem addCases_eq_append {sig : FlatSig} {m n : ℕ} (X : FlatOpenHyp)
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

private theorem mem_flatRuleSet {sig : FlatSig}
    {rules : List (FlatOpenHyp × FlatOpenHyp)}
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
       lhs := (if rev then rules[i.val].2 else rules[i.val].1).toRaw hL
       rhs := (if rev then rules[i.val].1 else rules[i.val].2).toRawAt hIn hOut hR } :
      DPORewriting.DPORule sig.toPROPSig) ∈ flatRuleSet rules hrules := by
  refine ⟨i, rev, ?_⟩
  cases rev <;> rfl

/-- Soundness of `checkDPOIStep`: produces a `DPORewriting.DPOIStepOnSet` witness. -/
theorem dpoiStep_of_checkDPOIStep {sig : FlatSig} {p q : ℕ}
    {rules : List (FlatOpenHyp × FlatOpenHyp)}
    (hrules : ∀ r ∈ rules,
      r.1.Valid sig ∧ r.2.Valid sig ∧ r.1.inArity = r.2.inArity ∧ r.1.outArity = r.2.outArity)
    {G H : FlatOpenHyp} {step : FlatDPOIStepWitness}
    (hpG : G.inArity = p) (hqG : G.outArity = q) (hG : G.Valid sig)
    (hstep : checkDPOIStep sig rules G H step = true) :
    ∃ (hpH : H.inArity = p) (hqH : H.outArity = q) (hH : H.Valid sig),
      DPORewriting.DPOIStepOnSet (flatRuleSet rules hrules)
        (G.toRawAt hpG hqG hG) (H.toRawAt hpH hqH hH) := by
  unfold checkDPOIStep at hstep
  by_cases hidx : step.ruleIdx < rules.length
  · simp only [hidx, ↓reduceDIte] at hstep
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLRin, hLRout⟩, hGHin⟩, hGHout⟩, hCin⟩, hCout⟩,
      hCvalB⟩, hHvalB⟩, hiClen⟩, hiClt⟩, hpoL⟩, hpoR⟩,
      hCGL⟩, hCGR⟩, hCHL⟩, hCHR⟩ := hstep
    have hC := FlatOpenHyp.valid_of_checkValid hCvalB
    have hH := FlatOpenHyp.valid_of_checkValid hHvalB
    have hpH : H.inArity = p := hGHin.symm.trans hpG
    have hqH : H.outArity = q := hGHout.symm.trans hqG
    have hpC : step.C.inArity = p := hCin.trans hpG
    have hqC : step.C.outArity = q := hCout.trans hqG
    refine ⟨hpH, hqH, hH, ?_⟩
    set pair := rules[step.ruleIdx]
    have hpair := hrules pair (List.getElem_mem _)
    set L := if step.rev then pair.2 else pair.1
    set R := if step.rev then pair.1 else pair.2
    have hLvalid : L.Valid sig := by
      dsimp only [L]; split_ifs
      · exact hpair.2.1
      · exact hpair.1
    have hRvalid : R.Valid sig := by
      dsimp only [R]; split_ifs
      · exact hpair.1
      · exact hpair.2.1
    have hRin : R.inArity = L.inArity := hLRin.symm
    have hRout : R.outArity = L.outArity := hLRout.symm
    let rule : DPORewriting.DPORule sig.toPROPSig :=
      { m := L.inArity, n := L.outArity,
        lhs := L.toRaw hLvalid,
        rhs := R.toRawAt hRin hRout hRvalid }
    have hruleMem : rule ∈ flatRuleSet rules hrules :=
      mem_flatRuleSet hrules ⟨step.ruleIdx, hidx⟩ step.rev hLvalid hRvalid hRin hRout
    have hmL_chk : checkHom L G step.m = true := by
      unfold checkDiscretePushout at hpoL
      simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.1
    have hcL_chk : checkHom step.C G step.cG = true := by
      unfold checkDiscretePushout at hpoL
      simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.2
    have hmR_chk : checkHom R H step.n = true := by
      unfold checkDiscretePushout at hpoR
      simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.1
    have hcR_chk : checkHom step.C H step.cH = true := by
      unfold checkDiscretePushout at hpoR
      simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.2
    have hpoL_sq := isPushoutSquare_of_checkDiscretePushout hLvalid hC hG hpoL
      (by simp [hLvalid.inMap_len, hLvalid.outMap_len]) hiClen
      (fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                      · exact hLvalid.inMap_lt v h1
                      · exact hLvalid.outMap_lt v h2)
      hiClt hmL_chk hcL_chk
    have hpoR_sq := isPushoutSquare_of_checkDiscretePushout hRvalid hC hH hpoR
      (by simp [hRvalid.inMap_len, hRvalid.outMap_len, hLRin, hLRout])
      (by simpa [hLRin, hLRout] using hiClen)
      (fun v hv => by rcases List.mem_append.mp hv with h1 | h2
                      · exact hRvalid.inMap_lt v h1
                      · exact hRvalid.outMap_lt v h2)
      hiClt hmR_chk hcR_chk
    have haddL := addCases_eq_append L rfl rfl hLvalid
    have haddR := addCases_eq_append R hRin hRout hRvalid
    have hcGvLen : step.cG.vMap.length = step.C.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcL_chk; exact hcL_chk.1.1.1.1
    have hcHvLen : step.cH.vMap.length = step.C.numV := by
      simp only [checkHom, Bool.and_eq_true, beq_iff_eq] at hcR_chk; exact hcR_chk.1.1.1.1
    refine ⟨rule, hruleMem, ⟨{
      C := step.C.toFinHypergraph hC
      iC := fun x =>
        ⟨step.iC[x.val]'(by have : x.val < L.inArity + L.outArity := x.isLt; omega),
          hiClt _ (List.getElem_mem _)⟩
      jC_left := (step.C.toRawAt hpC hqC hC).left
      jC_right := (step.C.toRawAt hpC hqC hC).right
      mL := toHypergraphHom_of_checkHom hmL_chk hLvalid hG
      cL := toHypergraphHom_of_checkHom hcL_chk hC hG
      mR := toHypergraphHom_of_checkHom hmR_chk hRvalid hH
      cR := toHypergraphHom_of_checkHom hcR_chk hC hH
      leftPushout := by
        change FinHypergraph.IsPushoutSquare
          (FinHypergraph.discreteHom (Fin.addCases (L.toRawAt rfl rfl hLvalid).left
            (L.toRawAt rfl rfl hLvalid).right)) _ _ _
        rw [haddL]
        exact hpoL_sq
      rightPushout := by
        change FinHypergraph.IsPushoutSquare
          (FinHypergraph.discreteHom (Fin.addCases (R.toRawAt hRin hRout hRvalid).left
            (R.toRawAt hRin hRout hRvalid).right)) _ _ _
        rw [haddR]
        exact hpoR_sq
      left_outer_L := fun x => by
        apply Fin.ext
        have hx : x.val < (step.C.inMap.zip G.inMap).length := by
          simp [hC.inMap_len, hG.inMap_len, hpC, hpG]
        have hmem := List.getElem_mem hx
        rw [List.getElem_zip] at hmem
        have h1 := hCGL _ hmem
        have hv : step.C.inMap[x.val]'(by have := hC.inMap_len; omega) < step.C.numV :=
          hC.inMap_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cG.vMap _ G.numV (by omega)] at h1
        exact h1
      right_outer_L := fun y => by
        apply Fin.ext
        have hy : y.val < (step.C.outMap.zip G.outMap).length := by
          simp [hC.outMap_len, hG.outMap_len, hqC, hqG]
        have hmem := List.getElem_mem hy
        rw [List.getElem_zip] at hmem
        have h1 := hCGR _ hmem
        have hv : step.C.outMap[y.val]'(by have := hC.outMap_len; omega) < step.C.numV :=
          hC.outMap_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cG.vMap _ G.numV (by omega)] at h1
        exact h1
      left_outer_R := fun x => by
        apply Fin.ext
        have hx : x.val < (step.C.inMap.zip H.inMap).length := by
          simp [hC.inMap_len, hH.inMap_len, hpC, hpH]
        have hmem := List.getElem_mem hx
        rw [List.getElem_zip] at hmem
        have h1 := hCHL _ hmem
        have hv : step.C.inMap[x.val]'(by have := hC.inMap_len; omega) < step.C.numV :=
          hC.inMap_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cH.vMap _ H.numV (by omega)] at h1
        exact h1
      right_outer_R := fun y => by
        apply Fin.ext
        have hy : y.val < (step.C.outMap.zip H.outMap).length := by
          simp [hC.outMap_len, hH.outMap_len, hqC, hqH]
        have hmem := List.getElem_mem hy
        rw [List.getElem_zip] at hmem
        have h1 := hCHR _ hmem
        have hv : step.C.outMap[y.val]'(by have := hC.outMap_len; omega) < step.C.numV :=
          hC.outMap_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cH.vMap _ H.numV (by omega)] at h1
        exact h1 }⟩⟩
  · simp only [hidx, ↓reduceDIte, Bool.false_eq_true] at hstep

/-- Soundness of `checkDPOIChain`: connects a verified witness chain directly to
`DPORewriting.DPOIStar`. -/
theorem dpoiStar_of_checkDPOIChain {sig : FlatSig} {p q : ℕ}
    {rules : List (FlatOpenHyp × FlatOpenHyp)}
    (hrules : ∀ r ∈ rules,
      r.1.Valid sig ∧ r.2.Valid sig ∧ r.1.inArity = r.2.inArity ∧ r.1.outArity = r.2.outArity) :
    ∀ (steps : List FlatDPOIStepWitness) {G H : FlatOpenHyp}
      (hpG : G.inArity = p) (hqG : G.outArity = q) (hG : G.Valid sig)
      (hpH : H.inArity = p) (hqH : H.outArity = q) (hH : H.Valid sig),
      checkDPOIChain sig rules G H steps = true →
      DPORewriting.DPOIStar (flatRuleSet rules hrules)
        (G.toRawAt hpG hqG hG) (H.toRawAt hpH hqH hH)
  | [], G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    simp only [checkDPOIChain, beq_iff_eq] at hchk
    subst hchk
    exact Relation.ReflTransGen.refl
  | [s], G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    obtain ⟨_, _, _, hstep⟩ := dpoiStep_of_checkDPOIStep hrules hpG hqG hG hchk
    exact Relation.ReflTransGen.single hstep
  | s :: s' :: rest, G, H, hpG, hqG, hG, hpH, hqH, hH, hchk => by
    simp only [checkDPOIChain, Bool.and_eq_true] at hchk
    obtain ⟨hpN, hqN, hN, hstep⟩ := dpoiStep_of_checkDPOIStep hrules hpG hqG hG hchk.1
    have hrest := dpoiStar_of_checkDPOIChain hrules (s' :: rest) hpN hqN hN hpH hqH hH hchk.2
    exact Relation.ReflTransGen.head hstep hrest

/-! ### Reified `HypExpr` AST and Top-Level Soundness Theorems -/

/-- Reified syntax tree for PROP + special commutative Frobenius + arbitrary-generator diagrams. -/
inductive HypExpr (sig : FlatSig) : ℕ → ℕ → Type
  | id (n : ℕ) : HypExpr sig n n
  | comp {m k n : ℕ} (f : HypExpr sig m k) (g : HypExpr sig k n) : HypExpr sig m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : HypExpr sig m₁ n₁) (g : HypExpr sig m₂ n₂) :
      HypExpr sig (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : HypExpr sig (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : HypExpr sig m₁ n₁) :
      HypExpr sig m₂ n₂
  | μ : HypExpr sig 2 1
  | η : HypExpr sig 0 1
  | δ : HypExpr sig 1 2
  | ε : HypExpr sig 1 0
  | cup : HypExpr sig 0 2
  | cap : HypExpr sig 2 0
  | spider (m n : ℕ) : HypExpr sig m n
  | gen (idx : Fin sig.length) : HypExpr sig (sig.get idx).1 (sig.get idx).2

/-- A reified rewrite rule `(lhs, rhs)` of common arity `(m, n)` over `sig`. -/
structure ReifiedRule (sig : FlatSig) where
  m : ℕ
  n : ℕ
  lhs : HypExpr sig m n
  rhs : HypExpr sig m n

namespace HypExpr

/-- Interpret a `HypExpr sig m n` in any PROP `P` equipped with `F : SpecialCommFrobInPROP P`
and generator environment `env`. -/
def denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    {m n : ℕ} → HypExpr sig m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote F env) (g.denote F env)
  | _, _, .tensor f g => P.tensor (f.denote F env) (g.denote F env)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote F env)
  | _, _, .μ => F.μ
  | _, _, .η => F.η
  | _, _, .δ => F.δ
  | _, _, .ε => F.ε
  | _, _, .cup => F.toSelfDualPROP.cup
  | _, _, .cap => F.toSelfDualPROP.cap
  | _, _, .spider m n => F.spider m n
  | _, _, .gen idx => env idx

/-- Fast computable evaluator `HypExpr sig m n → FlatOpenHyp`. -/
def eval {sig : FlatSig} : {m n : ℕ} → HypExpr sig m n → FlatOpenHyp
  | _, _, .id n => FlatOpenHyp.idHyp n
  | _, _, .comp f g => FlatOpenHyp.compHyp f.eval g.eval
  | _, _, .tensor f g => FlatOpenHyp.tensorHyp f.eval g.eval
  | _, _, .braid m n => FlatOpenHyp.braidHyp m n
  | _, _, .cast _ _ f => f.eval
  | _, _, .μ => FlatOpenHyp.frobMulHyp
  | _, _, .η => FlatOpenHyp.frobUnitHyp
  | _, _, .δ => FlatOpenHyp.frobComulHyp
  | _, _, .ε => FlatOpenHyp.frobCounitHyp
  | _, _, .cup => FlatOpenHyp.cupHyp
  | _, _, .cap => FlatOpenHyp.capHyp
  | _, _, .spider m n => FlatOpenHyp.spiderHyp m n
  | _, _, .gen idx => FlatOpenHyp.genHyp sig idx.val

private theorem elim_map_spiderHyp {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (m n : ℕ) :
    (OpenHypergraphPROP.elim F (sig.toInterp env)).map
      (OpenHypergraph.mk ((FlatOpenHyp.spiderHyp m n).toRawAt rfl rfl
        (FlatOpenHyp.valid_spiderHyp sig m n))) = F.spider m n := by
  let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
  have h1 : Φ.map (OpenHypergraph.mk ((FlatOpenHyp.spiderHyp m n).toRawAt rfl rfl
      (FlatOpenHyp.valid_spiderHyp sig m n))) =
      Φ.map ((OpenHypergraphPROP.ofCospanFunctor sig.toPROPSig).map
        (CospanFinSetPROP.spiderCospan m n)) :=
    congrArg Φ.map ((FlatOpenHyp.mk_toRawAt_eq (FlatOpenHyp.spiderHyp m n) rfl rfl _).trans
      (FlatOpenHyp.toOpen_spiderHyp sig m n))
  exact h1.trans (by
    rw [OpenHypergraphPROP.elim_map_ofCospan, CospanFinSetPROP.elim_map_spiderCospan])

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

/-- Every `HypExpr.eval` is well-formed and denotes the same morphism via
`OpenHypergraphPROP.elim F (sig.toInterp env)`. -/
theorem eval_valid_and_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    ∀ {m n : ℕ} (e : HypExpr sig m n),
      ∃ (hm : e.eval.inArity = m) (hn : e.eval.outArity = n) (h : e.eval.Valid sig),
        e.denote F env =
          (OpenHypergraphPROP.elim F (sig.toInterp env)).map
            (OpenHypergraph.mk (e.eval.toRawAt hm hn h))
  | _, _, .id n => by
    dsimp only [denote, eval]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_idHyp sig n, ?_⟩
    let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
    exact (Φ.map_id n).symm.trans (congrArg Φ.map
      ((FlatOpenHyp.toOpen_idHyp sig n).symm.trans
        (FlatOpenHyp.mk_toRawAt_eq (FlatOpenHyp.idHyp n) rfl rfl _).symm))
  | m, n, .comp f g => by
    dsimp only [denote, eval]
    obtain ⟨hmf, hnf, hf, hdf⟩ := eval_valid_and_denote F env f
    obtain ⟨hmg, hng, hg, hdg⟩ := eval_valid_and_denote F env g
    have hmid : f.eval.outArity = g.eval.inArity := hnf.trans hmg.symm
    obtain ⟨hcomp, htoOpen⟩ := FlatOpenHyp.valid_and_toOpen_compHyp hf hg hmid
    have hmc : (FlatOpenHyp.compHyp f.eval g.eval).inArity = m := hmf
    have hnc : (FlatOpenHyp.compHyp f.eval g.eval).outArity = n := hng
    refine ⟨hmc, hnc, hcomp, ?_⟩
    let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
    have hmapComp : Φ.map ((FlatOpenHyp.compHyp f.eval g.eval).toOpen hcomp) =
        P.comp (Φ.map (homCast (Hom := (OpenHypergraphPROP sig.toPROPSig).Hom) rfl hmid
          (f.eval.toOpen hf))) (Φ.map (g.eval.toOpen hg)) :=
      (congrArg Φ.map htoOpen).trans (Φ.map_comp _ _)
    rw [FlatOpenHyp.mk_toRawAt_eq, PROPFunctor.map_homCast, hmapComp,
      PROPFunctor.map_homCast, hdf, hdg,
      FlatOpenHyp.mk_toRawAt_eq, FlatOpenHyp.mk_toRawAt_eq,
      PROPFunctor.map_homCast, PROPFunctor.map_homCast]
    exact homCast_comp_eq hmf hnf hmg hng _ _
  | _, _, .tensor (m₁ := m₁) (n₁ := n₁) (m₂ := m₂) (n₂ := n₂) f g => by
    dsimp only [denote, eval]
    obtain ⟨hmf, hnf, hf, hdf⟩ := eval_valid_and_denote F env f
    obtain ⟨hmg, hng, hg, hdg⟩ := eval_valid_and_denote F env g
    have hmt : (FlatOpenHyp.tensorHyp f.eval g.eval).inArity = m₁ + m₂ :=
      congrArg₂ (· + ·) hmf hmg
    have hnt : (FlatOpenHyp.tensorHyp f.eval g.eval).outArity = n₁ + n₂ :=
      congrArg₂ (· + ·) hnf hng
    refine ⟨hmt, hnt, FlatOpenHyp.valid_tensorHyp hf hg, ?_⟩
    let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
    have hmapTensor :
        Φ.map ((FlatOpenHyp.tensorHyp f.eval g.eval).toOpen (FlatOpenHyp.valid_tensorHyp hf hg)) =
          P.tensor (Φ.map (f.eval.toOpen hf)) (Φ.map (g.eval.toOpen hg)) :=
      (congrArg Φ.map (FlatOpenHyp.toOpen_tensorHyp hf hg)).trans (Φ.map_tensor _ _)
    rw [FlatOpenHyp.mk_toRawAt_eq, PROPFunctor.map_homCast, hmapTensor, hdf, hdg,
      FlatOpenHyp.mk_toRawAt_eq, FlatOpenHyp.mk_toRawAt_eq,
      PROPFunctor.map_homCast, PROPFunctor.map_homCast]
    exact homCast_tensor_eq hmf hnf hmg hng _ _
  | _, _, .braid m n => by
    dsimp only [denote, eval]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_braidHyp sig m n, ?_⟩
    let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
    exact (Φ.map_braid m n).symm.trans (congrArg Φ.map
      ((FlatOpenHyp.toOpen_braidHyp sig m n).symm.trans
        (FlatOpenHyp.mk_toRawAt_eq (FlatOpenHyp.braidHyp m n) rfl rfl _).symm))
  | _, _, .cast hm hn f => by
    subst hm; subst hn
    exact eval_valid_and_denote F env f
  | _, _, .μ => by
    dsimp only [denote, eval, FlatOpenHyp.frobMulHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 2 1, ?_⟩
    exact (SpecialCommFrobInPROP.spider_two_one F).symm.trans (elim_map_spiderHyp F env 2 1).symm
  | _, _, .η => by
    dsimp only [denote, eval, FlatOpenHyp.frobUnitHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 0 1, ?_⟩
    refine Eq.trans ?_ (elim_map_spiderHyp F env 0 1).symm
    unfold SpecialCommFrobInPROP.spider
    rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]; rfl
  | _, _, .δ => by
    dsimp only [denote, eval, FlatOpenHyp.frobComulHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 1 2, ?_⟩
    exact (SpecialCommFrobInPROP.spider_one_two F).symm.trans (elim_map_spiderHyp F env 1 2).symm
  | _, _, .ε => by
    dsimp only [denote, eval, FlatOpenHyp.frobCounitHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 1 0, ?_⟩
    refine Eq.trans ?_ (elim_map_spiderHyp F env 1 0).symm
    unfold SpecialCommFrobInPROP.spider
    rw [CommMonInPROP.mergeN_one, P.id_comp]; rfl
  | _, _, .cup => by
    dsimp only [denote, eval, FlatOpenHyp.cupHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 0 2, ?_⟩
    refine Eq.trans ?_ (elim_map_spiderHyp F env 0 2).symm
    unfold SpecialCommFrobInPROP.spider SpecialCommFrobInPROP.toSelfDualPROP
    rw [CommMonInPROP.mergeN_zero, SpecialCommFrobInPROP.splitN_two]; rfl
  | _, _, .cap => by
    dsimp only [denote, eval, FlatOpenHyp.capHyp]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig 2 0, ?_⟩
    refine Eq.trans ?_ (elim_map_spiderHyp F env 2 0).symm
    unfold SpecialCommFrobInPROP.spider SpecialCommFrobInPROP.toSelfDualPROP
    rw [CommMonInPROP.mergeN_two, SpecialCommFrobInPROP.splitN_zero]; rfl
  | _, _, .spider m n => by
    dsimp only [denote, eval]
    refine ⟨rfl, rfl, FlatOpenHyp.valid_spiderHyp sig m n, ?_⟩
    exact (elim_map_spiderHyp F env m n).symm
  | _, _, .gen idx => by
    dsimp only [denote, eval]
    refine ⟨FlatOpenHyp.genHyp_inArity sig idx, FlatOpenHyp.genHyp_outArity sig idx,
      FlatOpenHyp.valid_genHyp sig idx, ?_⟩
    rw [FlatOpenHyp.mk_toRawAt_eq, FlatOpenHyp.toOpen_genHyp,
      OpenHypergraphPROP.elim_map_ofGen, FlatSig.toInterp_genOf]

/-- **Hypergraph Isomorphism Soundness** (zero `native_decide`): if `checkIso e₁.eval e₂.eval w`
reduces to `true` in the kernel, then `e₁.denote F env = e₂.denote F env`. -/
theorem sound_iso {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} (e₁ e₂ : HypExpr sig m n) (w : FlatIsoWitness)
    (hiso : checkIso e₁.eval e₂.eval w = true) :
    e₁.denote F env = e₂.denote F env := by
  obtain ⟨hm₁, hn₁, h₁, hd₁⟩ := eval_valid_and_denote F env e₁
  obtain ⟨hm₂, hn₂, h₂, hd₂⟩ := eval_valid_and_denote F env e₂
  rw [hd₁, hd₂, FlatOpenHyp.mk_toRawAt_eq, FlatOpenHyp.mk_toRawAt_eq,
    PROPFunctor.map_homCast, PROPFunctor.map_homCast]
  have heq := toOpen_eq_of_checkIso hiso h₁ h₂
  calc homCast hm₁ hn₁ ((OpenHypergraphPROP.elim F (sig.toInterp env)).map (e₁.eval.toOpen h₁))
      = homCast hm₂ hn₂ (homCast (checkIso_inArity hiso) (checkIso_outArity hiso)
          ((OpenHypergraphPROP.elim F (sig.toInterp env)).map (e₁.eval.toOpen h₁))) := by
        rw [homCast_trans]
    _ = homCast hm₂ hn₂ ((OpenHypergraphPROP.elim F (sig.toInterp env)).map
          (homCast (checkIso_inArity hiso) (checkIso_outArity hiso) (e₁.eval.toOpen h₁))) := by
        rw [PROPFunctor.map_homCast]
    _ = homCast hm₂ hn₂ ((OpenHypergraphPROP.elim F (sig.toInterp env)).map (e₂.eval.toOpen h₂)) :=
        by rw [heq]

/-- Inductive witness that every reified rule in a list holds in `(P, F, env)`. -/
inductive RulesHold {P : PROP.{u}} (F : SpecialCommFrobInPROP P) {sig : FlatSig}
    (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    List (ReifiedRule sig) → Prop
  | nil : RulesHold F env []
  | cons {r : ReifiedRule sig} {rs : List (ReifiedRule sig)}
      (h : r.lhs.denote F env = r.rhs.denote F env) (rest : RulesHold F env rs) :
      RulesHold F env (r :: rs)

theorem RulesHold.forall_mem {P : PROP.{u}} {F : SpecialCommFrobInPROP P} {sig : FlatSig}
    {env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2}
    {rules : List (ReifiedRule sig)} (h : RulesHold F env rules) :
    ∀ r ∈ rules, r.lhs.denote F env = r.rhs.denote F env := by
  induction h with
  | nil => intro _ hr; cases hr
  | cons hr _ ih =>
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact hr
    · exact ih r' hmem

private theorem elim_map_rule_eq {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {A B : FlatOpenHyp}
    (hmA : A.inArity = m) (hnA : A.outArity = n) (hA : A.Valid sig)
    (hmB : B.inArity = m) (hnB : B.outArity = n) (hB : B.Valid sig)
    (hIn : B.inArity = A.inArity) (hOut : B.outArity = A.outArity)
    (heq : (OpenHypergraphPROP.elim F (sig.toInterp env)).map
        (OpenHypergraph.mk (A.toRawAt hmA hnA hA)) =
      (OpenHypergraphPROP.elim F (sig.toInterp env)).map
        (OpenHypergraph.mk (B.toRawAt hmB hnB hB))) :
    (OpenHypergraphPROP.elim F (sig.toInterp env)).map (OpenHypergraph.mk (A.toRaw hA)) =
    (OpenHypergraphPROP.elim F (sig.toInterp env)).map
      (OpenHypergraph.mk (B.toRawAt hIn hOut hB)) := by
  let Φ := OpenHypergraphPROP.elim F (sig.toInterp env)
  have hA' : Φ.map (OpenHypergraph.mk (A.toRawAt hmA hnA hA)) =
      homCast hmA hnA (Φ.map (A.toOpen hA)) := by
    rw [FlatOpenHyp.mk_toRawAt_eq, PROPFunctor.map_homCast]
  have hB' : Φ.map (OpenHypergraph.mk (B.toRawAt hmB hnB hB)) =
      homCast hmB hnB (Φ.map (B.toOpen hB)) := by
    rw [FlatOpenHyp.mk_toRawAt_eq, PROPFunctor.map_homCast]
  have hR' : Φ.map (OpenHypergraph.mk (B.toRawAt hIn hOut hB)) =
      homCast hIn hOut (Φ.map (B.toOpen hB)) := by
    rw [FlatOpenHyp.mk_toRawAt_eq, PROPFunctor.map_homCast]
  rw [hA', hB'] at heq
  have h1 := congrArg (homCast hmA.symm hnA.symm) heq
  simp only [homCast_trans, homCast_rfl] at h1
  exact h1.trans hR'.symm

/-- **DPOI Chain Soundness** (zero `native_decide`): if every rule in `rules` holds in
`(P, F, env)` and `checkDPOIChain` reduces to `true` in the kernel, then
`e₁.denote F env = e₂.denote F env`. -/
theorem sound_dpoiChain {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} (rules : List (ReifiedRule sig))
    (hrules : ∀ r ∈ rules, r.lhs.denote F env = r.rhs.denote F env)
    (e₁ e₂ : HypExpr sig m n) (steps : List FlatDPOIStepWitness)
    (hchk : checkDPOIChain sig (rules.map fun r => (r.lhs.eval, r.rhs.eval))
      e₁.eval e₂.eval steps = true) :
    e₁.denote F env = e₂.denote F env := by
  obtain ⟨hm₁, hn₁, h₁, hd₁⟩ := eval_valid_and_denote F env e₁
  obtain ⟨hm₂, hn₂, h₂, hd₂⟩ := eval_valid_and_denote F env e₂
  let ruleHyps := rules.map fun r => (r.lhs.eval, r.rhs.eval)
  have hvalidRules : ∀ p ∈ ruleHyps,
      p.1.Valid sig ∧ p.2.Valid sig ∧ p.1.inArity = p.2.inArity ∧ p.1.outArity = p.2.outArity := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hmL, hnL, hL, _⟩ := eval_valid_and_denote F env r.lhs
    obtain ⟨hmR, hnR, hR, _⟩ := eval_valid_and_denote F env r.rhs
    exact ⟨hL, hR, hmL.trans hmR.symm, hnL.trans hnR.symm⟩
  have hstar := dpoiStar_of_checkDPOIChain hvalidRules steps hm₁ hn₁ h₁ hm₂ hn₂ h₂ hchk
  have hsoundRules : ∀ r ∈ flatRuleSet ruleHyps hvalidRules,
      (OpenHypergraphPROP.elim F (sig.toInterp env)).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F (sig.toInterp env)).map (OpenHypergraph.mk r.rhs) := by
    rintro r ⟨i, rev, hr⟩
    have hi : i.val < rules.length := by simpa [ruleHyps] using i.isLt
    set rr := rules[i.val]
    have hrrHold : rr.lhs.denote F env = rr.rhs.denote F env :=
      hrules rr (List.getElem_mem _)
    obtain ⟨hmL, hnL, hL, hdL⟩ := eval_valid_and_denote F env rr.lhs
    obtain ⟨hmR, hnR, hR, hdR⟩ := eval_valid_and_denote F env rr.rhs
    have hrawEq : (OpenHypergraphPROP.elim F (sig.toInterp env)).map
        (OpenHypergraph.mk (rr.lhs.eval.toRawAt hmL hnL hL)) =
        (OpenHypergraphPROP.elim F (sig.toInterp env)).map
        (OpenHypergraph.mk (rr.rhs.eval.toRawAt hmR hnR hR)) := by
      rw [← hdL, ← hdR]; exact hrrHold
    have hpElem : ruleHyps[i.val] = (rr.lhs.eval, rr.rhs.eval) := by
      simp [ruleHyps, rr]
    have hpair : ∀ (p : FlatOpenHyp × FlatOpenHyp), p = (rr.lhs.eval, rr.rhs.eval) →
        ∀ (h1 : p.1.Valid sig) (h2 : p.2.Valid sig)
          (hIn : p.1.inArity = p.2.inArity) (hOut : p.1.outArity = p.2.outArity),
        (OpenHypergraphPROP.elim F (sig.toInterp env)).map (OpenHypergraph.mk (p.1.toRaw h1)) =
          (OpenHypergraphPROP.elim F (sig.toInterp env)).map
            (OpenHypergraph.mk (p.2.toRawAt hIn.symm hOut.symm h2)) ∧
        (OpenHypergraphPROP.elim F (sig.toInterp env)).map (OpenHypergraph.mk (p.2.toRaw h2)) =
          (OpenHypergraphPROP.elim F (sig.toInterp env)).map
            (OpenHypergraph.mk (p.1.toRawAt hIn hOut h1)) := by
      rintro _ rfl h1 h2 hIn hOut
      exact ⟨elim_map_rule_eq F env hmL hnL h1 hmR hnR h2 hIn.symm hOut.symm hrawEq,
             elim_map_rule_eq F env hmR hnR h2 hmL hnL h1 hIn hOut hrawEq.symm⟩
    let hp := hvalidRules ruleHyps[i.val] (List.getElem_mem _)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
    · simp only [↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
  rw [hd₁, hd₂]
  exact DPORewriting.dpoiStar_sound F (sig.toInterp env) _ hsoundRules hstar

/-! ### Reification Proof Combinators -/

theorem sound_iso_of_eq {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} (e₁ e₂ : HypExpr sig m n)
    (h₁ : lhs = e₁.denote F env) (h₂ : rhs = e₂.denote F env)
    (w : FlatIsoWitness) (hiso : checkIso e₁.eval e₂.eval w = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_iso F env e₁ e₂ w hiso

theorem sound_dpoiChain_of_eq {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} (rules : List (ReifiedRule sig))
    (hrules : RulesHold F env rules) (e₁ e₂ : HypExpr sig m n)
    (h₁ : lhs = e₁.denote F env) (h₂ : rhs = e₂.denote F env)
    (steps : List FlatDPOIStepWitness)
    (hchk : checkDPOIChain sig (rules.map fun r => (r.lhs.eval, r.rhs.eval))
      e₁.eval e₂.eval steps = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_dpoiChain F env rules hrules.forall_mem e₁ e₂ steps hchk

theorem rule_eq_of_reify {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m n : ℕ} {lhs rhs : P.Hom m n} {el er : HypExpr sig m n}
    (hl : lhs = el.denote F env) (hr : rhs = er.denote F env) (h : lhs = rhs) :
    el.denote F env = er.denote F env := by
  rw [← hl, ← hr]; exact h

theorem comp_congr {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m k n : ℕ} {f : P.Hom m k} {g : P.Hom k n}
    {ef : HypExpr sig m k} {eg : HypExpr sig k n}
    (hf : f = ef.denote F env) (hg : g = eg.denote F env) :
    P.comp f g = (HypExpr.comp ef eg).denote F env := by
  rw [hf, hg]; rfl

theorem tensor_congr {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m₁ n₁ m₂ n₂ : ℕ} {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : HypExpr sig m₁ n₁} {eg : HypExpr sig m₂ n₂}
    (hf : f = ef.denote F env) (hg : g = eg.denote F env) :
    P.tensor f g = (HypExpr.tensor ef eg).denote F env := by
  rw [hf, hg]; rfl

theorem cast_congr {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : HypExpr sig m₁ n₁} (hf : f = ef.denote F env) :
    homCast hm hn f = (HypExpr.cast hm hn ef).denote F env := by
  rw [hf]; rfl

theorem bone_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) :
    F.bone = (HypExpr.spider (sig := sig) 0 0).denote F env := rfl

theorem mergeN_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (m : ℕ) :
    CommMonInPROP.mergeN F.toCommMonInPROP m = (HypExpr.spider (sig := sig) m 1).denote F env := by
  change CommMonInPROP.mergeN F.toCommMonInPROP m = F.spider m 1
  unfold SpecialCommFrobInPROP.spider
  rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]

theorem splitN_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2) (n : ℕ) :
    SpecialCommFrobInPROP.splitN F.toCommComonInPROP n =
      (HypExpr.spider (sig := sig) 1 n).denote F env := by
  change SpecialCommFrobInPROP.splitN F.toCommComonInPROP n = F.spider 1 n
  unfold SpecialCommFrobInPROP.spider
  rw [CommMonInPROP.mergeN_one, P.id_comp]

section ObjBridge

open CategoryTheory MonoidalCategory BraidedCategory

theorem eqToHom_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {X Y : P.Obj} (h : X = Y) :
    (eqToHom h : P.Hom X.val Y.val) =
      (HypExpr.cast (sig := sig) (congrArg PROP.Obj.val h).symm rfl
        (HypExpr.id Y.val)).denote F env := by
  subst h; rfl

theorem associator_hom_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X Y Z : P.Obj) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      (HypExpr.cast (sig := sig) (Nat.add_assoc X.val Y.val Z.val).symm rfl
        (HypExpr.id (X.val + (Y.val + Z.val)))).denote F env := by
  rw [PROP.associator_eqToIso]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val))

theorem associator_inv_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X Y Z : P.Obj) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      (HypExpr.cast (sig := sig) (Nat.add_assoc X.val Y.val Z.val) rfl
        (HypExpr.id (X.val + Y.val + Z.val))).denote F env := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm

theorem leftUnitor_hom_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      (HypExpr.cast (sig := sig) (Nat.zero_add X.val).symm rfl
        (HypExpr.id X.val)).denote F env := by
  rw [PROP.leftUnitor_eqToIso]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.zero_add X.val))

theorem leftUnitor_inv_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      (HypExpr.cast (sig := sig) (Nat.zero_add X.val) rfl
        (HypExpr.id (0 + X.val))).denote F env := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.zero_add X.val)).symm

theorem rightUnitor_hom_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      (HypExpr.cast (sig := sig) (Nat.add_zero X.val).symm rfl
        (HypExpr.id X.val)).denote F env := by
  rw [PROP.rightUnitor_eqToIso]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.add_zero X.val))

theorem rightUnitor_inv_eq_denote {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      (HypExpr.cast (sig := sig) (Nat.add_zero X.val) rfl
        (HypExpr.id (X.val + 0))).denote F env := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote F env (PROP.obj_ext P (Nat.add_zero X.val)).symm

theorem whiskerLeft_congr {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    (X : P.Obj) {Y Z : P.Obj} {f : Y ⟶ Z} {ef : HypExpr sig Y.val Z.val}
    (hf : (f : P.Hom Y.val Z.val) = ef.denote F env) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) =
      (HypExpr.tensor (HypExpr.id X.val) ef).denote F env := by
  change P.tensor (P.id X.val) f = P.tensor (P.id X.val) (ef.denote F env)
  rw [hf]

theorem whiskerRight_congr {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {sig : FlatSig} (env : ∀ i : Fin sig.length, P.Hom (sig.get i).1 (sig.get i).2)
    {X Y : P.Obj} {f : X ⟶ Y} (Z : P.Obj) {ef : HypExpr sig X.val Y.val}
    (hf : (f : P.Hom X.val Y.val) = ef.denote F env) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) =
      (HypExpr.tensor ef (HypExpr.id Z.val)).denote F env := by
  change P.tensor f (P.id Z.val) = P.tensor (ef.denote F env) (P.id Z.val)
  rw [hf]

end ObjBridge

end HypExpr

end CoherenceTheorems
