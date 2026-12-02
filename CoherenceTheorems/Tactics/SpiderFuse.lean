/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public import CoherenceTheorems.Coherence.DecoratedCospan
public import CoherenceTheorems.Coherence.CospanFinSet

/-!
# Reflective `spider_fuse` Tactic for (Phase-Labeled) Special Commutative Frobenius Algebras

Provides a verified reflective decision procedure `spider_fuse` for spider-fusion, Frobenius,
bialgebra-free bone-preserving, and phase-spider equalities in any `PROP` equipped with either a
`PhaseFrobInPROP G P` or an unphased `SpecialCommFrobInPROP P`.

## Architecture (Zero `native_decide`, Standard Axioms Only)
1. `SpiderExpr G m n`: reified syntax tree (`id`, `comp`, `tensor`, `braid`, `cast`, `merge`,
   `unit`, `split`, `counit`, `phase g`, `spider g m n`).
2. `RawCospan G m n`: computable decorated finite cospan `(apex, left, right, label)` composed by
   iterative one-edge pushout contraction (`RawCospan.comp`), with no `Quotient` or `Fintype` in
   the computable evaluation path.
3. `SpiderExpr.eval`: computable normalizer `SpiderExpr G m n → RawCospan G m n`, proved equal to
   `(DecoratedCospanPROP.elim F).map` via `SpiderExpr.denote_eq_elim`.
4. `SpiderExpr.sound`: concrete `[DecidableEq G]` soundness theorem closed purely by kernel `rfl`
   on `RawCospan.checkEq`.
5. `SpiderExpr.sound_symbolic`: symbolic `[AddCommMonoid G]` soundness theorem where topology is
   verified by kernel `rfl` on `RawCospan.checkTopoEq` and phase equations on each connected
   component are discharged by commutative-monoid normalization.
6. `spider_fuse`: thin `MetaM` reifier and tactic front-end, plus self-contained verification
   examples at the end of this file.
-/

@[expose] public section

namespace CoherenceTheorems

universe u

/-! ### Computable Decorated Cospans and One-Edge Pushout Contraction -/

/-- A concrete finite `G`-decorated cospan `Fin m → Fin apex ← Fin n` with vertex labels
`Fin apex → G`. -/
structure RawCospan (G : Type) (m n : ℕ) where
  apex : ℕ
  left : Fin m → Fin apex
  right : Fin n → Fin apex
  label : Fin apex → G

namespace RawCospan

/-- Interpret a `RawCospan G m n` as a morphism in `DecoratedCospanPROP G`. -/
def toDecoratedCospan {G : Type} [AddCommMonoid G] {m n : ℕ} (c : RawCospan G m n) :
    (DecoratedCospanPROP G).Hom m n :=
  DecoratedCospanPROP.ofRaw c.left c.right c.label

/-- Codomain cardinality after contracting `(u, v)` in `Fin a`. -/
def contractOneCod : {a : ℕ} → Fin a → Fin a → ℕ
  | 0, u, _ => u.elim0
  | a' + 1, u, v => if u.val = v.val then a' + 1 else a'

/-- Single-edge contraction map `Fin (a' + 1) → Fin a'` identifying `hi` with `lo`. -/
def contractOneStep (a' : ℕ) (lo hi : Fin (a' + 1)) (hlo : lo.val < a')
    (x : Fin (a' + 1)) : Fin a' :=
  if _ : x.val < hi.val then ⟨x.val, by omega⟩
  else if x.val = hi.val then ⟨lo.val, hlo⟩
  else ⟨x.val - 1, by omega⟩

/-- Purely topological single-edge contraction on `Fin a` (independent of `G` so kernel reduction
of apex sizes and legs never touches symbolic `G` expressions). -/
def contractOneFn : {a : ℕ} → (u v : Fin a) → Fin a → Fin (contractOneCod u v)
  | 0, u, _ => u.elim0
  | a' + 1, u, v =>
    if hlt : u.val < v.val then
      have hne : u.val ≠ v.val := Nat.ne_of_lt hlt
      have hlo : u.val < a' := by omega
      fun x => Fin.cast (by simp only [contractOneCod, hne, ↓reduceIte])
        (contractOneStep a' u v hlo x)
    else if hgt : v.val < u.val then
      have hne : u.val ≠ v.val := Nat.ne_of_gt hgt
      have hlo : v.val < a' := by omega
      fun x => Fin.cast (by simp only [contractOneCod, hne, ↓reduceIte])
        (contractOneStep a' v u hlo x)
    else
      have heq : u.val = v.val := by omega
      fun x => Fin.cast (by simp only [contractOneCod, heq, ↓reduceIte]) x

/-- Phase-summing step corresponding to `contractOneFn u v`. -/
def contractOneLbl {G : Type} [AddCommMonoid G] :
    {a : ℕ} → (u v : Fin a) → (Fin a → G) → Fin (contractOneCod u v) → G
  | 0, u, _, _ => u.elim0
  | a' + 1, u, v, φ =>
    if hlt : u.val < v.val then
      have hne : u.val ≠ v.val := Nat.ne_of_lt hlt
      fun z =>
        if z.val = u.val then φ u + φ v
        else if _ : z.val < v.val then φ ⟨z.val, by omega⟩
        else
          have hzlt : z.val < a' := by
            have := z.isLt
            simp only [contractOneCod, hne, ↓reduceIte] at this
            exact this
          φ ⟨z.val + 1, by omega⟩
    else if hgt : v.val < u.val then
      have hne : u.val ≠ v.val := Nat.ne_of_gt hgt
      fun z =>
        if z.val = v.val then φ v + φ u
        else if _ : z.val < u.val then φ ⟨z.val, by omega⟩
        else
          have hzlt : z.val < a' := by
            have := z.isLt
            simp only [contractOneCod, hne, ↓reduceIte] at this
            exact this
          φ ⟨z.val + 1, by omega⟩
    else
      have heq : u.val = v.val := by omega
      fun z => φ (Fin.cast (by simp only [contractOneCod, heq, ↓reduceIte]) z)

/-- Universal property predicate for a coequalizer `q : Fin a → Fin r` of `k` edge pairs
`u, v : Fin k → Fin a`. -/
structure IsCoequalizer {k a r : ℕ} (u v : Fin k → Fin a) (q : Fin a → Fin r) : Prop where
  comm : ∀ j : Fin k, q (u j) = q (v j)
  universal : ∀ {s : ℕ} (h : Fin a → Fin s), (∀ j : Fin k, h (u j) = h (v j)) →
    ∃! h' : Fin r → Fin s, ∀ x : Fin a, h' (q x) = h x

theorem contractOne_spec {G : Type} [AddCommMonoid G] {a : ℕ} (u v : Fin a) (φ : Fin a → G) :
    contractOneFn u v u = contractOneFn u v v ∧
    (∀ {s : ℕ} (h : Fin a → Fin s), h u = h v →
      ∃! h' : Fin (contractOneCod u v) → Fin s,
        ∀ x : Fin a, h' (contractOneFn u v x) = h x) ∧
    contractOneLbl u v φ = fiberSum (contractOneFn u v) φ := by
  cases a with
  | zero => exact u.elim0
  | succ a' =>
    by_cases huv : u.val = v.val
    · have heq : u = v := Fin.ext huv
      subst heq
      have hcod : contractOneCod u u = a' + 1 := by simp only [contractOneCod, ↓reduceIte]
      have hfn_val : ∀ x : Fin (a' + 1), (contractOneFn u u x).val = x.val := by
        intro x; simp only [contractOneFn, Nat.lt_irrefl, ↓reduceDIte, Fin.val_cast]
      refine ⟨rfl, ?_, ?_⟩
      · intro s h _
        refine ⟨fun z => h (Fin.cast hcod z), ?_, ?_⟩
        · intro x
          exact congrArg h (Fin.ext (hfn_val x))
        · intro h' hh'
          funext z
          have hz : contractOneFn u u (Fin.cast hcod z) = z := Fin.ext (hfn_val (Fin.cast hcod z))
          exact (congrArg h' hz.symm).trans (hh' (Fin.cast hcod z))
      · funext z
        simp only [contractOneLbl, Nat.lt_irrefl, ↓reduceDIte]
        have hfs : fiberSum (contractOneFn u u) φ z = φ (Fin.cast hcod z) := by
          dsimp only [fiberSum]
          rw [Finset.sum_eq_single (Fin.cast hcod z)]
          · intro x hx hne
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exfalso; apply hne; apply Fin.ext
            have := congrArg Fin.val hx
            rw [hfn_val] at this
            exact this
          · intro hmem
            exfalso; apply hmem
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact Fin.ext (hfn_val (Fin.cast hcod z))
        exact hfs.symm
    · set lo : Fin (a' + 1) := if u.val < v.val then u else v
      set hi : Fin (a' + 1) := if u.val < v.val then v else u
      have hlt : lo.val < hi.val := by
        dsimp only [lo, hi]
        split_ifs with hlt'
        · exact hlt'
        · omega
      have hlo : lo.val < a' := by omega
      set q : Fin (a' + 1) → Fin a' := contractOneStep a' lo hi hlo
      have hcod : contractOneCod u v = a' := by simp only [contractOneCod, huv, ↓reduceIte]
      have hfn_val : ∀ x : Fin (a' + 1), (contractOneFn u v x).val = (q x).val := by
        intro x
        by_cases hlt' : u.val < v.val
        · have h1 : lo = u := by simp [lo, hlt']
          have h2 : hi = v := by simp [hi, hlt']
          simp only [contractOneFn, hlt', ↓reduceDIte, Fin.val_cast, q, h1, h2]
        · have hgt' : v.val < u.val := by omega
          have h1 : lo = v := by simp [lo, hlt']
          have h2 : hi = u := by simp [hi, hlt']
          simp only [contractOneFn, hlt', hgt', ↓reduceDIte, Fin.val_cast, q, h1, h2]
      have hfn_cast : ∀ x : Fin (a' + 1), Fin.cast hcod (contractOneFn u v x) = q x :=
        fun x => Fin.ext (hfn_val x)
      have hq_lo : q lo = ⟨lo.val, hlo⟩ := by
        dsimp only [q, contractOneStep]; simp only [hlt, ↓reduceDIte]
      have hq_hi : q hi = ⟨lo.val, hlo⟩ := by
        dsimp only [q, contractOneStep]; simp only [Nat.lt_irrefl, ↓reduceDIte, ↓reduceIte]
      have hquv : q u = q v := by
        by_cases hlt' : u.val < v.val
        · have h1 : lo = u := by simp [lo, hlt']
          have h2 : hi = v := by simp [hi, hlt']
          rw [← h1, ← h2, hq_lo, hq_hi]
        · have h1 : lo = v := by simp [lo, hlt']
          have h2 : hi = u := by simp [hi, hlt']
          rw [← h1, ← h2, hq_lo, hq_hi]
      refine ⟨Fin.ext (by rw [hfn_val, hfn_val, hquv]), ?_, ?_⟩
      · intro s h huv_h
        have hlo_hi : h lo = h hi := by
          dsimp only [lo, hi]
          split_ifs
          · exact huv_h
          · exact huv_h.symm
        let h' : Fin a' → Fin s := fun z =>
          if hz : z.val < hi.val then h ⟨z.val, by omega⟩
          else h ⟨z.val + 1, by omega⟩
        refine ⟨fun z => h' (Fin.cast hcod z), ?_, ?_⟩
        · intro x
          dsimp only
          rw [hfn_cast]
          dsimp only [q, contractOneStep]
          split_ifs with hx1 hx2
          · dsimp only [h']
            simp only [hx1, ↓reduceDIte]
          · dsimp only [h']
            simp only [hlt, ↓reduceDIte]
            exact hlo_hi.trans (congrArg h (Fin.ext hx2.symm))
          · dsimp only [h']
            have hge : ¬ (x.val - 1 < hi.val) := by omega
            simp only [hge, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp only; omega
        · intro h'' hh''
          funext z
          set z' : Fin a' := Fin.cast hcod z
          have hz'val : z'.val = z.val := rfl
          by_cases hz : z'.val < hi.val
          · have hqz : contractOneFn u v ⟨z'.val, by omega⟩ = z := by
              apply Fin.ext; rw [hfn_val]; dsimp only [q, contractOneStep]
              simp only [hz, ↓reduceDIte]; rfl
            have := hh'' ⟨z'.val, by omega⟩
            rw [hqz] at this
            dsimp only [h']; simp only [hz, ↓reduceDIte]; exact this
          · have hqz : contractOneFn u v ⟨z'.val + 1, by omega⟩ = z := by
              apply Fin.ext; rw [hfn_val]; dsimp only [q, contractOneStep]
              have h1 : ¬ (z'.val + 1 < hi.val) := by omega
              have h2 : ¬ (z'.val + 1 = hi.val) := by omega
              simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
              omega
            have := hh'' ⟨z'.val + 1, by omega⟩
            rw [hqz] at this
            dsimp only [h']; simp only [hz, ↓reduceDIte]; exact this
      · funext z
        set z' : Fin a' := Fin.cast hcod z
        have hz'val : z'.val = z.val := rfl
        have hfilt : Finset.univ.filter (fun x : Fin (a' + 1) => contractOneFn u v x = z) =
            Finset.univ.filter (fun x : Fin (a' + 1) => q x = z') := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hx; rw [← hfn_cast, hx]
          · intro hx; apply Fin.ext; rw [hfn_val, hx]; rfl
        dsimp only [fiberSum]
        rw [hfilt]
        have hlbl_eq : contractOneLbl u v φ z =
            if z.val = lo.val then φ lo + φ hi
            else if _ : z.val < hi.val then φ ⟨z.val, by omega⟩
            else φ ⟨z.val + 1, by omega⟩ := by
          by_cases hlt' : u.val < v.val
          · have h1 : lo = u := by simp [lo, hlt']
            have h2 : hi = v := by simp [hi, hlt']
            simp only [contractOneLbl, hlt', ↓reduceDIte, h1, h2]
          · have hgt' : v.val < u.val := by omega
            have h1 : lo = v := by simp [lo, hlt']
            have h2 : hi = u := by simp [hi, hlt']
            simp only [contractOneLbl, hlt', hgt', ↓reduceDIte, h1, h2]
        rw [hlbl_eq]
        by_cases hzlo : z.val = lo.val
        · simp only [hzlo, ↓reduceIte]
          have hpair : Finset.univ.filter (fun x : Fin (a' + 1) => q x = z') = {lo, hi} := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hqx
              dsimp only [q, contractOneStep] at hqx
              split_ifs at hqx with hx1 hx2
              · left; apply Fin.ext
                have := congrArg Fin.val hqx; dsimp only at this; omega
              · right; exact Fin.ext hx2
              · exfalso
                have := congrArg Fin.val hqx; dsimp only at this; omega
            · rintro (rfl | rfl)
              · rw [hq_lo]; apply Fin.ext; exact hzlo.symm
              · rw [hq_hi]; apply Fin.ext; exact hzlo.symm
          rw [hpair, Finset.sum_pair (fun h => Nat.ne_of_lt hlt (congrArg Fin.val h))]
        · simp only [hzlo, ↓reduceIte]
          by_cases hzhi : z.val < hi.val
          · simp only [hzhi, ↓reduceDIte]
            have hsing : Finset.univ.filter (fun x : Fin (a' + 1) => q x = z') =
                {⟨z.val, by omega⟩} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hqx
                dsimp only [q, contractOneStep] at hqx
                split_ifs at hqx with hx1 hx2
                · apply Fin.ext; exact (congrArg Fin.val hqx).trans hz'val
                · exfalso; have := congrArg Fin.val hqx; dsimp only at this; omega
                · exfalso; have := congrArg Fin.val hqx; dsimp only at this; omega
              · rintro rfl
                dsimp only [q, contractOneStep]; simp only [hzhi, ↓reduceDIte]; rfl
            rw [hsing, Finset.sum_singleton]
          · simp only [hzhi, ↓reduceDIte]
            have hsing : Finset.univ.filter (fun x : Fin (a' + 1) => q x = z') =
                {⟨z.val + 1, by omega⟩} := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · intro hqx
                dsimp only [q, contractOneStep] at hqx
                split_ifs at hqx with hx1 hx2
                · exfalso; have := congrArg Fin.val hqx; dsimp only at this; omega
                · exfalso; have := congrArg Fin.val hqx; dsimp only at this; omega
                · apply Fin.ext
                  have := congrArg Fin.val hqx
                  dsimp only at this
                  change x.val = z.val + 1
                  omega
              · rintro rfl
                dsimp only [q, contractOneStep]
                have h1 : ¬ (z.val + 1 < hi.val) := by omega
                have h2 : ¬ (z.val + 1 = hi.val) := by omega
                simp only [h1, h2, ↓reduceDIte, ↓reduceIte]
                apply Fin.ext; dsimp only; omega
            rw [hsing, Finset.sum_singleton]

/-- Purely topological iterative contraction of `k` edge pairs `(u j, v j)` on `Fin a`. -/
def contractEdgesFn : ∀ {k a : ℕ}, (Fin k → Fin a) → (Fin k → Fin a) → Σ cod : ℕ, Fin a → Fin cod
  | 0, a, _, _ => ⟨a, _root_.id⟩
  | _ + 1, _, u, v =>
    let f := contractOneFn (u 0) (v 0)
    let rest := contractEdgesFn (fun j => f (u j.succ)) (fun j => f (v j.succ))
    ⟨rest.1, rest.2 ∘ f⟩

/-- Phase-summing pass along `contractEdgesFn u v`. -/
def contractEdgesLbl {G : Type} [AddCommMonoid G] :
    ∀ {k a : ℕ} (u v : Fin k → Fin a), (Fin a → G) → Fin (contractEdgesFn u v).1 → G
  | 0, _, _, _, φ => φ
  | _ + 1, _, u, v, φ =>
    let f := contractOneFn (u 0) (v 0)
    let lbl₁ := contractOneLbl (u 0) (v 0) φ
    contractEdgesLbl (fun j => f (u j.succ)) (fun j => f (v j.succ)) lbl₁

theorem contractEdges_spec {G : Type} [AddCommMonoid G] :
    ∀ {k a : ℕ} (u v : Fin k → Fin a) (φ : Fin a → G),
      IsCoequalizer u v (contractEdgesFn u v).2 ∧
      contractEdgesLbl u v φ = fiberSum (contractEdgesFn u v).2 φ
  | 0, a, u, v, φ =>
    ⟨⟨fun j => j.elim0, fun h _ => ⟨h, fun _ => rfl, fun _ h' => funext h'⟩⟩,
     (fiberSum_id φ).symm⟩
  | k + 1, a, u, v, φ => by
    dsimp only [contractEdgesFn, contractEdgesLbl]
    set f := contractOneFn (u 0) (v 0)
    set lbl₁ := contractOneLbl (u 0) (v 0) φ
    set rest := contractEdgesFn (fun j => f (u j.succ)) (fun j => f (v j.succ))
    obtain ⟨hstep_eq, hstep_univ, hstep_lbl⟩ := contractOne_spec (u 0) (v 0) φ
    obtain ⟨hrest_coeq, hrest_lbl⟩ :=
      contractEdges_spec (fun j => f (u j.succ)) (fun j => f (v j.succ)) lbl₁
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · change rest.2 (f (u 0)) = rest.2 (f (v 0))
        dsimp only [f]
        rw [hstep_eq]
      · intro j'
        exact hrest_coeq.comm j'
    · intro s h hh
      obtain ⟨h₁, hh₁, huniq₁⟩ := hstep_univ h (hh 0)
      have hh₁_rest : ∀ j : Fin k, h₁ (f (u j.succ)) = h₁ (f (v j.succ)) := by
        intro j; rw [hh₁, hh₁, hh j.succ]
      obtain ⟨h₂, hh₂, huniq₂⟩ := hrest_coeq.universal h₁ hh₁_rest
      refine ⟨h₂, fun x => by change h₂ (rest.2 (f x)) = h x; rw [hh₂, hh₁], ?_⟩
      intro φ' hφ'
      have h1 : φ' ∘ rest.2 = h₁ := huniq₁ (φ' ∘ rest.2) (fun x => hφ' x)
      exact huniq₂ φ' (fun y => congrFun h1 y)
    · rw [hrest_lbl, ← fiberSum_comp]
      exact congrArg (fiberSum rest.2) hstep_lbl

/-- Computable identity cospan `id n`. -/
def id {G : Type} [AddCommMonoid G] (n : ℕ) : RawCospan G n n where
  apex := n
  left := _root_.id
  right := _root_.id
  label := fun _ => 0

/-- Computable braiding cospan `braid m n`. -/
def braid {G : Type} [AddCommMonoid G] (m n : ℕ) : RawCospan G (m + n) (n + m) where
  apex := n + m
  left := finEquivBraid m n
  right := _root_.id
  label := fun _ => 0

/-- Computable tensor product of two `RawCospan`s. -/
def tensor {G : Type} {m₁ n₁ m₂ n₂ : ℕ}
    (c₁ : RawCospan G m₁ n₁) (c₂ : RawCospan G m₂ n₂) :
    RawCospan G (m₁ + m₂) (n₁ + n₂) where
  apex := c₁.apex + c₂.apex
  left := finFunTensor c₁.left c₂.left
  right := finFunTensor c₁.right c₂.right
  label := Fin.addCases c₁.label c₂.label

/-- Computable `cast` of boundary arities. -/
def cast {G : Type} {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (c : RawCospan G m₁ n₁) : RawCospan G m₂ n₂ where
  apex := c.apex
  left := fun i => c.left (Fin.cast hm.symm i)
  right := fun j => c.right (Fin.cast hn.symm j)
  label := c.label

/-- Computable composition of two `RawCospan`s via iterative one-edge pushout contraction. -/
def comp {G : Type} [AddCommMonoid G] {m k n : ℕ}
    (c₁ : RawCospan G m k) (c₂ : RawCospan G k n) : RawCospan G m n :=
  let u : Fin k → Fin (c₁.apex + c₂.apex) := fun j => Fin.castAdd c₂.apex (c₁.right j)
  let v : Fin k → Fin (c₁.apex + c₂.apex) := fun j => Fin.natAdd c₁.apex (c₂.left j)
  let res := contractEdgesFn u v
  { apex := res.1
    left := fun i => res.2 (Fin.castAdd c₂.apex (c₁.left i))
    right := fun j => res.2 (Fin.natAdd c₁.apex (c₂.right j))
    label := contractEdgesLbl u v (Fin.addCases c₁.label c₂.label) }

/-- Soundness of computable composition `RawCospan.comp` against `DecoratedCospanPROP.comp`. -/
theorem toDecoratedCospan_comp {G : Type} [AddCommMonoid G] {m k n : ℕ}
    (c₁ : RawCospan G m k) (c₂ : RawCospan G k n) :
    (c₁.comp c₂).toDecoratedCospan =
      (DecoratedCospanPROP G).comp c₁.toDecoratedCospan c₂.toDecoratedCospan := by
  dsimp only [comp, toDecoratedCospan, DecoratedCospanPROP.ofRaw]
  set u : Fin k → Fin (c₁.apex + c₂.apex) := fun j => Fin.castAdd c₂.apex (c₁.right j)
  set v : Fin k → Fin (c₁.apex + c₂.apex) := fun j => Fin.natAdd c₁.apex (c₂.left j)
  set φsum : Fin (c₁.apex + c₂.apex) → G := Fin.addCases c₁.label c₂.label
  set res := contractEdgesFn u v
  obtain ⟨hcoeq, hlbl⟩ := contractEdges_spec u v φsum
  let p : Fin c₁.apex → Fin res.1 := fun a => res.2 (Fin.castAdd c₂.apex a)
  let q : Fin c₂.apex → Fin res.1 := fun b => res.2 (Fin.natAdd c₁.apex b)
  let q_op : FinSetOpPROP.Hom res.1 c₂.apex := q
  let r1_op : FinSetOpPROP.Hom c₁.apex k := c₁.right
  let r2_op : FinSetOpPROP.Hom c₂.apex n := c₂.right
  have hpo : IsPushout r1_op c₂.left p q := by
    refine ⟨fun j => hcoeq.comm j, ?_⟩
    intro s α β hαβ
    obtain ⟨h', hh', huniq⟩ := hcoeq.universal (Fin.addCases α β) (fun j => by
      dsimp only [u, v]
      rw [Fin.addCases_left, Fin.addCases_right]
      exact hαβ j)
    refine ⟨h', ⟨fun a => by simpa [p] using hh' (Fin.castAdd c₂.apex a),
      fun b => by simpa [q] using hh' (Fin.natAdd c₁.apex b)⟩, ?_⟩
    intro h'' ⟨hl, hr⟩
    exact huniq h'' (fun x => Fin.addCases
      (fun a => by rw [Fin.addCases_left]; exact hl a)
      (fun b => by rw [Fin.addCases_right]; exact hr b) x)
  change ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
      (FinSetDecPROP.mk (p ∘ c₁.left) (contractEdgesLbl u v φsum))
      (FinSetOpPROP.comp q_op r2_op) =
    ComposeHom.preCompP (FinSetDecPROP.mk c₁.left c₁.label)
      (ComposeHom.postCompQ r2_op (decCospanSwap r1_op (FinSetDecPROP.mk c₂.left c₂.label)))
  have hsw : decCospanSwap r1_op (FinSetDecPROP.mk c₂.left c₂.label) =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        (FinSetDecPROP.mk p (fiberSum q c₂.label)) q_op :=
    (mk_eq_decCospanSwap_of_isPushout r1_op c₂.left c₂.label p q hpo).symm
  rw [hsw, ComposeHom.postCompQ_mk, ComposeHom.preCompP_mk]
  congr 1
  refine Prod.ext rfl ?_
  rw [hlbl]
  funext z
  change fiberSum res.2 φsum z = fiberSum q c₂.label z + fiberSum p c₁.label z
  dsimp only [fiberSum]
  have hdisj : Disjoint
      (Finset.univ.filter (fun x : Fin (c₁.apex + c₂.apex) => res.2 x = z ∧ x.val < c₁.apex))
      (Finset.univ.filter
        (fun x : Fin (c₁.apex + c₂.apex) => res.2 x = z ∧ ¬ x.val < c₁.apex)) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hx₂.2 hx₁.2
  have hunion : Finset.univ.filter (fun x : Fin (c₁.apex + c₂.apex) => res.2 x = z) =
      Finset.univ.filter (fun x : Fin (c₁.apex + c₂.apex) => res.2 x = z ∧ x.val < c₁.apex) ∪
      Finset.univ.filter (fun x : Fin (c₁.apex + c₂.apex) => res.2 x = z ∧ ¬ x.val < c₁.apex) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hunion, Finset.sum_union hdisj, add_comm]
  congr 1
  · symm
    refine Finset.sum_nbij (Fin.natAdd c₁.apex) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      exact ⟨hb, by simp⟩
    · intro b₁ _ b₂ _ h; exact Fin.natAdd_injective _ _ h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      revert hx
      refine Fin.addCases (fun a hx => ?_) (fun b hx => ?_) x
      · exfalso; simp only [Fin.val_castAdd] at hx; exact hx.2 a.isLt
      · exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩), rfl⟩
    · intro b _; simp [φsum]
  · symm
    refine Finset.sum_nbij (Fin.castAdd c₂.apex) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨ha, by simp⟩
    · intro a₁ _ a₂ _ h; exact Fin.castAdd_injective _ _ h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      revert hx
      refine Fin.addCases (fun a hx => ?_) (fun b hx => ?_) x
      · exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩), rfl⟩
      · exfalso; simp only [Fin.val_natAdd] at hx; omega
    · intro a _; simp [φsum]

/-- Computable spider cospan of phase `g` with `m` inputs and `n` outputs. -/
def spider {G : Type} (g : G) (m n : ℕ) : RawCospan G m n where
  apex := 1
  left := fun _ => 0
  right := fun _ => 0
  label := fun _ => g

/-! ### Computable Isomorphism Checking (Concrete & Symbolic) -/

/-- Find the first boundary index `b : Fin k` mapping to vertex `x : Fin a`, if any. -/
def findBdy {k a : ℕ} (bdy : Fin k → Fin a) (x : Fin a) : Option (Fin k) :=
  (List.finRange k).find? (fun b => bdy b == x)

/-- Extract the list of disconnected ("bone") vertices in `Fin a` not hit by `bdy`. -/
def boneList {k a : ℕ} (bdy : Fin k → Fin a) : List (Fin a) :=
  (List.finRange a).filter (fun x => (findBdy bdy x).isNone)

/-- Greedily match concrete-labeled bone vertices `bs₁` against `bs₂`. -/
def matchConcreteBones {G : Type} [DecidableEq G] {a₁ a₂ : ℕ}
    (φ₁ : Fin a₁ → G) (φ₂ : Fin a₂ → G) :
    List (Fin a₁) → List (Fin a₂) → List (Fin a₁ × Fin a₂)
  | [], _ => []
  | v₁ :: rest₁, bs₂ =>
    match bs₂.find? (fun v₂ => decide (φ₁ v₁ = φ₂ v₂)) with
    | none => matchConcreteBones φ₁ φ₂ rest₁ bs₂
    | some v₂ => (v₁, v₂) :: matchConcreteBones φ₁ φ₂ rest₁ (bs₂.erase v₂)

/-- Construct a candidate bijection `(fwd, inv)` between `c₁` and `c₂` (given `c₁.apex = c₂.apex`)
using topology for boundary-connected vertices and positional pairing for disconnected bones
(requires no `DecidableEq G`). -/
def findTopoWitness {G : Type} {m n : ℕ} (c₁ c₂ : RawCospan G m n) (h : c₁.apex = c₂.apex) :
    (Fin c₁.apex → Fin c₂.apex) × (Fin c₂.apex → Fin c₁.apex) :=
  let bdy₁ : Fin (m + n) → Fin c₁.apex := Fin.addCases c₁.left c₁.right
  let bdy₂ : Fin (m + n) → Fin c₂.apex := Fin.addCases c₂.left c₂.right
  let bones₁ := boneList bdy₁
  let bones₂ := boneList bdy₂
  let pairs := bones₁.zip bones₂
  let fwd : Fin c₁.apex → Fin c₂.apex := fun x =>
    match findBdy bdy₁ x with
    | some b => bdy₂ b
    | none =>
      match pairs.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => Fin.cast h x
  let inv : Fin c₂.apex → Fin c₁.apex := fun y =>
    match findBdy bdy₂ y with
    | some b => bdy₁ b
    | none =>
      match pairs.find? (fun p => p.2 == y) with
      | some p => p.1
      | none => Fin.cast h.symm y
  (fwd, inv)

/-- Construct a candidate bijection `(fwd, inv)` using concrete phase matching on bones. -/
def findConcreteWitness {G : Type} [DecidableEq G] {m n : ℕ} (c₁ c₂ : RawCospan G m n)
    (h : c₁.apex = c₂.apex) :
    (Fin c₁.apex → Fin c₂.apex) × (Fin c₂.apex → Fin c₁.apex) :=
  let bdy₁ : Fin (m + n) → Fin c₁.apex := Fin.addCases c₁.left c₁.right
  let bdy₂ : Fin (m + n) → Fin c₂.apex := Fin.addCases c₂.left c₂.right
  let bones₁ := boneList bdy₁
  let bones₂ := boneList bdy₂
  let pairs := matchConcreteBones c₁.label c₂.label bones₁ bones₂
  let fwd : Fin c₁.apex → Fin c₂.apex := fun x =>
    match findBdy bdy₁ x with
    | some b => bdy₂ b
    | none =>
      match pairs.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => Fin.cast h x
  let inv : Fin c₂.apex → Fin c₁.apex := fun y =>
    match findBdy bdy₂ y with
    | some b => bdy₁ b
    | none =>
      match pairs.find? (fun p => p.2 == y) with
      | some p => p.1
      | none => Fin.cast h.symm y
  (fwd, inv)

/-- Pure `Bool` verification that `(fwd, inv)` is a bijection preserving left and right legs. -/
def checkBijectionAndLegs {G : Type} {m n : ℕ} (c₁ c₂ : RawCospan G m n)
    (fwd : Fin c₁.apex → Fin c₂.apex) (inv : Fin c₂.apex → Fin c₁.apex) : Bool :=
  (c₁.apex == c₂.apex) &&
  (List.finRange c₁.apex).all (fun x => inv (fwd x) == x) &&
  (List.finRange c₂.apex).all (fun y => fwd (inv y) == y) &&
  (List.finRange m).all (fun i => fwd (c₁.left i) == c₂.left i) &&
  (List.finRange n).all (fun j => fwd (c₁.right j) == c₂.right j)

/-- Pure `Bool` topological check using `findTopoWitness` (no `DecidableEq G` needed). -/
def checkTopoEq {G : Type} {m n : ℕ} (c₁ c₂ : RawCospan G m n) : Bool :=
  if h : c₁.apex = c₂.apex then
    let w := findTopoWitness c₁ c₂ h
    checkBijectionAndLegs c₁ c₂ w.1 w.2
  else
    false

/-- Pure `Bool` full equality check (topology + concrete phases) for `[DecidableEq G]`. -/
def checkEq {G : Type} [DecidableEq G] {m n : ℕ} (c₁ c₂ : RawCospan G m n) : Bool :=
  if h : c₁.apex = c₂.apex then
    let w := findConcreteWitness c₁ c₂ h
    checkBijectionAndLegs c₁ c₂ w.1 w.2 &&
    (List.finRange c₁.apex).all (fun x => decide (c₂.label (w.1 x) = c₁.label x))
  else
    false

/-- Soundness of `(fwd, inv)` witness checking for equality in `DecoratedCospanPROP G`. -/
theorem toDecoratedCospan_eq_of_witness {G : Type} [AddCommMonoid G] {m n : ℕ}
    (c₁ c₂ : RawCospan G m n)
    (fwd : Fin c₁.apex → Fin c₂.apex) (inv : Fin c₂.apex → Fin c₁.apex)
    (htopo : checkBijectionAndLegs c₁ c₂ fwd inv = true)
    (hphase : ∀ x : Fin c₁.apex, c₂.label (fwd x) = c₁.label x) :
    c₁.toDecoratedCospan = c₂.toDecoratedCospan := by
  simp only [checkBijectionAndLegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at htopo
  obtain ⟨⟨⟨⟨_, hlinv⟩, hrinv⟩, hleft⟩, hright⟩ := htopo
  let e : Fin c₁.apex ≃ Fin c₂.apex :=
    { toFun := fwd
      invFun := inv
      left_inv := fun x => hlinv x (List.mem_finRange x)
      right_inv := fun y => hrinv y (List.mem_finRange y) }
  refine decCospan_sound e (fun i => hleft i (List.mem_finRange i)) ?_
    (fun j => hright j (List.mem_finRange j))
  intro z
  have hz := hphase (e.symm z)
  change c₂.label (e (e.symm z)) = c₁.label (e.symm z) at hz
  rw [Equiv.apply_symm_apply] at hz
  exact hz.symm

end RawCospan

/-! ### Non-Dependent List-Backed Cospans (`FlatCospan`) for Fast Kernel Reduction -/

/-- Pure non-dependent list-backed finite `G`-decorated cospan.
Because it contains zero `Fin` indices, proof terms, or nested closures, kernel `whnf` evaluates
compositions and extracts symbolic `AddCommMonoid G` phase sums linearly. -/
structure FlatCospan (G : Type) where
  apex : ℕ
  left : List ℕ
  right : List ℕ
  label : List G

namespace FlatCospan

/-- Well-formedness predicate for a `FlatCospan G` of boundary arities `(m, n)`. -/
structure Valid {G : Type} (m n : ℕ) (c : FlatCospan G) : Prop where
  left_len : c.left.length = m
  right_len : c.right.length = n
  label_len : c.label.length = c.apex
  left_lt : ∀ x ∈ c.left, x < c.apex
  right_lt : ∀ x ∈ c.right, x < c.apex

/-- Convert a valid `FlatCospan G` into a `RawCospan G m n`. -/
def toRaw {G : Type} {m n : ℕ} (c : FlatCospan G) (h : Valid m n c) : RawCospan G m n where
  apex := c.apex
  left := fun i => ⟨c.left[i.val]'(h.left_len.symm ▸ i.isLt), h.left_lt _ (List.getElem_mem _)⟩
  right := fun j => ⟨c.right[j.val]'(h.right_len.symm ▸ j.isLt), h.right_lt _ (List.getElem_mem _)⟩
  label := fun z => c.label[z.val]'(h.label_len.symm ▸ z.isLt)

/-- Interpret a valid `FlatCospan G` as a morphism in `DecoratedCospanPROP G`. -/
def toDecoratedCospan {G : Type} [AddCommMonoid G] {m n : ℕ}
    (c : FlatCospan G) (h : Valid m n c) : (DecoratedCospanPROP G).Hom m n :=
  (c.toRaw h).toDecoratedCospan

/-- Non-dependent single-vertex contraction step mapping `hi ↦ lo` and shifting `> hi` down by 1. -/
def stepNat (lo hi x : ℕ) : ℕ :=
  if x < hi then x else if x = hi then lo else x - 1

theorem stepNat_lt {a' lo hi x : ℕ} (hlo : lo < a') (hhi : hi < a' + 1) (hx : x < a' + 1) :
    stepNat lo hi x < a' := by
  unfold stepNat
  split_ifs <;> omega

theorem stepNat_eq_contractOneStep (a' : ℕ) (lo hi : Fin (a' + 1)) (hlo : lo.val < a')
    (x : Fin (a' + 1)) :
    stepNat lo.val hi.val x.val = (RawCospan.contractOneStep a' lo hi hlo x).val := by
  unfold stepNat RawCospan.contractOneStep
  split_ifs <;> rfl

/-- Eager single-edge contraction on a `FlatCospan G` (destructuring `FlatCospan` to prevent
call-by-name re-evaluation in kernel `whnf`). -/
def contractOne {G : Type} [AddCommMonoid G] (u v : ℕ) : FlatCospan G → FlatCospan G
  | ⟨a, l, r, p⟩ =>
    if u < v then
      { apex := a - 1
        left := l.map (stepNat u v)
        right := r.map (stepNat u v)
        label := (p.set u (p.getD u 0 + p.getD v 0)).eraseIdx v }
    else if v < u then
      { apex := a - 1
        left := l.map (stepNat v u)
        right := r.map (stepNat v u)
        label := (p.set v (p.getD v 0 + p.getD u 0)).eraseIdx u }
    else
      ⟨a, l, r, p⟩

/-- Structurally recursive fuel-bounded iterative contraction of edges on a `FlatCospan G`. -/
def contractEdgesAux {G : Type} [AddCommMonoid G] :
    ℕ → List (ℕ × ℕ) → FlatCospan G → FlatCospan G
  | 0, _, c => c
  | _, [], c => c
  | k + 1, (u, v) :: rest, ⟨a, l, r, p⟩ =>
    if u < v then
      contractEdgesAux k (rest.map fun q => (stepNat u v q.1, stepNat u v q.2))
        (contractOne u v ⟨a, l, r, p⟩)
    else if v < u then
      contractEdgesAux k (rest.map fun q => (stepNat v u q.1, stepNat v u q.2))
        (contractOne u v ⟨a, l, r, p⟩)
    else
      contractEdgesAux k rest ⟨a, l, r, p⟩

/-- Eager iterative contraction of `k` edges on a `FlatCospan G`. -/
def contractEdges {G : Type} [AddCommMonoid G]
    (k : ℕ) (edges : List (ℕ × ℕ)) (c : FlatCospan G) : FlatCospan G :=
  contractEdgesAux k edges c

theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem contractOne_spec {G : Type} [AddCommMonoid G] {m n : ℕ}
    (u v : ℕ) (c : FlatCospan G) (h : Valid m n c) (hu : u < c.apex) (hv : v < c.apex) :
    let u' : Fin c.apex := ⟨u, hu⟩
    let v' : Fin c.apex := ⟨v, hv⟩
    let c₁ := contractOne u v c
    ∃ (h₁ : Valid m n c₁) (hap : c₁.apex = RawCospan.contractOneCod u' v'),
      (∀ i : Fin m,
        ((c₁.toRaw h₁).left i).val = (RawCospan.contractOneFn u' v' ((c.toRaw h).left i)).val) ∧
      (∀ j : Fin n,
        ((c₁.toRaw h₁).right j).val = (RawCospan.contractOneFn u' v' ((c.toRaw h).right j)).val) ∧
      (∀ z : Fin c₁.apex,
        (c₁.toRaw h₁).label z =
          RawCospan.contractOneLbl u' v' (c.toRaw h).label (Fin.cast hap z)) := by
  cases c with
  | mk apex left right label =>
    cases apex with
    | zero => dsimp only at hu; omega
    | succ a' =>
      dsimp only at hu hv
      have hllen : left.length = m := h.left_len
      have hrlen : right.length = n := h.right_len
      have hphlen : label.length = a' + 1 := h.label_len
      by_cases hlt : u < v
      · have hne : u ≠ v := Nat.ne_of_lt hlt
        have hlo : u < a' := by omega
        have hv_set : v < (label.set u (label.getD u 0 + label.getD v 0)).length := by
          rw [List.length_set]; omega
        have h₁ : Valid m n (contractOne u v ⟨a' + 1, left, right, label⟩) := by
          simp only [contractOne, hlt, ↓reduceIte, Nat.add_sub_cancel]
          refine ⟨by simp [hllen], by simp [hrlen], ?_, ?_, ?_⟩
          · dsimp only
            rw [List.length_eraseIdx_of_lt hv_set, List.length_set, hphlen]
            omega
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact stepNat_lt hlo hv (h.left_lt y hy)
          · intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            exact stepNat_lt hlo hv (h.right_lt y hy)
        have hap : (contractOne u v ⟨a' + 1, left, right, label⟩).apex =
            RawCospan.contractOneCod (⟨u, hu⟩ : Fin (a' + 1)) ⟨v, hv⟩ := by
          simp [contractOne, RawCospan.contractOneCod, hlt, hne]
        refine ⟨h₁, hap, ?_, ?_, ?_⟩
        · intro i
          simp only [toRaw, contractOne, hlt, ↓reduceIte, List.getElem_map,
            RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
          exact stepNat_eq_contractOneStep a' ⟨u, hu⟩ ⟨v, hv⟩ hlo ⟨left[i.val]'(by omega), _⟩
        · intro j
          simp only [toRaw, contractOne, hlt, ↓reduceIte, List.getElem_map,
            RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
          exact stepNat_eq_contractOneStep a' ⟨u, hu⟩ ⟨v, hv⟩ hlo ⟨right[j.val]'(by omega), _⟩
        · intro z
          have hzlt : z.val < a' := by
            have := z.isLt
            simp only [contractOne, hlt, ↓reduceIte, Nat.add_sub_cancel] at this
            exact this
          simp only [toRaw, contractOne, hlt, ↓reduceIte, RawCospan.contractOneLbl,
            ↓reduceDIte]
          dsimp only [Fin.cast]
          rw [List.getElem_eraseIdx]
          by_cases hzu : z.val = u
          · simp only [hzu, ↓reduceIte, hlt, ↓reduceDIte]
            rw [List.getElem_set_self (by omega), getD_eq_getElem _ _ _ (by omega),
              getD_eq_getElem _ _ _ (by omega)]
          · by_cases hzv : z.val < v
            · simp only [hzv, ↓reduceDIte, hzu, ↓reduceIte]
              rw [List.getElem_set_ne (by omega)]
            · simp only [hzv, ↓reduceDIte, hzu, ↓reduceIte]
              rw [List.getElem_set_ne (by omega)]
      · by_cases hgt : v < u
        · have hne : u ≠ v := Nat.ne_of_gt hgt
          have hlo : v < a' := by omega
          have hu_set : u < (label.set v (label.getD v 0 + label.getD u 0)).length := by
            rw [List.length_set]; omega
          have h₁ : Valid m n (contractOne u v ⟨a' + 1, left, right, label⟩) := by
            simp only [contractOne, hlt, hgt, ↓reduceIte, Nat.add_sub_cancel]
            refine ⟨by simp [hllen], by simp [hrlen], ?_, ?_, ?_⟩
            · dsimp only
              rw [List.length_eraseIdx_of_lt hu_set, List.length_set, hphlen]
              omega
            · intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact stepNat_lt hlo hu (h.left_lt y hy)
            · intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
              exact stepNat_lt hlo hu (h.right_lt y hy)
          have hap : (contractOne u v ⟨a' + 1, left, right, label⟩).apex =
              RawCospan.contractOneCod (⟨u, hu⟩ : Fin (a' + 1)) ⟨v, hv⟩ := by
            simp [contractOne, RawCospan.contractOneCod, hlt, hgt, hne]
          refine ⟨h₁, hap, ?_, ?_, ?_⟩
          · intro i
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, List.getElem_map,
              RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
            exact stepNat_eq_contractOneStep a' ⟨v, hv⟩ ⟨u, hu⟩ hlo ⟨left[i.val]'(by omega), _⟩
          · intro j
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, List.getElem_map,
              RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
            exact stepNat_eq_contractOneStep a' ⟨v, hv⟩ ⟨u, hu⟩ hlo ⟨right[j.val]'(by omega), _⟩
          · intro z
            have hzlt : z.val < a' := by
              have := z.isLt
              simp only [contractOne, hlt, hgt, ↓reduceIte, Nat.add_sub_cancel] at this
              exact this
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, RawCospan.contractOneLbl,
              ↓reduceDIte]
            dsimp only [Fin.cast]
            rw [List.getElem_eraseIdx]
            by_cases hzv : z.val = v
            · simp only [hzv, ↓reduceIte, hgt, ↓reduceDIte]
              rw [List.getElem_set_self (by omega), getD_eq_getElem _ _ _ (by omega),
                getD_eq_getElem _ _ _ (by omega)]
            · by_cases hzu : z.val < u
              · simp only [hzu, ↓reduceDIte, hzv, ↓reduceIte]
                rw [List.getElem_set_ne (by omega)]
              · simp only [hzu, ↓reduceDIte, hzv, ↓reduceIte]
                rw [List.getElem_set_ne (by omega)]
        · have heq : u = v := by omega
          have h₁ : Valid m n (contractOne u v ⟨a' + 1, left, right, label⟩) := by
            simpa only [contractOne, hlt, hgt, ↓reduceIte] using h
          have hap : (contractOne u v ⟨a' + 1, left, right, label⟩).apex =
              RawCospan.contractOneCod (⟨u, hu⟩ : Fin (a' + 1)) ⟨v, hv⟩ := by
            simp [contractOne, RawCospan.contractOneCod, heq]
          refine ⟨h₁, hap, ?_, ?_, ?_⟩
          · intro i
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, RawCospan.contractOneFn,
              ↓reduceDIte, Fin.val_cast]
          · intro j
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, RawCospan.contractOneFn,
              ↓reduceDIte, Fin.val_cast]
          · intro z
            simp only [toRaw, contractOne, hlt, hgt, ↓reduceIte, RawCospan.contractOneLbl,
              ↓reduceDIte]
            rfl

theorem contractEdges_cast {G : Type} [AddCommMonoid G] {k a₁ a₂ : ℕ} (ha : a₁ = a₂)
    (u₁ v₁ : Fin k → Fin a₁) (u₂ v₂ : Fin k → Fin a₂)
    (hu : ∀ j, (u₁ j).val = (u₂ j).val) (hv : ∀ j, (v₁ j).val = (v₂ j).val)
    (φ₁ : Fin a₁ → G) (φ₂ : Fin a₂ → G)
    (hφ : ∀ x : Fin a₁, φ₁ x = φ₂ (Fin.cast ha x)) :
    ∃ hcod : (RawCospan.contractEdgesFn u₁ v₁).1 = (RawCospan.contractEdgesFn u₂ v₂).1,
      (∀ x : Fin a₁,
        ((RawCospan.contractEdgesFn u₁ v₁).2 x).val =
          ((RawCospan.contractEdgesFn u₂ v₂).2 (Fin.cast ha x)).val) ∧
      (∀ z : Fin (RawCospan.contractEdgesFn u₁ v₁).1,
        RawCospan.contractEdgesLbl u₁ v₁ φ₁ z =
          RawCospan.contractEdgesLbl u₂ v₂ φ₂ (Fin.cast hcod z)) := by
  subst ha
  have hu' : u₁ = u₂ := funext fun j => Fin.ext (hu j)
  have hv' : v₁ = v₂ := funext fun j => Fin.ext (hv j)
  have hφ' : φ₁ = φ₂ := funext hφ
  subst hu'; subst hv'; subst hφ'
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem contractEdges_cast_len {G : Type} [AddCommMonoid G] {k₁ k₂ a : ℕ} (hk : k₁ = k₂)
    (u₁ v₁ : Fin k₁ → Fin a) (φ : Fin a → G) :
    let u₂ : Fin k₂ → Fin a := fun j => u₁ (Fin.cast hk.symm j)
    let v₂ : Fin k₂ → Fin a := fun j => v₁ (Fin.cast hk.symm j)
    ∃ hcod : (RawCospan.contractEdgesFn u₁ v₁).1 = (RawCospan.contractEdgesFn u₂ v₂).1,
      (∀ x : Fin a,
        ((RawCospan.contractEdgesFn u₁ v₁).2 x).val =
          ((RawCospan.contractEdgesFn u₂ v₂).2 x).val) ∧
      (∀ z : Fin (RawCospan.contractEdgesFn u₁ v₁).1,
        RawCospan.contractEdgesLbl u₁ v₁ φ z =
          RawCospan.contractEdgesLbl u₂ v₂ φ (Fin.cast hcod z)) := by
  subst hk
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

theorem contractEdgesAux_equiv {G : Type} [AddCommMonoid G] {m n : ℕ} :
    ∀ (k : ℕ) (edges : List (ℕ × ℕ)) (hlen : edges.length = k)
      (c : FlatCospan G) (h : Valid m n c)
      (hedges : ∀ p ∈ edges, p.1 < c.apex ∧ p.2 < c.apex),
      let u : Fin edges.length → Fin c.apex :=
        fun j => ⟨edges[j.val].1, (hedges _ (List.getElem_mem _)).1⟩
      let v : Fin edges.length → Fin c.apex :=
        fun j => ⟨edges[j.val].2, (hedges _ (List.getElem_mem _)).2⟩
      let res := RawCospan.contractEdgesFn u v
      let c' := contractEdgesAux k edges c
      ∃ (h' : Valid m n c') (hap : c'.apex = res.1),
        (∀ i : Fin m, ((c'.toRaw h').left i).val = (res.2 ((c.toRaw h).left i)).val) ∧
        (∀ j : Fin n, ((c'.toRaw h').right j).val = (res.2 ((c.toRaw h).right j)).val) ∧
        (∀ z : Fin c'.apex,
          (c'.toRaw h').label z =
            RawCospan.contractEdgesLbl u v (c.toRaw h).label (Fin.cast hap z))
  | 0, [], _, c, h, _ => ⟨h, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | _ + 1, [], hlen, _, _, _ => by simp at hlen
  | k + 1, (u0, v0) :: rest, hlen, c, h, hedges => by
    have hrest_len_k : rest.length = k := by simpa using hlen
    have huv0 := hedges (u0, v0) (by simp)
    have hu0 : u0 < c.apex := huv0.1
    have hv0 : v0 < c.apex := huv0.2
    obtain ⟨h₁, hap₁, hl₁, hr₁, hlbl₁⟩ := contractOne_spec u0 v0 c h hu0 hv0
    let u0' : Fin c.apex := ⟨u0, hu0⟩
    let v0' : Fin c.apex := ⟨v0, hv0⟩
    let f := RawCospan.contractOneFn u0' v0'
    let rest' : List (ℕ × ℕ) :=
      if u0 < v0 then rest.map fun p => (stepNat u0 v0 p.1, stepNat u0 v0 p.2)
      else if v0 < u0 then rest.map fun p => (stepNat v0 u0 p.1, stepNat v0 u0 p.2)
      else rest
    have hce_eq : contractEdgesAux (k + 1) ((u0, v0) :: rest) c =
        contractEdgesAux k rest' (contractOne u0 v0 c) := by
      cases c
      dsimp only [contractEdgesAux, rest', contractOne]
      split_ifs <;> rfl
    have hstep_val : ∀ x : Fin c.apex,
        (if u0 < v0 then stepNat u0 v0 x.val
         else if v0 < u0 then stepNat v0 u0 x.val
         else x.val) = (f x).val := by
      cases c with
      | mk apex left right label =>
        cases apex with
        | zero => intro x; exact x.elim0
        | succ a' =>
          intro x
          have hu0' : u0 < a' + 1 := hu0
          have hv0' : v0 < a' + 1 := hv0
          dsimp only [f, u0', v0']
          by_cases hlt : u0 < v0
          · have hlo : u0 < a' := by omega
            simp only [hlt, ↓reduceIte, RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
            exact stepNat_eq_contractOneStep a' ⟨u0, hu0'⟩ ⟨v0, hv0'⟩ hlo x
          · by_cases hgt : v0 < u0
            · have hlo : v0 < a' := by omega
              simp only [hlt, hgt, ↓reduceIte, RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
              exact stepNat_eq_contractOneStep a' ⟨v0, hv0'⟩ ⟨u0, hu0'⟩ hlo x
            · simp only [hlt, hgt, ↓reduceIte, RawCospan.contractOneFn, ↓reduceDIte, Fin.val_cast]
    have hrest'_len : rest'.length = rest.length := by
      dsimp only [rest']; split_ifs <;> simp
    have hrest'_elem : ∀ (j : Fin rest.length),
        rest'[j.val]'(by omega) =
          let p := rest[j.val]
          (if u0 < v0 then stepNat u0 v0 p.1 else if v0 < u0 then stepNat v0 u0 p.1 else p.1,
           if u0 < v0 then stepNat u0 v0 p.2 else if v0 < u0 then stepNat v0 u0 p.2 else p.2) := by
      intro j
      dsimp only [rest']
      split_ifs <;> simp
    have hedges' : ∀ p ∈ rest',
        p.1 < (contractOne u0 v0 c).apex ∧ p.2 < (contractOne u0 v0 c).apex := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hjr : j < rest.length := by omega
      have hmem := hedges rest[j] (by simp)
      have he := hrest'_elem ⟨j, hjr⟩
      rw [he]
      have h1 := hstep_val ⟨rest[j].1, hmem.1⟩
      have h2 := hstep_val ⟨rest[j].2, hmem.2⟩
      dsimp only at h1 h2 ⊢
      rw [h1, h2, hap₁]
      exact ⟨(f _).isLt, (f _).isLt⟩
    obtain ⟨h', hap_ih, hl_ih, hr_ih, hlbl_ih⟩ :=
      contractEdgesAux_equiv k rest' (hrest'_len.trans hrest_len_k) (contractOne u0 v0 c) h₁ hedges'
    let uFull : Fin (((u0, v0) :: rest).length) → Fin c.apex :=
      fun j => ⟨((u0, v0) :: rest)[j.val].1, (hedges _ (List.getElem_mem _)).1⟩
    let vFull : Fin (((u0, v0) :: rest).length) → Fin c.apex :=
      fun j => ⟨((u0, v0) :: rest)[j.val].2, (hedges _ (List.getElem_mem _)).2⟩
    let uRest : Fin rest'.length → Fin (contractOne u0 v0 c).apex :=
      fun j => ⟨rest'[j.val].1, (hedges' _ (List.getElem_mem _)).1⟩
    let vRest : Fin rest'.length → Fin (contractOne u0 v0 c).apex :=
      fun j => ⟨rest'[j.val].2, (hedges' _ (List.getElem_mem _)).2⟩
    let uTail : Fin rest.length → Fin (RawCospan.contractOneCod u0' v0') :=
      fun j => f (uFull j.succ)
    let vTail : Fin rest.length → Fin (RawCospan.contractOneCod u0' v0') :=
      fun j => f (vFull j.succ)
    let uRestC : Fin rest.length → Fin (contractOne u0 v0 c).apex :=
      fun j => uRest (Fin.cast hrest'_len.symm j)
    let vRestC : Fin rest.length → Fin (contractOne u0 v0 c).apex :=
      fun j => vRest (Fin.cast hrest'_len.symm j)
    obtain ⟨hcl, hcl_fn, hcl_lbl⟩ :=
      contractEdges_cast_len hrest'_len uRest vRest ((contractOne u0 v0 c).toRaw h₁).label
    obtain ⟨hcod, hcod_fn, hcod_lbl⟩ := contractEdges_cast hap₁ uRestC vRestC uTail vTail
      (fun j => by
        dsimp only [uRestC, uRest, uTail, uFull]
        simp only [Fin.val_cast]
        rw [hrest'_elem j]
        exact hstep_val ⟨rest[j.val].1, (hedges _ (by simp)).1⟩)
      (fun j => by
        dsimp only [vRestC, vRest, vTail, vFull]
        simp only [Fin.val_cast]
        rw [hrest'_elem j]
        exact hstep_val ⟨rest[j.val].2, (hedges _ (by simp)).2⟩)
      ((contractOne u0 v0 c).toRaw h₁).label
      (RawCospan.contractOneLbl u0' v0' (c.toRaw h).label)
      hlbl₁
    have h'final : Valid m n (contractEdgesAux (k + 1) ((u0, v0) :: rest) c) := hce_eq ▸ h'
    have hap_final : (contractEdgesAux (k + 1) ((u0, v0) :: rest) c).apex =
        (RawCospan.contractEdgesFn uFull vFull).1 := by
      rw [hce_eq]
      exact hap_ih.trans (hcl.trans hcod)
    refine ⟨h'final, hap_final, ?_, ?_, ?_⟩
    · intro i
      have hL : (((contractEdgesAux k rest' (contractOne u0 v0 c)).toRaw h').left i).val =
          ((RawCospan.contractEdgesFn uTail vTail).2
            (Fin.cast hap₁ (((contractOne u0 v0 c).toRaw h₁).left i))).val :=
        (hl_ih i).trans ((hcl_fn (((contractOne u0 v0 c).toRaw h₁).left i)).trans
          (hcod_fn (((contractOne u0 v0 c).toRaw h₁).left i)))
      have hcast_i : Fin.cast hap₁ (((contractOne u0 v0 c).toRaw h₁).left i) =
          f ((c.toRaw h).left i) := Fin.ext (hl₁ i)
      rw [hcast_i] at hL
      have hce_l : (((contractEdgesAux (k + 1) ((u0, v0) :: rest) c).toRaw h'final).left i).val =
          (((contractEdgesAux k rest' (contractOne u0 v0 c)).toRaw h').left i).val := by
        simp only [toRaw, hce_eq]
      exact hce_l.trans hL
    · intro j
      have hR : (((contractEdgesAux k rest' (contractOne u0 v0 c)).toRaw h').right j).val =
          ((RawCospan.contractEdgesFn uTail vTail).2
            (Fin.cast hap₁ (((contractOne u0 v0 c).toRaw h₁).right j))).val :=
        (hr_ih j).trans ((hcl_fn (((contractOne u0 v0 c).toRaw h₁).right j)).trans
          (hcod_fn (((contractOne u0 v0 c).toRaw h₁).right j)))
      have hcast_j : Fin.cast hap₁ (((contractOne u0 v0 c).toRaw h₁).right j) =
          f ((c.toRaw h).right j) := Fin.ext (hr₁ j)
      rw [hcast_j] at hR
      have hce_r : (((contractEdgesAux (k + 1) ((u0, v0) :: rest) c).toRaw h'final).right j).val =
          (((contractEdgesAux k rest' (contractOne u0 v0 c)).toRaw h').right j).val := by
        simp only [toRaw, hce_eq]
      exact hce_r.trans hR
    · intro z
      let z' : Fin (contractEdgesAux k rest' (contractOne u0 v0 c)).apex :=
        ⟨z.val, by rw [← hce_eq]; exact z.isLt⟩
      have hce_lbl : ((contractEdgesAux (k + 1) ((u0, v0) :: rest) c).toRaw h'final).label z =
          ((contractEdgesAux k rest' (contractOne u0 v0 c)).toRaw h').label z' := by
        simp only [toRaw, hce_eq, z']
      exact (hce_lbl.trans ((hlbl_ih z').trans ((hcl_lbl _).trans (hcod_lbl _))))

theorem contractEdges_equiv {G : Type} [AddCommMonoid G] {m n : ℕ}
    (k : ℕ) (edges : List (ℕ × ℕ)) (hlen : edges.length = k) (c : FlatCospan G) (h : Valid m n c)
    (hedges : ∀ p ∈ edges, p.1 < c.apex ∧ p.2 < c.apex) :
    let u : Fin edges.length → Fin c.apex :=
      fun j => ⟨edges[j.val].1, (hedges _ (List.getElem_mem _)).1⟩
    let v : Fin edges.length → Fin c.apex :=
      fun j => ⟨edges[j.val].2, (hedges _ (List.getElem_mem _)).2⟩
    let res := RawCospan.contractEdgesFn u v
    let c' := contractEdges k edges c
    ∃ (h' : Valid m n c') (hap : c'.apex = res.1),
      (∀ i : Fin m, ((c'.toRaw h').left i).val = (res.2 ((c.toRaw h).left i)).val) ∧
      (∀ j : Fin n, ((c'.toRaw h').right j).val = (res.2 ((c.toRaw h).right j)).val) ∧
      (∀ z : Fin c'.apex,
        (c'.toRaw h').label z =
          RawCospan.contractEdgesLbl u v (c.toRaw h).label (Fin.cast hap z)) :=
  contractEdgesAux_equiv k edges hlen c h hedges

/-- Computable flat identity cospan. -/
def id {G : Type} [AddCommMonoid G] (n : ℕ) : FlatCospan G where
  apex := n
  left := List.range n
  right := List.range n
  label := List.replicate n 0

/-- Computable flat braiding cospan. -/
def braid {G : Type} [AddCommMonoid G] (m n : ℕ) : FlatCospan G where
  apex := n + m
  left := (List.range m).map (· + n) ++ List.range n
  right := List.range (n + m)
  label := List.replicate (n + m) 0

/-- Computable flat tensor product of two `FlatCospan`s (destructuring inputs to avoid
call-by-name duplication in kernel `whnf`). -/
def tensor {G : Type} : FlatCospan G → FlatCospan G → FlatCospan G
  | ⟨a₁, l₁, r₁, p₁⟩, ⟨a₂, l₂, r₂, p₂⟩ =>
    { apex := a₁ + a₂
      left := l₁ ++ l₂.map (· + a₁)
      right := r₁ ++ r₂.map (· + a₁)
      label := p₁ ++ p₂ }

/-- Computable flat spider cospan. -/
def spider {G : Type} (g : G) (m n : ℕ) : FlatCospan G where
  apex := 1
  left := List.replicate m 0
  right := List.replicate n 0
  label := [g]

/-- Computable flat composition of two `FlatCospan`s along `k` interface wires (destructuring
inputs to avoid call-by-name re-evaluation in kernel `whnf`). -/
def comp {G : Type} [AddCommMonoid G] (k : ℕ) : FlatCospan G → FlatCospan G → FlatCospan G
  | ⟨a₁, l₁, r₁, p₁⟩, ⟨a₂, l₂, r₂, p₂⟩ =>
    contractEdges k (r₁.zip (l₂.map (· + a₁)))
      { apex := a₁ + a₂
        left := l₁
        right := r₂.map (· + a₁)
        label := p₁ ++ p₂ }

theorem valid_id {G : Type} [AddCommMonoid G] (n : ℕ) : Valid n n (id (G := G) n) where
  left_len := List.length_range
  right_len := List.length_range
  label_len := List.length_replicate
  left_lt _ hx := List.mem_range.mp hx
  right_lt _ hx := List.mem_range.mp hx

theorem valid_braid {G : Type} [AddCommMonoid G] (m n : ℕ) :
    Valid (m + n) (n + m) (braid (G := G) m n) where
  left_len := by simp [braid]
  right_len := List.length_range
  label_len := List.length_replicate
  left_lt x hx := by
    simp only [braid, List.mem_append, List.mem_map, List.mem_range] at hx ⊢
    rcases hx with ⟨y, hy, rfl⟩ | hx <;> omega
  right_lt _ hx := List.mem_range.mp hx

theorem valid_tensor {G : Type} {m₁ n₁ m₂ n₂ : ℕ} {c₁ c₂ : FlatCospan G}
    (h₁ : Valid m₁ n₁ c₁) (h₂ : Valid m₂ n₂ c₂) :
    Valid (m₁ + m₂) (n₁ + n₂) (tensor c₁ c₂) := by
  cases c₁; cases c₂
  refine ⟨by simp [tensor, h₁.left_len, h₂.left_len],
    by simp [tensor, h₁.right_len, h₂.right_len],
    by simp [tensor, h₁.label_len, h₂.label_len], ?_, ?_⟩
  · intro x hx
    simp only [tensor, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Nat.lt_of_lt_of_le (h₁.left_lt x hx) (Nat.le_add_right _ _)
    · have hylt : y < _ := h₂.left_lt y hy
      dsimp only at hylt; omega
  · intro x hx
    simp only [tensor, List.mem_append, List.mem_map] at hx ⊢
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Nat.lt_of_lt_of_le (h₁.right_lt x hx) (Nat.le_add_right _ _)
    · have hylt : y < _ := h₂.right_lt y hy
      dsimp only at hylt; omega

theorem valid_spider {G : Type} (g : G) (m n : ℕ) : Valid m n (spider g m n) where
  left_len := List.length_replicate
  right_len := List.length_replicate
  label_len := rfl
  left_lt x hx := by
    simp only [spider, List.mem_replicate] at hx ⊢
    omega
  right_lt x hx := by
    simp only [spider, List.mem_replicate] at hx ⊢
    omega

theorem toDecoratedCospan_id {G : Type} [AddCommMonoid G] (n : ℕ) :
    (id (G := G) n).toDecoratedCospan (valid_id n) = (DecoratedCospanPROP G).id n := by
  dsimp only [toDecoratedCospan, RawCospan.toDecoratedCospan]
  refine decCospan_sound (Equiv.refl (Fin n)) (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext; simp [toRaw, id]
  · simp [toRaw, id]
  · apply Fin.ext
    change ((List.range n)[j.val]'(by simp)) = j.val
    exact List.getElem_range _

theorem toDecoratedCospan_braid {G : Type} [AddCommMonoid G] (m n : ℕ) :
    (braid (G := G) m n).toDecoratedCospan (valid_braid m n) =
      (DecoratedCospanPROP G).braid m n := by
  dsimp only [toDecoratedCospan, RawCospan.toDecoratedCospan]
  refine decCospan_sound (Equiv.refl (Fin (n + m))) (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext
    simp only [toRaw, braid, Equiv.refl_apply, finEquivBraid_apply_val]
    rw [List.getElem_append]
    simp only [List.length_map, List.length_range]
    split_ifs with h1
    · simp only [List.getElem_map, List.getElem_range]
      omega
    · simp only [List.getElem_range]
  · simp [toRaw, braid]
  · apply Fin.ext
    change ((List.range (n + m))[j.val]'(by simp)) = j.val
    exact List.getElem_range _

theorem toDecoratedCospan_tensor {G : Type} [AddCommMonoid G] {m₁ n₁ m₂ n₂ : ℕ}
    {c₁ c₂ : FlatCospan G} (h₁ : Valid m₁ n₁ c₁) (h₂ : Valid m₂ n₂ c₂) :
    (tensor c₁ c₂).toDecoratedCospan (valid_tensor h₁ h₂) =
      (DecoratedCospanPROP G).tensor (c₁.toDecoratedCospan h₁) (c₂.toDecoratedCospan h₂) := by
  cases c₁ with | mk a₁ l₁ r₁ p₁ =>
  cases c₂ with | mk a₂ l₂ r₂ p₂ =>
  have hl1 : l₁.length = m₁ := h₁.left_len
  have hr1 : r₁.length = n₁ := h₁.right_len
  have hph1 : p₁.length = a₁ := h₁.label_len
  change ((tensor ⟨a₁, l₁, r₁, p₁⟩ ⟨a₂, l₂, r₂, p₂⟩).toRaw (valid_tensor h₁ h₂)).toDecoratedCospan =
    (RawCospan.tensor (FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁)
      (FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂)).toDecoratedCospan
  dsimp only [RawCospan.toDecoratedCospan]
  refine decCospan_sound (Equiv.refl (Fin (a₁ + a₂)))
    (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext
    simp only [toRaw, tensor, RawCospan.tensor, Equiv.refl_apply, finFunTensor_apply_val]
    rw [List.getElem_append]
    split_ifs with hlt hlt'
    · rfl
    · omega
    · omega
    · simp only [List.getElem_map, hl1]
      omega
  · simp only [toRaw, tensor, RawCospan.tensor, Equiv.refl_symm, Equiv.refl_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) z
    · rw [Fin.addCases_left, List.getElem_append_left (by simp [hph1])]
      rfl
    · rw [Fin.addCases_right, List.getElem_append_right (by simp [hph1])]
      simp [hph1]
  · apply Fin.ext
    simp only [toRaw, tensor, RawCospan.tensor, Equiv.refl_apply, finFunTensor_apply_val]
    rw [List.getElem_append]
    split_ifs with hlt hlt'
    · rfl
    · omega
    · omega
    · simp only [List.getElem_map, hr1]
      omega

theorem toDecoratedCospan_spider {G : Type} [AddCommMonoid G] (g : G) (m n : ℕ) :
    (spider g m n).toDecoratedCospan (valid_spider g m n) =
      DecoratedCospanPROP.spiderCospan g m n := by
  dsimp only [toDecoratedCospan, RawCospan.toDecoratedCospan]
  refine decCospan_sound (Equiv.refl (Fin 1)) (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext; simp [toRaw, spider]
  · have hz : z = 0 := Fin.eq_zero z
    subst hz; rfl
  · apply Fin.ext; simp [toRaw, spider]

theorem comp_spec {G : Type} [AddCommMonoid G] {m k n : ℕ}
    {c₁ c₂ : FlatCospan G} (h₁ : Valid m k c₁) (h₂ : Valid k n c₂) :
    ∃ h' : Valid m n (comp k c₁ c₂),
      (comp k c₁ c₂).toDecoratedCospan h' =
        (DecoratedCospanPROP G).comp (c₁.toDecoratedCospan h₁) (c₂.toDecoratedCospan h₂) := by
  cases c₁ with | mk a₁ l₁ r₁ p₁ =>
  cases c₂ with | mk a₂ l₂ r₂ p₂ =>
  let init : FlatCospan G :=
    { apex := a₁ + a₂
      left := l₁
      right := r₂.map (· + a₁)
      label := p₁ ++ p₂ }
  have hinit : Valid m n init :=
    { left_len := h₁.left_len
      right_len := by simp [init, h₂.right_len]
      label_len := by simp [init, h₁.label_len, h₂.label_len]
      left_lt := fun x hx => Nat.lt_of_lt_of_le (h₁.left_lt x hx) (Nat.le_add_right _ _)
      right_lt := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        have hylt : y < a₂ := h₂.right_lt y hy
        dsimp only [init]; omega }
  let edges := r₁.zip (l₂.map (· + a₁))
  have hedges_len : edges.length = k := by
    simp [edges, h₁.right_len, h₂.left_len]
  have hedges : ∀ p ∈ edges, p.1 < init.apex ∧ p.2 < init.apex := by
    intro p hp
    have h1 := List.of_mem_zip hp
    refine ⟨Nat.lt_of_lt_of_le (h₁.right_lt p.1 h1.1) (Nat.le_add_right _ _), ?_⟩
    obtain ⟨y, hy, hyEq⟩ := List.mem_map.mp h1.2
    have hylt : y < a₂ := h₂.left_lt y hy
    dsimp only [init]; omega
  obtain ⟨h', hap, hl, hr, hlbl⟩ := contractEdges_equiv k edges hedges_len init hinit hedges
  refine ⟨h', ?_⟩
  change ((contractEdges k edges init).toRaw h').toDecoratedCospan =
    (DecoratedCospanPROP G).comp (FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁).toDecoratedCospan
      (FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).toDecoratedCospan
  rw [← RawCospan.toDecoratedCospan_comp]
  let uE : Fin edges.length → Fin init.apex :=
    fun j => ⟨edges[j.val].1, (hedges _ (List.getElem_mem _)).1⟩
  let vE : Fin edges.length → Fin init.apex :=
    fun j => ⟨edges[j.val].2, (hedges _ (List.getElem_mem _)).2⟩
  let uR : Fin k → Fin (a₁ + a₂) :=
    fun j => Fin.castAdd a₂ ((FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁).right j)
  let vR : Fin k → Fin (a₁ + a₂) :=
    fun j => Fin.natAdd a₁ ((FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).left j)
  let uEC : Fin k → Fin init.apex := fun j => uE (Fin.cast hedges_len.symm j)
  let vEC : Fin k → Fin init.apex := fun j => vE (Fin.cast hedges_len.symm j)
  obtain ⟨h1, h1_fn, h1_lbl⟩ :=
    contractEdges_cast_len hedges_len uE vE (init.toRaw hinit).label
  obtain ⟨h2, h2_fn, h2_lbl⟩ := contractEdges_cast rfl uEC vEC uR vR
    (fun j => by
      dsimp only [uEC, uE, uR, toRaw, edges]
      simp [List.getElem_zip])
    (fun j => by
      dsimp only [vEC, vE, vR, toRaw, edges]
      simp [List.getElem_zip]; omega)
    (init.toRaw hinit).label
    (Fin.addCases (FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁).label
      (FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).label)
    (fun x => by
      dsimp only [toRaw, init, Fin.cast]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · rw [Fin.addCases_left, List.getElem_append_left (by simp [h₁.label_len])]
        rfl
      · rw [Fin.addCases_right, List.getElem_append_right (by simp [h₁.label_len])]
        simp [h₁.label_len])
  have hcod : (contractEdges k edges init).apex =
      (RawCospan.comp (FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁)
        (FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂)).apex :=
    hap.trans (h1.trans h2)
  dsimp only [RawCospan.toDecoratedCospan]
  refine decCospan_sound (finCongr hcod) (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext
    have hli : (((contractEdges k edges init).toRaw h').left i).val =
        ((RawCospan.contractEdgesFn uR vR).2
          (Fin.cast rfl ((init.toRaw hinit).left i : Fin init.apex))).val :=
      (hl i).trans ((h1_fn ((init.toRaw hinit).left i)).trans
        (h2_fn ((init.toRaw hinit).left i)))
    change (((contractEdges k edges init).toRaw h').left i).val =
      ((RawCospan.contractEdgesFn uR vR).2
        (Fin.castAdd a₂ ((FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁).left i))).val
    exact hli
  · have hzl : ((contractEdges k edges init).toRaw h').label (Fin.cast hcod.symm z) =
        RawCospan.contractEdgesLbl uR vR
          (Fin.addCases (FlatCospan.toRaw ⟨a₁, l₁, r₁, p₁⟩ h₁).label
            (FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).label)
          (Fin.cast h2 (Fin.cast h1 (Fin.cast hap (Fin.cast hcod.symm z)))) :=
      (hlbl (Fin.cast hcod.symm z)).trans ((h1_lbl _).trans (h2_lbl _))
    have hzeq : Fin.cast h2 (Fin.cast h1 (Fin.cast hap (Fin.cast hcod.symm z))) = z :=
      Fin.ext rfl
    rw [hzeq] at hzl
    exact hzl
  · apply Fin.ext
    have hrj : (((contractEdges k edges init).toRaw h').right j).val =
        ((RawCospan.contractEdgesFn uR vR).2
          (Fin.cast rfl ((init.toRaw hinit).right j : Fin init.apex))).val :=
      (hr j).trans ((h1_fn ((init.toRaw hinit).right j)).trans
        (h2_fn ((init.toRaw hinit).right j)))
    change (((contractEdges k edges init).toRaw h').right j).val =
      ((RawCospan.contractEdgesFn uR vR).2
        (Fin.natAdd a₁ ((FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).right j))).val
    have harg : Fin.cast rfl ((init.toRaw hinit).right j : Fin init.apex) =
        Fin.natAdd a₁ ((FlatCospan.toRaw ⟨a₂, l₂, r₂, p₂⟩ h₂).right j) := by
      apply Fin.ext
      change (r₂.map (· + a₁))[j.val]'(by simp [h₂.right_len]) =
        a₁ + r₂[j.val]'(by simp [h₂.right_len])
      simp only [List.getElem_map]
      omega
    exact hrj.trans (congrArg Fin.val (congrArg (RawCospan.contractEdgesFn uR vR).2 harg))

/-! ### Pure List Witness Construction and Soundness for `FlatCospan` -/

/-- Find the first index of `x` in `l`, or `none`. -/
def listIdxOfAux (x : ℕ) : ℕ → List ℕ → Option ℕ
  | _, [] => none
  | i, a :: as => if a == x then some i else listIdxOfAux x (i + 1) as

def listIdxOf? (l : List ℕ) (x : ℕ) : Option ℕ := listIdxOfAux x 0 l

/-- Extract disconnected ("bone") vertices in `0 .. apex - 1` not appearing in `bdy`. -/
def boneList (apex : ℕ) (bdy : List ℕ) : List ℕ :=
  (List.range apex).filter (fun x => !(bdy.contains x))

/-- Greedily match concrete-labeled bone vertices `bs₁` against `bs₂`. -/
def matchConcreteBones {G : Type} [AddCommMonoid G] [DecidableEq G]
    (φ₁ φ₂ : List G) : List ℕ → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | v₁ :: rest₁, bs₂ =>
    match bs₂.find? (fun v₂ => decide (φ₁.getD v₁ 0 = φ₂.getD v₂ 0)) with
    | none => matchConcreteBones φ₁ φ₂ rest₁ bs₂
    | some v₂ => (v₁, v₂) :: matchConcreteBones φ₁ φ₂ rest₁ (bs₂.erase v₂)

/-- Construct a flat candidate bijection `(fwd, inv) : List ℕ × List ℕ` using topology for
boundary-connected vertices and positional pairing for disconnected bones (no `DecidableEq G`). -/
def findTopoWitness {G : Type} (c₁ c₂ : FlatCospan G) : List ℕ × List ℕ :=
  let bdy₁ := c₁.left ++ c₁.right
  let bdy₂ := c₂.left ++ c₂.right
  let pairs := (boneList c₁.apex bdy₁).zip (boneList c₂.apex bdy₂)
  let fwd := (List.range c₁.apex).map fun x =>
    match listIdxOf? bdy₁ x with
    | some idx => bdy₂.getD idx x
    | none =>
      match pairs.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => x
  let inv := (List.range c₂.apex).map fun y =>
    match listIdxOf? bdy₂ y with
    | some idx => bdy₁.getD idx y
    | none =>
      match pairs.find? (fun p => p.2 == y) with
      | some p => p.1
      | none => y
  (fwd, inv)

/-- Construct a flat candidate bijection `(fwd, inv)` using concrete phase matching on bones. -/
def findConcreteWitness {G : Type} [AddCommMonoid G] [DecidableEq G]
    (c₁ c₂ : FlatCospan G) : List ℕ × List ℕ :=
  let bdy₁ := c₁.left ++ c₁.right
  let bdy₂ := c₂.left ++ c₂.right
  let pairs := matchConcreteBones c₁.label c₂.label
    (boneList c₁.apex bdy₁) (boneList c₂.apex bdy₂)
  let fwd := (List.range c₁.apex).map fun x =>
    match listIdxOf? bdy₁ x with
    | some idx => bdy₂.getD idx x
    | none =>
      match pairs.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => x
  let inv := (List.range c₂.apex).map fun y =>
    match listIdxOf? bdy₂ y with
    | some idx => bdy₁.getD idx y
    | none =>
      match pairs.find? (fun p => p.2 == y) with
      | some p => p.1
      | none => y
  (fwd, inv)

/-- Pure `Bool` verification that `(fwd, inv)` is a bijection preserving left and right legs. -/
def checkBijectionAndLegs {G : Type} (c₁ c₂ : FlatCospan G) (fwd inv : List ℕ) : Bool :=
  (c₁.apex == c₂.apex) &&
  (fwd.length == c₁.apex) &&
  (inv.length == c₂.apex) &&
  (List.range c₁.apex).all (fun x =>
    let y := fwd.getD x c₂.apex
    (y < c₂.apex) && (inv.getD y c₁.apex == x)) &&
  (List.range c₂.apex).all (fun y =>
    let x := inv.getD y c₁.apex
    (x < c₁.apex) && (fwd.getD x c₂.apex == y)) &&
  (c₁.left.zip c₂.left).all (fun p => fwd.getD p.1 c₂.apex == p.2) &&
  (c₁.right.zip c₂.right).all (fun p => fwd.getD p.1 c₂.apex == p.2)

/-- Pure `Bool` topological check using `findTopoWitness` (no `DecidableEq G` needed). -/
def checkTopoEq {G : Type} : FlatCospan G → FlatCospan G → Bool
  | ⟨a₁, l₁, r₁, p₁⟩, ⟨a₂, l₂, r₂, p₂⟩ =>
    let c₁ := FlatCospan.mk a₁ l₁ r₁ p₁
    let c₂ := FlatCospan.mk a₂ l₂ r₂ p₂
    match findTopoWitness c₁ c₂ with
    | (fwd, inv) => checkBijectionAndLegs c₁ c₂ fwd inv

/-- Pure `Bool` full equality check (topology + concrete phases) for `[DecidableEq G]`. -/
def checkEq {G : Type} [AddCommMonoid G] [DecidableEq G] : FlatCospan G → FlatCospan G → Bool
  | ⟨a₁, l₁, r₁, p₁⟩, ⟨a₂, l₂, r₂, p₂⟩ =>
    let c₁ := FlatCospan.mk a₁ l₁ r₁ p₁
    let c₂ := FlatCospan.mk a₂ l₂ r₂ p₂
    match findConcreteWitness c₁ c₂ with
    | (fwd, inv) =>
      checkBijectionAndLegs c₁ c₂ fwd inv &&
      (List.range a₁).all (fun x =>
        decide (p₂.getD (fwd.getD x 0) 0 = p₁.getD x 0))

theorem toDecoratedCospan_eq_of_witness {G : Type} [AddCommMonoid G] {m n : ℕ}
    {c₁ c₂ : FlatCospan G} (h₁ : Valid m n c₁) (h₂ : Valid m n c₂)
    (fwd inv : List ℕ)
    (htopo : checkBijectionAndLegs c₁ c₂ fwd inv = true)
    (hphase : ∀ x : Fin c₁.apex,
      c₂.label.getD (fwd.getD x.val 0) 0 = c₁.label.getD x.val 0) :
    c₁.toDecoratedCospan h₁ = c₂.toDecoratedCospan h₂ := by
  have hl1 := h₁.left_len
  have hl2 := h₂.left_len
  have hr1 := h₁.right_len
  have hr2 := h₂.right_len
  have hph1 := h₁.label_len
  have hph2 := h₂.label_len
  simp only [checkBijectionAndLegs, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at htopo
  obtain ⟨⟨⟨⟨⟨⟨hap, hflen⟩, hilen⟩, hfwd_ok⟩, hinv_ok⟩, hleft_ok⟩, hright_ok⟩ := htopo
  have hfwd_lt : ∀ x : Fin c₁.apex, fwd.getD x.val c₂.apex < c₂.apex := fun x =>
    (hfwd_ok x.val (List.mem_range.mpr x.isLt)).1
  have hinv_lt : ∀ y : Fin c₂.apex, inv.getD y.val c₁.apex < c₁.apex := fun y =>
    (hinv_ok y.val (List.mem_range.mpr y.isLt)).1
  let e : Fin c₁.apex ≃ Fin c₂.apex :=
    { toFun := fun x => ⟨fwd.getD x.val c₂.apex, hfwd_lt x⟩
      invFun := fun y => ⟨inv.getD y.val c₁.apex, hinv_lt y⟩
      left_inv := fun x => Fin.ext (hfwd_ok x.val (List.mem_range.mpr x.isLt)).2
      right_inv := fun y => Fin.ext (hinv_ok y.val (List.mem_range.mpr y.isLt)).2 }
  dsimp only [toDecoratedCospan, RawCospan.toDecoratedCospan]
  refine decCospan_sound e (fun i => ?_) (fun z => ?_) (fun j => ?_)
  · apply Fin.ext
    have hmem : (c₁.left[i.val]'(by omega), c₂.left[i.val]'(by omega)) ∈ c₁.left.zip c₂.left := by
      have hi : i.val < (c₁.left.zip c₂.left).length := by
        simp [hl1, hl2]
      have := List.getElem_mem hi
      rwa [List.getElem_zip] at this
    exact hleft_ok _ hmem
  · have hz := hphase (e.symm z)
    have hez : (e (e.symm z)).val = z.val := congrArg Fin.val (e.apply_symm_apply z)
    have hfwd_eq : fwd.getD (e.symm z).val 0 = z.val := by
      rw [getD_eq_getElem _ _ _ (by omega)]
      have hfd : fwd.getD (e.symm z).val c₂.apex = fwd[(e.symm z).val]'(by omega) :=
        getD_eq_getElem _ _ _ (by omega)
      exact hfd.symm.trans hez
    rw [hfwd_eq, getD_eq_getElem _ _ _ (by omega), getD_eq_getElem _ _ _ (by omega)] at hz
    exact hz.symm
  · apply Fin.ext
    have hmem : (c₁.right[j.val]'(by omega), c₂.right[j.val]'(by omega)) ∈
        c₁.right.zip c₂.right := by
      have hj : j.val < (c₁.right.zip c₂.right).length := by
        simp [hr1, hr2]
      have := List.getElem_mem hj
      rwa [List.getElem_zip] at this
    exact hright_ok _ hmem

end FlatCospan

/-! ### Reified Spider AST and Soundness Theorems -/

/-- Reified syntax tree for phase-labeled spider / Frobenius PROP diagrams. -/
inductive SpiderExpr (G : Type) : ℕ → ℕ → Type
  | id (n : ℕ) : SpiderExpr G n n
  | comp {m k n : ℕ} (f : SpiderExpr G m k) (g : SpiderExpr G k n) : SpiderExpr G m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : SpiderExpr G m₁ n₁) (g : SpiderExpr G m₂ n₂) :
      SpiderExpr G (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : SpiderExpr G (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : SpiderExpr G m₁ n₁) :
      SpiderExpr G m₂ n₂
  | merge : SpiderExpr G 2 1
  | unit : SpiderExpr G 0 1
  | split : SpiderExpr G 1 2
  | counit : SpiderExpr G 1 0
  | phase (g : G) : SpiderExpr G 1 1
  | spider (g : G) (m n : ℕ) : SpiderExpr G m n

namespace SpiderExpr

/-- Interpretation of a `SpiderExpr G m n` into an arbitrary `PhaseFrobInPROP G P`. -/
def denote {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    {m n : ℕ} → SpiderExpr G m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote F) (g.denote F)
  | _, _, .tensor f g => P.tensor (f.denote F) (g.denote F)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote F)
  | _, _, .merge => F.μ
  | _, _, .unit => F.η
  | _, _, .split => F.δ
  | _, _, .counit => F.ε
  | _, _, .phase g => F.phase g
  | _, _, .spider g m n => F.spider g m n

/-- Fast non-dependent computable normalizer `SpiderExpr G m n → FlatCospan G`. -/
def eval {G : Type} [AddCommMonoid G] : {m n : ℕ} → SpiderExpr G m n → FlatCospan G
  | _, _, .id n => FlatCospan.id n
  | _, _, .comp (k := k) f g => FlatCospan.comp k f.eval g.eval
  | _, _, .tensor f g => FlatCospan.tensor f.eval g.eval
  | _, _, .braid m n => FlatCospan.braid m n
  | _, _, .cast _ _ f => f.eval
  | _, _, .merge => FlatCospan.spider 0 2 1
  | _, _, .unit => FlatCospan.spider 0 0 1
  | _, _, .split => FlatCospan.spider 0 1 2
  | _, _, .counit => FlatCospan.spider 0 1 0
  | _, _, .phase g => FlatCospan.spider g 1 1
  | _, _, .spider g m n => FlatCospan.spider g m n

/-- Every `SpiderExpr.eval` is well-formed and denotes the same morphism via
`DecoratedCospanPROP.elim F`. -/
theorem eval_valid_and_denote {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) :
    ∀ {m n : ℕ} (e : SpiderExpr G m n),
      ∃ h : FlatCospan.Valid m n e.eval,
        e.denote F = (DecoratedCospanPROP.elim F).map (e.eval.toDecoratedCospan h)
  | _, _, .id n =>
    ⟨FlatCospan.valid_id n, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_id]
      exact ((DecoratedCospanPROP.elim F).map_id n).symm⟩
  | _, _, .comp f g => by
    obtain ⟨hf, hdf⟩ := eval_valid_and_denote F f
    obtain ⟨hg, hdg⟩ := eval_valid_and_denote F g
    obtain ⟨hcomp, hdcomp⟩ := FlatCospan.comp_spec hf hg
    refine ⟨hcomp, ?_⟩
    dsimp only [denote, eval]
    rw [hdcomp, (DecoratedCospanPROP.elim F).map_comp, hdf, hdg]
  | _, _, .tensor f g => by
    obtain ⟨hf, hdf⟩ := eval_valid_and_denote F f
    obtain ⟨hg, hdg⟩ := eval_valid_and_denote F g
    refine ⟨FlatCospan.valid_tensor hf hg, ?_⟩
    dsimp only [denote, eval]
    rw [FlatCospan.toDecoratedCospan_tensor, (DecoratedCospanPROP.elim F).map_tensor, hdf, hdg]
  | _, _, .braid m n =>
    ⟨FlatCospan.valid_braid m n, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_braid]
      exact ((DecoratedCospanPROP.elim F).map_braid m n).symm⟩
  | _, _, .cast hm hn f => by
    subst hm; subst hn
    exact eval_valid_and_denote F f
  | _, _, .merge =>
    ⟨FlatCospan.valid_spider 0 2 1, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan,
        PhaseFrobInPROP.spider_zero_phase, SpecialCommFrobInPROP.spider_two_one]⟩
  | _, _, .unit =>
    ⟨FlatCospan.valid_spider 0 0 1, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan,
        PhaseFrobInPROP.spider_zero_phase]
      unfold SpecialCommFrobInPROP.spider
      rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]; rfl⟩
  | _, _, .split =>
    ⟨FlatCospan.valid_spider 0 1 2, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan,
        PhaseFrobInPROP.spider_zero_phase, SpecialCommFrobInPROP.spider_one_two]⟩
  | _, _, .counit =>
    ⟨FlatCospan.valid_spider 0 1 0, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan,
        PhaseFrobInPROP.spider_zero_phase]
      unfold SpecialCommFrobInPROP.spider
      rw [FinSetPROP.mergeN_one, P.id_comp]; rfl⟩
  | _, _, .phase g =>
    ⟨FlatCospan.valid_spider g 1 1, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan,
        PhaseFrobInPROP.spider_one_one]⟩
  | _, _, .spider g m n =>
    ⟨FlatCospan.valid_spider g m n, by
      dsimp only [denote, eval]
      rw [FlatCospan.toDecoratedCospan_spider, DecoratedCospanPROP.elim_map_spiderCospan]⟩

/-- **Concrete Soundness Theorem** (zero `native_decide`): if `FlatCospan.checkEq e₁.eval e₂.eval`
reduces to `true` in the kernel, then `e₁.denote F = e₂.denote F`. -/
theorem sound {G : Type} [AddCommMonoid G] [DecidableEq G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (e₁ e₂ : SpiderExpr G m n)
    (h : FlatCospan.checkEq e₁.eval e₂.eval = true) :
    e₁.denote F = e₂.denote F := by
  obtain ⟨h₁, hd₁⟩ := eval_valid_and_denote F e₁
  obtain ⟨h₂, hd₂⟩ := eval_valid_and_denote F e₂
  rw [hd₁, hd₂]
  congr 1
  generalize he₁ : e₁.eval = c₁ at h h₁ ⊢
  generalize he₂ : e₂.eval = c₂ at h h₂ ⊢
  cases c₁; cases c₂
  unfold FlatCospan.checkEq at h
  dsimp only at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact FlatCospan.toDecoratedCospan_eq_of_witness h₁ h₂ _ _ h.1
    (fun x => h.2 x.val (List.mem_range.mpr x.isLt))

/-- **Symbolic Soundness Theorem**: for arbitrary `[AddCommMonoid G]` (without `DecidableEq G`),
if `FlatCospan.checkTopoEq e₁.eval e₂.eval = true` reduces by kernel `rfl` and vertex phases match
under `FlatCospan.findTopoWitness`, then `e₁.denote F = e₂.denote F`. -/
theorem sound_symbolic {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (e₁ e₂ : SpiderExpr G m n)
    (htopo : FlatCospan.checkTopoEq e₁.eval e₂.eval = true)
    (hphase : ∀ x : Fin e₁.eval.apex,
      e₂.eval.label.getD ((FlatCospan.findTopoWitness e₁.eval e₂.eval).1.getD x.val 0) 0 =
        e₁.eval.label.getD x.val 0) :
    e₁.denote F = e₂.denote F := by
  obtain ⟨h₁, hd₁⟩ := eval_valid_and_denote F e₁
  obtain ⟨h₂, hd₂⟩ := eval_valid_and_denote F e₂
  rw [hd₁, hd₂]
  congr 1
  generalize he₁ : e₁.eval = c₁ at htopo hphase h₁ ⊢
  generalize he₂ : e₂.eval = c₂ at htopo hphase h₂ ⊢
  cases c₁; cases c₂
  exact FlatCospan.toDecoratedCospan_eq_of_witness h₁ h₂ _ _ htopo hphase

/-! ### Reification Proof Combinators -/

theorem sound_of_eq {G : Type} [AddCommMonoid G] [DecidableEq G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : SpiderExpr G m n) (h₁ : lhs = e₁.denote F) (h₂ : rhs = e₂.denote F)
    (heq : FlatCospan.checkEq e₁.eval e₂.eval = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound F e₁ e₂ heq

theorem sound_symbolic_of_eq {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : SpiderExpr G m n) (h₁ : lhs = e₁.denote F) (h₂ : rhs = e₂.denote F)
    (htopo : FlatCospan.checkTopoEq e₁.eval e₂.eval = true)
    (hphase : ∀ x : Fin e₁.eval.apex,
      e₂.eval.label.getD ((FlatCospan.findTopoWitness e₁.eval e₂.eval).1.getD x.val 0) 0 =
        e₁.eval.label.getD x.val 0) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_symbolic F e₁ e₂ htopo hphase

theorem comp_congr {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    {m k n : ℕ} {f : P.Hom m k} {g : P.Hom k n}
    {ef : SpiderExpr G m k} {eg : SpiderExpr G k n}
    (hf : f = ef.denote F) (hg : g = eg.denote F) :
    P.comp f g = (SpiderExpr.comp ef eg).denote F := by
  rw [hf, hg]; rfl

theorem tensor_congr {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    {m₁ n₁ m₂ n₂ : ℕ} {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : SpiderExpr G m₁ n₁} {eg : SpiderExpr G m₂ n₂}
    (hf : f = ef.denote F) (hg : g = eg.denote F) :
    P.tensor f g = (SpiderExpr.tensor ef eg).denote F := by
  rw [hf, hg]; rfl

theorem cast_congr {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : SpiderExpr G m₁ n₁} (hf : f = ef.denote F) :
    homCast hm hn f = (SpiderExpr.cast hm hn ef).denote F := by
  rw [hf]; rfl

theorem unphased_spider_eq_denote {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (m n : ℕ) :
    F.toSpecialCommFrobInPROP.spider m n = (SpiderExpr.spider (0 : G) m n).denote F :=
  (F.spider_zero_phase m n).symm

theorem unphased_bone_eq_denote {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) :
    F.toSpecialCommFrobInPROP.bone = (SpiderExpr.spider (0 : G) 0 0).denote F :=
  (F.spider_zero_phase 0 0).symm

theorem mergeN_eq_denote {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (m : ℕ) :
    FinSetPROP.mergeN F.toCommMonInPROP m = (SpiderExpr.spider (0 : G) m 1).denote F := by
  change FinSetPROP.mergeN F.toCommMonInPROP m = F.spider 0 m 1
  rw [F.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider
  rw [SpecialCommFrobInPROP.splitN_one, P.comp_id]

theorem splitN_eq_denote {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (n : ℕ) :
    SpecialCommFrobInPROP.splitN F.toCommComonInPROP n =
      (SpiderExpr.spider (0 : G) 1 n).denote F := by
  change SpecialCommFrobInPROP.splitN F.toCommComonInPROP n = F.spider 0 1 n
  rw [F.spider_zero_phase]
  unfold SpecialCommFrobInPROP.spider
  rw [FinSetPROP.mergeN_one, P.id_comp]

end SpiderExpr

end CoherenceTheorems

end

/-! ### `MetaM` Reifier and `spider_fuse` Tactic -/

public meta section

open Lean Meta Elab Tactic
open CoherenceTheorems

namespace CoherenceTheorems.SpiderFuse

/-- Context describing the target PROP `P`, phase monoid `G`, and `PhaseFrobInPROP G P` instance
discovered from the goal. -/
structure FrobCtx where
  u : Level
  P : Expr
  G : Expr
  instAdd : Expr
  F : Expr

/-- Result of reifying a morphism expression into `SpiderExpr G m n`. -/
structure ReifyResult where
  m : Expr
  n : Expr
  ast : Expr
  pf : Expr

/-- Extract `(u, P, m, n)` from a morphism type `P.Hom m n`. -/
def extractPROPAndEndpoints (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let ty ← instantiateMVars ty
  let mkRes (P m n : Expr) : MetaM (Level × Expr × Expr × Expr) := do
    let pTy ← whnf (← inferType P)
    let u ← match pTy.getAppFn with
      | .const ``PROP [u] => pure u
      | _ =>
        let l ← getLevel pTy
        match l with
        | .succ (.succ u') => pure u'
        | .succ u' => pure u'
        | _ => pure Level.zero
    return (u, P, m, n)
  match ty.getAppFnArgs with
  | (``PROP.Hom, #[P, m, n]) => mkRes P m n
  | _ =>
    let ty ← whnfR ty
    match ty with
    | .app (.app (.proj ``PROP 0 P) m) n => mkRes P m n
    | _ =>
      match ty.getAppFnArgs with
      | (``PROP.Hom, #[P, m, n]) => mkRes P m n
      | _ =>
        throwError "spider_fuse: expected equality of `P.Hom m n` morphisms, got type `{ty}`"

/-- Scan an expression to discover a `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P` term. -/
partial def findFrobInExpr (u : Level) (P : Expr) (e : Expr) : MetaM (Option FrobCtx) := do
  let fnArgs := e.getAppFnArgs
  match fnArgs with
  | (``PhaseFrobInPROP.phase, #[G, instAdd, _, F, _])
  | (``PhaseFrobInPROP.spider, #[G, instAdd, _, F, _, _, _])
  | (``PhaseFrobInPROP.bone, #[G, instAdd, _, F, _]) =>
    return some { u, P, G, instAdd, F }
  | (``PhaseFrobInPROP.toSpecialCommFrobInPROP, #[G, instAdd, _, F]) =>
    return some { u, P, G, instAdd, F }
  | _ =>
    -- Check if `e` itself has type `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P`.
    let eTy ← try inferType e catch _ => pure (mkSort Level.zero)
    let eTy ← whnfR eTy
    match eTy.getAppFnArgs with
    | (``PhaseFrobInPROP, #[G, instAdd, _]) =>
      return some { u, P, G, instAdd, F := e }
    | (``SpecialCommFrobInPROP, #[_]) =>
      let unitTy := mkConst ``PUnit [Level.succ Level.zero]
      let unitInst ← synthInstance (mkApp (mkConst ``AddCommMonoid [Level.zero]) unitTy)
      let liftedF := mkApp2 (mkConst ``SpecialCommFrobInPROP.toPhaseFrobUnit [u]) P e
      return some { u, P, G := unitTy, instAdd := unitInst, F := liftedF }
    | _ =>
      -- Recurse into subexpressions.
      match e with
      | .app f a =>
        if let some ctx ← findFrobInExpr u P f then return some ctx
        findFrobInExpr u P a
      | _ => return none

/-- Search local context for a `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P` if not directly
found inside the goal terms. -/
def findFrobInLocalCtx (u : Level) (P : Expr) : MetaM (Option FrobCtx) := do
  let lctx ← getLCtx
  -- Prefer `PhaseFrobInPROP` over `SpecialCommFrobInPROP`.
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    match ty.getAppFnArgs with
    | (``PhaseFrobInPROP, #[G, instAdd, P']) =>
      if ← isDefEq P P' then
        return some { u, P, G, instAdd, F := ldecl.toExpr }
    | _ => pure ()
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    match ty.getAppFnArgs with
    | (``SpecialCommFrobInPROP, #[P']) =>
      if ← isDefEq P P' then
        let unitTy := mkConst ``PUnit [Level.succ Level.zero]
        let unitInst ← synthInstance (mkApp (mkConst ``AddCommMonoid [Level.zero]) unitTy)
        let liftedF := mkApp2 (mkConst ``SpecialCommFrobInPROP.toPhaseFrobUnit [u]) P ldecl.toExpr
        return some { u, P, G := unitTy, instAdd := unitInst, F := liftedF }
    | _ => pure ()
  return none

/-- Reify a morphism expression `e : P.Hom m n` into `SpiderExpr ctx.G m n` with an equality proof
`e = ast.denote ctx.F`. -/
partial def reifySpider (ctx : FrobCtx) (e : Expr) (depth : Nat := 128) : MetaM ReifyResult := do
  if depth == 0 then
    throwError "spider_fuse: reification depth exceeded on `{e}`"
  let e ← instantiateMVars e
  match e.getAppFnArgs with
  | (``PROP.id, #[_, n]) =>
    let ast := mkApp2 (mkConst ``SpiderExpr.id) ctx.G n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``PROP.comp, #[_, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let ast := mkApp6 (mkConst ``SpiderExpr.comp) ctx.G rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.comp_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``PROP.tensor, #[_, _, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp7 (mkConst ``SpiderExpr.tensor) ctx.G rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.tensor_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.m,
        some rg.n, some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``PROP.braid, #[_, m, n]) =>
    let ast := mkApp3 (mkConst ``SpiderExpr.braid) ctx.G m n
    let pf ← mkEqRefl e
    let mn ← mkAppM ``HAdd.hAdd #[m, n]
    let nm ← mkAppM ``HAdd.hAdd #[n, m]
    return { m := mn, n := nm, ast, pf }
  | (``homCast, #[_, _, m₂, _, n₂, hm, hn, f]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G rf.m m₂ rf.n n₂ hm hn rf.ast
    let pf ← mkAppOptM ``SpiderExpr.cast_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some m₂, some rf.n,
        some n₂, some hm, some hn, some f, some rf.ast, some rf.pf]
    return { m := m₂, n := n₂, ast, pf }
  | (``CommMonInPROP.μ, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.merge) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 2, n := mkNatLit 1, ast, pf }
  | (``CommMonInPROP.η, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.unit) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 0, n := mkNatLit 1, ast, pf }
  | (``CommComonInPROP.δ, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.split) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 2, ast, pf }
  | (``CommComonInPROP.ε, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.counit) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 0, ast, pf }
  | (``PhaseFrobInPROP.phase, #[_, _, _, _, g]) =>
    let ast := mkApp2 (mkConst ``SpiderExpr.phase) ctx.G g
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 1, ast, pf }
  | (``PhaseFrobInPROP.spider, #[_, _, _, _, g, m, n]) =>
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G g m n
    let pf ← mkEqRefl e
    return { m, n, ast, pf }
  | (``PhaseFrobInPROP.bone, #[_, _, _, _, g]) =>
    let z := mkNatLit 0
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G g z z
    let pf ← mkEqRefl e
    return { m := z, n := z, ast, pf }
  | (``SpecialCommFrobInPROP.spider, #[_, _, m, n]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG m n
    let pf ← mkAppOptM ``SpiderExpr.unphased_spider_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some m, some n]
    return { m, n, ast, pf }
  | (``SpecialCommFrobInPROP.bone, #[_, _]) =>
    let z := mkNatLit 0
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG z z
    let pf ← mkAppOptM ``SpiderExpr.unphased_bone_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F]
    return { m := z, n := z, ast, pf }
  | (``FinSetPROP.mergeN, #[_, _, m]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG m (mkNatLit 1)
    let pf ← mkAppOptM ``SpiderExpr.mergeN_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some m]
    return { m, n := mkNatLit 1, ast, pf }
  | (``SpecialCommFrobInPROP.splitN, #[_, _, n]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG (mkNatLit 1) n
    let pf ← mkAppOptM ``SpiderExpr.splitN_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some n]
    return { m := mkNatLit 1, n, ast, pf }
  | _ =>
    if let some e' ← unfoldDefinition? e then
      reifySpider ctx e' (depth - 1)
    else
      throwError "spider_fuse: cannot reify `{e}` as a spider/Frobenius PROP morphism"

/-- Evaluate a closed `ℕ` expression to a `Nat` value by weak head reduction. -/
partial def exprToNat? (e : Expr) : MetaM (Option ℕ) := do
  let e' ← whnf e
  match e' with
  | .lit (.natVal k) => return some k
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) a =>
    match ← exprToNat? a with
    | some k => return some (k + 1)
    | none => return none
  | _ => return none

/-- Reduce a concrete vertex phase lookup into an explicit sum of `G` expressions (`+` and `0`)
without unfolding abstract `AddCommMonoid G` operations or duplicating `if` branches. -/
partial def reducePhaseSum (G : Expr) (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    let a' ← reducePhaseSum G args[4]!
    let b' ← reducePhaseSum G args[5]!
    return mkAppN e.getAppFn ((args.set! 4 a').set! 5 b')
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isFVar then
    return e
  if e.isAppOfArity ``Zero.zero 2 then
    return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
  let e' ← whnf e
  match e' with
  | .app (.app (.proj ``Add 0 _) a) b =>
    let a' ← reducePhaseSum G a
    let b' ← reducePhaseSum G b
    return ← mkAppM ``HAdd.hAdd #[a', b']
  | .proj ``Zero 0 _ =>
    return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
  | _ =>
    if e'.isAppOfArity ``Add.add 4 then
      let args := e'.getAppArgs
      let a' ← reducePhaseSum G args[2]!
      let b' ← reducePhaseSum G args[3]!
      return ← mkAppM ``HAdd.hAdd #[a', b']
    if e'.isAppOfArity ``HAdd.hAdd 6 then
      let args := e'.getAppArgs
      let a' ← reducePhaseSum G args[4]!
      let b' ← reducePhaseSum G args[5]!
      return mkAppN e'.getAppFn ((args.set! 4 a').set! 5 b')
    if e'.isAppOfArity ``Zero.zero 2 then
      return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
    return e'

/-- Core `TacticM` implementation of `spider_fuse`. -/
def spiderFuseTac : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (ty, lhs, rhs) := target.eq?
      | throwError "spider_fuse: goal must be an equality of PROP morphisms, got `{target}`"
    let (u, P, m, n) ← extractPROPAndEndpoints ty
    let ctx? ← match ← findFrobInExpr u P lhs with
      | some ctx => pure (some ctx)
      | none =>
        match ← findFrobInExpr u P rhs with
        | some ctx => pure (some ctx)
        | none => findFrobInLocalCtx u P
    let some ctx := ctx?
      | throwError "spider_fuse: could not find a `PhaseFrobInPROP` or \
          `SpecialCommFrobInPROP` for `{P}`"
    let r₁ ← reifySpider ctx lhs
    let r₂ ← reifySpider ctx rhs
    let e₁ := r₁.ast
    let e₂ := r₂.ast
    let trueExpr := mkConst ``Bool.true
    -- Try concrete `[DecidableEq G]` kernel `rfl` path first (zero `native_decide`).
    let decInst? ← synthInstance? (mkApp (mkConst ``DecidableEq [Level.succ Level.zero]) ctx.G)
    let eval₁ ← mkAppOptM ``SpiderExpr.eval
      #[some ctx.G, some ctx.instAdd, some m, some n, some e₁]
    let eval₂ ← mkAppOptM ``SpiderExpr.eval
      #[some ctx.G, some ctx.instAdd, some m, some n, some e₂]
    if let some decInst := decInst? then
      let checkExpr ← mkAppOptM ``FlatCospan.checkEq
        #[some ctx.G, some ctx.instAdd, some decInst, some eval₁, some eval₂]
      if ← isDefEq checkExpr trueExpr then
        let reflTrue ← mkEqRefl trueExpr
        let proof ← mkAppOptM ``SpiderExpr.sound_of_eq
          #[some ctx.G, some ctx.instAdd, some decInst, some ctx.P, some ctx.F,
            some m, some n, some lhs, some rhs, some e₁, some e₂,
            some r₁.pf, some r₂.pf, some reflTrue]
        goal.assign proof
        return
    -- Symbolic path: check topology by kernel `rfl`, then discharge vertex phase sums.
    let topoExpr ← mkAppOptM ``FlatCospan.checkTopoEq #[some ctx.G, some eval₁, some eval₂]
    if !(← isDefEq topoExpr trueExpr) then
      throwError "spider_fuse: diagrams are not topologically equivalent \
        (check connectivity and bones)"
    let reflTrue ← mkEqRefl trueExpr
    let apex₁ ← mkAppM ``FlatCospan.apex #[eval₁]
    let wit ← mkAppM ``FlatCospan.findTopoWitness #[eval₁, eval₂]
    let fwd ← mkAppM ``Prod.fst #[wit]
    let lbl₁ ← mkAppM ``FlatCospan.label #[eval₁]
    let lbl₂ ← mkAppM ``FlatCospan.label #[eval₂]
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let mkPhaseEq (x : Expr) : MetaM Expr := do
      let xVal ← mkAppM ``Fin.val #[x]
      let idx ← mkAppM ``List.getD #[fwd, xVal, mkNatLit 0]
      let lhsPh ← mkAppM ``List.getD #[lbl₂, idx, zeroG]
      let rhsPh ← mkAppM ``List.getD #[lbl₁, xVal, zeroG]
      mkEq lhsPh rhsPh
    let finApex₁ := mkApp (mkConst ``Fin) apex₁
    let phaseGoalTy ← withLocalDeclD `x finApex₁ fun x => do
      mkForallFVars #[x] (← mkPhaseEq x)
    let phaseMVar ← mkFreshExprMVar phaseGoalTy
    let proof ← mkAppOptM ``SpiderExpr.sound_symbolic_of_eq
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F,
        some m, some n, some lhs, some rhs, some e₁, some e₂,
        some r₁.pf, some r₂.pf, some reflTrue, some phaseMVar]
    goal.assign proof
    let some nApex ← exprToNat? apex₁
      | throwError "spider_fuse: could not reduce apex count `{apex₁}` to a numeral"
    let finApexLit := mkApp (mkConst ``Fin) (mkNatLit nApex)
    let phaseGoalLit ← withLocalDeclD `x finApexLit fun x => do
      mkForallFVars #[x] (← mkPhaseEq x)
    let phaseMVarId ← phaseMVar.mvarId!.change phaseGoalLit
    let mut cur := phaseMVarId
    let mut leafGoals : List MVarId := []
    for _ in [:nApex] do
      setGoals [cur]
      evalTactic (← `(tactic| apply Fin.cases))
      let gs ← getUnsolvedGoals
      match gs with
      | [g0, gRest] =>
        leafGoals := leafGoals ++ [g0]
        cur := gRest
      | _ => throwError "spider_fuse: unexpected subgoals from `Fin.cases`"
    setGoals [cur]
    evalTactic (← `(tactic| (intro x; exact x.elim0)))
    for sg in leafGoals do
      let sg' ← sg.withContext do
        let ty ← instantiateMVars (← sg.getType)
        let some (_, lhsPh, rhsPh) := ty.eq?
          | throwError "spider_fuse: internal error: expected phase equality, got `{ty}`"
        let lhsNorm ← reducePhaseSum ctx.G lhsPh
        let rhsNorm ← reducePhaseSum ctx.G rhsPh
        sg.change (← mkEq lhsNorm rhsNorm)
      setGoals [sg']
      evalTactic (← `(tactic| simp only [add_zero, zero_add, add_assoc, add_comm, add_left_comm]))
      let rem ← getUnsolvedGoals
      if !rem.isEmpty then
        throwError "spider_fuse: could not close phase equation `{← rem.head!.getType}`"

/-- Reflective decision procedure for special commutative Frobenius and phase-spider equalities
in any `PROP`.

Closes goals built from `P.id`, `P.comp`, `P.tensor`, `P.braid`, `homCast`, `F.μ`, `F.η`, `F.δ`,
`F.ε`, `F.phase`, `F.spider`, `F.bone`, `mergeN`, and `splitN`. Concrete phase monoids with
`DecidableEq G` (including unphased Frobenius algebras via `G = PUnit`) are verified completely in
the kernel via `rfl` (never `native_decide`); symbolic `AddCommMonoid G` phase equations are
verified topologically in the kernel via `rfl` and algebraically via commutative-monoid
normalization. -/
elab "spider_fuse" : tactic => spiderFuseTac

end CoherenceTheorems.SpiderFuse

end

/-! ### Self-Contained Verification Examples -/

section Examples

universe u

open CoherenceTheorems

/-- Example 1: Unphased Frobenius law + commutativity proved automatically by `spider_fuse`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2) =
      P.comp F.μ F.δ := by
  spider_fuse

/-- Example 2: Unphased 2-wire spider fusion `(3, 2) ≫ (2, 3) = (3, 3)`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (F.spider 3 2) (F.spider 2 3) = F.spider 3 3 := by
  spider_fuse

/-- Example 3: Unphased loop elimination (specialness + associativity). -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.comp F.δ (P.tensor F.δ (P.id 1)) : P.Hom 1 3)
      (P.comp (P.tensor (P.id 1) F.μ) F.μ : P.Hom 3 1) = P.id 1 := by
  spider_fuse

/-- Example 4: Concrete phased spider fusion in `ℕ`
(`spider 2 2 2 ≫ spider 5 2 1 = spider 7 2 1`). -/
example {P : PROP.{u}} (F : PhaseFrobInPROP ℕ P) :
    P.comp (F.spider 2 2 2) (F.spider 5 2 1) = F.spider 7 2 1 := by
  spider_fuse

/-- Example 5: Concrete phased spider fusion with disconnected bone preservation in `ℕ`. -/
example {P : PROP.{u}} (F : PhaseFrobInPROP ℕ P) :
    P.tensor (P.comp (F.spider 1 1 2) (F.spider 3 2 1)) (F.bone 4) =
      P.tensor (F.phase 4) (P.comp F.η (P.comp (F.phase 4) F.ε)) := by
  spider_fuse

/-- Example 6: Symbolic `AddCommMonoid G` phase-spider fusion with braiding and phase sliding. -/
example {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) (a b c : G) :
    P.comp (P.tensor (F.phase a) (F.phase b))
      (P.comp F.μ (P.comp (F.phase c) F.δ)) =
    F.spider (c + (a + b)) 2 2 := by
  spider_fuse

end Examples
