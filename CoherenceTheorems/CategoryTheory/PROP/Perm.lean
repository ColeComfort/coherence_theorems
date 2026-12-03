/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Basic

/-!
# The Permutation PROP (`PermPROP`) and Mac Lane's Coherence for PROPs

We define the permutation PROP `PermPROP` (morphisms `m ⟶ n` are bijections `Fin m ≃ Fin n`)
and its dagger upgrade `PermDaggerPROP` (`dagger := Equiv.symm`), and prove its universal
property: **`PermPROP` is the initial PROP** (and `PermDaggerPROP` is the initial dagger PROP).

## Proof strategy (Mac Lane / `cycleRange` induction — zero brute force)
Every permutation `σ : Equiv.Perm (Fin (n + 1))` decomposes uniquely as
`σ = (liftTailPerm (tailPerm σ)).trans (σ 0).cycleRange.symm`.
This defines `permHom P σ : P.Hom n n` by structural recursion on `n` using `moveWire0To P n k`
(`braid 1 k ⊗ id (n - k)`).

Proving `permHom P (σ.trans s_i) = P.comp (permHom P σ) (adjSwap P n i)` splits into four
short cases against `k = σ 0`, each proved inside `P.Obj` with one Mathlib lemma:
1. `i + 1 < k`: `braiding_naturality_right` + IH
2. `k < i`: `whisker_exchange` + IH
3. `i = k`: `hexagon_forward`
4. `i + 1 = k`: Case 3 + `adjSwap_sq`

Since adjacent transpositions generate `Equiv.Perm (Fin n)` (proved directly from the same
`cycleRange` decomposition), `permHom P` is automatically a `PROPFunctor` and unique!
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-! ### Helper equivalences on `Fin` -/

/-- Parallel composition of bijections on `Fin` via `finSumFinEquiv`. -/
def finEquivTensor {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    Fin (m₁ + m₂) ≃ Fin (n₁ + n₂) :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr e₁ e₂)).trans finSumFinEquiv

/-- Block swap bijection `Fin (m + n) ≃ Fin (n + m)` via `finSumFinEquiv`. -/
def finEquivBraid (m n : ℕ) : Fin (m + n) ≃ Fin (n + m) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin n))).trans finSumFinEquiv

theorem finEquivTensor_apply_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (i : Fin m₁) :
    finEquivTensor e₁ e₂ (Fin.castAdd m₂ i) = Fin.castAdd n₂ (e₁ i) := by
  simp [finEquivTensor]

theorem finEquivTensor_apply_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (j : Fin m₂) :
    finEquivTensor e₁ e₂ (Fin.natAdd m₁ j) = Fin.natAdd n₁ (e₂ j) := by
  simp [finEquivTensor]

theorem finEquivBraid_apply_castAdd (m n : ℕ) (i : Fin m) :
    finEquivBraid m n (Fin.castAdd n i) = Fin.natAdd n i := by
  simp [finEquivBraid]

theorem finEquivBraid_apply_natAdd (m n : ℕ) (j : Fin n) :
    finEquivBraid m n (Fin.natAdd m j) = Fin.castAdd m j := by
  simp [finEquivBraid]

/-- `homCast` on `Fin m ≃ Fin n` acts by `Fin.cast` on input and output. -/
theorem homCast_finEquiv {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (e : Fin m₁ ≃ Fin n₁) (x : Fin m₂) :
    homCast (Hom := fun m n => Fin m ≃ Fin n) hm hn e x =
      Fin.cast hn (e (Fin.cast hm.symm x)) := by
  subst hm; subst hn; rfl

theorem finEquivTensor_apply_val {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) (x : Fin (m₁ + m₂)) :
    (finEquivTensor e₁ e₂ x).val =
      if h : x.val < m₁ then (e₁ ⟨x.val, h⟩).val
      else n₁ + (e₂ ⟨x.val - m₁, by omega⟩).val := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp [finEquivTensor_apply_castAdd, i.isLt]
  · simp [finEquivTensor_apply_natAdd]

theorem finEquivBraid_apply_val (m n : ℕ) (x : Fin (m + n)) :
    (finEquivBraid m n x).val =
      if x.val < m then n + x.val else x.val - m := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp [finEquivBraid_apply_castAdd, i.isLt]
  · simp [finEquivBraid_apply_natAdd]

/-! ### The Permutation PROP and Dagger PROP -/

/-- The permutation PROP `PermPROP`: objects are `ℕ`, morphisms `m ⟶ n` are bijections
`Fin m ≃ Fin n`. -/
def PermPROP : PROP.{0} where
  Hom m n := Fin m ≃ Fin n
  id n := Equiv.refl (Fin n)
  comp e₁ e₂ := e₁.trans e₂
  tensor e₁ e₂ := finEquivTensor e₁ e₂
  braid m n := finEquivBraid m n
  id_comp e := Equiv.refl_trans e
  comp_id e := Equiv.trans_refl e
  assoc e₁ e₂ e₃ := Equiv.trans_assoc e₁ e₂ e₃
  tensor_id m n := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finEquivTensor_apply_castAdd]
    · simp [finEquivTensor_apply_natAdd]
  tensor_comp f₁ g₁ f₂ g₂ := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finEquivTensor_apply_castAdd]
    · simp [finEquivTensor_apply_natAdd]
  tensor_assoc f₁ f₂ f₃ := by
    apply Equiv.ext; intro x
    apply Fin.ext
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val]
    split_ifs <;> first
      | rfl
      | omega
      | (rw [Nat.add_assoc]; congr 4; apply Fin.ext; dsimp only; omega)
  tensor_zero_left f := by
    apply Equiv.ext; intro x
    apply Fin.ext
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, Nat.not_lt_zero, ↓reduceDIte,
      Nat.sub_zero, Nat.zero_add]
  tensor_zero_right f := by
    apply Equiv.ext; intro x
    apply Fin.ext
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, x.isLt, ↓reduceDIte]
  braid_natural f g := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finEquivTensor_apply_castAdd, finEquivBraid_apply_castAdd,
        finEquivTensor_apply_natAdd]
    · simp [finEquivTensor_apply_natAdd, finEquivBraid_apply_natAdd,
        finEquivTensor_apply_castAdd]
  braid_symm m n := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
    · simp [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]
  braid_hexagon m n k := by
    apply Equiv.ext; intro x
    apply Fin.ext
    rw [homCast_finEquiv]
    simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast,
      finEquivBraid_apply_val, finEquivTensor_apply_val, Equiv.refl_apply]
    split_ifs <;> omega

/-- The permutation dagger PROP (`dagger := Equiv.symm`). -/
def PermDaggerPROP : DaggerPROP.{0} where
  toPROP := PermPROP
  dagger e := e.symm
  dagger_id _ := rfl
  dagger_comp _ _ := rfl
  dagger_dagger _ := rfl
  dagger_tensor {m₁ n₁ m₂ n₂} e₁ e₂ := by
    let f₁ : Fin m₁ ≃ Fin n₁ := e₁
    let f₂ : Fin m₂ ≃ Fin n₂ := e₂
    change (finEquivTensor f₁ f₂).symm = finEquivTensor f₁.symm f₂.symm
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · rw [finEquivTensor_apply_castAdd]
      apply (finEquivTensor f₁ f₂).injective
      rw [Equiv.apply_symm_apply, finEquivTensor_apply_castAdd, Equiv.apply_symm_apply]
    · rw [finEquivTensor_apply_natAdd]
      apply (finEquivTensor f₁ f₂).injective
      rw [Equiv.apply_symm_apply, finEquivTensor_apply_natAdd, Equiv.apply_symm_apply]
  dagger_braid m n := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · change (finEquivBraid m n).symm (Fin.castAdd m i) = finEquivBraid n m (Fin.castAdd m i)
      rw [finEquivBraid_apply_castAdd]
      apply (finEquivBraid m n).injective
      simp [finEquivBraid_apply_natAdd]
    · change (finEquivBraid m n).symm (Fin.natAdd n j) = finEquivBraid n m (Fin.natAdd n j)
      rw [finEquivBraid_apply_natAdd]
      apply (finEquivBraid m n).injective
      simp [finEquivBraid_apply_castAdd]

/-! ### Constructive `cycleRange` Decomposition of `Equiv.Perm (Fin n)` -/

namespace PermPROP

/-- The adjacent transposition swapping `i` and `i + 1` in `Equiv.Perm (Fin n)`. -/
def adjSwapPerm (n i : ℕ) (hi : i + 1 < n) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i, by omega⟩ ⟨i + 1, hi⟩

/-- The `tailPerm` of `σ : Equiv.Perm (Fin (n + 1))`: compose with `(σ 0).cycleRange` so `0`
is fixed, and restrict to `Fin n`. -/
def tailPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  let τ : Equiv.Perm (Fin (n + 1)) := σ.trans (σ 0).cycleRange
  have h0 : τ 0 = 0 := by simp [τ]
  have h0_symm : τ.symm 0 = 0 := by
    apply τ.injective; simp [h0]
  { toFun := fun j => (τ j.succ).pred (fun h => Fin.succ_ne_zero j (τ.injective (h.trans h0.symm)))
    invFun := fun j =>
      (τ.symm j.succ).pred (fun h => Fin.succ_ne_zero j (τ.symm.injective (h.trans h0_symm.symm)))
    left_inv := fun j => by
      apply Fin.succ_injective
      simp [Fin.succ_pred]
    right_inv := fun j => by
      apply Fin.succ_injective
      simp [Fin.succ_pred] }

theorem tailPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin n) :
    (tailPerm σ j).succ = (σ 0).cycleRange (σ j.succ) := by
  simp [tailPerm, Fin.succ_pred]

/-- `liftTailPerm σ'` acts as identity on wire `0` and as `σ'` on wires `1, ..., n`. -/
def liftTailPerm {n : ℕ} (σ' : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  homCast (Hom := fun m k => Fin m ≃ Fin k) (Nat.add_comm 1 n) (Nat.add_comm 1 n)
    (finEquivTensor (Equiv.refl (Fin 1)) σ')

theorem liftTailPerm_zero {n : ℕ} (σ' : Equiv.Perm (Fin n)) :
    liftTailPerm σ' 0 = 0 := by
  apply Fin.ext
  rw [liftTailPerm, homCast_finEquiv]
  simp [finEquivTensor_apply_val]

theorem liftTailPerm_succ {n : ℕ} (σ' : Equiv.Perm (Fin n)) (j : Fin n) :
    liftTailPerm σ' j.succ = (σ' j).succ := by
  apply Fin.ext
  rw [liftTailPerm, homCast_finEquiv]
  simp [finEquivTensor_apply_val]
  omega

/-- Every permutation `σ : Equiv.Perm (Fin (n + 1))` factors canonically as
`liftTailPerm (tailPerm σ)` followed by `(σ 0).cycleRange.symm`. -/
theorem decompose_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    σ = (liftTailPerm (tailPerm σ)).trans (σ 0).cycleRange.symm := by
  apply Equiv.ext; intro x
  refine Fin.cases ?_ (fun j => ?_) x
  · simp [liftTailPerm_zero]
  · simp only [Equiv.trans_apply, liftTailPerm_succ, tailPerm_succ, Equiv.symm_apply_apply]

theorem tailPerm_refl (n : ℕ) : tailPerm (Equiv.refl (Fin (n + 1))) = Equiv.refl (Fin n) := by
  apply Equiv.ext; intro j
  apply Fin.succ_injective
  simp [tailPerm_succ]

/-! ### Effect of post-composing with an adjacent transposition on `(σ 0, tailPerm σ)` -/

theorem adjSwapPerm_apply_val {n i : ℕ} (hi : i + 1 < n) (x : Fin n) :
    (adjSwapPerm n i hi x).val =
      if x.val = i then i + 1 else if x.val = i + 1 then i else x.val := by
  unfold adjSwapPerm
  by_cases h1 : x = ⟨i, by omega⟩
  · subst h1; simp
  · by_cases h2 : x = ⟨i + 1, hi⟩
    · subst h2
      simp [Equiv.swap_apply_right]
    · have hv1 : x.val ≠ i := fun h => h1 (Fin.ext h)
      have hv2 : x.val ≠ i + 1 := fun h => h2 (Fin.ext h)
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, hv1, hv2]

theorem cycleRange_apply_val {n : ℕ} (k x : Fin (n + 1)) :
    (k.cycleRange x).val =
      if x.val < k.val then x.val + 1 else if x.val = k.val then 0 else x.val := by
  by_cases h1 : x < k
  · have hv : x.val < k.val := h1
    simp [Fin.coe_cycleRange_of_lt h1, hv]
  · by_cases h2 : x = k
    · subst h2; simp
    · have hgt : k < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
      have hv1 : ¬ x.val < k.val := Nat.not_lt.mpr (le_of_lt hgt)
      have hv2 : x.val ≠ k.val := Fin.val_ne_of_ne h2
      simp [Fin.cycleRange_of_gt hgt, hv1, hv2]

theorem cycleRange_symm_trans_adjSwap_eq {n : ℕ} (k : Fin (n + 1)) (hk : k.val + 1 < n + 1) :
    k.cycleRange.symm.trans (adjSwapPerm (n + 1) k.val hk) =
      (⟨k.val + 1, hk⟩ : Fin (n + 1)).cycleRange.symm := by
  apply Equiv.symm_bijective.injective
  apply Equiv.ext; intro x
  have hL : (k.cycleRange.symm.trans (adjSwapPerm (n + 1) k.val hk)).symm x =
      k.cycleRange (adjSwapPerm (n + 1) k.val hk x) := by
    simp [adjSwapPerm]
  rw [hL, Equiv.symm_symm]
  apply Fin.ext
  rw [cycleRange_apply_val, cycleRange_apply_val, adjSwapPerm_apply_val]
  dsimp only
  split_ifs <;> omega

theorem tailPerm_trans_adjSwap_lt {n i : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hik : i + 1 < (σ 0).val) :
    (σ.trans (adjSwapPerm (n + 1) i (by omega))) 0 = σ 0 ∧
      tailPerm (σ.trans (adjSwapPerm (n + 1) i (by omega))) =
        (tailPerm σ).trans (adjSwapPerm n i (by omega)) := by
  have h0 : (σ.trans (adjSwapPerm (n + 1) i (by omega))) 0 = σ 0 := by
    apply Fin.ext
    rw [Equiv.trans_apply, adjSwapPerm_apply_val]
    split_ifs <;> omega
  refine ⟨h0, ?_⟩
  ext j
  have hs := tailPerm_succ (σ.trans (adjSwapPerm (n + 1) i (by omega))) j
  rw [h0] at hs
  have hval := congrArg Fin.val hs
  have hts := congrArg Fin.val (tailPerm_succ σ j)
  simp only [Fin.val_succ, Equiv.trans_apply, cycleRange_apply_val,
    adjSwapPerm_apply_val] at hval hts ⊢
  split_ifs at hval hts ⊢ <;> omega

theorem tailPerm_trans_adjSwap_gt {n i : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hki : (σ 0).val < i) (hi : i + 1 < n + 1) :
    (σ.trans (adjSwapPerm (n + 1) i hi)) 0 = σ 0 ∧
      tailPerm (σ.trans (adjSwapPerm (n + 1) i hi)) =
        (tailPerm σ).trans (adjSwapPerm n (i - 1) (by omega)) := by
  have h0 : (σ.trans (adjSwapPerm (n + 1) i hi)) 0 = σ 0 := by
    apply Fin.ext
    rw [Equiv.trans_apply, adjSwapPerm_apply_val]
    split_ifs <;> omega
  refine ⟨h0, ?_⟩
  ext j
  have hs := tailPerm_succ (σ.trans (adjSwapPerm (n + 1) i hi)) j
  rw [h0] at hs
  have hval := congrArg Fin.val hs
  have hts := congrArg Fin.val (tailPerm_succ σ j)
  simp only [Fin.val_succ, Equiv.trans_apply, cycleRange_apply_val,
    adjSwapPerm_apply_val] at hval hts ⊢
  split_ifs at hval hts ⊢ <;> omega

theorem tailPerm_trans_adjSwap_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hk : (σ 0).val + 1 < n + 1) :
    (σ.trans (adjSwapPerm (n + 1) (σ 0).val hk)) 0 = ⟨(σ 0).val + 1, hk⟩ ∧
      tailPerm (σ.trans (adjSwapPerm (n + 1) (σ 0).val hk)) = tailPerm σ := by
  have h0 : (σ.trans (adjSwapPerm (n + 1) (σ 0).val hk)) 0 = ⟨(σ 0).val + 1, hk⟩ := by
    apply Fin.ext
    rw [Equiv.trans_apply, adjSwapPerm_apply_val]
    simp
  refine ⟨h0, ?_⟩
  ext j
  have hs := tailPerm_succ (σ.trans (adjSwapPerm (n + 1) (σ 0).val hk)) j
  rw [h0] at hs
  have hval := congrArg Fin.val hs
  have hts := congrArg Fin.val (tailPerm_succ σ j)
  have hne : σ j.succ ≠ σ 0 := fun h => Fin.succ_ne_zero j (σ.injective h)
  have hneVal : (σ j.succ).val ≠ (σ 0).val := fun h => hne (Fin.ext h)
  simp only [Fin.val_succ, Equiv.trans_apply, cycleRange_apply_val,
    adjSwapPerm_apply_val] at hval hts ⊢
  split_ifs at hval hts ⊢ <;> omega

theorem tailPerm_trans_adjSwap_pred {n i : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hik : i + 1 = (σ 0).val) :
    (σ.trans (adjSwapPerm (n + 1) i (by omega))) 0 = ⟨i, by omega⟩ ∧
      tailPerm (σ.trans (adjSwapPerm (n + 1) i (by omega))) = tailPerm σ := by
  have h0 : (σ.trans (adjSwapPerm (n + 1) i (by omega))) 0 = ⟨i, by omega⟩ := by
    apply Fin.ext
    rw [Equiv.trans_apply, adjSwapPerm_apply_val]
    dsimp only
    split_ifs <;> omega
  refine ⟨h0, ?_⟩
  ext j
  have hs := tailPerm_succ (σ.trans (adjSwapPerm (n + 1) i (by omega))) j
  rw [h0] at hs
  have hval := congrArg Fin.val hs
  have hts := congrArg Fin.val (tailPerm_succ σ j)
  have hne : σ j.succ ≠ σ 0 := fun h => Fin.succ_ne_zero j (σ.injective h)
  have hneVal : (σ j.succ).val ≠ (σ 0).val := fun h => hne (Fin.ext h)
  simp only [Fin.val_succ, Equiv.trans_apply, cycleRange_apply_val,
    adjSwapPerm_apply_val] at hval hts ⊢
  split_ifs at hval hts ⊢ <;> omega

/-! ### Adjacent Transpositions Generate `Equiv.Perm (Fin n)` -/

/-- Induction principle on `Equiv.Perm (Fin n)`: any property holding for `Equiv.refl` and
preserved under post-composition with adjacent swaps holds for all permutations. -/
theorem perm_induction_adjSwap {n : ℕ} (motive : Equiv.Perm (Fin n) → Prop)
    (hrefl : motive (Equiv.refl (Fin n)))
    (hstep : ∀ (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i + 1 < n),
      motive σ → motive (σ.trans (adjSwapPerm n i hi))) :
    ∀ σ : Equiv.Perm (Fin n), motive σ := by
  induction n with
  | zero =>
    intro σ
    have h : σ = Equiv.refl (Fin 0) := by ext x; exact x.elim0
    rwa [h]
  | succ n ih =>
    have hlift : ∀ σ' : Equiv.Perm (Fin n), motive (liftTailPerm σ') := by
      refine ih (fun σ' => motive (liftTailPerm σ')) ?_ ?_
      · have h1 : liftTailPerm (Equiv.refl (Fin n)) = Equiv.refl (Fin (n + 1)) := by
          apply Equiv.ext; intro x
          refine Fin.cases ?_ (fun j => ?_) x
          · simp [liftTailPerm_zero]
          · simp [liftTailPerm_succ]
        rwa [h1]
      · intro σ' i hi hσ'
        have hcomp : liftTailPerm (σ'.trans (adjSwapPerm n i hi)) =
            (liftTailPerm σ').trans (adjSwapPerm (n + 1) (i + 1) (by omega)) := by
          apply Equiv.ext; intro x
          refine Fin.cases ?_ (fun j => ?_) x
          · apply Fin.ext
            simp [liftTailPerm_zero, adjSwapPerm_apply_val]
          · apply Fin.ext
            simp only [liftTailPerm_succ, Equiv.trans_apply, Fin.val_succ, adjSwapPerm_apply_val]
            split_ifs <;> omega
        rw [hcomp]
        exact hstep _ (i + 1) (by omega) hσ'
    have hmove : ∀ (σ' : Equiv.Perm (Fin n)) (k : ℕ) (hk : k < n + 1),
        motive ((liftTailPerm σ').trans (⟨k, hk⟩ : Fin (n + 1)).cycleRange.symm) := by
      intro σ' k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (n + 1)).cycleRange.symm = Equiv.refl _ := by
          rw [Fin.cycleRange_mk_zero hk]; rfl
        rw [h0, Equiv.trans_refl]
        exact hlift σ'
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        have hstepEq : (liftTailPerm σ').trans (⟨k + 1, hk⟩ : Fin (n + 1)).cycleRange.symm =
            ((liftTailPerm σ').trans (⟨k, by omega⟩ : Fin (n + 1)).cycleRange.symm).trans
              (adjSwapPerm (n + 1) k hk) := by
          rw [Equiv.trans_assoc]
          congr 1
          exact (cycleRange_symm_trans_adjSwap_eq ⟨k, by omega⟩ hk).symm
        rw [hstepEq]
        exact hstep _ k hk hprev
    intro σ
    rw [decompose_eq σ]
    exact hmove (tailPerm σ) (σ 0).val (σ 0).isLt

/-! ### Building Permutations in an Arbitrary PROP `P` -/

/-- Lift an `n`-wire morphism to an `(n + 1)`-wire morphism by tensoring with `id 1` on the left. -/
def liftTail (P : PROP.{u}) {n : ℕ} (f : P.Hom n n) : P.Hom (n + 1) (n + 1) :=
  homCast (Nat.add_comm 1 n) (Nat.add_comm 1 n) (P.tensor (P.id 1) f)

/-- Move wire `0` past the next `k` wires to position `k`: `(braid 1 k) ⊗ id (n - k)`. -/
def moveWire0To (P : PROP.{u}) (n : ℕ) (k : Fin (n + 1)) : P.Hom (n + 1) (n + 1) :=
  homCast (by omega) (by omega) (P.tensor (P.braid 1 k.val) (P.id (n - k.val)))

/-- Single adjacent transposition swapping wires `i` and `i + 1` among `n` wires. -/
def adjSwap (P : PROP.{u}) (n i : ℕ) (hi : i + 1 < n) : P.Hom n n :=
  homCast (by omega) (by omega)
    (P.tensor (P.tensor (P.id i) (P.braid 1 1)) (P.id (n - (i + 2))))

/-- Canonical interpretation of any `σ : Equiv.Perm (Fin n)` inside an arbitrary PROP `P`,
defined recursively via the `cycleRange` decomposition. -/
def permHom (P : PROP.{u}) : ∀ {n : ℕ}, Equiv.Perm (Fin n) → P.Hom n n
  | 0, _ => P.id 0
  | n + 1, σ => P.comp (liftTail P (permHom P (tailPerm σ))) (moveWire0To P n (σ 0))

/-! ### Clean `homCast` & Whiskering Helpers in `P.Obj` -/

theorem homCast_comp {P : PROP.{u}} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hk : k₁ = k₂)
    (f : P.Hom m₁ n₁) (g : P.Hom n₁ k₁) :
    P.comp (homCast hm hn f) (homCast hn hk g) = homCast hm hk (P.comp f g) := by
  subst hm; subst hn; subst hk; rfl

theorem homCast_id {P : PROP.{u}} {m n : ℕ} (h : m = n) :
    homCast h h (P.id m) = P.id n := by
  subst h; rfl

theorem homCast_tensor {P : PROP.{u}} {m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂')
    (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor (homCast hm₁ hn₁ f) (homCast hm₂ hn₂ g) =
      homCast (congrArg₂ (· + ·) hm₁ hm₂) (congrArg₂ (· + ·) hn₁ hn₂) (P.tensor f g) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂; rfl

theorem homCast_tensor_left {P : PROP.{u}} {m₁ m₁' n₁ n₁' m₂ n₂ : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor (homCast hm₁ hn₁ f) g =
      homCast (congrArg (· + m₂) hm₁) (congrArg (· + n₂) hn₁) (P.tensor f g) := by
  subst hm₁; subst hn₁; rfl

theorem homCast_tensor_right {P : PROP.{u}} {m₁ n₁ m₂ m₂' n₂ n₂' : ℕ}
    (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂') (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor f (homCast hm₂ hn₂ g) =
      homCast (congrArg (m₁ + ·) hm₂) (congrArg (n₁ + ·) hn₂) (P.tensor f g) := by
  subst hm₂; subst hn₂; rfl

theorem liftTail_id (P : PROP.{u}) (n : ℕ) :
    liftTail P (P.id n) = P.id (n + 1) := by
  unfold liftTail
  rw [P.tensor_id, homCast_id]

theorem liftTail_comp (P : PROP.{u}) {n : ℕ} (f g : P.Hom n n) :
    P.comp (liftTail P f) (liftTail P g) = liftTail P (P.comp f g) := by
  unfold liftTail
  rw [homCast_comp, P.tensor_comp, P.id_comp]

theorem braid_zero_right (P : PROP.{u}) (m : ℕ) :
    P.braid m 0 = homCast (Nat.add_zero m).symm (Nat.zero_add m).symm (P.id m) := by
  rw [PROP.homCast_eq_eqToHom]
  change (β_ (⟨m⟩ : P.Obj) (𝟙_ P.Obj)).hom =
    eqToHom (congrArg PROP.Obj.mk (Nat.add_zero m)) ≫ 𝟙 (⟨m⟩ : P.Obj) ≫
      eqToHom (congrArg PROP.Obj.mk (Nat.zero_add m).symm)
  rw [braiding_tensorUnit_right]
  simp only [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso, eqToIso, Category.id_comp,
    eqToHom_trans]

theorem moveWire0To_zero (P : PROP.{u}) (n : ℕ) :
    moveWire0To P n 0 = P.id (n + 1) := by
  unfold moveWire0To
  generalize_proofs _ h1 h2
  simp only [Fin.val_zero, Nat.sub_zero] at h1 h2 ⊢
  rw [braid_zero_right, homCast_tensor_left, homCast_trans, P.tensor_id, homCast_id]

theorem adjSwap_sq (P : PROP.{u}) (n i : ℕ) (hi : i + 1 < n) :
    P.comp (adjSwap P n i hi) (adjSwap P n i hi) = P.id n := by
  unfold adjSwap
  rw [homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.braid_symm, P.id_comp,
    P.tensor_id, P.tensor_id, homCast_id]

/-- Re-associate a triple tensor product in `P` via `homCast`. -/
theorem tensor_assoc_symm (P : PROP.{u}) {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : P.Hom m₁ n₁) (f₂ : P.Hom m₂ n₂) (f₃ : P.Hom m₃ n₃) :
    P.tensor (P.tensor f₁ f₂) f₃ =
      homCast (Nat.add_assoc m₁ m₂ m₃).symm (Nat.add_assoc n₁ n₂ n₃).symm
        (P.tensor f₁ (P.tensor f₂ f₃)) := by
  rw [← P.tensor_assoc, homCast_trans, homCast_rfl]

/-- Split `adjSwap P (a + b) i` into `adjSwap P a i ⊗ id b` when `i + 1 < a`. -/
theorem adjSwap_split_right (P : PROP.{u}) {a b n i : ℕ} (hab : a + b = n) (hia : i + 1 < a) :
    adjSwap P n i (by omega) =
      homCast hab hab (P.tensor (adjSwap P a i hia) (P.id b)) := by
  unfold adjSwap
  rw [homCast_tensor_left, homCast_trans]
  rw [tensor_assoc_symm P (P.tensor (P.id i) (P.braid 1 1)) (P.id (a - (i + 2))) (P.id b)]
  rw [homCast_trans, P.tensor_id]
  have hsub : a - (i + 2) + b = n - (i + 2) := by omega
  have hid : P.id (a - (i + 2) + b) = homCast hsub.symm hsub.symm (P.id (n - (i + 2))) := by
    rw [homCast_id]
  rw [hid, homCast_tensor_right, homCast_trans]

/-- Split `adjSwap P (a + b) i` into `id a ⊗ adjSwap P b (i - a)` when `a ≤ i`. -/
theorem adjSwap_split_left (P : PROP.{u}) {a b n i : ℕ} (hab : a + b = n)
    (hai : a ≤ i) (hi : i + 1 < n) :
    adjSwap P n i hi =
      homCast hab hab (P.tensor (P.id a) (adjSwap P b (i - a) (by omega))) := by
  unfold adjSwap
  rw [homCast_tensor_right, homCast_trans]
  rw [← P.tensor_assoc (P.id a) (P.tensor (P.id (i - a)) (P.braid 1 1)) (P.id (b - (i - a + 2)))]
  rw [homCast_trans]
  rw [← P.tensor_assoc (P.id a) (P.id (i - a)) (P.braid 1 1)]
  rw [homCast_tensor_left, homCast_trans, P.tensor_id]
  have h1 : a + (i - a) = i := by omega
  have h2 : b - (i - a + 2) = n - (i + 2) := by omega
  have hid1 : P.id (a + (i - a)) = homCast h1.symm h1.symm (P.id i) := by rw [homCast_id]
  have hid2 : P.id (b - (i - a + 2)) = homCast h2.symm h2.symm (P.id (n - (i + 2))) := by
    rw [homCast_id]
  rw [hid1, hid2, homCast_tensor_left, homCast_tensor, homCast_trans]

/-- Case 1: an adjacent swap strictly left of `k` slides back through `moveWire0To`. -/
theorem moveWire0To_comp_adjSwap_lt (P : PROP.{u}) (n : ℕ) (k : Fin (n + 1)) (i : ℕ)
    (hik : i + 1 < k.val) :
    P.comp (moveWire0To P n k) (adjSwap P (n + 1) i (by omega)) =
      P.comp (liftTail P (adjSwap P n i (by omega))) (moveWire0To P n k) := by
  have hklt := k.isLt
  have h1 : (k.val + 1) + (n - k.val) = n + 1 := by omega
  have h2 : k.val + 1 = k.val + 1 := rfl
  have h3 : k.val + (n - k.val) = n := by omega
  -- Split `adjSwap P (n+1) i` into `(adjSwap P k i ⊗ id 1) ⊗ id (n - k)`.
  rw [adjSwap_split_right P h1 (by omega : i + 1 < k.val + 1)]
  rw [adjSwap_split_right P h2 hik]
  rw [homCast_tensor_left, homCast_trans]
  -- Split `adjSwap P n i` on RHS into `adjSwap P k i ⊗ id (n - k)`.
  rw [adjSwap_split_right P h3 hik]
  -- Rewrite LHS using `braid_natural` on `P.braid 1 k.val`.
  unfold moveWire0To liftTail
  rw [homCast_comp, P.tensor_comp, ← P.braid_natural, P.id_comp]
  -- Rewrite RHS into the same `(id 1 ⊗ adjSwap P k i) ⊗ id (n - k)` followed by `moveWire0To`.
  rw [homCast_tensor_right, homCast_trans]
  rw [← P.tensor_assoc (P.id 1) (adjSwap P k.val i hik) (P.id (n - k.val)), homCast_trans]
  rw [homCast_comp, P.tensor_comp, P.id_comp]

/-- Case 2: an adjacent swap strictly right of `k` slides back through `moveWire0To`. -/
theorem moveWire0To_comp_adjSwap_gt (P : PROP.{u}) (n : ℕ) (k : Fin (n + 1)) (i : ℕ)
    (hki : k.val < i) (hi : i + 1 < n + 1) :
    P.comp (moveWire0To P n k) (adjSwap P (n + 1) i hi) =
      P.comp (liftTail P (adjSwap P n (i - 1) (by omega))) (moveWire0To P n k) := by
  have h1 : (k.val + 1) + (n - k.val) = n + 1 := by omega
  have h2 : k.val + (n - k.val) = n := by omega
  rw [adjSwap_split_left P h1 (by omega) hi]
  rw [adjSwap_split_left P h2 (by omega) (by omega)]
  have heqIdx : i - (k.val + 1) = i - 1 - k.val := by omega
  unfold moveWire0To liftTail
  rw [homCast_comp, P.tensor_comp, P.comp_id, P.id_comp]
  rw [homCast_tensor_right, homCast_trans]
  rw [← P.tensor_assoc (P.id 1) (P.id k.val) (adjSwap P (n - k.val) (i - 1 - k.val) (by omega))]
  rw [homCast_trans, P.tensor_id]
  rw [homCast_comp, P.tensor_comp, P.id_comp, P.comp_id]
  have heqSwap : adjSwap P (n - k.val) (i - (k.val + 1)) (by omega) =
      adjSwap P (n - k.val) (i - 1 - k.val) (by omega) := by
    congr 1
  rw [heqSwap]

/-- Case 3: moving wire `0` to `k` then swapping `(k, k + 1)` moves wire `0` to `k + 1`. -/
theorem moveWire0To_comp_adjSwap_eq (P : PROP.{u}) (n : ℕ) (k : Fin (n + 1))
    (hk : k.val + 1 < n + 1) :
    P.comp (moveWire0To P n k) (adjSwap P (n + 1) k.val hk) =
      moveWire0To P n ⟨k.val + 1, hk⟩ := by
  let m := n - (k.val + 1)
  have hnm : 1 + m = n - k.val := by omega
  have hidSplit : P.id (n - k.val) = homCast hnm hnm (P.tensor (P.id 1) (P.id m)) := by
    rw [P.tensor_id, homCast_id]
  have h2 : (1 + k.val + 1) + m = n + 1 := by omega
  -- Split `adjSwap P (n+1) k` as `(id k ⊗ braid 1 1) ⊗ id m`.
  have hadj : adjSwap P (n + 1) k.val hk =
      homCast (by omega : (k.val + 1 + 1) + m = n + 1) (by omega)
        (P.tensor (homCast (Nat.add_assoc k.val 1 1).symm rfl (P.tensor (P.id k.val) (P.braid 1 1)))
          (P.id m)) := by
    unfold adjSwap
    rw [homCast_tensor_left, homCast_trans]
    have hm' : n + 1 - (k.val + 2) = m := by omega
    have hmid : P.id (n + 1 - (k.val + 2)) = homCast hm'.symm hm'.symm (P.id m) := by
      rw [homCast_id]
    rw [hmid, homCast_tensor_right, homCast_trans]
  -- Split `moveWire0To P n k` as `(braid 1 k ⊗ id 1) ⊗ id m`.
  have hmove : moveWire0To P n k =
      homCast h2 (by omega : (k.val + 1 + 1) + m = n + 1)
        (P.tensor (P.tensor (P.braid 1 k.val) (P.id 1)) (P.id m)) := by
    unfold moveWire0To
    rw [hidSplit, homCast_tensor_right, homCast_trans]
    rw [← P.tensor_assoc (P.braid 1 k.val) (P.id 1) (P.id m), homCast_trans]
  rw [hmove, hadj, homCast_comp, P.tensor_comp, P.id_comp, ← P.braid_hexagon 1 k.val 1]
  rw [homCast_tensor_left, homCast_trans]
  rfl

/-- Case 4: moving wire `0` to `i + 1` then swapping `(i, i + 1)` moves wire `0` back to `i`. -/
theorem moveWire0To_comp_adjSwap_pred (P : PROP.{u}) (n i : ℕ) (hi : i + 1 < n + 1) :
    P.comp (moveWire0To P n ⟨i + 1, hi⟩) (adjSwap P (n + 1) i hi) =
      moveWire0To P n ⟨i, by omega⟩ := by
  rw [← moveWire0To_comp_adjSwap_eq P n ⟨i, by omega⟩ hi, P.assoc, adjSwap_sq, P.comp_id]

/-! ### Main Homomorphism Theorem for `permHom` -/

/-- `permHom P` preserves identities. -/
theorem permHom_refl (P : PROP.{u}) (n : ℕ) : permHom P (Equiv.refl (Fin n)) = P.id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [permHom, Equiv.refl_apply, tailPerm_refl, ih, liftTail_id, moveWire0To_zero,
      P.id_comp]

/-- Core step: post-composing any permutation `σ` with an adjacent transposition `adjSwapPerm`
corresponds in `P` to post-composing `permHom P σ` with `adjSwap P n i`. -/
theorem permHom_trans_adjSwap (P : PROP.{u}) :
    ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : ℕ) (hi : i + 1 < n),
      permHom P (σ.trans (adjSwapPerm n i hi)) = P.comp (permHom P σ) (adjSwap P n i hi)
  | 0, _, _, hi => by omega
  | n + 1, σ, i, hi => by
    by_cases hlt : i + 1 < (σ 0).val
    · -- Case 1: `i + 1 < σ 0`
      obtain ⟨h0, htail⟩ := tailPerm_trans_adjSwap_lt σ hlt
      simp only [permHom, h0, htail]
      rw [permHom_trans_adjSwap P (tailPerm σ) i (by omega)]
      rw [← liftTail_comp, P.assoc, ← moveWire0To_comp_adjSwap_lt P n (σ 0) i hlt, ← P.assoc]
    · by_cases hgt : (σ 0).val < i
      · -- Case 2: `σ 0 < i`
        obtain ⟨h0, htail⟩ := tailPerm_trans_adjSwap_gt σ hgt hi
        simp only [permHom, h0, htail]
        rw [permHom_trans_adjSwap P (tailPerm σ) (i - 1) (by omega)]
        rw [← liftTail_comp, P.assoc, ← moveWire0To_comp_adjSwap_gt P n (σ 0) i hgt hi, ← P.assoc]
      · by_cases heq : i = (σ 0).val
        · -- Case 3: `i = σ 0`
          subst heq
          obtain ⟨h0, htail⟩ := tailPerm_trans_adjSwap_eq σ hi
          simp only [permHom, h0, htail]
          rw [P.assoc, moveWire0To_comp_adjSwap_eq P n (σ 0) hi]
        · -- Case 4: `i + 1 = σ 0`
          have hpred : i + 1 = (σ 0).val := by omega
          obtain ⟨h0, htail⟩ := tailPerm_trans_adjSwap_pred σ hpred
          simp only [permHom, h0, htail]
          have hσ0 : σ 0 = ⟨i + 1, hi⟩ := Fin.ext hpred.symm
          rw [P.assoc, hσ0, moveWire0To_comp_adjSwap_pred P n i hi]

/-- `permHom P` sends `adjSwapPerm` to `adjSwap`. -/
theorem permHom_adjSwapPerm (P : PROP.{u}) (n i : ℕ) (hi : i + 1 < n) :
    permHom P (adjSwapPerm n i hi) = adjSwap P n i hi := by
  have h := permHom_trans_adjSwap P (Equiv.refl (Fin n)) i hi
  simpa [permHom_refl, P.id_comp] using h

/-- `permHom P` is functorial: `permHom P (σ.trans τ) = P.comp (permHom P σ) (permHom P τ)`. -/
theorem permHom_trans (P : PROP.{u}) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permHom P (σ.trans τ) = P.comp (permHom P σ) (permHom P τ) := by
  refine perm_induction_adjSwap
    (fun τ => permHom P (σ.trans τ) = P.comp (permHom P σ) (permHom P τ))
    ?_ ?_ τ
  · rw [Equiv.trans_refl, permHom_refl, P.comp_id]
  · intro τ i hi ih
    rw [← Equiv.trans_assoc, permHom_trans_adjSwap, ih, permHom_trans_adjSwap, P.assoc]

/-- `permHom P` preserves `liftTail`. -/
theorem permHom_liftTailPerm (P : PROP.{u}) {n : ℕ} (σ' : Equiv.Perm (Fin n)) :
    permHom P (liftTailPerm σ') = liftTail P (permHom P σ') := by
  have h0 : liftTailPerm σ' 0 = 0 := liftTailPerm_zero σ'
  have ht : tailPerm (liftTailPerm σ') = σ' := by
    apply Equiv.ext; intro j
    apply Fin.succ_injective
    rw [tailPerm_succ, h0, Fin.cycleRange_zero, Equiv.Perm.coe_one, id_eq, liftTailPerm_succ]
  simp only [permHom, h0, ht, moveWire0To_zero, P.comp_id]

/-- `permHom P` maps `finEquivTensor (refl a) τ` to `P.tensor (P.id a) (permHom P τ)`. -/
theorem permHom_tensor_id_left (P : PROP.{u}) (a : ℕ) {b : ℕ} (τ : Equiv.Perm (Fin b)) :
    permHom P (finEquivTensor (Equiv.refl (Fin a)) τ) = P.tensor (P.id a) (permHom P τ) := by
  refine perm_induction_adjSwap
    (fun τ => permHom P (finEquivTensor (Equiv.refl (Fin a)) τ) = P.tensor (P.id a) (permHom P τ))
    ?_ ?_ τ
  · have h : finEquivTensor (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) = Equiv.refl (Fin (a + b)) :=
      PermPROP.tensor_id a b
    rw [h, permHom_refl, permHom_refl, P.tensor_id]
  · intro τ i hi ih
    have hcomp : finEquivTensor (Equiv.refl (Fin a)) (τ.trans (adjSwapPerm b i hi)) =
        (finEquivTensor (Equiv.refl (Fin a)) τ).trans (adjSwapPerm (a + b) (a + i) (by omega)) := by
      apply Equiv.ext; intro x
      refine Fin.addCases (fun u => ?_) (fun v => ?_) x
      · apply Fin.ext
        simp only [finEquivTensor_apply_castAdd, Equiv.refl_apply, Equiv.trans_apply,
          Fin.val_castAdd, adjSwapPerm_apply_val]
        split_ifs <;> omega
      · apply Fin.ext
        simp only [finEquivTensor_apply_natAdd, Equiv.trans_apply, Fin.val_natAdd,
          adjSwapPerm_apply_val]
        split_ifs <;> omega
    rw [hcomp, permHom_trans_adjSwap, ih, permHom_trans_adjSwap]
    rw [adjSwap_split_left P rfl (Nat.le_add_right a i) (by omega), homCast_rfl]
    rw [P.tensor_comp, P.id_comp]
    congr 2
    simp only [Nat.add_sub_cancel_left]

/-- `permHom P` maps `finEquivTensor σ (refl b)` to `P.tensor (permHom P σ) (P.id b)`. -/
theorem permHom_tensor_id_right (P : PROP.{u}) {a : ℕ} (σ : Equiv.Perm (Fin a)) (b : ℕ) :
    permHom P (finEquivTensor σ (Equiv.refl (Fin b))) = P.tensor (permHom P σ) (P.id b) := by
  refine perm_induction_adjSwap
    (fun σ => permHom P (finEquivTensor σ (Equiv.refl (Fin b))) = P.tensor (permHom P σ) (P.id b))
    ?_ ?_ σ
  · have h : finEquivTensor (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) = Equiv.refl (Fin (a + b)) :=
      PermPROP.tensor_id a b
    rw [h, permHom_refl, permHom_refl, P.tensor_id]
  · intro σ i hi ih
    have hcomp : finEquivTensor (σ.trans (adjSwapPerm a i hi)) (Equiv.refl (Fin b)) =
        (finEquivTensor σ (Equiv.refl (Fin b))).trans (adjSwapPerm (a + b) i (by omega)) := by
      apply Equiv.ext; intro x
      refine Fin.addCases (fun u => ?_) (fun v => ?_) x
      · apply Fin.ext
        simp only [finEquivTensor_apply_castAdd, Equiv.trans_apply, Fin.val_castAdd,
          adjSwapPerm_apply_val]
      · apply Fin.ext
        simp only [finEquivTensor_apply_natAdd, Equiv.refl_apply, Equiv.trans_apply,
          Fin.val_natAdd, adjSwapPerm_apply_val]
        split_ifs <;> omega
    rw [hcomp, permHom_trans_adjSwap, ih, permHom_trans_adjSwap]
    rw [adjSwap_split_right P rfl hi, homCast_rfl, P.tensor_comp, P.comp_id]

/-- `permHom P` preserves parallel tensor products of permutations. -/
theorem permHom_tensor (P : PROP.{u}) {a b : ℕ} (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)) :
    permHom P (finEquivTensor σ τ) = P.tensor (permHom P σ) (permHom P τ) := by
  have h : finEquivTensor σ τ =
      (finEquivTensor σ (Equiv.refl (Fin b))).trans (finEquivTensor (Equiv.refl (Fin a)) τ) := by
    have ht := PermPROP.tensor_comp σ (Equiv.refl (Fin a)) (Equiv.refl (Fin b)) τ
    simpa [PermPROP] using ht.symm
  rw [h, permHom_trans, permHom_tensor_id_right, permHom_tensor_id_left, P.tensor_comp,
    P.comp_id, P.id_comp]

/-- `permHom P` sends `finEquivBraid m n` to `P.braid m n` (up to `homCast` on `m + n = n + m`). -/
theorem permHom_braid (P : PROP.{u}) (m n : ℕ) :
    permHom P (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n m)
      (finEquivBraid m n)) = homCast rfl (Nat.add_comm n m) (P.braid m n) := by
  induction m with
  | zero =>
    have hperm : homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n 0)
        (finEquivBraid 0 n) = Equiv.refl (Fin (0 + n)) := by
      apply Equiv.ext; intro x; apply Fin.ext
      rw [homCast_finEquiv]
      simp only [Fin.val_cast, finEquivBraid_apply_val, Equiv.refl_apply]
      split_ifs <;> omega
    rw [hperm, permHom_refl]
    have hb0 : P.braid 0 n = homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n) := by
      have hs := P.braid_symm n 0
      rw [braid_zero_right] at hs
      have hs' := congrArg
        (fun f => P.comp (homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n)) f) hs
      rw [← P.assoc, homCast_comp, P.id_comp, homCast_id, P.id_comp, P.comp_id] at hs'
      exact hs'
    rw [hb0, homCast_trans, homCast_id]
  | succ m ih =>
    have hstep : homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n (m + 1))
        (finEquivBraid (m + 1) n) =
        homCast (Hom := fun a b => Fin a ≃ Fin b)
          (by omega : 1 + (m + n) = m + 1 + n) (by omega : 1 + (m + n) = m + 1 + n)
          ((finEquivTensor (Equiv.refl (Fin 1))
            (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n m)
              (finEquivBraid m n))).trans
            (homCast (Hom := fun a b => Fin a ≃ Fin b)
              (by omega : 1 + n + m = 1 + (m + n)) (by omega : n + 1 + m = 1 + (m + n))
              (finEquivTensor (finEquivBraid 1 n) (Equiv.refl (Fin m))))) := by
      apply Equiv.ext; intro x; apply Fin.ext
      rw [homCast_finEquiv, homCast_finEquiv]
      simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast,
        finEquivBraid_apply_val, finEquivTensor_apply_val, Equiv.refl_apply]
      split_ifs <;> omega
    have hcast_perm : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
        permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
          homCast h h (permHom P σ) := by
      rintro a _ rfl σ; rfl
    rw [hstep, hcast_perm, permHom_trans, permHom_tensor_id_left, ih]
    have hbraid1 : ∀ k : ℕ,
        permHom P (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm k 1)
          (finEquivBraid 1 k)) = homCast rfl (Nat.add_comm k 1) (P.braid 1 k) := by
      intro k
      have hk : homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm k 1)
          (finEquivBraid 1 k) =
          homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_comm k 1) (Nat.add_comm k 1)
            (Fin.last k).cycleRange.symm := by
        apply Equiv.ext; intro x; apply Fin.ext
        rw [homCast_finEquiv, homCast_finEquiv]
        simp only [Fin.val_cast, finEquivBraid_apply_val]
        have hx : (Fin.last k).cycleRange.symm (Fin.cast (Nat.add_comm 1 k) x) =
            if h : x.val < 1 then Fin.last k else ⟨x.val - 1, by omega⟩ := by
          apply (Fin.last k).cycleRange.injective
          rw [Equiv.apply_symm_apply]
          apply Fin.ext
          split_ifs with h
          · simp only [Fin.cycleRange_self, Fin.val_zero, Fin.val_cast]; omega
          · rw [cycleRange_apply_val]
            simp only [Fin.val_last, Fin.val_cast]
            split_ifs <;> omega
        rw [hx]
        split_ifs with h
        · simp only [Fin.val_last]; omega
        · simp
      rw [hk, hcast_perm]
      have h0 : (Fin.last k).cycleRange.symm 0 = Fin.last k := Fin.cycleRange_symm_zero _
      have ht : tailPerm (Fin.last k).cycleRange.symm = Equiv.refl (Fin k) := by
        apply Equiv.ext; intro j
        apply Fin.succ_injective
        rw [tailPerm_succ, h0, Equiv.apply_symm_apply, Equiv.refl_apply]
      simp only [permHom, h0, ht, permHom_refl, liftTail_id, P.id_comp]
      unfold moveWire0To
      dsimp only [Fin.last]
      have hid : P.id (k - k) =
          homCast (Nat.sub_self k).symm (Nat.sub_self k).symm (P.id 0) := (homCast_id _).symm
      rw [hid, homCast_tensor_right, homCast_trans]
      have hz := P.tensor_zero_right (P.braid 1 k)
      rw [homCast_eq_iff] at hz
      rw [hz, homCast_trans, homCast_trans]
    have hmove1 : permHom P (homCast (Hom := fun a b => Fin a ≃ Fin b)
          (by omega : 1 + n + m = 1 + (m + n)) (by omega : n + 1 + m = 1 + (m + n))
          (finEquivTensor (finEquivBraid 1 n) (Equiv.refl (Fin m)))) =
        homCast (by omega : 1 + n + m = 1 + (m + n)) (by omega : n + 1 + m = 1 + (m + n))
          (P.tensor (P.braid 1 n) (P.id m)) := by
      have hsplit : homCast (Hom := fun a b => Fin a ≃ Fin b)
          (by omega : 1 + n + m = 1 + (m + n)) (by omega : n + 1 + m = 1 + (m + n))
          (finEquivTensor (finEquivBraid 1 n) (Equiv.refl (Fin m))) =
          homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : (1 + n) + m = 1 + (m + n))
            (by omega : (1 + n) + m = 1 + (m + n))
            (finEquivTensor
              (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n 1) (finEquivBraid 1 n))
              (Equiv.refl (Fin m))) := by
        apply Equiv.ext; intro x; apply Fin.ext
        rw [homCast_finEquiv, homCast_finEquiv]
        simp only [Fin.val_cast, finEquivTensor_apply_val, homCast_finEquiv, Equiv.refl_apply]
        split_ifs
        · congr 2
        · omega
      rw [hsplit, hcast_perm, permHom_tensor_id_right, hbraid1 n,
        homCast_tensor_left, homCast_trans]
    rw [hmove1]
    -- Combine `(id 1 ⊗ braid m n)` and `(braid 1 n ⊗ id m)` using `hexagon_reverse` in `P.Obj`.
    rw [PROP.homCast_eq_eqToHom (f := P.comp _ _),
      PROP.homCast_eq_eqToHom (f := P.braid m n),
      PROP.homCast_eq_eqToHom (f := P.tensor (P.braid 1 n) (P.id m)),
      PROP.homCast_eq_eqToHom (f := P.braid (m + 1) n)]
    have hhex := BraidedCategory.hexagon_reverse (C := P.Obj) ⟨1⟩ ⟨m⟩ ⟨n⟩
    have h1m : (⟨1 + m⟩ : P.Obj) = ⟨m + 1⟩ := PROP.obj_ext P (Nat.add_comm 1 m)
    have hbraid_cast : ∀ {a₁ a₂ b₁ b₂ : P.Obj} (ha : a₁ = a₂) (hb : b₁ = b₂),
        (β_ a₂ b₂).hom = eqToHom (congrArg₂ (· ⊗ ·) ha.symm hb.symm) ≫ (β_ a₁ b₁).hom ≫
          eqToHom (congrArg₂ (· ⊗ ·) hb ha) := by
      rintro a _ b _ rfl rfl; simp
    have hbm := hbraid_cast h1m (rfl : (⟨n⟩ : P.Obj) = ⟨n⟩)
    change eqToHom _ ≫
        (((⟨1⟩ : P.Obj) ◁ (eqToHom rfl ≫ (β_ (⟨m⟩ : P.Obj) ⟨n⟩).hom ≫ eqToHom _)) ≫
        (eqToHom _ ≫ ((β_ (⟨1⟩ : P.Obj) ⟨n⟩).hom ▷ (⟨m⟩ : P.Obj)) ≫ eqToHom _)) ≫ eqToHom _ =
      eqToHom rfl ≫ (β_ (⟨m + 1⟩ : P.Obj) ⟨n⟩).hom ≫ eqToHom _
    have hlhs : eqToHom (congrArg PROP.Obj.mk (by omega : m + 1 + n = 1 + (m + n))) ≫
        (((⟨1⟩ : P.Obj) ◁ (eqToHom rfl ≫ (β_ (⟨m⟩ : P.Obj) ⟨n⟩).hom ≫
          eqToHom (congrArg PROP.Obj.mk (Nat.add_comm n m)))) ≫
        (eqToHom (congrArg PROP.Obj.mk (by omega : 1 + (m + n) = 1 + n + m)) ≫
          ((β_ (⟨1⟩ : P.Obj) ⟨n⟩).hom ▷ (⟨m⟩ : P.Obj)) ≫
          eqToHom (congrArg PROP.Obj.mk (by omega : n + 1 + m = 1 + (m + n))))) ≫
        eqToHom (congrArg PROP.Obj.mk (by omega : 1 + (m + n) = m + 1 + n)) =
        eqToHom (congrArg PROP.Obj.mk (by omega : m + 1 + n = 1 + (m + n))) ≫
          ((⟨1⟩ : P.Obj) ◁ (β_ (⟨m⟩ : P.Obj) ⟨n⟩).hom ≫ (α_ (⟨1⟩ : P.Obj) ⟨n⟩ ⟨m⟩).inv ≫
            (β_ (⟨1⟩ : P.Obj) ⟨n⟩).hom ▷ (⟨m⟩ : P.Obj)) ≫
          eqToHom (congrArg PROP.Obj.mk (by omega : n + 1 + m = m + 1 + n)) := by
      simp only [whiskerLeft_comp, eqToHom_refl, Category.id_comp, PROP.eqToHom_whiskerLeft,
        Category.assoc, eqToHom_trans, eqToHom_trans_assoc, PROP.associator_eqToIso, eqToIso.inv]
    rw [hlhs, ← hhex, hbm]
    simp only [PROP.associator_eqToIso, eqToIso.inv, Category.assoc, eqToHom_trans,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

/-! ### Initiality of `PermPROP` and `PermDaggerPROP` -/

/-- Convert any `e : Fin m ≃ Fin n` into a morphism `P.Hom m n` via `permHom P`. -/
def elimMap (P : PROP.{u}) {m n : ℕ} (e : Fin m ≃ Fin n) : P.Hom m n :=
  have h : m = n := by simpa using Fintype.card_congr e
  homCast rfl h (permHom P (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl h.symm e))

theorem elimMap_eq_permHom (P : PROP.{u}) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    elimMap P σ = permHom P σ :=
  rfl

/-- **Mac Lane's Coherence / Initiality of `PermPROP`**: for every PROP `P`, there is a
canonical `PROPFunctor PermPROP P`. -/
def elim (P : PROP.{u}) : PROPFunctor PermPROP P where
  map e := elimMap P e
  map_id n := by
    change elimMap P (Equiv.refl (Fin n)) = P.id n
    exact permHom_refl P n
  map_comp {m n k} f g := by
    have hmn : m = n := by simpa using Fintype.card_congr f
    have hnk : n = k := by simpa using Fintype.card_congr g
    subst hmn; subst hnk
    exact permHom_trans P f g
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    have h1 : m₁ = n₁ := by simpa using Fintype.card_congr f
    have h2 : m₂ = n₂ := by simpa using Fintype.card_congr g
    subst h1; subst h2
    exact permHom_tensor P f g
  map_braid m n := by
    unfold elimMap
    change homCast rfl (Nat.add_comm m n)
      (permHom P (homCast (Hom := fun a b => Fin a ≃ Fin b) rfl (Nat.add_comm n m)
        (finEquivBraid m n))) = P.braid m n
    rw [permHom_braid, homCast_trans, homCast_rfl]

/-- **Uniqueness**: `PermPROP.elim P` is the unique `PROPFunctor` from `PermPROP` to `P`. -/
theorem elim_unique (P : PROP.{u}) (F : PROPFunctor PermPROP P) : F = elim P := by
  ext m n e
  have hmn : m = n := by simpa using Fintype.card_congr e
  subst hmn
  let σ : Equiv.Perm (Fin m) := e
  change F.map (m := m) (n := m) σ = permHom P σ
  refine perm_induction_adjSwap (fun τ => F.map (m := m) (n := m) τ = permHom P τ) ?_ ?_ σ
  · exact (F.map_id m).trans (permHom_refl P m).symm
  · intro τ i hi ih
    have hc : F.map (m := m) (n := m) (τ.trans (adjSwapPerm m i hi)) =
        P.comp (F.map (m := m) (n := m) τ) (F.map (m := m) (n := m) (adjSwapPerm m i hi)) :=
      F.map_comp (f := (τ : PermPROP.Hom m m)) (g := (adjSwapPerm m i hi : PermPROP.Hom m m))
    rw [hc, ih, permHom_trans_adjSwap]
    congr 1
    -- Show `F.map (adjSwapPerm m i hi) = adjSwap P m i hi`.
    have hadj : (adjSwapPerm m i hi : PermPROP.Hom m m) =
        homCast (Hom := PermPROP.Hom) (by omega : i + (1 + 1) + (m - (i + 2)) = m)
          (by omega) (PermPROP.tensor (PermPROP.tensor (PermPROP.id i) (PermPROP.braid 1 1))
            (PermPROP.id (m - (i + 2)))) := by
      change adjSwapPerm m i hi =
        homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : i + (1 + 1) + (m - (i + 2)) = m)
          (by omega) (finEquivTensor (finEquivTensor (Equiv.refl (Fin i)) (finEquivBraid 1 1))
            (Equiv.refl (Fin (m - (i + 2)))))
      ext x
      rw [homCast_finEquiv]
      simp only [Fin.val_cast, adjSwapPerm_apply_val, finEquivTensor_apply_val,
        finEquivBraid_apply_val, Equiv.refl_apply]
      split_ifs <;> omega
    rw [hadj, F.map_homCast, F.map_tensor, F.map_tensor, F.map_id, F.map_braid, F.map_id]
    rfl

end PermPROP

namespace PermDaggerPROP

/-- **Initiality of `PermDaggerPROP`**: for every `DaggerPROP P`, `PermPROP.elim P.toPROP`
automatically preserves `†` (every wire permutation is unitary!). -/
def elim (P : DaggerPROP.{u}) : DaggerPROPFunctor PermDaggerPROP P where
  toPROPFunctor := PermPROP.elim P.toPROP
  map_dagger {m n} e := by
    have hmn : m = n := by simpa using Fintype.card_congr e
    subst hmn
    change PermPROP.permHom P.toPROP e.symm = P.dagger (PermPROP.permHom P.toPROP e)
    refine PermPROP.perm_induction_adjSwap
      (fun σ => PermPROP.permHom P.toPROP σ.symm = P.dagger (PermPROP.permHom P.toPROP σ))
      ?_ ?_ e
    · simp [PermPROP.permHom_refl, P.dagger_id]
    · intro σ i hi ih
      have hsymm : (σ.trans (PermPROP.adjSwapPerm m i hi)).symm =
          (PermPROP.adjSwapPerm m i hi).trans σ.symm := by
        ext x
        simp [PermPROP.adjSwapPerm]
      rw [hsymm, PermPROP.permHom_trans, PermPROP.permHom_trans_adjSwap, P.dagger_comp, ← ih]
      congr 1
      rw [PermPROP.permHom_adjSwapPerm]
      unfold PermPROP.adjSwap
      have hdcast : ∀ {a b : ℕ} (h : a = b) (f : P.Hom a a),
          P.dagger (homCast h h f) = homCast h h (P.dagger f) := by
        rintro a _ rfl f; rfl
      rw [hdcast, P.dagger_tensor, P.dagger_tensor, P.dagger_id, P.dagger_braid, P.dagger_id]

end PermDaggerPROP


/-! ### Canonical Middle-Swap Wiring (`midSwap`) -/

section MidSwap

universe v

/-- Canonical middle-swap wire isomorphism `(a + b) + (c + d) ⟶ (a + c) + (b + d)` swapping
the inner two blocks of widths `b` and `c`. -/
def midSwap (P : PROP.{u}) (a b c d : ℕ) :
    P.Hom ((a + b) + (c + d)) ((a + c) + (b + d)) :=
  homCast (by omega : a + ((b + c) + d) = (a + b) + (c + d))
    (by omega : a + ((c + b) + d) = (a + c) + (b + d))
    (P.tensor (P.id a) (P.tensor (P.braid b c) (P.id d)))

theorem midSwap_perm_apply_val (a b c d : ℕ) (x : Fin ((a + b) + (c + d))) :
    (DFunLike.coe (F := Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)))
      (midSwap PermPROP a b c d) x).val =
      if x.val < a then x.val
      else if x.val < a + b then c + x.val
      else if x.val < a + b + c then x.val - b
      else x.val := by
  change (homCast (Hom := fun m n => Fin m ≃ Fin n)
      (by omega : a + ((b + c) + d) = (a + b) + (c + d))
      (by omega : a + ((c + b) + d) = (a + c) + (b + d))
      (finEquivTensor (Equiv.refl (Fin a))
        (finEquivTensor (finEquivBraid b c) (Equiv.refl (Fin d)))) x).val = _
  rw [homCast_finEquiv]
  simp only [Fin.val_cast, finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
  have hx := x.isLt
  split_ifs <;> omega

theorem map_midSwap {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q) (a b c d : ℕ) :
    F.map (midSwap P a b c d) = midSwap Q a b c d := by
  unfold midSwap
  rw [F.map_homCast, F.map_tensor, F.map_tensor, F.map_id, F.map_braid, F.map_id]

theorem elim_midSwap (P : PROP.{u}) (a b c d : ℕ) :
    (PermPROP.elim P).map (midSwap PermPROP a b c d) = midSwap P a b c d :=
  map_midSwap (PermPROP.elim P) a b c d

theorem midSwap_invol (P : PROP.{u}) (a b c d : ℕ) :
    P.comp (midSwap P a b c d) (midSwap P a c b d) = P.id ((a + b) + (c + d)) := by
  unfold midSwap
  rw [homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.braid_symm, P.id_comp,
    P.tensor_id, P.tensor_id, homCast_id]

theorem dagger_midSwap (P : DaggerPROP.{u}) (a b c d : ℕ) :
    P.dagger (midSwap P.toPROP a b c d) = midSwap P.toPROP a c b d := by
  unfold midSwap
  rw [homCast_dagger, P.dagger_tensor, P.dagger_tensor, P.dagger_id, P.dagger_braid, P.dagger_id]

theorem midSwap_natural (P : PROP.{u})
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (fa : P.Hom a₁ a₂) (fb : P.Hom b₁ b₂) (fc : P.Hom c₁ c₂) (fd : P.Hom d₁ d₂) :
    P.comp (P.tensor (P.tensor fa fb) (P.tensor fc fd)) (midSwap P a₂ b₂ c₂ d₂) =
      P.comp (midSwap P a₁ b₁ c₁ d₁) (P.tensor (P.tensor fa fc) (P.tensor fb fd)) := by
  have h1 : P.tensor (P.tensor fa fb) (P.tensor fc fd) =
      homCast (by omega : a₁ + ((b₁ + c₁) + d₁) = (a₁ + b₁) + (c₁ + d₁))
        (by omega : a₂ + ((b₂ + c₂) + d₂) = (a₂ + b₂) + (c₂ + d₂))
        (P.tensor fa (P.tensor (P.tensor fb fc) fd)) := by
    have ha := P.tensor_assoc fa fb (P.tensor fc fd)
    have hb := P.tensor_assoc fb fc fd
    rw [← hb, PermPROP.homCast_tensor_right] at ha
    rw [homCast_eq_iff] at ha
    simpa [homCast_trans] using ha
  have h2 : P.tensor (P.tensor fa fc) (P.tensor fb fd) =
      homCast (by omega : a₁ + ((c₁ + b₁) + d₁) = (a₁ + c₁) + (b₁ + d₁))
        (by omega : a₂ + ((c₂ + b₂) + d₂) = (a₂ + c₂) + (b₂ + d₂))
        (P.tensor fa (P.tensor (P.tensor fc fb) fd)) := by
    have ha := P.tensor_assoc fa fc (P.tensor fb fd)
    have hb := P.tensor_assoc fc fb fd
    rw [← hb, PermPROP.homCast_tensor_right] at ha
    rw [homCast_eq_iff] at ha
    simpa [homCast_trans] using ha
  rw [h1, h2]
  unfold midSwap
  rw [homCast_comp, homCast_comp, P.tensor_comp, P.tensor_comp, P.tensor_comp, P.tensor_comp,
    P.comp_id, P.id_comp, P.comp_id, P.id_comp, P.braid_natural]

end MidSwap

end CoherenceTheorems
