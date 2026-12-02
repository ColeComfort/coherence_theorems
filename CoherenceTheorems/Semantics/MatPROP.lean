/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Algebra.Frobenius
public import CoherenceTheorems.Algebra.SelfDualPROP

/-!
# Matrix PROPs: Additive (`MatAddPROP`) and Tensor-Power (`QuditMatPROP`)

This file constructs the two fundamental matrix PROPs used in graphical linear algebra
(Interacting Hopf Algebras) and quantum circuits / ZX-calculus:

1. **Additive matrix PROP** `MatAddPROP R`:
   - `Hom m n := Matrix (Fin n) (Fin m) R`
   - `comp f g := g * f`, `id n := 1`, `tensor` via block diagonal `Matrix.fromBlocks`,
     `braid` via permutation matrices of `finEquivBraid`
   - Dagger versions `MatAddDaggerPROP R` (`conjTranspose`) and
     `MatAddTransposeDaggerPROP R` (`transpose`)
   - Canonical commutative monoid, cocommutative comonoid, and bialgebra structure on `1`

2. **Tensor-power (Kronecker) matrix PROP** `QuditMatPROP R d`:
   - `Hom m n := Matrix (Fin (d ^ n)) (Fin (d ^ m)) R`
   - `comp f g := g * f`, `id n := 1`, `tensor` via Kronecker product reindexed through
     `quditProdEquiv`, `braid` swapping the two tensor factors
   - Dagger version `QuditMatDaggerPROP R d` (`conjTranspose`)
   - `SelfDualCompactCategory (QuditMatPROP R d).Obj` and
     `SelfDualDaggerCompactCategory (QuditMatDaggerPROP R d).toPROP.Obj` via the unnormalized
     Bell state `quditCup` and Bell effect `quditCap`, with scalar loop equal to `d ^ n • 1`
   - Concrete qubit gates (`X`, `Z`, `H`, `CNOT`) with `CNOT * CNOT = 1` and `3-CNOT = SWAP`
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

/-! ### Permutation Matrices and `homCast` Helpers -/

/-- The permutation matrix associated to a bijection `e : Fin m ≃ Fin n`, acting on column
vectors by sending basis vector `e_j` to `e_{e j}`. -/
def permMatrix (R : Type u) [CommSemiring R] {m n : ℕ} (e : Fin m ≃ Fin n) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if i = e j then 1 else 0

@[simp]
theorem permMatrix_apply (R : Type u) [CommSemiring R] {m n : ℕ}
    (e : Fin m ≃ Fin n) (i : Fin n) (j : Fin m) :
    permMatrix R e i j = if i = e j then 1 else 0 :=
  rfl

@[simp]
theorem permMatrix_refl (R : Type u) [CommSemiring R] (n : ℕ) :
    permMatrix R (Equiv.refl (Fin n)) = 1 := by
  ext i j
  simp only [permMatrix_apply, Equiv.refl_apply, Matrix.one_apply]
  split_ifs <;> simp_all

theorem mul_permMatrix {R : Type u} [CommSemiring R] {m n k : ℕ}
    (A : Matrix (Fin k) (Fin n) R) (e : Fin m ≃ Fin n) (i : Fin k) (j : Fin m) :
    (A * permMatrix R e) i j = A i (e j) := by
  simp [Matrix.mul_apply, permMatrix]

theorem permMatrix_mul_left {R : Type u} [CommSemiring R] {m n k : ℕ}
    (e : Fin n ≃ Fin k) (A : Matrix (Fin n) (Fin m) R) (i : Fin k) (j : Fin m) :
    (permMatrix R e * A) i j = A (e.symm i) j := by
  have h : ∀ x : Fin n, (if i = e x then (1 : R) else 0) * A x j =
      if x = e.symm i then A x j else 0 := by
    intro x
    by_cases hx : x = e.symm i
    · subst hx; simp
    · have hi : i ≠ e x := fun h => hx (e.symm_apply_eq.mpr h).symm
      simp [hx, hi]
  simp [Matrix.mul_apply, permMatrix, h]

theorem permMatrix_mul (R : Type u) [CommSemiring R] {m n k : ℕ}
    (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin k) :
    permMatrix R e₂ * permMatrix R e₁ = permMatrix R (e₁.trans e₂) := by
  ext i j
  rw [mul_permMatrix]
  simp only [permMatrix_apply, Equiv.trans_apply]
  split_ifs <;> simp_all

theorem permMatrix_transpose (R : Type u) [CommSemiring R] {m n : ℕ} (e : Fin m ≃ Fin n) :
    (permMatrix R e)ᵀ = permMatrix R e.symm := by
  ext i j
  simp only [Matrix.transpose_apply, permMatrix_apply]
  by_cases h : i = e.symm j
  · subst h; simp
  · have h' : j ≠ e i := fun heq => h (e.symm_apply_eq.mpr heq).symm
    simp [h, h']

theorem permMatrix_conjTranspose (R : Type u) [CommSemiring R] [StarRing R]
    {m n : ℕ} (e : Fin m ≃ Fin n) :
    (permMatrix R e)ᴴ = permMatrix R e.symm := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  by_cases h : i = e.symm j
  · subst h; simp
  · have h' : j ≠ e i := fun heq => h (e.symm_apply_eq.mpr heq).symm
    simp [h, h']

/-- Evaluation of `homCast` on any `ℕ`-indexed matrix family `Matrix (Fin (f n)) (Fin (f m)) R`. -/
theorem homCast_matrix {R : Type u} (f : ℕ → ℕ) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A : Matrix (Fin (f n₁)) (Fin (f m₁)) R)
    (i : Fin (f n₂)) (j : Fin (f m₂)) :
    homCast (Hom := fun m n => Matrix (Fin (f n)) (Fin (f m)) R) hm hn A i j =
      A (Fin.cast (congrArg f hn.symm) i) (Fin.cast (congrArg f hm.symm) j) := by
  subst hm; subst hn; rfl

/-! ### 1. Additive Matrix PROP (`MatAddPROP`) -/

section MatAdd

variable (R : Type u) [CommSemiring R]

/-- Block-diagonal direct sum of matrices `f ⊕ g` on `Fin (m₁ + m₂) → Fin (n₁ + n₂)`. -/
def addTensor {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R) :
    Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks f 0 0 g)

/-- Block wire-swap permutation matrix for `MatAddPROP R`. -/
def addBraid (m n : ℕ) : Matrix (Fin (n + m)) (Fin (m + n)) R :=
  permMatrix R (finEquivBraid m n)

theorem addTensor_apply_castAdd_castAdd {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (i : Fin n₁) (j : Fin m₁) :
    addTensor f g (Fin.castAdd n₂ i) (Fin.castAdd m₂ j) = f i j := by
  simp [addTensor]

theorem addTensor_apply_castAdd_natAdd {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (i : Fin n₁) (j : Fin m₂) :
    addTensor f g (Fin.castAdd n₂ i) (Fin.natAdd m₁ j) = 0 := by
  simp [addTensor]

theorem addTensor_apply_natAdd_castAdd {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (i : Fin n₂) (j : Fin m₁) :
    addTensor f g (Fin.natAdd n₁ i) (Fin.castAdd m₂ j) = 0 := by
  simp [addTensor]

theorem addTensor_apply_natAdd_natAdd {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (i : Fin n₂) (j : Fin m₂) :
    addTensor f g (Fin.natAdd n₁ i) (Fin.natAdd m₁ j) = g i j := by
  simp [addTensor]

theorem addTensor_apply_val {R : Type u} [CommSemiring R] {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (i : Fin (n₁ + n₂)) (j : Fin (m₁ + m₂)) :
    addTensor f g i j =
      if hi : i.val < n₁ then
        if hj : j.val < m₁ then f ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m₁ then 0
        else g ⟨i.val - n₁, by omega⟩ ⟨j.val - m₁, by omega⟩ := by
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp [addTensor_apply_castAdd_castAdd, i₁.isLt, j₁.isLt]
  · simp [addTensor_apply_castAdd_natAdd, i₁.isLt]
  · simp [addTensor_apply_natAdd_castAdd, j₁.isLt]
  · simp [addTensor_apply_natAdd_natAdd]

theorem addTensor_permMatrix {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    addTensor (permMatrix R e₁) (permMatrix R e₂) = permMatrix R (finEquivTensor e₁ e₂) := by
  ext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp [addTensor_apply_castAdd_castAdd, finEquivTensor_apply_castAdd]
  · simp [addTensor_apply_castAdd_natAdd, finEquivTensor_apply_natAdd, Fin.ext_iff]
    omega
  · simp [addTensor_apply_natAdd_castAdd, finEquivTensor_apply_castAdd, Fin.ext_iff]
    omega
  · simp [addTensor_apply_natAdd_natAdd, finEquivTensor_apply_natAdd]

/-- The additive matrix PROP over a commutative semiring `R`.
Morphisms `m ⟶ n` are `n × m` matrices over `R`, composition is `g * f`, and tensor product is
block-diagonal direct sum `f ⊕ g`. -/
def MatAddPROP : PROP.{u} where
  Hom m n := Matrix (Fin n) (Fin m) R
  id n := 1
  comp f g := g * f
  tensor f g := addTensor f g
  braid m n := addBraid R m n
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm
  tensor_id m n := by
    simp [addTensor, Matrix.fromBlocks_one]
  tensor_comp f₁ g₁ f₂ g₂ := by
    simp [addTensor, Matrix.fromBlocks_multiply]
  tensor_assoc f₁ f₂ f₃ := by
    ext i j
    rw [homCast_matrix id]
    simp only [addTensor_apply_val, Fin.val_cast]
    split_ifs <;> first
      | rfl
      | omega
      | (congr 1 <;> apply Fin.ext <;> dsimp only <;> omega)
  tensor_zero_left f := by
    ext i j
    rw [homCast_matrix id]
    simp only [Fin.val_cast, addTensor_apply_val, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  tensor_zero_right f := by
    ext i j
    rw [homCast_matrix id]
    simp only [Fin.val_cast, addTensor_apply_val, i.isLt, j.isLt, ↓reduceDIte]
  braid_natural {m₁ n₁ m₂ n₂} f g := by
    ext i j
    rw [addBraid, permMatrix_mul_left, addBraid, mul_permMatrix]
    have hsymm : (finEquivBraid n₁ n₂).symm = finEquivBraid n₂ n₁ := by
      apply Equiv.ext; intro x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · apply (finEquivBraid n₁ n₂).injective
        simp [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
      · apply (finEquivBraid n₁ n₂).injective
        simp [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]
    rw [hsymm]
    refine Fin.addCases (fun i₂ => ?_) (fun i₁ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [finEquivBraid_apply_castAdd, addTensor_apply_natAdd_castAdd,
        addTensor_apply_castAdd_natAdd]
    · simp [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd,
        addTensor_apply_natAdd_natAdd, addTensor_apply_castAdd_castAdd]
    · simp [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd,
        addTensor_apply_castAdd_castAdd, addTensor_apply_natAdd_natAdd]
    · simp [finEquivBraid_apply_natAdd, addTensor_apply_castAdd_natAdd,
        addTensor_apply_natAdd_castAdd]
  braid_symm m n := by
    rw [addBraid, addBraid, permMatrix_mul]
    have h : (finEquivBraid m n).trans (finEquivBraid n m) = Equiv.refl (Fin (m + n)) :=
      PermPROP.braid_symm m n
    rw [h, permMatrix_refl]
  braid_hexagon m n k := by
    ext i j
    change homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R)
        (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (addBraid R m (n + k)) i j =
      (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R)
          (Nat.add_assoc n m k).symm rfl
          (addTensor (1 : Matrix (Fin n) (Fin n) R) (addBraid R m k)) *
        addTensor (addBraid R m n) (1 : Matrix (Fin k) (Fin k) R)) i j
    rw [homCast_matrix id]
    have h1 : (1 : Matrix (Fin n) (Fin n) R) = permMatrix R (Equiv.refl (Fin n)) :=
      (permMatrix_refl R n).symm
    have h2 : (1 : Matrix (Fin k) (Fin k) R) = permMatrix R (Equiv.refl (Fin k)) :=
      (permMatrix_refl R k).symm
    rw [h1, h2, addBraid, addBraid, addBraid, addTensor_permMatrix, addTensor_permMatrix]
    have hcast : homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R)
        (Nat.add_assoc n m k).symm rfl
        (permMatrix R (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k))) =
        permMatrix R (homCast (Hom := fun a b => Fin a ≃ Fin b)
          (Nat.add_assoc n m k).symm rfl
          (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k))) := by
      ext a b
      rw [homCast_matrix id, permMatrix_apply, permMatrix_apply, homCast_finEquiv]
      simp
    rw [hcast, permMatrix_mul]
    have hhex := PermPROP.braid_hexagon m n k
    have hhex' : homCast (Hom := fun a b => Fin a ≃ Fin b)
        (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (finEquivBraid m (n + k)) =
        (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).trans
          (homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_assoc n m k).symm rfl
            (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k))) := hhex
    rw [← hhex', permMatrix_apply, permMatrix_apply, homCast_finEquiv]
    simp [Fin.ext_iff]

/-- The additive matrix dagger PROP with conjugate transpose `Aᴴ`. -/
def MatAddDaggerPROP [StarRing R] : DaggerPROP.{u} where
  toPROP := MatAddPROP R
  dagger A := Aᴴ
  dagger_id n := Matrix.conjTranspose_one
  dagger_comp f g := Matrix.conjTranspose_mul g f
  dagger_dagger f := Matrix.conjTranspose_conjTranspose f
  dagger_tensor f g := by
    let f' : Matrix (Fin _) (Fin _) R := f
    let g' : Matrix (Fin _) (Fin _) R := g
    change (addTensor f' g')ᴴ = addTensor f'ᴴ g'ᴴ
    ext i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [Matrix.conjTranspose_apply, addTensor_apply_castAdd_castAdd,
        addTensor_apply_castAdd_natAdd, addTensor_apply_natAdd_castAdd,
        addTensor_apply_natAdd_natAdd]
  dagger_braid m n := by
    change (addBraid R m n)ᴴ = addBraid R n m
    rw [addBraid, addBraid, permMatrix_conjTranspose]
    exact congrArg (permMatrix R) (PermDaggerPROP.dagger_braid m n)

/-- The additive matrix dagger PROP with plain transpose `Aᵀ`,
available for any `CommSemiring R`. -/
def MatAddTransposeDaggerPROP : DaggerPROP.{u} where
  toPROP := MatAddPROP R
  dagger A := Aᵀ
  dagger_id n := Matrix.transpose_one
  dagger_comp f g := Matrix.transpose_mul g f
  dagger_dagger f := Matrix.transpose_transpose f
  dagger_tensor f g := by
    let f' : Matrix (Fin _) (Fin _) R := f
    let g' : Matrix (Fin _) (Fin _) R := g
    change (addTensor f' g')ᵀ = addTensor f'ᵀ g'ᵀ
    ext i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [Matrix.transpose_apply, addTensor_apply_castAdd_castAdd,
        addTensor_apply_castAdd_natAdd, addTensor_apply_natAdd_castAdd,
        addTensor_apply_natAdd_natAdd]
  dagger_braid m n := by
    change (addBraid R m n)ᵀ = addBraid R n m
    rw [addBraid, addBraid, permMatrix_transpose]
    exact congrArg (permMatrix R) (PermDaggerPROP.dagger_braid m n)

/-! #### Canonical Commutative Monoid, Cocommutative Comonoid, and Bialgebra in `MatAddPROP R` -/

/-- Addition `[1, 1] : 2 ⟶ 1` in `MatAddPROP R`. -/
def addMul : Matrix (Fin 1) (Fin 2) R :=
  Matrix.of fun _ _ => 1

/-- Zero `[] : 0 ⟶ 1` in `MatAddPROP R`. -/
def addUnit : Matrix (Fin 1) (Fin 0) R :=
  0

/-- Diagonal copy `[1; 1] : 1 ⟶ 2` in `MatAddPROP R`. -/
def addComul : Matrix (Fin 2) (Fin 1) R :=
  Matrix.of fun _ _ => 1

/-- Discard `[] : 1 ⟶ 0` in `MatAddPROP R`. -/
def addCounit : Matrix (Fin 0) (Fin 1) R :=
  0

theorem addMul_transpose : (addMul R)ᵀ = addComul R := rfl

theorem addUnit_transpose : (addUnit R)ᵀ = addCounit R := by
  ext i _; exact i.elim0

theorem addMul_conjTranspose [StarRing R] :
    (addMul R)ᴴ = addComul R := by
  ext i j; simp [addMul, addComul]

theorem addUnit_conjTranspose [StarRing R] :
    (addUnit R)ᴴ = addCounit R := by
  ext i _; exact i.elim0

/-- Associativity of `addMul` in `MatAddPROP R`. -/
theorem addMul_assoc :
    (MatAddPROP R).comp (m := 3) (n := 2) (k := 1)
      ((MatAddPROP R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        (addMul R) ((MatAddPROP R).id 1)) (addMul R) =
      (MatAddPROP R).comp (m := 3) (n := 2) (k := 1)
        (homCast (Hom := (MatAddPROP R).Hom) (Nat.add_assoc 1 1 1).symm rfl
          ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((MatAddPROP R).id 1) (addMul R)))
        (addMul R) := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j <;>
    simp [MatAddPROP, addMul, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, addTensor_apply_val]

/-- Left unitality of `addMul` with `addUnit`. -/
theorem addMul_unit_left :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 1)
      (homCast (Hom := (MatAddPROP R).Hom) (Nat.zero_add 1) rfl
        ((MatAddPROP R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (addUnit R) ((MatAddPROP R).id 1)))
      (addMul R) = (MatAddPROP R).id 1 := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  simp [MatAddPROP, addMul, addUnit, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_two, addTensor_apply_val]

/-- Right unitality of `addMul` with `addUnit`. -/
theorem addMul_unit_right :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 1)
      (homCast (Hom := (MatAddPROP R).Hom) (Nat.add_zero 1) rfl
        ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((MatAddPROP R).id 1) (addUnit R)))
      (addMul R) = (MatAddPROP R).id 1 := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  simp [MatAddPROP, addMul, addUnit, Matrix.mul_apply, Matrix.one_apply,
    addTensor_apply_val]

/-- Commutativity of `addMul`. -/
theorem addMul_comm :
    (MatAddPROP R).comp (m := 2) (n := 2) (k := 1) ((MatAddPROP R).braid 1 1) (addMul R) =
      addMul R := by
  apply Matrix.ext; intro i j
  change (addMul R * addBraid R 1 1) i j = addMul R i j
  rw [addBraid, mul_permMatrix]
  rfl

/-- Coassociativity of `addComul` in `MatAddPROP R`. -/
theorem addComul_coassoc :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 3) (addComul R)
      ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (addComul R) ((MatAddPROP R).id 1)) =
      (MatAddPROP R).comp (m := 1) (n := 2) (k := 3) (addComul R)
        (homCast (Hom := (MatAddPROP R).Hom) rfl (Nat.add_assoc 1 1 1).symm
          ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
            ((MatAddPROP R).id 1) (addComul R))) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [MatAddPROP, addComul, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, addTensor_apply_val]

/-- Left counitality of `addComul` with `addCounit`. -/
theorem addComul_counit_left :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 1) (addComul R)
      (homCast (Hom := (MatAddPROP R).Hom) rfl (Nat.zero_add 1)
        ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (addCounit R) ((MatAddPROP R).id 1))) =
      (MatAddPROP R).id 1 := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  simp [MatAddPROP, addComul, addCounit, Matrix.mul_apply, Matrix.one_apply,
    Fin.sum_univ_two, addTensor_apply_val]

/-- Right counitality of `addComul` with `addCounit`. -/
theorem addComul_counit_right :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 1) (addComul R)
      (homCast (Hom := (MatAddPROP R).Hom) rfl (Nat.add_zero 1)
        ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((MatAddPROP R).id 1) (addCounit R))) =
      (MatAddPROP R).id 1 := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  simp [MatAddPROP, addComul, addCounit, Matrix.mul_apply, Matrix.one_apply,
    addTensor_apply_val]

/-- Cocommutativity of `addComul`. -/
theorem addComul_cocomm :
    (MatAddPROP R).comp (m := 1) (n := 2) (k := 2) (addComul R) ((MatAddPROP R).braid 1 1) =
      addComul R := by
  apply Matrix.ext; intro i j
  change (addBraid R 1 1 * addComul R) i j = addComul R i j
  rw [addBraid, permMatrix_mul_left]
  rfl

/-- Bialgebra interchange law in `MatAddPROP R`:
`addMul ≫ addComul = (addComul ⊗ addComul) ≫ (id 1 ⊗ braid 1 1 ⊗ id 1) ≫ (addMul ⊗ addMul)`. -/
theorem addBialg_mul_comul :
    (MatAddPROP R).comp (m := 2) (n := 1) (k := 2) (addMul R) (addComul R) =
      (MatAddPROP R).comp (m := 2) (n := 4) (k := 2)
        ((MatAddPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 2) (addComul R) (addComul R))
        ((MatAddPROP R).comp (m := 4) (n := 4) (k := 2)
          (homCast (Hom := (MatAddPROP R).Hom)
            (by omega : (1 + (1 + 1)) + 1 = 2 + 2) (by omega : (1 + (1 + 1)) + 1 = 2 + 2)
            ((MatAddPROP R).tensor
              ((MatAddPROP R).tensor ((MatAddPROP R).id 1) ((MatAddPROP R).braid 1 1))
              ((MatAddPROP R).id 1)))
          ((MatAddPROP R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            (addMul R) (addMul R))) := by
  have hb0 : finEquivBraid 1 1 0 = 1 := by decide
  have hb1 : finEquivBraid 1 1 1 = 0 := by decide
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [MatAddPROP, addMul, addComul, addBraid, permMatrix, Matrix.mul_apply,
      Fin.sum_univ_four, addTensor_apply_val, hb0, hb1]

/-- Bialgebra law: `addUnit ≫ addComul = addUnit ⊗ addUnit`. -/
theorem addBialg_unit_comul :
    (MatAddPROP R).comp (m := 0) (n := 1) (k := 2) (addUnit R) (addComul R) =
      (MatAddPROP R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 0) (n₂ := 1) (addUnit R) (addUnit R) := by
  apply Matrix.ext; intro _ j; exact j.elim0

/-- Bialgebra law: `addMul ≫ addCounit = addCounit ⊗ addCounit`. -/
theorem addBialg_mul_counit :
    (MatAddPROP R).comp (m := 2) (n := 1) (k := 0) (addMul R) (addCounit R) =
      (MatAddPROP R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 0)
        (addCounit R) (addCounit R) := by
  apply Matrix.ext; intro i _; exact i.elim0

/-- Bialgebra law: `addUnit ≫ addCounit = id 0`. -/
theorem addBialg_unit_counit :
    (MatAddPROP R).comp (m := 0) (n := 1) (k := 0) (addUnit R) (addCounit R) =
      (MatAddPROP R).id 0 := by
  apply Matrix.ext; intro i _; exact i.elim0

/-- Canonical commutative monoid `(addMul R, addUnit R)` in `MatAddPROP R`. -/
def MatAddPROP.commMon : CommMonInPROP (MatAddPROP R) where
  μ := addMul R
  η := addUnit R
  mul_assoc := by simpa [homCast_rfl] using addMul_assoc R
  unit_left := by simpa [homCast_rfl] using addMul_unit_left R
  unit_right := by simpa [homCast_rfl] using addMul_unit_right R
  mul_comm := addMul_comm R

/-- Canonical commutative comonoid `(addComul R, addCounit R)` in `MatAddPROP R`. -/
def MatAddPROP.commComon : CommComonInPROP (MatAddPROP R) where
  δ := addComul R
  ε := addCounit R
  comul_assoc := by simpa [homCast_rfl] using addComul_coassoc R
  counit_left := by simpa [homCast_rfl] using addComul_counit_left R
  counit_right := by simpa [homCast_rfl] using addComul_counit_right R
  comul_comm := addComul_cocomm R

/-- Canonical commutative bialgebra `(addMul R, addUnit R, addComul R, addCounit R)`
in `MatAddPROP R`. -/
def MatAddPROP.commBialg : CommBialgInPROP (MatAddPROP R) where
  toCommMonInPROP := MatAddPROP.commMon R
  toCommComonInPROP := MatAddPROP.commComon R
  bialg := by
    have hb0 : finEquivBraid 1 1 0 = 1 := by decide
    have hb1 : finEquivBraid 1 1 1 = 0 := by decide
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [MatAddPROP.commMon, MatAddPROP.commComon, MatAddPROP, addMul, addComul, addBraid,
        permMatrix, Matrix.mul_apply, Fin.sum_univ_four, addTensor_apply_val, hb0, hb1]
  mul_counit := addBialg_mul_counit R
  unit_comul := addBialg_unit_comul R
  unit_counit := addBialg_unit_counit R

end MatAdd

/-! ### 2. Tensor-Power (Kronecker) Matrix PROP (`QuditMatPROP`) -/

section QuditMat

/-- Canonical bijection `Fin (d ^ a) × Fin (d ^ b) ≃ Fin (d ^ (a + b))` via big-endian
Kronecker indexing `i * d ^ b + j`. -/
def quditProdEquiv (d a b : ℕ) : Fin (d ^ a) × Fin (d ^ b) ≃ Fin (d ^ (a + b)) :=
  finProdFinEquiv.trans (finCongr (pow_add d a b).symm)

theorem quditProdEquiv_val (d a b : ℕ) (p : Fin (d ^ a) × Fin (d ^ b)) :
    (quditProdEquiv d a b p).val = p.1.val * d ^ b + p.2.val := by
  simp [quditProdEquiv]
  ring

theorem quditProdEquiv_symm_fst_val (d a b : ℕ) (x : Fin (d ^ (a + b))) :
    ((quditProdEquiv d a b).symm x).1.val = x.val / d ^ b := by
  simp [quditProdEquiv, finProdFinEquiv_symm_apply]

theorem quditProdEquiv_symm_snd_val (d a b : ℕ) (x : Fin (d ^ (a + b))) :
    ((quditProdEquiv d a b).symm x).2.val = x.val % d ^ b := by
  simp [quditProdEquiv, finProdFinEquiv_symm_apply]

/-- Associativity of `quditProdEquiv`: both parenthesizations yield the same `Fin` index. -/
theorem quditProdEquiv_assoc (d a b c : ℕ)
    (i : Fin (d ^ a)) (j : Fin (d ^ b)) (k : Fin (d ^ c)) :
    Fin.cast (congrArg (d ^ ·) (Nat.add_assoc a b c))
      (quditProdEquiv d (a + b) c (quditProdEquiv d a b (i, j), k)) =
      quditProdEquiv d a (b + c) (i, quditProdEquiv d b c (j, k)) := by
  apply Fin.ext
  simp only [Fin.val_cast, quditProdEquiv_val, pow_add]
  ring

theorem quditProdEquiv_zero_left (d a : ℕ) (u : Fin (d ^ 0)) (x : Fin (d ^ a)) :
    Fin.cast (congrArg (d ^ ·) (Nat.zero_add a)) (quditProdEquiv d 0 a (u, x)) = x := by
  apply Fin.ext
  have hu : u.val = 0 := by
    have h := u.isLt
    simp only [Nat.pow_zero] at h
    omega
  rw [Fin.val_cast, quditProdEquiv_val]
  simp [hu]

theorem quditProdEquiv_zero_right (d a : ℕ) (x : Fin (d ^ a)) (u : Fin (d ^ 0)) :
    Fin.cast (congrArg (d ^ ·) (Nat.add_zero a)) (quditProdEquiv d a 0 (x, u)) = x := by
  apply Fin.ext
  have hu : u.val = 0 := by
    have h := u.isLt
    simp only [Nat.pow_zero] at h
    omega
  rw [Fin.val_cast, quditProdEquiv_val]
  simp [hu]

/-- Tensor product of qudit matrices via Kronecker product reindexed through `quditProdEquiv`. -/
def quditTensor {R : Type u} [CommSemiring R] {d m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin (d ^ n₁)) (Fin (d ^ m₁)) R)
    (g : Matrix (Fin (d ^ n₂)) (Fin (d ^ m₂)) R) :
    Matrix (Fin (d ^ (n₁ + n₂))) (Fin (d ^ (m₁ + m₂))) R :=
  Matrix.reindex (quditProdEquiv d n₁ n₂) (quditProdEquiv d m₁ m₂)
    (Matrix.kroneckerMap (· * ·) f g)

theorem quditTensor_apply {R : Type u} [CommSemiring R] {d m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin (d ^ n₁)) (Fin (d ^ m₁)) R)
    (g : Matrix (Fin (d ^ n₂)) (Fin (d ^ m₂)) R)
    (i : Fin (d ^ (n₁ + n₂))) (j : Fin (d ^ (m₁ + m₂))) :
    quditTensor f g i j =
      f ((quditProdEquiv d n₁ n₂).symm i).1 ((quditProdEquiv d m₁ m₂).symm j).1 *
      g ((quditProdEquiv d n₁ n₂).symm i).2 ((quditProdEquiv d m₁ m₂).symm j).2 :=
  rfl

theorem quditTensor_apply_prod {R : Type u} [CommSemiring R] {d m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin (d ^ n₁)) (Fin (d ^ m₁)) R)
    (g : Matrix (Fin (d ^ n₂)) (Fin (d ^ m₂)) R)
    (i₁ : Fin (d ^ n₁)) (i₂ : Fin (d ^ n₂)) (j₁ : Fin (d ^ m₁)) (j₂ : Fin (d ^ m₂)) :
    quditTensor f g (quditProdEquiv d n₁ n₂ (i₁, i₂)) (quditProdEquiv d m₁ m₂ (j₁, j₂)) =
      f i₁ j₁ * g i₂ j₂ := by
  simp [quditTensor]

/-- Bijection swapping the two tensor factors `Fin (d ^ (m + n)) ≃ Fin (d ^ (n + m))`. -/
def quditBraidEquiv (d m n : ℕ) : Fin (d ^ (m + n)) ≃ Fin (d ^ (n + m)) :=
  ((quditProdEquiv d m n).symm.trans (Equiv.prodComm _ _)).trans (quditProdEquiv d n m)

theorem quditBraidEquiv_apply_prod (d m n : ℕ) (a : Fin (d ^ m)) (b : Fin (d ^ n)) :
    quditBraidEquiv d m n (quditProdEquiv d m n (a, b)) = quditProdEquiv d n m (b, a) := by
  simp [quditBraidEquiv]

theorem quditBraidEquiv_symm (d m n : ℕ) :
    (quditBraidEquiv d m n).symm = quditBraidEquiv d n m := by
  apply Equiv.ext; intro x
  obtain ⟨⟨b, a⟩, rfl⟩ := (quditProdEquiv d n m).surjective x
  apply (quditBraidEquiv d m n).injective
  simp [quditBraidEquiv_apply_prod]

theorem quditBraidEquiv_trans_self (d m n : ℕ) :
    (quditBraidEquiv d m n).trans (quditBraidEquiv d n m) = Equiv.refl _ := by
  apply Equiv.ext; intro x
  obtain ⟨⟨a, b⟩, rfl⟩ := (quditProdEquiv d m n).surjective x
  simp [quditBraidEquiv_apply_prod]

/-- Block swap matrix on qudit tensor powers. -/
def quditBraid (R : Type u) [CommSemiring R] (d m n : ℕ) :
    Matrix (Fin (d ^ (n + m))) (Fin (d ^ (m + n))) R :=
  permMatrix R (quditBraidEquiv d m n)

/-- Tensor product of permutation matrices on qudit spaces. -/
theorem quditTensor_permMatrix (R : Type u) [CommSemiring R] {d m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin (d ^ m₁) ≃ Fin (d ^ n₁)) (e₂ : Fin (d ^ m₂) ≃ Fin (d ^ n₂)) :
    quditTensor (permMatrix R e₁) (permMatrix R e₂) =
      permMatrix R (((quditProdEquiv d m₁ m₂).symm.trans (e₁.prodCongr e₂)).trans
        (quditProdEquiv d n₁ n₂)) := by
  ext i j
  obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (quditProdEquiv d n₁ n₂).surjective i
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (quditProdEquiv d m₁ m₂).surjective j
  simp only [quditTensor_apply_prod, permMatrix_apply, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- The tensor-power (Kronecker) matrix PROP `QuditMatPROP R d` for `d`-level quantum systems
over a commutative semiring `R`. -/
def QuditMatPROP (R : Type u) [CommSemiring R] (d : ℕ) : PROP.{u} where
  Hom m n := Matrix (Fin (d ^ n)) (Fin (d ^ m)) R
  id n := 1
  comp f g := g * f
  tensor f g := quditTensor f g
  braid m n := quditBraid R d m n
  id_comp f := Matrix.mul_one f
  comp_id f := Matrix.one_mul f
  assoc f g h := (Matrix.mul_assoc h g f).symm
  tensor_id m n := by
    simp [quditTensor]
  tensor_comp f₁ g₁ f₂ g₂ := by
    simp [quditTensor, Matrix.mul_kronecker_mul]
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} f₁ f₂ f₃ := by
    ext i j
    obtain ⟨⟨i₁, i₂₃⟩, rfl⟩ := (quditProdEquiv d n₁ (n₂ + n₃)).surjective i
    obtain ⟨⟨i₂, i₃⟩, rfl⟩ := (quditProdEquiv d n₂ n₃).surjective i₂₃
    obtain ⟨⟨j₁, j₂₃⟩, rfl⟩ := (quditProdEquiv d m₁ (m₂ + m₃)).surjective j
    obtain ⟨⟨j₂, j₃⟩, rfl⟩ := (quditProdEquiv d m₂ m₃).surjective j₂₃
    rw [homCast_matrix (d ^ ·)]
    have hi : Fin.cast (congrArg (d ^ ·) (Nat.add_assoc n₁ n₂ n₃).symm)
        (quditProdEquiv d n₁ (n₂ + n₃) (i₁, quditProdEquiv d n₂ n₃ (i₂, i₃))) =
        quditProdEquiv d (n₁ + n₂) n₃ (quditProdEquiv d n₁ n₂ (i₁, i₂), i₃) := by
      rw [← quditProdEquiv_assoc]; simp
    have hj : Fin.cast (congrArg (d ^ ·) (Nat.add_assoc m₁ m₂ m₃).symm)
        (quditProdEquiv d m₁ (m₂ + m₃) (j₁, quditProdEquiv d m₂ m₃ (j₂, j₃))) =
        quditProdEquiv d (m₁ + m₂) m₃ (quditProdEquiv d m₁ m₂ (j₁, j₂), j₃) := by
      rw [← quditProdEquiv_assoc]; simp
    rw [hi, hj, quditTensor_apply_prod, quditTensor_apply_prod,
      quditTensor_apply_prod, quditTensor_apply_prod, mul_assoc]
  tensor_zero_left {m n} f := by
    ext i j
    rw [homCast_matrix (d ^ ·)]
    let u : Fin (d ^ 0) := ⟨0, by simp⟩
    have hi : Fin.cast (congrArg (d ^ ·) (Nat.zero_add n).symm) i =
        quditProdEquiv d 0 n (u, i) := by
      apply Fin.ext
      rw [Fin.val_cast, quditProdEquiv_val]
      simp [u]
    have hj : Fin.cast (congrArg (d ^ ·) (Nat.zero_add m).symm) j =
        quditProdEquiv d 0 m (u, j) := by
      apply Fin.ext
      rw [Fin.val_cast, quditProdEquiv_val]
      simp [u]
    rw [hi, hj, quditTensor_apply_prod]
    simp
  tensor_zero_right {m n} f := by
    ext i j
    rw [homCast_matrix (d ^ ·)]
    let u : Fin (d ^ 0) := ⟨0, by simp⟩
    have hi : Fin.cast (congrArg (d ^ ·) (Nat.add_zero n).symm) i =
        quditProdEquiv d n 0 (i, u) := by
      apply Fin.ext
      rw [Fin.val_cast, quditProdEquiv_val]
      simp [u]
    have hj : Fin.cast (congrArg (d ^ ·) (Nat.add_zero m).symm) j =
        quditProdEquiv d m 0 (j, u) := by
      apply Fin.ext
      rw [Fin.val_cast, quditProdEquiv_val]
      simp [u]
    rw [hi, hj, quditTensor_apply_prod]
    simp
  braid_natural {m₁ n₁ m₂ n₂} f g := by
    ext i j
    rw [quditBraid, permMatrix_mul_left, quditBraid, mul_permMatrix, quditBraidEquiv_symm]
    obtain ⟨⟨i₂, i₁⟩, rfl⟩ := (quditProdEquiv d n₂ n₁).surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (quditProdEquiv d m₁ m₂).surjective j
    rw [quditBraidEquiv_apply_prod, quditBraidEquiv_apply_prod,
      quditTensor_apply_prod, quditTensor_apply_prod, mul_comm]
  braid_symm m n := by
    rw [quditBraid, quditBraid, permMatrix_mul, quditBraidEquiv_trans_self, permMatrix_refl]
  braid_hexagon m n k := by
    ext i j
    change homCast (Hom := fun a b => Matrix (Fin (d ^ b)) (Fin (d ^ a)) R)
        (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (quditBraid R d m (n + k)) i j =
      (homCast (Hom := fun a b => Matrix (Fin (d ^ b)) (Fin (d ^ a)) R)
          (Nat.add_assoc n m k).symm rfl
          (quditTensor (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) (quditBraid R d m k)) *
        quditTensor (quditBraid R d m n) (1 : Matrix (Fin (d ^ k)) (Fin (d ^ k)) R)) i j
    have h1 : (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) = permMatrix R (Equiv.refl _) :=
      (permMatrix_refl R (d ^ n)).symm
    have h2 : (1 : Matrix (Fin (d ^ k)) (Fin (d ^ k)) R) = permMatrix R (Equiv.refl _) :=
      (permMatrix_refl R (d ^ k)).symm
    rw [h1, h2, quditBraid, quditBraid, quditBraid, quditTensor_permMatrix, quditTensor_permMatrix]
    set eL : Fin (d ^ (m + n + k)) ≃ Fin (d ^ (n + m + k)) :=
      ((quditProdEquiv d (m + n) k).symm.trans
        ((quditBraidEquiv d m n).prodCongr (Equiv.refl _))).trans
        (quditProdEquiv d (n + m) k)
    set eR : Fin (d ^ (n + (m + k))) ≃ Fin (d ^ (n + (k + m))) :=
      ((quditProdEquiv d n (m + k)).symm.trans
        ((Equiv.refl _).prodCongr (quditBraidEquiv d m k))).trans
        (quditProdEquiv d n (k + m))
    have hcast : homCast (Hom := fun a b => Matrix (Fin (d ^ b)) (Fin (d ^ a)) R)
        (Nat.add_assoc n m k).symm rfl (permMatrix R eR) =
        permMatrix R ((finCongr (congrArg (d ^ ·) (Nat.add_assoc n m k))).trans eR) := by
      ext a b
      rw [homCast_matrix (d ^ ·), permMatrix_apply, permMatrix_apply]
      simp [finCongr_apply]
    rw [hcast, permMatrix_mul, homCast_matrix (d ^ ·), permMatrix_apply, permMatrix_apply]
    obtain ⟨⟨a, bc⟩, hja⟩ := (quditProdEquiv d m (n + k)).surjective
      (Fin.cast (congrArg (d ^ ·) (Nat.add_assoc m n k)) j)
    obtain ⟨⟨b, c⟩, rfl⟩ := (quditProdEquiv d n k).surjective bc
    have hj : j = quditProdEquiv d (m + n) k (quditProdEquiv d m n (a, b), c) := by
      have h' := congrArg (Fin.cast (congrArg (d ^ ·) (Nat.add_assoc m n k).symm)) hja
      simp only [Fin.cast_cast, Fin.cast_eq_self] at h'
      rw [← h', ← quditProdEquiv_assoc]
      simp
    have hRHS : (eL.trans ((finCongr (congrArg (d ^ ·) (Nat.add_assoc n m k))).trans eR)) j =
        quditProdEquiv d n (k + m) (b, quditProdEquiv d k m (c, a)) := by
      rw [hj]
      simp only [Equiv.trans_apply, eL, eR, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
        Prod.map_apply, quditBraidEquiv_apply_prod, Equiv.refl_apply, finCongr_apply]
      rw [quditProdEquiv_assoc, Equiv.symm_apply_apply]
      simp [quditBraidEquiv_apply_prod]
    have hLHS : quditBraidEquiv d m (n + k)
        (Fin.cast (congrArg (d ^ ·) (Nat.add_assoc m n k)) j) =
        quditProdEquiv d (n + k) m (quditProdEquiv d n k (b, c), a) := by
      rw [← hja, quditBraidEquiv_apply_prod]
    rw [hRHS, hLHS]
    have hcast_eq :
        (Fin.cast (congrArg (d ^ ·) (Nat.add_assoc n k m).symm) i =
          quditProdEquiv d (n + k) m (quditProdEquiv d n k (b, c), a)) ↔
        (i = quditProdEquiv d n (k + m) (b, quditProdEquiv d k m (c, a))) := by
      rw [← quditProdEquiv_assoc]
      constructor
      · intro h
        have h' := congrArg (Fin.cast (congrArg (d ^ ·) (Nat.add_assoc n k m))) h
        simpa using h'
      · intro h
        rw [h]; simp
    simp [hcast_eq]

/-- The qudit matrix dagger PROP with conjugate transpose `Aᴴ`. -/
def QuditMatDaggerPROP (R : Type u) [CommSemiring R] [StarRing R] (d : ℕ) : DaggerPROP.{u} where
  toPROP := QuditMatPROP R d
  dagger A := Aᴴ
  dagger_id n := Matrix.conjTranspose_one
  dagger_comp f g := Matrix.conjTranspose_mul g f
  dagger_dagger f := Matrix.conjTranspose_conjTranspose f
  dagger_tensor f g := by
    let f' : Matrix (Fin (d ^ _)) (Fin (d ^ _)) R := f
    let g' : Matrix (Fin (d ^ _)) (Fin (d ^ _)) R := g
    change (quditTensor f' g')ᴴ = quditTensor f'ᴴ g'ᴴ
    ext i j
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (quditProdEquiv d _ _).surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (quditProdEquiv d _ _).surjective j
    rw [Matrix.conjTranspose_apply, quditTensor_apply_prod, quditTensor_apply_prod,
      Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, star_mul', mul_comm]
  dagger_braid m n := by
    change (quditBraid R d m n)ᴴ = quditBraid R d n m
    rw [quditBraid, quditBraid, permMatrix_conjTranspose, quditBraidEquiv_symm]

/-- The qudit matrix dagger PROP with plain transpose `Aᵀ` (for any `CommSemiring R`). -/
def QuditMatTransposeDaggerPROP (R : Type u) [CommSemiring R] (d : ℕ) : DaggerPROP.{u} where
  toPROP := QuditMatPROP R d
  dagger A := Aᵀ
  dagger_id n := Matrix.transpose_one
  dagger_comp f g := Matrix.transpose_mul g f
  dagger_dagger f := Matrix.transpose_transpose f
  dagger_tensor f g := by
    let f' : Matrix (Fin (d ^ _)) (Fin (d ^ _)) R := f
    let g' : Matrix (Fin (d ^ _)) (Fin (d ^ _)) R := g
    change (quditTensor f' g')ᵀ = quditTensor f'ᵀ g'ᵀ
    ext i j
    obtain ⟨⟨i₁, i₂⟩, rfl⟩ := (quditProdEquiv d _ _).surjective i
    obtain ⟨⟨j₁, j₂⟩, rfl⟩ := (quditProdEquiv d _ _).surjective j
    rw [Matrix.transpose_apply, quditTensor_apply_prod, quditTensor_apply_prod,
      Matrix.transpose_apply, Matrix.transpose_apply]
  dagger_braid m n := by
    change (quditBraid R d m n)ᵀ = quditBraid R d n m
    rw [quditBraid, quditBraid, permMatrix_transpose, quditBraidEquiv_symm]

/-! #### Self-Dual (Dagger) Compact Closed Structure on `QuditMatPROP R d` -/

theorem fin_pow_zero_subsingleton (d : ℕ) (u v : Fin (d ^ 0)) : u = v := by
  apply Fin.ext
  have hu := u.isLt
  have hv := v.isLt
  simp only [Nat.pow_zero] at hu hv
  omega

/-- Unnormalized Bell state `∑ i : Fin (d ^ n), |i, i⟩ : 0 ⟶ n + n` in `QuditMatPROP R d`. -/
def quditCup (R : Type u) [CommSemiring R] (d n : ℕ) :
    Matrix (Fin (d ^ (n + n))) (Fin (d ^ 0)) R :=
  Matrix.of fun k _ =>
    if ((quditProdEquiv d n n).symm k).1 = ((quditProdEquiv d n n).symm k).2 then 1 else 0

/-- Unnormalized Bell effect `∑ i : Fin (d ^ n), ⟨i, i| : n + n ⟶ 0` in `QuditMatPROP R d`. -/
def quditCap (R : Type u) [CommSemiring R] (d n : ℕ) :
    Matrix (Fin (d ^ 0)) (Fin (d ^ (n + n))) R :=
  Matrix.of fun _ k =>
    if ((quditProdEquiv d n n).symm k).1 = ((quditProdEquiv d n n).symm k).2 then 1 else 0

@[simp]
theorem quditCup_apply_prod (R : Type u) [CommSemiring R] (d n : ℕ)
    (i j : Fin (d ^ n)) (u : Fin (d ^ 0)) :
    quditCup R d n (quditProdEquiv d n n (i, j)) u = if i = j then 1 else 0 := by
  change (if ((quditProdEquiv d n n).symm (quditProdEquiv d n n (i, j))).1 =
      ((quditProdEquiv d n n).symm (quditProdEquiv d n n (i, j))).2 then (1 : R) else 0) =
    if i = j then 1 else 0
  simp

@[simp]
theorem quditCap_apply_prod (R : Type u) [CommSemiring R] (d n : ℕ)
    (u : Fin (d ^ 0)) (i j : Fin (d ^ n)) :
    quditCap R d n u (quditProdEquiv d n n (i, j)) = if i = j then 1 else 0 := by
  change (if ((quditProdEquiv d n n).symm (quditProdEquiv d n n (i, j))).1 =
      ((quditProdEquiv d n n).symm (quditProdEquiv d n n (i, j))).2 then (1 : R) else 0) =
    if i = j then 1 else 0
  simp

theorem quditCup_conjTranspose (R : Type u) [CommSemiring R] [StarRing R] (d n : ℕ) :
    (quditCup R d n)ᴴ = quditCap R d n := by
  ext u k
  simp only [Matrix.conjTranspose_apply, quditCup, quditCap, Matrix.of_apply]
  split_ifs <;> simp

theorem quditCup_transpose (R : Type u) [CommSemiring R] (d n : ℕ) :
    (quditCup R d n)ᵀ = quditCap R d n :=
  rfl

/-- Evaluation of `eqToHom` in `(QuditMatPROP R d).Obj` as a delta matrix via `Fin.cast`. -/
theorem quditMat_eqToHom_apply {R : Type u} [CommSemiring R] {d : ℕ}
    {X Y : (QuditMatPROP R d).Obj} (h : X = Y)
    (i : Fin (d ^ Y.val)) (j : Fin (d ^ X.val)) :
    (eqToHom h : (QuditMatPROP R d).Hom X.val Y.val) i j =
      if i = Fin.cast (congrArg (fun Z : (QuditMatPROP R d).Obj => d ^ Z.val) h) j
      then 1 else 0 := by
  subst h
  rw [eqToHom_refl]
  change (1 : Matrix (Fin (d ^ X.val)) (Fin (d ^ X.val)) R) i j = if i = j then 1 else 0
  rw [Matrix.one_apply]

theorem quditMat_mul_eqToHom {R : Type u} [CommSemiring R] {d : ℕ}
    {X Y Z : (QuditMatPROP R d).Obj} (A : (QuditMatPROP R d).Hom Y.val Z.val) (h : X = Y)
    (i : Fin (d ^ Z.val)) (j : Fin (d ^ X.val)) :
    ((eqToHom h ≫ A : X ⟶ Z) : Matrix (Fin (d ^ Z.val)) (Fin (d ^ X.val)) R) i j =
      A i (Fin.cast (congrArg (fun W : (QuditMatPROP R d).Obj => d ^ W.val) h) j) := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  rfl

theorem quditMat_eqToHom_mul {R : Type u} [CommSemiring R] {d : ℕ}
    {X Y Z : (QuditMatPROP R d).Obj} (A : (QuditMatPROP R d).Hom X.val Y.val) (h : Y = Z)
    (i : Fin (d ^ Z.val)) (j : Fin (d ^ X.val)) :
    ((A ≫ eqToHom h : X ⟶ Z) : Matrix (Fin (d ^ Z.val)) (Fin (d ^ X.val)) R) i j =
      A (Fin.cast (congrArg (fun W : (QuditMatPROP R d).Obj => d ^ W.val) h.symm) i) j := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  rfl

/-- Direct `SelfDualCompactCategory` structure on `(QuditMatPROP R d).Obj` via `quditCup` and
`quditCap` (kept as a non-instance `def` so `SelfDualPROP.toSelfDualCompactCategory` provides the
unique diamond-free instance). -/
@[instance_reducible]
def instSelfDualCompactQuditMat (R : Type u) [CommSemiring R] (d : ℕ) :
    SelfDualCompactCategory (QuditMatPROP R d).Obj where
  cup X := quditCup R d X.val
  cap X := quditCap R d X.val
  cup_cap X := by
    cases X with | mk n =>
    apply Matrix.ext; intro y x
    let u : Fin (d ^ 0) := ⟨0, by simp⟩
    have hu_eq : ∀ v : Fin (d ^ 0), v = u := fun v => fin_pow_zero_subsingleton d v u
    have hRHS : (((ρ_ (⟨n⟩ : (QuditMatPROP R d).Obj)).hom ≫
        (λ_ (⟨n⟩ : (QuditMatPROP R d).Obj)).inv : (⟨n + 0⟩ : (QuditMatPROP R d).Obj) ⟶ ⟨0 + n⟩) :
        Matrix (Fin (d ^ (0 + n))) (Fin (d ^ (n + 0))) R) y x =
        if (quditProdEquiv d 0 n).symm y = (u, ((quditProdEquiv d n 0).symm x).1)
        then 1 else 0 := by
      simp only [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_trans, quditMat_eqToHom_apply]
      obtain ⟨⟨u₁, y'⟩, rfl⟩ := (quditProdEquiv d 0 n).surjective y
      obtain ⟨⟨x', u₂⟩, rfl⟩ := (quditProdEquiv d n 0).surjective x
      have hu1 : u₁ = u := hu_eq u₁
      have hu2 : u₂ = u := hu_eq u₂
      subst hu1; subst hu2
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and, Fin.ext_iff, Fin.val_cast,
        quditProdEquiv_val]
      have h0 : u.val = 0 := rfl
      simp [h0]
    rw [hRHS]
    obtain ⟨⟨u₁, y'⟩, rfl⟩ := (quditProdEquiv d 0 n).surjective y
    obtain ⟨⟨x', u₂⟩, rfl⟩ := (quditProdEquiv d n 0).surjective x
    have hu1 : u₁ = u := hu_eq u₁
    have hu2 : u₂ = u := hu_eq u₂
    subst hu1; subst hu2
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
    let M : Matrix (Fin (d ^ ((n + n) + n))) (Fin (d ^ (n + 0))) R :=
      ((⟨n⟩ : (QuditMatPROP R d).Obj) ◁
        (quditCup R d n : (⟨0⟩ : (QuditMatPROP R d).Obj) ⟶ ⟨n + n⟩) ≫
        (α_ (⟨n⟩ : (QuditMatPROP R d).Obj) ⟨n⟩ ⟨n⟩).inv)
    rw [← Category.assoc]
    change (quditTensor (quditCap R d n) (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) * M)
      (quditProdEquiv d 0 n (u, y')) (quditProdEquiv d n 0 (x', u)) =
      if y' = x' then 1 else 0
    rw [Matrix.mul_apply]
    rw [← Equiv.sum_comp (quditProdEquiv d (n + n) n)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (ab : Fin (d ^ (n + n))) (c : Fin (d ^ n)),
        quditTensor (quditCap R d n) (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R)
          (quditProdEquiv d 0 n (u, y')) (quditProdEquiv d (n + n) n (ab, c)) *
        M (quditProdEquiv d (n + n) n (ab, c)) (quditProdEquiv d n 0 (x', u)) =
        if y' = x' ∧ ab = quditProdEquiv d n n (x', y') ∧ c = y' then 1 else 0 := by
      intro ab c
      obtain ⟨⟨a, b⟩, rfl⟩ := (quditProdEquiv d n n).surjective ab
      rw [quditTensor_apply_prod, quditCap_apply_prod, Matrix.one_apply]
      dsimp only [M]
      rw [PROP.associator_eqToIso, eqToIso.inv, quditMat_eqToHom_mul]
      have hcast : Fin.cast (congrArg (fun W : (QuditMatPROP R d).Obj => d ^ W.val)
          (PROP.obj_ext (QuditMatPROP R d) (Nat.add_assoc n n n)).symm.symm)
          (quditProdEquiv d (n + n) n (quditProdEquiv d n n (a, b), c)) =
          quditProdEquiv d n (n + n) (a, quditProdEquiv d n n (b, c)) := by
        exact quditProdEquiv_assoc d n n n a b c
      rw [hcast]
      change (if a = b then (1 : R) else 0) * (if y' = c then 1 else 0) *
        quditTensor (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) (quditCup R d n)
          (quditProdEquiv d n (n + n) (a, quditProdEquiv d n n (b, c)))
          (quditProdEquiv d n 0 (x', u)) =
        if y' = x' ∧ quditProdEquiv d n n (a, b) = quditProdEquiv d n n (x', y') ∧ c = y'
        then 1 else 0
      rw [quditTensor_apply_prod, Matrix.one_apply, quditCup_apply_prod]
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases h : y' = x' ∧ (a = x' ∧ b = y') ∧ c = y'
      · obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        simp
      · simp only [h, ↓reduceIte]
        by_cases hab : a = b
        · by_cases hyc : y' = c
          · by_cases hax : a = x'
            · by_cases hbc : b = c
              · exact absurd ⟨hyc.trans (hbc.symm.trans (hab.symm.trans hax)),
                  ⟨hax, hbc.trans hyc.symm⟩, hyc.symm⟩ h
              · simp [hbc]
            · simp [hax]
          · simp [hyc]
        · simp [hab]
    simp_rw [hterm]
    by_cases hyx : y' = x'
    · subst hyx
      rw [Finset.sum_eq_single (quditProdEquiv d n n (y', y'))]
      · simp
      · intro ab _ hab
        simp [hab]
      · simp
    · simp [hyx]
  cap_cup X := by
    cases X with | mk n =>
    apply Matrix.ext; intro y x
    let u : Fin (d ^ 0) := ⟨0, by simp⟩
    have hu_eq : ∀ v : Fin (d ^ 0), v = u := fun v => fin_pow_zero_subsingleton d v u
    have hRHS : (((λ_ (⟨n⟩ : (QuditMatPROP R d).Obj)).hom ≫
        (ρ_ (⟨n⟩ : (QuditMatPROP R d).Obj)).inv : (⟨0 + n⟩ : (QuditMatPROP R d).Obj) ⟶ ⟨n + 0⟩) :
        Matrix (Fin (d ^ (n + 0))) (Fin (d ^ (0 + n))) R) y x =
        if (quditProdEquiv d n 0).symm y = (((quditProdEquiv d 0 n).symm x).2, u)
        then 1 else 0 := by
      simp only [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_trans, quditMat_eqToHom_apply]
      obtain ⟨⟨y', u₁⟩, rfl⟩ := (quditProdEquiv d n 0).surjective y
      obtain ⟨⟨u₂, x'⟩, rfl⟩ := (quditProdEquiv d 0 n).surjective x
      have hu1 : u₁ = u := hu_eq u₁
      have hu2 : u₂ = u := hu_eq u₂
      subst hu1; subst hu2
      simp only [Equiv.symm_apply_apply, Prod.mk.injEq, and_true, Fin.ext_iff, Fin.val_cast,
        quditProdEquiv_val]
      have h0 : u.val = 0 := rfl
      simp [h0]
    rw [hRHS]
    obtain ⟨⟨y', u₁⟩, rfl⟩ := (quditProdEquiv d n 0).surjective y
    obtain ⟨⟨u₂, x'⟩, rfl⟩ := (quditProdEquiv d 0 n).surjective x
    have hu1 : u₁ = u := hu_eq u₁
    have hu2 : u₂ = u := hu_eq u₂
    subst hu1; subst hu2
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq, and_true]
    let M : Matrix (Fin (d ^ (n + (n + n)))) (Fin (d ^ (0 + n))) R :=
      ((quditCup R d n : (⟨0⟩ : (QuditMatPROP R d).Obj) ⟶ ⟨n + n⟩) ▷
        (⟨n⟩ : (QuditMatPROP R d).Obj) ≫
        (α_ (⟨n⟩ : (QuditMatPROP R d).Obj) ⟨n⟩ ⟨n⟩).hom)
    rw [← Category.assoc]
    change (quditTensor (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) (quditCap R d n) * M)
      (quditProdEquiv d n 0 (y', u)) (quditProdEquiv d 0 n (u, x')) =
      if y' = x' then 1 else 0
    rw [Matrix.mul_apply]
    rw [← Equiv.sum_comp (quditProdEquiv d n (n + n))]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (a : Fin (d ^ n)) (bc : Fin (d ^ (n + n))),
        quditTensor (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R) (quditCap R d n)
          (quditProdEquiv d n 0 (y', u)) (quditProdEquiv d n (n + n) (a, bc)) *
        M (quditProdEquiv d n (n + n) (a, bc)) (quditProdEquiv d 0 n (u, x')) =
        if y' = x' ∧ a = y' ∧ bc = quditProdEquiv d n n (y', x') then 1 else 0 := by
      intro a bc
      obtain ⟨⟨b, c⟩, rfl⟩ := (quditProdEquiv d n n).surjective bc
      rw [quditTensor_apply_prod, Matrix.one_apply, quditCap_apply_prod]
      dsimp only [M]
      rw [PROP.associator_eqToIso, eqToIso.hom, quditMat_eqToHom_mul]
      have hcast : Fin.cast (congrArg (fun W : (QuditMatPROP R d).Obj => d ^ W.val)
          (PROP.obj_ext (QuditMatPROP R d) (Nat.add_assoc n n n)).symm)
          (quditProdEquiv d n (n + n) (a, quditProdEquiv d n n (b, c))) =
          quditProdEquiv d (n + n) n (quditProdEquiv d n n (a, b), c) := by
        rw [← quditProdEquiv_assoc]; simp
      rw [hcast]
      change (if y' = a then (1 : R) else 0) * (if b = c then 1 else 0) *
        quditTensor (quditCup R d n) (1 : Matrix (Fin (d ^ n)) (Fin (d ^ n)) R)
          (quditProdEquiv d (n + n) n (quditProdEquiv d n n (a, b), c))
          (quditProdEquiv d 0 n (u, x')) =
        if y' = x' ∧ a = y' ∧ quditProdEquiv d n n (b, c) = quditProdEquiv d n n (y', x')
        then 1 else 0
      rw [quditTensor_apply_prod, quditCup_apply_prod, Matrix.one_apply]
      simp only [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases h : y' = x' ∧ a = y' ∧ (b = y' ∧ c = x')
      · obtain ⟨rfl, rfl, ⟨rfl, rfl⟩⟩ := h
        simp
      · simp only [h, ↓reduceIte]
        by_cases hya : y' = a
        · by_cases hbc : b = c
          · by_cases hab : a = b
            · by_cases hcx : c = x'
              · exact absurd ⟨hya.trans (hab.trans (hbc.trans hcx)), hya.symm,
                  ⟨(hya.trans hab).symm, hcx⟩⟩ h
              · simp [hcx]
            · simp [hab]
          · simp [hbc]
        · simp [hya]
    simp_rw [hterm]
    by_cases hyx : y' = x'
    · subst hyx
      rw [Finset.sum_eq_single y']
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    · simp [hyx]
  cup_symm X := by
    cases X with | mk n =>
    apply Matrix.ext; intro k u
    change (quditBraid R d n n * quditCup R d n) k u = quditCup R d n k u
    rw [quditBraid, permMatrix_mul_left, quditBraidEquiv_symm]
    obtain ⟨⟨i, j⟩, rfl⟩ := (quditProdEquiv d n n).surjective k
    rw [quditBraidEquiv_apply_prod, quditCup_apply_prod, quditCup_apply_prod]
    simp [eq_comm]

/-- Canonical `SelfDualPROP` instance on `QuditMatPROP R d` with the Bell-state cup `quditCup R d 1`
and Bell-effect cap `quditCap R d 1`. -/
instance QuditMatPROP.instSelfDualPROP (R : Type u) [CommSemiring R] (d : ℕ) :
    SelfDualPROP (QuditMatPROP R d) :=
  @SelfDualPROP.ofObj (QuditMatPROP R d) (instSelfDualCompactQuditMat R d)

/-- Canonical `SelfDualPROP` instance on `(QuditMatDaggerPROP R d).toPROP`. -/
instance QuditMatDaggerPROP.instSelfDualPROP (R : Type u) [CommSemiring R] [StarRing R] (d : ℕ) :
    SelfDualPROP (QuditMatDaggerPROP R d).toPROP :=
  QuditMatPROP.instSelfDualPROP R d

/-- Canonical `SelfDualDaggerPROP` instance on `QuditMatDaggerPROP R d`. -/
instance QuditMatDaggerPROP.instSelfDualDaggerPROP (R : Type u) [CommSemiring R] [StarRing R]
    (d : ℕ) :
    SelfDualDaggerPROP (QuditMatDaggerPROP R d) where
  dagger_cup := quditCup_conjTranspose R d 1

/-- Canonical `SelfDualPROP` instance on `(QuditMatTransposeDaggerPROP R d).toPROP`. -/
instance QuditMatTransposeDaggerPROP.instSelfDualPROP (R : Type u) [CommSemiring R] (d : ℕ) :
    SelfDualPROP (QuditMatTransposeDaggerPROP R d).toPROP :=
  QuditMatPROP.instSelfDualPROP R d

/-- Canonical `SelfDualDaggerPROP` instance on `QuditMatTransposeDaggerPROP R d`. -/
instance QuditMatTransposeDaggerPROP.instSelfDualDaggerPROP (R : Type u) [CommSemiring R] (d : ℕ) :
    SelfDualDaggerPROP (QuditMatTransposeDaggerPROP R d) where
  dagger_cup := quditCup_transpose R d 1

/-- Closed loop scalar on `n` wires in `QuditMatPROP R d`: `cup n ≫ cap n = d ^ n • 1`. -/
theorem quditCup_comp_cap (R : Type u) [CommSemiring R] (d n : ℕ) :
    (QuditMatPROP R d).comp (quditCup R d n) (quditCap R d n) =
      (d ^ n : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) := by
  apply Matrix.ext; intro u v
  have huv : u = v := fin_pow_zero_subsingleton d u v
  subst huv
  change (quditCap R d n * quditCup R d n) u u = (d ^ n : R) * (1 : Matrix _ _ R) u u
  rw [Matrix.mul_apply, ← Equiv.sum_comp (quditProdEquiv d n n), Fintype.sum_prod_type]
  simp [quditCap_apply_prod, quditCup_apply_prod]

/-- Closed loop scalar on a single qudit wire: `cup 1 ≫ cap 1 = d • 1`. -/
theorem quditCup_comp_cap_one (R : Type u) [CommSemiring R] (d : ℕ) :
    (QuditMatPROP R d).comp (quditCup R d 1) (quditCap R d 1) =
      (d : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) := by
  simpa using quditCup_comp_cap R d 1

/-- Parallel cups composed with parallel caps in `QuditMatPROP R d` equal `d ^ n • 1`. -/
theorem qudit_cups_comp_caps (R : Type u) [CommSemiring R] (d n : ℕ) :
    (QuditMatPROP R d).comp
      (SelfDualPROP.cups (QuditMatPROP R d) n)
      (SelfDualPROP.caps (QuditMatPROP R d) n) =
      (d ^ n : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) := by
  induction n with
  | zero =>
    change (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) * 1 = (d ^ 0 : R) • 1
    have h0 : (d : R) ^ 0 = 1 := pow_zero (d : R)
    rw [h0, one_smul, Matrix.mul_one]
  | succ n ih =>
    unfold SelfDualPROP.cups SelfDualPROP.caps
    rw [homCast_comp, (QuditMatPROP R d).tensor_comp, ih]
    have hcup : SelfDualPROP.cup (P := QuditMatPROP R d) = quditCup R d 1 := rfl
    have hcap : SelfDualPROP.cap (P := QuditMatPROP R d) = quditCap R d 1 := rfl
    rw [hcup, hcap, quditCup_comp_cap_one]
    apply Matrix.ext; intro u v
    have huv : u = v := fin_pow_zero_subsingleton d u v
    subst huv
    change quditTensor
        ((d ^ n : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R))
        ((d : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R)) u u =
      ((d ^ (n + 1) : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R)) u u
    have hu : u = quditProdEquiv d 0 0 (u, u) := fin_pow_zero_subsingleton d _ _
    conv_lhs => rw [hu]
    rw [quditTensor_apply_prod]
    change ((d ^ n : R) * (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) u u) *
        ((d : R) * (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) u u) =
      (d ^ (n + 1) : R) * (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) u u
    simp [pow_succ]

/-- Categorical loop scalar `cup X ≫ cap X` in `(QuditMatPROP R d).Obj` equals `d ^ X.val • 1`. -/
theorem qudit_loop_eq_dim (R : Type u) [CommSemiring R] (d : ℕ)
    (X : (QuditMatPROP R d).Obj) :
    (SelfDualCompactCategory.cup X ≫ SelfDualCompactCategory.cap X :
      (QuditMatPROP R d).Hom 0 0) =
      (d ^ X.val : R) • (1 : Matrix (Fin (d ^ 0)) (Fin (d ^ 0)) R) := by
  change (QuditMatPROP R d).comp
    (SelfDualPROP.cupN (QuditMatPROP R d) X.val)
    (SelfDualPROP.capN (QuditMatPROP R d) X.val) = _
  unfold SelfDualPROP.cupN SelfDualPROP.capN
  rw [(QuditMatPROP R d).assoc, ← (QuditMatPROP R d).assoc (PermPROP.permHom _ _),
    ← PermPROP.permHom_trans, Equiv.self_trans_symm, PermPROP.permHom_refl,
    (QuditMatPROP R d).id_comp]
  exact qudit_cups_comp_caps R d X.val

end QuditMat

/-! ### 3. Concrete Qubit Gates & Sanity-Check Identities -/

section QubitGates

/-- Pauli-X (NOT) gate on 1 qubit in `QuditMatPROP R 2`. -/
def qubitX (R : Type u) [CommSemiring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 0]

/-- Pauli-Z gate on 1 qubit in `QuditMatPROP R 2`. -/
def qubitZ (R : Type u) [CommRing R] : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; 0, -1]

/-- Hadamard gate `H = (1 / √2) • !![1, 1; 1, -1]` on 1 qubit in `QuditMatPROP ℂ 2`. -/
noncomputable def qubitH : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 1; 1, -1]

/-- Controlled-NOT (CNOT) gate on 2 qubits (control = wire 0, target = wire 1). -/
def qubitCNOT (R : Type u) [CommSemiring R] : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- The 2-qubit SWAP matrix `(QuditMatPROP R 2).braid 1 1` as a `4 × 4` matrix. -/
def qubitSwap (R : Type u) [CommSemiring R] : Matrix (Fin 4) (Fin 4) R :=
  (QuditMatPROP R 2).braid 1 1

/-- Reversed CNOT gate (control = wire 1, target = wire 0): `SWAP ≫ CNOT ≫ SWAP`. -/
def qubitCNOTRev (R : Type u) [CommSemiring R] : Matrix (Fin 4) (Fin 4) R :=
  qubitSwap R * qubitCNOT R * qubitSwap R

theorem qubitX_mul_self (R : Type u) [CommSemiring R] :
    qubitX R * qubitX R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitX, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitZ_mul_self (R : Type u) [CommRing R] :
    qubitZ R * qubitZ R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitH_mul_self :
    qubitH * qubitH = 1 := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    field_simp [hne]
    rw [hsq]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitH, Matrix.mul_apply, Fin.sum_univ_two, h2]

theorem qubitH_X_H :
    qubitH * qubitX ℂ * qubitH = qubitZ ℂ := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have h2 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = 1 := by
    field_simp [hne]
    rw [hsq]
    ring
  have h2sq : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 * 2 = 1 := by
    field_simp [hne]
    rw [hsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitH, qubitX, qubitZ, Matrix.mul_apply, Fin.sum_univ_two, h2]
  · ring_nf
    rw [h2sq]

theorem qubitCNOT_mul_self (R : Type u) [CommSemiring R] :
    qubitCNOT R * qubitCNOT R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitCNOT, Matrix.mul_apply, Fin.sum_univ_four]

theorem qubitCNOT_comp_self (R : Type u) [CommSemiring R] :
    (QuditMatPROP R 2).comp (m := 2) (n := 2) (k := 2) (qubitCNOT R) (qubitCNOT R) =
      (QuditMatPROP R 2).id 2 :=
  qubitCNOT_mul_self R

/-- The 2-qubit SWAP matrix `(QuditMatPROP R 2).braid 1 1` explicitly. -/
theorem qubitSwap_eq (R : Type u) [CommSemiring R] :
    qubitSwap R = !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1] := by
  have hbraid : ∀ (j : Fin 4),
      quditBraidEquiv 2 1 1 j = (![0, 2, 1, 3] : Fin 4 → Fin 4) j := by
    decide
  ext i j
  change (if i = quditBraidEquiv 2 1 1 j then (1 : R) else 0) = _
  rw [hbraid j]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit matrix of `qubitCNOTRev R`. -/
theorem qubitCNOTRev_eq (R : Type u) [CommSemiring R] :
    qubitCNOTRev R = !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0] := by
  unfold qubitCNOTRev
  rw [qubitSwap_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitCNOT, Matrix.mul_apply, Fin.sum_univ_four]

/-- Three alternating CNOT gates implement the 2-qubit SWAP gate:
`CNOT ≫ CNOT_rev ≫ CNOT = SWAP`. -/
theorem three_CNOT_eq_swap (R : Type u) [CommSemiring R] :
    (QuditMatPROP R 2).comp (m := 2) (n := 2) (k := 2) (qubitCNOT R)
      ((QuditMatPROP R 2).comp (m := 2) (n := 2) (k := 2) (qubitCNOTRev R) (qubitCNOT R)) =
      (QuditMatPROP R 2).braid 1 1 := by
  change (qubitCNOT R * qubitCNOTRev R) * qubitCNOT R = qubitSwap R
  rw [qubitCNOTRev_eq, qubitSwap_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitCNOT, Matrix.mul_apply, Fin.sum_univ_four]

end QubitGates

end CoherenceTheorems
