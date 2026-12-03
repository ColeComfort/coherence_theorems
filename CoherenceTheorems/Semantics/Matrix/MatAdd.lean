/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import CoherenceTheorems.CategoryTheory.PROP.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Perm
public import CoherenceTheorems.CategoryTheory.PROP.Scalable
public import CoherenceTheorems.Algebra.Frobenius
public import CoherenceTheorems.Algebra.Hopf

/-!
# Additive Matrix PROP (`MatAddPROP`) and Thick-Wire Matrix Arrows

This file constructs the additive matrix PROP `MatAddPROP R` over an arbitrary commutative
semiring `R` (the semantic model for graphical linear algebra and Interacting Hopf Algebras):

* Permutation matrices `permMatrix` and `homCast_matrix`.
* **Additive matrix PROP** `MatAddPROP R`:
  - `Hom m n := Matrix (Fin n) (Fin m) R`
  - `comp f g := g * f`, `id n := 1`, `tensor` via block diagonal `Matrix.fromBlocks`,
    `braid` via permutation matrices of `finEquivBraid`
  - Dagger versions `MatAddDaggerPROP R` (`conjTranspose`) and
    `MatAddTransposeDaggerPROP R` (`transpose`)
* Canonical algebraic structures on `1` in `MatAddPROP R`:
  - `MatAddPROP.commMon`, `MatAddPROP.commComon`, `MatAddPROP.commBialg`
  - `addScale`, `MatAddPROP.ringBialg` (for any `CommSemiring R`), and `MatAddPROP.hopfAlg`
    (for any `CommRing R`)
* **Scalable thick-wire matrix arrows** `Scalable.matArrowOf` for any
  `PROPFunctor (MatAddPROP R) P`, functorial with respect to identity, matrix multiplication,
  block-diagonal direct sum, and block wire swaps.
-/

@[expose] public section

universe u w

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

/-! ### Additive Matrix PROP (`MatAddPROP`) -/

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

/-! ### Canonical `RingBialgInPROP` and `HopfAlgInPROP` on `MatAddPROP R` -/

/-- `1 × 1` scalar matrix `[r] : 1 ⟶ 1` in `MatAddPROP R`. -/
def addScale (R : Type u) (r : R) : Matrix (Fin 1) (Fin 1) R :=
  Matrix.of fun _ _ => r

@[simp]
theorem addScale_apply (R : Type u) (r : R) (i j : Fin 1) :
    addScale R r i j = r := rfl

/-- Canonical `R`-bialgebra structure on `MatAddPROP R` for any commutative semiring `R`. -/
def MatAddPROP.ringBialg (R : Type u) [CommSemiring R] : RingBialgInPROP R (MatAddPROP R) where
  toCommBialgInPROP := MatAddPROP.commBialg R
  scale r := addScale R r
  scale_zero := by
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    simp [MatAddPROP, MatAddPROP.commBialg, MatAddPROP.commMon, MatAddPROP.commComon,
      addScale, addUnit, addCounit]
  scale_one := by
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    simp [MatAddPROP, addScale]
  scale_add r s := by
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    simp [MatAddPROP, MatAddPROP.commBialg, MatAddPROP.commMon, MatAddPROP.commComon,
      addScale, addMul, addComul, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val]
  scale_mul r s := by
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j
    simp [MatAddPROP, addScale, Matrix.mul_apply]
  scale_μ r := by
    apply Matrix.ext; intro i j
    fin_cases i; fin_cases j <;>
      simp [MatAddPROP, MatAddPROP.commBialg, MatAddPROP.commMon,
        addScale, addMul, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val]
  scale_η r := by
    apply Matrix.ext; intro _ j; exact j.elim0
  scale_δ r := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [MatAddPROP, MatAddPROP.commBialg, MatAddPROP.commComon,
        addScale, addComul, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val]
  scale_ε r := by
    apply Matrix.ext; intro i _; exact i.elim0

/-- Canonical Hopf algebra structure on `MatAddPROP R` for any commutative ring `R`
(with antipode `[-1]`). -/
def MatAddPROP.hopfAlg (R : Type u) [CommRing R] : HopfAlgInPROP (MatAddPROP R) :=
  (MatAddPROP.ringBialg R).toHopfAlg

/-! ### Scalable Thick-Wire Matrix Arrows (`Scalable.matArrowOf`) -/

namespace Scalable

section MatrixArrows

/-- Thick-wire matrix arrow associated to an `n × m` matrix `A` over an arbitrary commutative
semiring `R`, pushed forward along a `PROPFunctor (MatAddPROP R) P`. -/
def matArrowOf {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) R) :
    (⟨[m]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  homCast (sum_singleton' m).symm (sum_singleton' n).symm (F.map A)

/-- The identity matrix `1` maps to the thick-wire identity `𝟙 ⟨[n]⟩`. -/
@[simp]
theorem matArrowOf_one {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) (n : ℕ) :
    matArrowOf F (1 : Matrix (Fin n) (Fin n) R) = 𝟙 (⟨[n]⟩ : ScalableObj P) := by
  unfold matArrowOf
  change homCast (sum_singleton' n).symm (sum_singleton' n).symm
      (F.map ((MatAddPROP R).id n)) = P.id ([n] : List ℕ).sum
  rw [F.map_id, PermPROP.homCast_id]

/-- Composition of thick-wire matrix arrows is matrix multiplication. -/
@[simp]
theorem matArrowOf_mul {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) {m n k : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (C : Matrix (Fin k) (Fin n) R) :
    matArrowOf F A ≫ matArrowOf F C = matArrowOf F (C * A) := by
  change P.comp
      (homCast (sum_singleton' m).symm (sum_singleton' n).symm (F.map A))
      (homCast (sum_singleton' n).symm (sum_singleton' k).symm (F.map C)) =
    homCast (sum_singleton' m).symm (sum_singleton' k).symm
      (F.map ((MatAddPROP R).comp A C))
  rw [PermPROP.homCast_comp]
  exact congrArg (homCast (sum_singleton' m).symm (sum_singleton' k).symm)
    (F.map_comp A C).symm

/-- Block-diagonal matrix arrow `addTensor A C` decomposes via divider and gatherer. -/
theorem matArrowOf_block {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (C : Matrix (Fin n₂) (Fin m₂) R) :
    matArrowOf F (addTensor A C) =
      (divide P m₁ m₂).hom ≫ (matArrowOf F A ⊗ₘ matArrowOf F C) ≫ (gather P n₁ n₂).hom := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_gather, toObjHom_tensorHom]
  unfold matArrowOf
  rw [toObjHom_homCast, toObjHom_homCast, toObjHom_homCast, eqToHom_tensorHom_both]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hten : ((F.map A : (⟨m₁⟩ : P.Obj) ⟶ ⟨n₁⟩) ⊗ₘ
      (F.map C : (⟨m₂⟩ : P.Obj) ⟶ ⟨n₂⟩)) =
      eqToHom (PROP.obj_ext P rfl : ((⟨m₁⟩ : P.Obj) ⊗ ⟨m₂⟩) = ⟨m₁ + m₂⟩) ≫
        (F.map (addTensor A C) : (⟨m₁ + m₂⟩ : P.Obj) ⟶ ⟨n₁ + n₂⟩) ≫
        eqToHom (PROP.obj_ext P rfl : (⟨n₁ + n₂⟩ : P.Obj) = ⟨n₁⟩ ⊗ ⟨n₂⟩) := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (F.map_tensor A C).symm
  have hten' := congrArg (fun k =>
    eqToHom (PROP.obj_ext P (sum_singleton' (m₁ + m₂)) :
      (⟨([m₁ + m₂] : List ℕ).sum⟩ : P.Obj) = (⟨m₁⟩ : P.Obj) ⊗ ⟨m₂⟩) ≫
    k ≫
    eqToHom (PROP.obj_ext P (sum_singleton' (n₁ + n₂)).symm :
      ((⟨n₁⟩ : P.Obj) ⊗ ⟨n₂⟩) = ⟨([n₁ + n₂] : List ℕ).sum⟩)) hten.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hten'

/-- Block-diagonal matrix arrow expressed with `Matrix.fromBlocks A 0 0 C`. -/
theorem matArrowOf_fromBlocks_diag {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (C : Matrix (Fin n₂) (Fin m₂) R) :
    matArrowOf F (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C)) =
      (divide P m₁ m₂).hom ≫ (matArrowOf F A ⊗ₘ matArrowOf F C) ≫ (gather P n₁ n₂).hom :=
  matArrowOf_block F A C

/-- Block swap permutation matrix arrow `addBraid R m n` equals divider, braiding, and gatherer. -/
theorem matArrowOf_braid {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) (m n : ℕ) :
    matArrowOf F (addBraid R m n) =
      (divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom := by
  rw [divide_symm]
  unfold matArrowOf
  change homCast (sum_singleton' (m + n)).symm (sum_singleton' (n + m)).symm
      (F.map ((MatAddPROP R).braid m n)) = _
  rw [F.map_braid]

/-- Block swap permutation matrix arrow `permMatrix R (finEquivBraid m n)` equals divider, braiding,
and gatherer. -/
theorem matArrowOf_swap {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (F : PROPFunctor (MatAddPROP R) P) (m n : ℕ) :
    matArrowOf F (permMatrix R (finEquivBraid m n)) =
      (divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom :=
  matArrowOf_braid F m n

end MatrixArrows

end Scalable

end CoherenceTheorems
