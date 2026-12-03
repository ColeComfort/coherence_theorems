/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.CompactClosed

/-!
# Self-Dual (Dagger) Compact Closed Categories

In quantum circuits and graphical calculi (ZX, ZW, ZH), every wire object is canonically
self-dual (`Xᘁ = X`) with a symmetric cup `η : 𝟙_ C ⟶ X ⊗ X` and cap `ε : X ⊗ X ⟶ 𝟙_ C`.
Working directly with `SelfDualCompactCategory` eliminates `Xᘁ` / `Xᘁᘁ` type noise.

To avoid typeclass diamonds with categories that already carry a `RightRigidCategory`
instance (such as `FGModuleCat K`), the bridge to `ExactPairing X X` and `RightRigidCategory C`
is provided as a **scoped instance** inside `SelfDualCompactCategory`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

/-- A symmetric self-dual compact closed category: every object `X` has a symmetric cup
`cup X : 𝟙_ C ⟶ X ⊗ X` and cap `cap X : X ⊗ X ⟶ 𝟙_ C` satisfying the snake equations. -/
class SelfDualCompactCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The cup (Bell state / coevaluation) `𝟙_ C ⟶ X ⊗ X`. -/
  cup : ∀ (X : C), 𝟙_ C ⟶ X ⊗ X
  /-- The cap (Bell effect / evaluation) `X ⊗ X ⟶ 𝟙_ C`. -/
  cap : ∀ (X : C), X ⊗ X ⟶ 𝟙_ C
  /-- Left snake equation. -/
  cup_cap : ∀ (X : C),
    X ◁ cup X ≫ (α_ X X X).inv ≫ cap X ▷ X = (ρ_ X).hom ≫ (λ_ X).inv := by cat_disch
  /-- Right snake equation. -/
  cap_cup : ∀ (X : C),
    cup X ▷ X ≫ (α_ X X X).hom ≫ X ◁ cap X = (λ_ X).hom ≫ (ρ_ X).inv := by cat_disch
  /-- The cup is symmetric under swapping the two wires. -/
  cup_symm : ∀ (X : C), cup X ≫ (β_ X X).hom = cup X := by cat_disch

attribute [reassoc (attr := simp)] SelfDualCompactCategory.cup_cap
  SelfDualCompactCategory.cap_cup SelfDualCompactCategory.cup_symm

namespace SelfDualCompactCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [SelfDualCompactCategory C]

/-- Scoped `ExactPairing X X` instance induced by a `SelfDualCompactCategory`. -/
@[instance_reducible]
scoped instance exactPairingSelf (X : C) : ExactPairing X X where
  coevaluation' := cup X
  evaluation' := cap X
  coevaluation_evaluation' := cup_cap X
  evaluation_coevaluation' := cap_cup X

/-- Scoped `RightRigidCategory C` instance induced by a `SelfDualCompactCategory`. -/
@[instance_reducible]
scoped instance rightRigid : RightRigidCategory C where
  rightDual X := ⟨X⟩

/-- Symmetry of the cap follows automatically from `cup_symm` and the snake equations. -/
@[reassoc (attr := simp)]
theorem cap_symm (X : C) : (β_ X X).hom ≫ cap X = cap X := by
  let _ : ExactPairing X X := exactPairingSelf X
  apply (tensorLeftHomEquiv X X X (𝟙_ C)).injective
  have hswap : (cup X ≫ (β_ X X).inv) ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ cap X) =
      (λ_ X).hom ≫ (ρ_ X).inv :=
    (BraidedCategory.exactPairing_swap X X).evaluation_coevaluation'
  have hcup : cup X ≫ (β_ X X).inv = cup X := by
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact cup_symm X
  rw [hcup] at hswap
  change (λ_ X).inv ≫ cup X ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).hom ≫ cap X) =
    (λ_ X).inv ≫ cup X ▷ X ≫ (α_ X X X).hom ≫ X ◁ cap X
  rw [cap_cup, hswap]

/-- The transpose `fᵀ : Y ⟶ X` of a morphism `f : X ⟶ Y` in a self-dual compact closed category. -/
def transpose {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  (ρ_ Y).inv ≫ Y ◁ cup X ≫ (α_ Y X X).inv ≫ (Y ◁ f ≫ cap Y) ▷ X ≫ (λ_ X).hom

/-- Scoped postfix notation `fᵀ` for `SelfDualCompactCategory.transpose f`. -/
scoped postfix:max "ᵀ" => SelfDualCompactCategory.transpose

/-- `transpose` agrees with Mathlib's `rightAdjointMate` under `exactPairingSelf`. -/
theorem transpose_eq_rightAdjointMate {X Y : C} (f : X ⟶ Y) :
    letI : HasRightDual X := ⟨X⟩
    letI : HasRightDual Y := ⟨Y⟩
    fᵀ = fᘁ := by
  let _ : HasRightDual X := ⟨X⟩
  let _ : HasRightDual Y := ⟨Y⟩
  unfold transpose rightAdjointMate
  simp only [ExactPairing.coevaluation, ExactPairing.evaluation, comp_whiskerRight, Category.assoc]
  congr 2
  rw [← associator_inv_naturality_middle_assoc]
  rfl

@[simp]
theorem transpose_id (X : C) : (𝟙 X)ᵀ = 𝟙 X := by
  let _ : RightRigidCategory C := rightRigid
  rw [transpose_eq_rightAdjointMate]
  exact rightAdjointMate_id

@[simp]
theorem transpose_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g)ᵀ = gᵀ ≫ fᵀ := by
  let _ : RightRigidCategory C := rightRigid
  rw [transpose_eq_rightAdjointMate, transpose_eq_rightAdjointMate, transpose_eq_rightAdjointMate]
  exact comp_rightAdjointMate

/-- Sliding a morphism `f : X ⟶ Y` across a cup yields `fᵀ` on the other leg. -/
@[reassoc]
theorem cup_slide {X Y : C} (f : X ⟶ Y) :
    cup X ≫ f ▷ X = cup Y ≫ Y ◁ fᵀ := by
  let _ : RightRigidCategory C := rightRigid
  rw [transpose_eq_rightAdjointMate]
  exact (coevaluation_comp_rightAdjointMate f).symm

/-- Sliding a morphism `f : X ⟶ Y` across a cap yields `fᵀ` on the other leg. -/
@[reassoc]
theorem cap_slide {X Y : C} (f : X ⟶ Y) :
    Y ◁ f ≫ cap Y = fᵀ ▷ X ≫ cap X := by
  let _ : RightRigidCategory C := rightRigid
  rw [transpose_eq_rightAdjointMate]
  exact (rightAdjointMate_comp_evaluation f).symm

/-- Transpose is an involution in a symmetric self-dual compact closed category: `(fᵀ)ᵀ = f`. -/
@[simp]
theorem transpose_transpose {X Y : C} (f : X ⟶ Y) : (fᵀ)ᵀ = f := by
  let _ : ExactPairing X X := exactPairingSelf X
  -- Compare `cup X ≫ X ◁ (fᵀ)ᵀ` and `cup X ≫ X ◁ f` using `cup_symm` and `cup_slide`.
  have h : η_ X X ≫ X ◁ (fᵀ)ᵀ = η_ X X ≫ X ◁ f := by
    change cup X ≫ X ◁ (fᵀ)ᵀ = cup X ≫ X ◁ f
    calc
      cup X ≫ X ◁ (fᵀ)ᵀ
        = cup Y ≫ fᵀ ▷ Y := (cup_slide fᵀ).symm
      _ = cup Y ≫ (β_ Y Y).hom ≫ fᵀ ▷ Y := by rw [cup_symm_assoc]
      _ = cup Y ≫ Y ◁ fᵀ ≫ (β_ Y X).hom := by rw [braiding_naturality_right]
      _ = (cup X ≫ f ▷ X) ≫ (β_ Y X).hom := by rw [← cup_slide_assoc, Category.assoc]
      _ = cup X ≫ (β_ X X).hom ≫ X ◁ f := by rw [Category.assoc, braiding_naturality_left]
      _ = cup X ≫ X ◁ f := by rw [cup_symm_assoc]
  have h' := congrArg (tensorLeftHomEquiv (𝟙_ C) X X Y).symm h
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h'
  exact (cancel_epi (ρ_ X).hom).1 h'

/-- Self-dual map–state duality `(X ⟶ Y) ≃ (𝟙_ C ⟶ X ⊗ Y)`. -/
noncomputable def mapStateEquiv (X Y : C) : (X ⟶ Y) ≃ (𝟙_ C ⟶ X ⊗ Y) :=
  (Iso.homCongr (ρ_ X) (Iso.refl Y)).symm.trans (tensorLeftHomEquiv (𝟙_ C) X X Y)

end SelfDualCompactCategory

/-- A self-dual dagger compact closed category is a self-dual compact closed dagger symmetric
monoidal category where `(cup X)† = cap X`. -/
class SelfDualDaggerCompactCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [SelfDualCompactCategory C]
    [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C] : Prop where
  dagger_cup : ∀ (X : C), (SelfDualCompactCategory.cup X)† = SelfDualCompactCategory.cap X

namespace SelfDualDaggerCompactCategory

open SelfDualCompactCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [SelfDualCompactCategory C] [DaggerCategory C] [DaggerMonoidalCategory C]
  [DaggerBraidedCategory C] [SelfDualDaggerCompactCategory C]

@[simp]
theorem dagger_cup_eq (X : C) : (cup X)† = cap X :=
  SelfDualDaggerCompactCategory.dagger_cup X

@[simp]
theorem dagger_cap_eq (X : C) : (cap X)† = cup X := by
  rw [← dagger_cup_eq, DaggerCategory.dagger_dagger]

/-- Scoped bridge to `DaggerCompactClosedCategory` via `SelfDualCompactCategory.rightRigid`. -/
scoped instance toDaggerCompactClosed :
    letI : RightRigidCategory C := SelfDualCompactCategory.rightRigid
    DaggerCompactClosedCategory C := by
  let _ : RightRigidCategory C := SelfDualCompactCategory.rightRigid
  exact ⟨fun X => by
    change (cup X)† = (β_ X X).hom ≫ cap X
    rw [dagger_cup_eq, cap_symm]⟩

/-- Dagger and transpose commute in a self-dual dagger compact closed category. -/
theorem dagger_transpose {X Y : C} (f : X ⟶ Y) : (fᵀ)† = (f†)ᵀ := by
  let _ : RightRigidCategory C := SelfDualCompactCategory.rightRigid
  let _ : DaggerCompactClosedCategory C := toDaggerCompactClosed
  rw [transpose_eq_rightAdjointMate, transpose_eq_rightAdjointMate]
  exact DaggerCompactClosed.dagger_rightAdjointMate f

/-- Quantum teleportation identity (purely structural): bending a wire through a Bell state
(`cup X`) and post-selecting on a Bell effect (`cap X`) implements the identity channel `𝟙 X`. -/
theorem teleportation_id (X : C) :
    (ρ_ X).inv ≫ X ◁ cup X ≫ (α_ X X X).inv ≫ (cup X)† ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  rw [dagger_cup_eq]
  rw [SelfDualCompactCategory.cup_cap_assoc]
  simp

end SelfDualDaggerCompactCategory

end CoherenceTheorems
