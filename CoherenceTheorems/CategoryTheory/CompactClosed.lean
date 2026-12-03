/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import CoherenceTheorems.CategoryTheory.Dagger

/-!
# Compact Closed and Dagger Compact Closed Categories

In Mathlib, a compact closed category is a `SymmetricCategory` equipped with a
`RightRigidCategory` instance (which yields left duals via
`BraidedCategory.rigidCategoryOfRightRigidCategory`). We therefore layer the compact-closed API
directly on `[MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]` to avoid
redundant data-bearing classes and typeclass diamonds (e.g. with `FGModuleCat K`).

## Main definitions
* `CompactClosed.trace` — canonical categorical partial trace `(X ⊗ U ⟶ Y ⊗ U) → (X ⟶ Y)`
* `CompactClosed.dim` — categorical dimension scalar `𝟙_ C ⟶ 𝟙_ C`
* `CompactClosed.mapStateEquiv` — map–state duality (Choi–Jamiołkowski isomorphism)
  `(X ⟶ Y) ≃ (𝟙_ C ⟶ Xᘁ ⊗ Y)` derived cleanly via Mathlib's `tensorLeftHomEquiv` +
  `BraidedCategory.exactPairing_swap`
* `DaggerCompactClosedCategory` — Prop mixin requiring `(η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ`
* `DaggerCompactClosed.conj` — conjugate of a morphism `(f†)ᘁ`
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

namespace CompactClosed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C]

/-- The categorical partial trace of `f : X ⊗ U ⟶ Y ⊗ U` along `U`. -/
noncomputable def trace {X Y : C} (U : C) (f : X ⊗ U ⟶ Y ⊗ U) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ f ▷ Uᘁ ≫ (α_ Y U Uᘁ).hom ≫
    Y ◁ ((β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (ρ_ Y).hom

/-- The categorical dimension (closed loop scalar) of an object `X`. -/
noncomputable def dim (X : C) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

/-- Trace of the identity on `𝟙_ C ⊗ U` recovers `dim U`. -/
theorem trace_id_unit (U : C) :
    trace U (𝟙 (𝟙_ C ⊗ U)) = dim U := by
  unfold trace dim
  simp only [id_whiskerRight, Category.id_comp]
  calc
    (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ η_ U Uᘁ ≫ (α_ (𝟙_ C) U Uᘁ).inv ≫ (α_ (𝟙_ C) U Uᘁ).hom ≫
        𝟙_ C ◁ ((β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (ρ_ (𝟙_ C)).hom
      = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ (η_ U Uᘁ ≫ (β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (λ_ (𝟙_ C)).hom := by
          rw [Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc]
          congr 1
          · exact (unitors_inv_equal (C := C)).symm
          · congr 1
            exact (unitors_equal (C := C)).symm
    _ = η_ U Uᘁ ≫ (β_ U Uᘁ).hom ≫ ε_ U Uᘁ := by
          rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

/-- Tightening (left naturality) of the canonical trace. -/
theorem trace_comp_left {X' X Y : C} (U : C) (g : X' ⟶ X) (f : X ⊗ U ⟶ Y ⊗ U) :
    trace U (g ▷ U ≫ f) = g ≫ trace U f := by
  unfold trace
  rw [comp_whiskerRight]
  slice_lhs 3 4 => rw [← associator_inv_naturality_left]
  slice_lhs 2 3 => rw [whisker_exchange]
  slice_lhs 1 2 => rw [← rightUnitor_inv_naturality]
  simp only [Category.assoc]

/-- Tightening (right naturality) of the canonical trace. -/
theorem trace_comp_right {X Y Y' : C} (U : C) (f : X ⊗ U ⟶ Y ⊗ U) (h : Y ⟶ Y') :
    trace U (f ≫ h ▷ U) = trace U f ≫ h := by
  unfold trace
  rw [comp_whiskerRight]
  slice_lhs 5 6 => rw [associator_naturality_left]
  slice_lhs 6 7 => rw [← whisker_exchange]
  slice_lhs 7 8 => rw [rightUnitor_naturality]
  simp only [Category.assoc]

/-- Map–state duality (Choi–Jamiołkowski isomorphism) `(X ⟶ Y) ≃ (𝟙_ C ⟶ Xᘁ ⊗ Y)`,
derived directly from Mathlib's `tensorLeftHomEquiv` and `BraidedCategory.exactPairing_swap`. -/
noncomputable def mapStateEquiv (X Y : C) : (X ⟶ Y) ≃ (𝟙_ C ⟶ Xᘁ ⊗ Y) :=
  letI : ExactPairing Xᘁ X := BraidedCategory.exactPairing_swap X Xᘁ
  (Iso.homCongr (ρ_ X) (Iso.refl Y)).symm.trans (tensorLeftHomEquiv (𝟙_ C) Xᘁ X Y)

/-- The name (Choi–Jamiołkowski state) of `f : X ⟶ Y` is `𝟙_ C ⟶ Xᘁ ⊗ Y`. -/
noncomputable def name {X Y : C} (f : X ⟶ Y) : 𝟙_ C ⟶ Xᘁ ⊗ Y :=
  η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ f

/-- `mapStateEquiv` sends `f` to `name f`. -/
theorem mapStateEquiv_apply {X Y : C} (f : X ⟶ Y) :
    mapStateEquiv X Y f = name f := by
  let _ : ExactPairing Xᘁ X := BraidedCategory.exactPairing_swap X Xᘁ
  change ((Iso.homCongr (ρ_ X) (Iso.refl Y)).symm.trans
      (tensorLeftHomEquiv (𝟙_ C) Xᘁ X Y)) f = η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ f
  simp only [Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_symm_mk,
    Iso.refl_inv, Category.comp_id, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  change (λ_ (𝟙_ C)).inv ≫ (η_ X Xᘁ ≫ (β_ Xᘁ X).inv) ▷ 𝟙_ C ≫ (α_ Xᘁ X (𝟙_ C)).hom ≫
      Xᘁ ◁ ((ρ_ X).hom ≫ f) = η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ f
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding Xᘁ X, whiskerLeft_comp]
  monoidal

/-- Naturality of `name` on the codomain. -/
@[simp]
theorem name_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    name (f ≫ g) = name f ≫ Xᘁ ◁ g := by
  simp [name, whiskerLeft_comp, Category.assoc]

/-- Sliding a morphism through `name` turns precomposition into mate action on `Xᘁ`. -/
theorem comp_name {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    name (f ≫ g) = name g ≫ fᘁ ▷ Z := by
  unfold name
  calc
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ (f ≫ g)
      = (η_ X Xᘁ ≫ f ▷ Xᘁ) ≫ (β_ Y Xᘁ).hom ≫ Xᘁ ◁ g := by
          rw [whiskerLeft_comp, ← braiding_naturality_left_assoc, Category.assoc]
    _ = (η_ Y Yᘁ ≫ Y ◁ fᘁ) ≫ (β_ Y Xᘁ).hom ≫ Xᘁ ◁ g := by
          rw [coevaluation_comp_rightAdjointMate]
    _ = η_ Y Yᘁ ≫ (β_ Y Yᘁ).hom ≫ fᘁ ▷ Y ≫ Xᘁ ◁ g := by
          rw [Category.assoc, braiding_naturality_right_assoc]
    _ = (η_ Y Yᘁ ≫ (β_ Y Yᘁ).hom ≫ Yᘁ ◁ g) ≫ fᘁ ▷ Z := by
          rw [← whisker_exchange]
          simp only [Category.assoc]

end CompactClosed

/-- A dagger compact closed category is a dagger symmetric monoidal right-rigid category
where `(η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ` for every object `X`. -/
class DaggerCompactClosedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [RightRigidCategory C]
    [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C] : Prop where
  dagger_coevaluation : ∀ (X : C), (η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ

namespace DaggerCompactClosed

section Basic

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [DaggerCategory C]

/-- The conjugate of a morphism `f : X ⟶ Y` is `conj f := (f†)ᘁ : Xᘁ ⟶ Yᘁ`. -/
noncomputable def conj {X Y : C} (f : X ⟶ Y) : Xᘁ ⟶ Yᘁ :=
  (f†)ᘁ

/-- `conj` is covariant and preserves identities and composition. -/
@[simp]
theorem conj_id (X : C) : conj (𝟙 X) = 𝟙 (Xᘁ) := by
  simp [conj]

@[simp]
theorem conj_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conj (f ≫ g) = conj f ≫ conj g := by
  simp [conj, comp_rightAdjointMate]

end Basic

section DaggerCompact

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] [DaggerCategory C] [DaggerMonoidalCategory C]
  [DaggerBraidedCategory C] [DaggerCompactClosedCategory C]

@[simp]
theorem dagger_coevaluation (X : C) : (η_ X Xᘁ)† = (β_ X Xᘁ).hom ≫ ε_ X Xᘁ :=
  DaggerCompactClosedCategory.dagger_coevaluation X

@[simp]
theorem dagger_evaluation (X : C) : (ε_ X Xᘁ)† = η_ X Xᘁ ≫ (β_ X Xᘁ).hom := by
  have h := congrArg DaggerCategory.dagger (dagger_coevaluation X)
  simp only [DaggerCategory.dagger_dagger, DaggerCategory.dagger_comp, dagger_braiding_symm] at h
  calc
    (ε_ X Xᘁ)† = (ε_ X Xᘁ)† ≫ (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom := by simp
    _ = ((ε_ X Xᘁ)† ≫ (β_ Xᘁ X).hom) ≫ (β_ X Xᘁ).hom := by rw [Category.assoc]
    _ = η_ X Xᘁ ≫ (β_ X Xᘁ).hom := by rw [← h]

/-- Dagger and right adjoint mate commute: `(fᘁ)† = (f†)ᘁ`. -/
theorem dagger_rightAdjointMate {X Y : C} (f : X ⟶ Y) : (fᘁ)† = (f†)ᘁ := by
  -- Take the dagger of `rightAdjointMate_comp_evaluation f : fᘁ ▷ X ≫ ε_ X Xᘁ = Yᘁ ◁ f ≫ ε_ Y Yᘁ`.
  have h := congrArg DaggerCategory.dagger (rightAdjointMate_comp_evaluation f)
  simp only [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_whiskerRight,
    DaggerMonoidalCategory.dagger_whiskerLeft, dagger_evaluation, Category.assoc] at h
  rw [← braiding_naturality_right, ← braiding_naturality_left] at h
  have h' : η_ X Xᘁ ≫ X ◁ (fᘁ)† = η_ X Xᘁ ≫ X ◁ (f†)ᘁ := by
    rw [coevaluation_comp_rightAdjointMate]
    exact (cancel_mono (β_ X Yᘁ).hom).1 (by simpa only [Category.assoc] using h)
  -- Recover `(fᘁ)† = (f†)ᘁ` via the adjunction `tensorLeftHomEquiv`.
  have h'' := congrArg (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Yᘁ).symm h'
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h''
  exact (cancel_epi (ρ_ Xᘁ).hom).1 h''

@[simp]
theorem dagger_conj {X Y : C} (f : X ⟶ Y) : (conj f)† = fᘁ := by
  rw [conj, dagger_rightAdjointMate, DaggerCategory.dagger_dagger]

/-- The categorical dimension of any object in a dagger compact closed category is self-adjoint. -/
@[simp]
theorem dagger_dim (X : C) : (CompactClosed.dim X)† = CompactClosed.dim X := by
  unfold CompactClosed.dim
  simp [Category.assoc]

end DaggerCompact

end DaggerCompactClosed

end CoherenceTheorems
