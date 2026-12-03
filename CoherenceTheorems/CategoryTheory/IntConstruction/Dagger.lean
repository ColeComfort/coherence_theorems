/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.CompactClosed
public import CoherenceTheorems.CategoryTheory.IntConstruction.Basic

/-!
# The `Int C` Construction: Dagger Lift and Canonical Embedding

Lifts a `DaggerTracedSymmetricCategory` structure on `C` to a `DaggerCompactClosedCategory`
structure on `IntObj C`, and constructs the canonical full and faithful symmetric monoidal
(dagger) embedding `IntObj.embed : C ⥤ IntObj C` sending `X ↦ (X, 𝟙_ C)`.
-/

@[expose] public section

universe v u

namespace CoherenceTheorems

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing TracedSymmetricCategory

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Unitarity of `swap23` in a dagger symmetric monoidal category. -/
theorem dagger_swap23 [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C]
    (A B C' : C) :
    (swap23 A B C').hom† = (swap23 A C' B).hom := by
  unfold swap23
  simp [← SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc]

end Helpers

namespace IntObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [TracedSymmetricCategory C]

/-! ### Dagger Compact Closed Lift (`DaggerCompactClosedCategory (IntObj C)`) -/

section DaggerLift

variable [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C]
  [DaggerTracedSymmetricCategory C]

instance : DaggerCategory (IntObj C) where
  dagger f := (DaggerCategory.dagger (toC f) : _ ⟶ _)
  dagger_id X := DaggerCategory.dagger_id (X.pos ⊗ X.neg)
  dagger_comp {X Y Z} f g := by
    change DaggerCategory.dagger (IntObj.comp f g) =
      IntObj.comp (X := Z) (Y := Y) (Z := X) (DaggerCategory.dagger (toC g))
        (DaggerCategory.dagger (toC f))
    unfold IntObj.comp
    rw [DaggerTracedSymmetricCategory.dagger_trace]
    simp only [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_whiskerRight,
      dagger_swap23, Category.assoc]
  dagger_dagger f := DaggerCategory.dagger_dagger (toC f)

theorem dagger_splitHom {X Y : IntObj C} (u : X.pos ⟶ Y.pos) (v : Y.neg ⟶ X.neg) :
    (splitHom (X := X) (Y := Y) u v)† = splitHom (X := Y) (Y := X) (u†) (v†) :=
  DaggerMonoidalCategory.dagger_tensorHom u v

omit [TracedSymmetricCategory C] [DaggerTracedSymmetricCategory C] in
private theorem dagger_grp_hom (A B C' D : C) :
    (grp A B C' D).hom† = (grp A B C' D).inv := by
  unfold grp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, DaggerCategory.dagger_comp,
    DaggerMonoidalCategory.dagger_whiskerLeft, DaggerMonoidalCategory.associator_isUnitary,
    DaggerMonoidalCategory.dagger_associator_inv, DaggerBraidedCategory.braiding_isUnitary,
    Category.assoc]

omit [TracedSymmetricCategory C] [DaggerTracedSymmetricCategory C] in
private theorem dagger_grp_inv (A B C' D : C) :
    (grp A B C' D).inv† = (grp A B C' D).hom := by
  rw [← dagger_grp_hom, DaggerCategory.dagger_dagger]

instance : DaggerMonoidalCategory (IntObj C) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f₁ f₂ := by
    dsimp only [DaggerCategory.dagger, MonoidalCategoryStruct.tensorHom, IntObj.tensorHom, toC]
    simp only [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_tensorHom,
      dagger_grp_hom, dagger_grp_inv, Category.assoc]
  associator_isUnitary X Y Z := by
    change (splitHom (X := tensorObj (tensorObj X Y) Z)
        (Y := tensorObj X (tensorObj Y Z))
        (α_ X.pos Y.pos Z.pos).hom (α_ Z.neg Y.neg X.neg).hom)† =
      splitHom (X := tensorObj X (tensorObj Y Z))
        (Y := tensorObj (tensorObj X Y) Z)
        (α_ X.pos Y.pos Z.pos).inv (α_ Z.neg Y.neg X.neg).inv
    rw [dagger_splitHom, DaggerMonoidalCategory.associator_isUnitary,
      DaggerMonoidalCategory.associator_isUnitary]
  leftUnitor_isUnitary X := by
    change (splitHom (X := tensorObj tensorUnit X) (Y := X) (λ_ X.pos).hom (ρ_ X.neg).inv)† =
      splitHom (X := X) (Y := tensorObj tensorUnit X) (λ_ X.pos).inv (ρ_ X.neg).hom
    rw [dagger_splitHom, DaggerMonoidalCategory.leftUnitor_isUnitary,
      DaggerMonoidalCategory.dagger_rightUnitor_inv]
  rightUnitor_isUnitary X := by
    change (splitHom (X := tensorObj X tensorUnit) (Y := X) (ρ_ X.pos).hom (λ_ X.neg).inv)† =
      splitHom (X := X) (Y := tensorObj X tensorUnit) (ρ_ X.pos).inv (λ_ X.neg).hom
    rw [dagger_splitHom, DaggerMonoidalCategory.rightUnitor_isUnitary,
      DaggerMonoidalCategory.dagger_leftUnitor_inv]

instance : DaggerBraidedCategory (IntObj C) where
  braiding_isUnitary X Y := by
    change (splitHom (X := tensorObj X Y) (Y := tensorObj Y X)
        (β_ X.pos Y.pos).hom (β_ X.neg Y.neg).hom)† =
      splitHom (X := tensorObj Y X) (Y := tensorObj X Y)
        (β_ X.pos Y.pos).inv (β_ X.neg Y.neg).inv
    rw [dagger_splitHom, DaggerBraidedCategory.braiding_isUnitary,
      DaggerBraidedCategory.braiding_isUnitary]

instance : DaggerCompactClosedCategory (IntObj C) where
  dagger_coevaluation X := by
    change (coeval X)† = (braidIso X (dual X)).hom ≫ eval X
    unfold braidIso splitIso
    rw [splitHom_comp]
    change DaggerCategory.dagger ((λ_ (X.pos ⊗ X.neg)).hom ≫ (ρ_ (X.pos ⊗ X.neg)).inv) =
      (β_ X.pos X.neg).hom ▷ 𝟙_ C ≫ ((ρ_ (X.neg ⊗ X.pos)).hom ≫ (λ_ (X.neg ⊗ X.pos)).inv) ≫
        𝟙_ C ◁ (β_ X.neg X.pos).hom
    rw [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_rightUnitor_inv,
      DaggerMonoidalCategory.leftUnitor_isUnitary]
    rw [← Category.assoc, ← Category.assoc, MonoidalCategory.rightUnitor_naturality,
      Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality, ← Category.assoc,
      Category.assoc (ρ_ _).hom, SymmetricCategory.symmetry, Category.comp_id]

end DaggerLift

/-! ### Canonical Full and Faithful Symmetric Monoidal Embedding `C ⥤ IntObj C` -/

/-- Object map `X ↦ (X, 𝟙_ C)` of the canonical embedding `C ⥤ IntObj C`. -/
abbrev embedObj (X : C) : IntObj C := ⟨X, 𝟙_ C⟩

/-- Canonical embedding `X ↦ (X, 𝟙_ C)` of a traced symmetric monoidal category `C` into its
compact closed completion `IntObj C`. -/
def embed : C ⥤ IntObj C where
  obj := embedObj
  map f := splitHom (X := embedObj _) (Y := embedObj _) f (𝟙 (𝟙_ C))
  map_id X := splitHom_id (embedObj X)
  map_comp f g := by
    change splitHom (X := embedObj _) (Y := embedObj _) (f ≫ g) (𝟙 (𝟙_ C)) =
      splitHom (X := embedObj _) (Y := embedObj _) f (𝟙 (𝟙_ C)) ≫
        splitHom (X := embedObj _) (Y := embedObj _) g (𝟙 (𝟙_ C))
    rw [splitHom_comp_splitHom, Category.id_comp]

/-- Explicit hom equivalence `(X ⟶ Y) ≃ (embed.obj X ⟶ embed.obj Y)` witnessing that
`IntObj.embed` is full and faithful. -/
def embedEquiv (X Y : C) : (X ⟶ Y) ≃ ((embed (C := C)).obj X ⟶ (embed (C := C)).obj Y) where
  toFun := (embed (C := C)).map
  invFun g := (ρ_ X).inv ≫ toC g ≫ (ρ_ Y).hom
  left_inv f := by
    dsimp only [embed, splitHom, toC]
    rw [tensorHom_id, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  right_inv g := by
    set g' : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C := g
    change ((ρ_ X).inv ≫ g' ≫ (ρ_ Y).hom) ⊗ₘ 𝟙 (𝟙_ C) = g'
    rw [tensorHom_id]
    monoidal

instance : (embed (C := C)).Full where
  map_surjective {X Y} g := ⟨(embedEquiv X Y).symm g, (embedEquiv X Y).apply_symm_apply g⟩

instance : (embed (C := C)).Faithful where
  map_injective {X Y _ _} h := (embedEquiv X Y).injective h

/-- Tensorator isomorphism `embed.obj X ⊗ embed.obj Y ≅ embed.obj (X ⊗ Y)`. -/
def embedMuIso (X Y : C) :
    tensorObj (embedObj X) (embedObj Y) ≅ embedObj (X ⊗ Y) :=
  splitIso (X := tensorObj (embedObj X) (embedObj Y)) (Y := embedObj (X ⊗ Y))
    (Iso.refl (X ⊗ Y)) (λ_ (𝟙_ C)).symm

/-- Core strong monoidal structure for `IntObj.embed`. -/
def embedCoreMonoidal : Functor.CoreMonoidal (embed (C := C)) where
  εIso := Iso.refl _
  μIso := embedMuIso
  μIso_hom_natural_left f X' := by
    change whiskerRight (splitHom (X := embedObj _) (Y := embedObj _) f (𝟙 (𝟙_ C))) (embedObj X') ≫
        splitHom (X := tensorObj (embedObj _) (embedObj X')) (Y := embedObj (_ ⊗ X'))
          (𝟙 (_ ⊗ X')) (λ_ (𝟙_ C)).inv =
      splitHom (X := tensorObj (embedObj _) (embedObj X')) (Y := embedObj (_ ⊗ X'))
        (𝟙 (_ ⊗ X')) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj _) (Y := embedObj _) (f ▷ X') (𝟙 (𝟙_ C))
    rw [whiskerRight_splitHom, splitHom_comp_splitHom, splitHom_comp_splitHom]
    congr 1 <;> simp
  μIso_hom_natural_right X' f := by
    change whiskerLeft (embedObj X') (splitHom (X := embedObj _) (Y := embedObj _) f (𝟙 (𝟙_ C))) ≫
        splitHom (X := tensorObj (embedObj X') (embedObj _)) (Y := embedObj (X' ⊗ _))
          (𝟙 (X' ⊗ _)) (λ_ (𝟙_ C)).inv =
      splitHom (X := tensorObj (embedObj X') (embedObj _)) (Y := embedObj (X' ⊗ _))
        (𝟙 (X' ⊗ _)) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj _) (Y := embedObj _) (X' ◁ f) (𝟙 (𝟙_ C))
    rw [whiskerLeft_splitHom, splitHom_comp_splitHom, splitHom_comp_splitHom]
    congr 1 <;> simp
  associativity X Y Z := by
    change whiskerRight
          (splitHom (X := tensorObj (embedObj X) (embedObj Y)) (Y := embedObj (X ⊗ Y))
            (𝟙 (X ⊗ Y)) (λ_ (𝟙_ C)).inv) (embedObj Z) ≫
        splitHom (X := tensorObj (embedObj (X ⊗ Y)) (embedObj Z)) (Y := embedObj ((X ⊗ Y) ⊗ Z))
          (𝟙 ((X ⊗ Y) ⊗ Z)) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj ((X ⊗ Y) ⊗ Z)) (Y := embedObj (X ⊗ (Y ⊗ Z)))
          (α_ X Y Z).hom (𝟙 (𝟙_ C)) =
      splitHom (X := tensorObj (tensorObj (embedObj X) (embedObj Y)) (embedObj Z))
          (Y := tensorObj (embedObj X) (tensorObj (embedObj Y) (embedObj Z)))
          (α_ X Y Z).hom (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
        whiskerLeft (embedObj X)
          (splitHom (X := tensorObj (embedObj Y) (embedObj Z)) (Y := embedObj (Y ⊗ Z))
            (𝟙 (Y ⊗ Z)) (λ_ (𝟙_ C)).inv) ≫
        splitHom (X := tensorObj (embedObj X) (embedObj (Y ⊗ Z))) (Y := embedObj (X ⊗ (Y ⊗ Z)))
          (𝟙 (X ⊗ (Y ⊗ Z))) (λ_ (𝟙_ C)).inv
    rw [whiskerRight_splitHom, whiskerLeft_splitHom]
    simp only [splitHom_comp_splitHom]
    congr 1
    · simp
    · monoidal
  left_unitality X := by
    change splitHom (X := tensorObj tensorUnit (embedObj X)) (Y := embedObj X)
        (λ_ X).hom (ρ_ (𝟙_ C)).inv =
      whiskerRight (𝟙 tensorUnit) (embedObj X) ≫
        splitHom (X := tensorObj (embedObj (𝟙_ C)) (embedObj X)) (Y := embedObj (𝟙_ C ⊗ X))
          (𝟙 (𝟙_ C ⊗ X)) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj (𝟙_ C ⊗ X)) (Y := embedObj X) (λ_ X).hom (𝟙 (𝟙_ C))
    rw [id_whiskerRight, Category.id_comp, splitHom_comp_splitHom]
    congr 1
    · simp
    · simp [unitors_inv_equal]
  right_unitality X := by
    change splitHom (X := tensorObj (embedObj X) tensorUnit) (Y := embedObj X)
        (ρ_ X).hom (λ_ (𝟙_ C)).inv =
      whiskerLeft (embedObj X) (𝟙 tensorUnit) ≫
        splitHom (X := tensorObj (embedObj X) (embedObj (𝟙_ C))) (Y := embedObj (X ⊗ 𝟙_ C))
          (𝟙 (X ⊗ 𝟙_ C)) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj (X ⊗ 𝟙_ C)) (Y := embedObj X) (ρ_ X).hom (𝟙 (𝟙_ C))
    rw [whiskerLeft_id, Category.id_comp, splitHom_comp_splitHom]
    congr 1
    · simp
    · simp

instance : (embed (C := C)).Monoidal := (embedCoreMonoidal (C := C)).toMonoidal

instance : (embed (C := C)).Braided where
  braided X Y := by
    change splitHom (X := tensorObj (embedObj X) (embedObj Y)) (Y := embedObj (X ⊗ Y))
          (𝟙 (X ⊗ Y)) (λ_ (𝟙_ C)).inv ≫
        splitHom (X := embedObj (X ⊗ Y)) (Y := embedObj (Y ⊗ X)) (β_ X Y).hom (𝟙 (𝟙_ C)) =
      splitHom (X := tensorObj (embedObj X) (embedObj Y))
          (Y := tensorObj (embedObj Y) (embedObj X)) (β_ X Y).hom (β_ (𝟙_ C) (𝟙_ C)).hom ≫
        splitHom (X := tensorObj (embedObj Y) (embedObj X)) (Y := embedObj (Y ⊗ X))
          (𝟙 (Y ⊗ X)) (λ_ (𝟙_ C)).inv
    rw [splitHom_comp_splitHom, splitHom_comp_splitHom]
    congr 1
    · simp
    · simp only [Category.id_comp]
      have h : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
        rw [← cancel_mono (λ_ (𝟙_ C)).hom, braiding_leftUnitor, Category.id_comp, unitors_equal]
      rw [h, Category.comp_id]

instance [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C]
    [DaggerTracedSymmetricCategory C] : IsDaggerFunctor (embed (C := C)) where
  map_dagger {X Y} f := by
    change splitHom (X := embedObj Y) (Y := embedObj X) (f†) (𝟙 (𝟙_ C)) =
      (splitHom (X := embedObj X) (Y := embedObj Y) f (𝟙 (𝟙_ C)))†
    rw [dagger_splitHom, DaggerCategory.dagger_id]

end IntObj

end CoherenceTheorems
