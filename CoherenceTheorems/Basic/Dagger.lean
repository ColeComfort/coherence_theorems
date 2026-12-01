/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Dagger Categories and Dagger (Symmetric) Monoidal Categories

Mixin typeclasses layering dagger structure cleanly on top of Mathlib's
`Category`, `MonoidalCategory`, `BraidedCategory`, and `SymmetricCategory`.

Following Mathlib's mixin convention (cf. `Preadditive`, `MonoidalPreadditive`),
`DaggerCategory` takes `[Category C]` as a parameter rather than extending `Category`,
preventing typeclass diamonds.
-/

@[expose] public section

universe v v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-- A dagger category is a category equipped with an identity-on-objects involutive
contravariant endofunctor `†`. -/
class DaggerCategory (C : Type u) [Category.{v} C] where
  /-- The dagger (adjoint) of a morphism `f : X ⟶ Y` is `f† : Y ⟶ X`. -/
  dagger : ∀ {X Y : C}, (X ⟶ Y) → (Y ⟶ X)
  /-- Dagger preserves identities. -/
  dagger_id : ∀ (X : C), dagger (𝟙 X) = 𝟙 X := by cat_disch
  /-- Dagger reverses composition. -/
  dagger_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
    dagger (f ≫ g) = dagger g ≫ dagger f := by cat_disch
  /-- Dagger is involutive. -/
  dagger_dagger : ∀ {X Y : C} (f : X ⟶ Y), dagger (dagger f) = f := by cat_disch

/-- Scoped postfix notation `f†` for `DaggerCategory.dagger f`. -/
scoped postfix:max "†" => DaggerCategory.dagger

attribute [simp] DaggerCategory.dagger_id DaggerCategory.dagger_comp DaggerCategory.dagger_dagger

namespace DaggerCategory

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

theorem dagger_injective {X Y : C} : Function.Injective (@dagger C _ _ X Y) := by
  intro f g h
  have := congrArg dagger h
  simpa using this

@[simp]
theorem dagger_inj {X Y : C} {f g : X ⟶ Y} : f† = g† ↔ f = g :=
  dagger_injective.eq_iff

theorem dagger_eq_iff {X Y : C} {f : X ⟶ Y} {g : Y ⟶ X} : f† = g ↔ f = g† := by
  constructor <;> rintro rfl <;> simp

theorem eq_dagger_iff {X Y : C} {f : Y ⟶ X} {g : X ⟶ Y} : f = g† ↔ f† = g := by
  constructor <;> rintro rfl <;> simp

@[simp]
theorem dagger_eqToHom {X Y : C} (h : X = Y) : (eqToHom h)† = eqToHom h.symm := by
  subst h
  simp

/-- The dagger as a contravariant functor `Cᵒᵖ ⥤ C`. -/
@[simps]
def daggerFunctor (C : Type u) [Category.{v} C] [DaggerCategory C] : Cᵒᵖ ⥤ C where
  obj X := X.unop
  map f := f.unop†
  map_id X := by simp
  map_comp f g := by simp

/-- A morphism `f : X ⟶ Y` is an isometry if `f ≫ f† = 𝟙 X`. -/
def IsIsometry {X Y : C} (f : X ⟶ Y) : Prop :=
  f ≫ f† = 𝟙 X

/-- A morphism `f : X ⟶ Y` is unitary if `f†` is a two-sided inverse to `f`. -/
structure IsUnitary {X Y : C} (f : X ⟶ Y) : Prop where
  comp_dagger : f ≫ f† = 𝟙 X
  dagger_comp : f† ≫ f = 𝟙 Y

/-- A morphism `f : X ⟶ X` is self-adjoint (Hermitian) if `f† = f`. -/
def IsSelfAdjoint {X : C} (f : X ⟶ X) : Prop :=
  f† = f

/-- A morphism `p : X ⟶ X` is a (dagger) projection if `p† = p` and `p ≫ p = p`. -/
structure IsProjection {X : C} (p : X ⟶ X) : Prop where
  selfAdjoint : p† = p
  idempotent : p ≫ p = p

namespace IsUnitary

theorem id (X : C) : IsUnitary (𝟙 X) where
  comp_dagger := by simp
  dagger_comp := by simp

theorem dagger {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsUnitary (f†) where
  comp_dagger := by simpa using hf.dagger_comp
  dagger_comp := by simpa using hf.comp_dagger

theorem comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsUnitary f) (hg : IsUnitary g) :
    IsUnitary (f ≫ g) where
  comp_dagger := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc g, hg.comp_dagger,
      Category.id_comp, hf.comp_dagger]
  dagger_comp := by
    rw [DaggerCategory.dagger_comp, Category.assoc, ← Category.assoc f†, hf.dagger_comp,
      Category.id_comp, hg.dagger_comp]

theorem eqToHom {X Y : C} (h : X = Y) : IsUnitary (CategoryTheory.eqToHom h) := by
  subst h
  simpa using id X

/-- Promote a unitary morphism to an isomorphism whose inverse is `f†`. -/
@[simps]
def toIso {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : X ≅ Y where
  hom := f
  inv := f†
  hom_inv_id := hf.comp_dagger
  inv_hom_id := hf.dagger_comp

theorem isIso {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) : IsIso f :=
  ⟨f†, hf.comp_dagger, hf.dagger_comp⟩

theorem inv_eq_dagger {X Y : C} {f : X ⟶ Y} (hf : IsUnitary f) [IsIso f] :
    inv f = f† :=
  (IsIso.eq_inv_of_hom_inv_id hf.comp_dagger).symm

theorem of_iso_inv_eq_dagger {X Y : C} (e : X ≅ Y) (h : e.hom† = e.inv) :
    IsUnitary e.hom where
  comp_dagger := by rw [h, e.hom_inv_id]
  dagger_comp := by rw [h, e.inv_hom_id]

end IsUnitary

instance isIso_dagger {X Y : C} (f : X ⟶ Y) [IsIso f] : IsIso (f†) where
  out := ⟨(inv f)†,
    by rw [← DaggerCategory.dagger_comp, IsIso.inv_hom_id, dagger_id],
    by rw [← DaggerCategory.dagger_comp, IsIso.hom_inv_id, dagger_id]⟩

@[simp]
theorem inv_dagger {X Y : C} (f : X ⟶ Y) [IsIso f] : inv (f†) = (inv f)† := by
  apply (IsIso.eq_inv_of_hom_inv_id _).symm
  rw [← DaggerCategory.dagger_comp, IsIso.inv_hom_id, dagger_id]

/-- An isomorphism is unitary if `e.hom† = e.inv`. -/
def Iso.IsUnitary {X Y : C} (e : X ≅ Y) : Prop :=
  e.hom† = e.inv

theorem Iso.IsUnitary.dagger_inv {X Y : C} {e : X ≅ Y} (he : Iso.IsUnitary e) :
    e.inv† = e.hom := by
  rw [← he, dagger_dagger]

theorem Iso.IsUnitary.symm {X Y : C} {e : X ≅ Y} (he : Iso.IsUnitary e) :
    Iso.IsUnitary e.symm :=
  he.dagger_inv

theorem Iso.IsUnitary.trans {X Y Z : C} {e₁ : X ≅ Y} {e₂ : Y ≅ Z}
    (h₁ : Iso.IsUnitary e₁) (h₂ : Iso.IsUnitary e₂) :
    Iso.IsUnitary (e₁ ≪≫ e₂) := by
  simp only [Iso.IsUnitary] at h₁ h₂ ⊢
  simp [h₁, h₂]

theorem Iso.IsUnitary.toIsUnitary {X Y : C} {e : X ≅ Y} (he : Iso.IsUnitary e) :
    DaggerCategory.IsUnitary e.hom :=
  IsUnitary.of_iso_inv_eq_dagger e he

end DaggerCategory

/-- A dagger monoidal category is a monoidal dagger category where `†` distributes over `⊗ₘ`
and the associator and unitors are unitary. -/
class DaggerMonoidalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [DaggerCategory C] : Prop where
  /-- Dagger distributes over tensor products of morphisms. -/
  dagger_tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    (f ⊗ₘ g)† = f† ⊗ₘ g† := by cat_disch
  /-- The associator is unitary. -/
  associator_isUnitary : ∀ (X Y Z : C), (α_ X Y Z).hom† = (α_ X Y Z).inv := by cat_disch
  /-- The left unitor is unitary. -/
  leftUnitor_isUnitary : ∀ (X : C), (λ_ X).hom† = (λ_ X).inv := by cat_disch
  /-- The right unitor is unitary. -/
  rightUnitor_isUnitary : ∀ (X : C), (ρ_ X).hom† = (ρ_ X).inv := by cat_disch

namespace DaggerMonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C]

attribute [simp] DaggerMonoidalCategory.dagger_tensorHom
  DaggerMonoidalCategory.associator_isUnitary
  DaggerMonoidalCategory.leftUnitor_isUnitary
  DaggerMonoidalCategory.rightUnitor_isUnitary

@[simp]
theorem dagger_associator_inv (X Y Z : C) : (α_ X Y Z).inv† = (α_ X Y Z).hom := by
  rw [← associator_isUnitary, DaggerCategory.dagger_dagger]

@[simp]
theorem dagger_leftUnitor_inv (X : C) : (λ_ X).inv† = (λ_ X).hom := by
  rw [← leftUnitor_isUnitary, DaggerCategory.dagger_dagger]

@[simp]
theorem dagger_rightUnitor_inv (X : C) : (ρ_ X).inv† = (ρ_ X).hom := by
  rw [← rightUnitor_isUnitary, DaggerCategory.dagger_dagger]

@[simp]
theorem dagger_whiskerLeft (X : C) {Y Z : C} (f : Y ⟶ Z) : (X ◁ f)† = X ◁ (f†) := by
  rw [← id_tensorHom, ← id_tensorHom, dagger_tensorHom, DaggerCategory.dagger_id]

@[simp]
theorem dagger_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : (f ▷ Z)† = (f†) ▷ Z := by
  rw [← tensorHom_id, ← tensorHom_id, dagger_tensorHom, DaggerCategory.dagger_id]

theorem isUnitary_tensorHom {X₁ Y₁ X₂ Y₂ : C} {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    (hf : DaggerCategory.IsUnitary f) (hg : DaggerCategory.IsUnitary g) :
    DaggerCategory.IsUnitary (f ⊗ₘ g) where
  comp_dagger := by
    rw [dagger_tensorHom, tensorHom_comp_tensorHom, hf.comp_dagger, hg.comp_dagger,
      id_tensorHom_id]
  dagger_comp := by
    rw [dagger_tensorHom, tensorHom_comp_tensorHom, hf.dagger_comp, hg.dagger_comp,
      id_tensorHom_id]

theorem isUnitary_whiskerLeft (X : C) {Y Z : C} {f : Y ⟶ Z}
    (hf : DaggerCategory.IsUnitary f) : DaggerCategory.IsUnitary (X ◁ f) := by
  rw [← id_tensorHom]
  exact isUnitary_tensorHom (DaggerCategory.IsUnitary.id X) hf

theorem isUnitary_whiskerRight {X Y : C} {f : X ⟶ Y} (Z : C)
    (hf : DaggerCategory.IsUnitary f) : DaggerCategory.IsUnitary (f ▷ Z) := by
  rw [← tensorHom_id]
  exact isUnitary_tensorHom hf (DaggerCategory.IsUnitary.id Z)

end DaggerMonoidalCategory

/-- A dagger braided monoidal category is a braided dagger monoidal category whose braiding
is unitary. -/
class DaggerBraidedCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [DaggerCategory C] [DaggerMonoidalCategory C] : Prop where
  /-- The braiding isomorphism is unitary. -/
  braiding_isUnitary : ∀ (X Y : C), (β_ X Y).hom† = (β_ X Y).inv := by cat_disch

attribute [simp] DaggerBraidedCategory.braiding_isUnitary

namespace DaggerBraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C]

@[simp]
theorem dagger_braiding_inv (X Y : C) : (β_ X Y).inv† = (β_ X Y).hom := by
  rw [← braiding_isUnitary, DaggerCategory.dagger_dagger]

end DaggerBraidedCategory

/-- In a dagger symmetric monoidal category, `(β_ X Y).hom† = (β_ Y X).hom`. -/
@[simp]
theorem dagger_braiding_symm {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [DaggerCategory C] [DaggerMonoidalCategory C]
    [DaggerBraidedCategory C] (X Y : C) :
    (β_ X Y).hom† = (β_ Y X).hom := by
  rw [DaggerBraidedCategory.braiding_isUnitary, SymmetricCategory.braiding_swap_eq_inv_braiding]

/-- A functor between dagger categories is a dagger functor if it commutes with `†`. -/
class IsDaggerFunctor {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [DaggerCategory C] [DaggerCategory D] (F : C ⥤ D) : Prop where
  map_dagger : ∀ {X Y : C} (f : X ⟶ Y), F.map (f†) = (F.map f)†

attribute [simp] IsDaggerFunctor.map_dagger

namespace IsDaggerFunctor

instance id (C : Type u) [Category.{v} C] [DaggerCategory C] :
    IsDaggerFunctor (𝟭 C) where
  map_dagger _ := rfl

instance comp {C : Type u₁} {D : Type u₂} {E : Type u₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E]
    (F : C ⥤ D) (G : D ⥤ E) [IsDaggerFunctor F] [IsDaggerFunctor G] :
    IsDaggerFunctor (F ⋙ G) where
  map_dagger f := by simp

theorem map_isUnitary {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    [DaggerCategory C] [DaggerCategory D] (F : C ⥤ D) [IsDaggerFunctor F]
    {X Y : C} {f : X ⟶ Y} (hf : DaggerCategory.IsUnitary f) :
    DaggerCategory.IsUnitary (F.map f) where
  comp_dagger := by rw [← map_dagger, ← F.map_comp, hf.comp_dagger, F.map_id]
  dagger_comp := by rw [← map_dagger, ← F.map_comp, hf.dagger_comp, F.map_id]

end IsDaggerFunctor

/-- A dagger equivalence between dagger categories is an equivalence whose functors are dagger
functors and whose unit and counit are pointwise unitary. -/
structure DaggerEquivalence (C : Type u₁) (D : Type u₂)
    [Category.{v₁} C] [Category.{v₂} D] [DaggerCategory C] [DaggerCategory D]
    extends C ≌ D where
  [functor_isDagger : IsDaggerFunctor functor]
  [inverse_isDagger : IsDaggerFunctor inverse]
  unitIso_isUnitary : ∀ X : C, DaggerCategory.Iso.IsUnitary (unitIso.app X)
  counitIso_isUnitary : ∀ Y : D, DaggerCategory.Iso.IsUnitary (counitIso.app Y)

attribute [instance] DaggerEquivalence.functor_isDagger DaggerEquivalence.inverse_isDagger

end CoherenceTheorems
