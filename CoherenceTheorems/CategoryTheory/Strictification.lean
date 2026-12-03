/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import CoherenceTheorems.CategoryTheory.Dagger
public import CoherenceTheorems.CategoryTheory.CompactClosed
public import CoherenceTheorems.CategoryTheory.SelfDual

/-!
# (Dagger) Symmetric Monoidal Strictification

For any monoidal category `C`, this file constructs its Mac Lane strictification `Strictify C`,
whose objects are finite lists `List C` with strict concatenation tensor `L₁ ⊗ L₂ := ⟨L₁ ++ L₂⟩`
and unit `𝟙_ := ⟨[]⟩`, and whose associators and unitors are `eqToIso`.

## Main results
* `Strictify C`: strict monoidal category with `MonoidalCategory`, `BraidedCategory`,
  `SymmetricCategory`, `DaggerCategory`, `DaggerMonoidalCategory`, `DaggerBraidedCategory`,
  `RightRigidCategory`, `DaggerCompactClosedCategory`, `SelfDualCompactCategory`, and
  `SelfDualDaggerCompactCategory` instances lifted from `C`.
* `Strictify.evalFunctor : Strictify C ⥤ C` and `Strictify.inclFunctor : C ⥤ Strictify C`:
  both monoidal, braided, and dagger functors, with `evalFunctor` and `inclFunctor` full and
  faithful.
* `Strictify.equiv : Strictify C ≌ C` and `Strictify.daggerEquiv`: (dagger) symmetric monoidal
  equivalence witnessing that every (dagger) (symmetric) monoidal category is equivalent to a
  strict one.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

/-- The Mac Lane strictification of a monoidal category `C`: objects are finite lists of objects
of `C`, evaluated by right-associated tensor products. -/
structure Strictify (C : Type u) where
  toList : List C

namespace Strictify

@[ext]
theorem ext {C : Type u} {L₁ L₂ : Strictify C} (h : L₁.toList = L₂.toList) : L₁ = L₂ := by
  cases L₁; cases L₂; exact congrArg Strictify.mk h

/-! ### Evaluation of Object Lists and Coherence of `evalAppend` -/

section Eval

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Right-associated tensor product of a list of objects in `C`. -/
@[reducible]
def evalObj : List C → C
  | [] => 𝟙_ C
  | X :: xs => X ⊗ evalObj xs

@[simp]
theorem evalObj_nil : evalObj ([] : List C) = 𝟙_ C :=
  rfl

@[simp]
theorem evalObj_cons (X : C) (xs : List C) : evalObj (X :: xs) = X ⊗ evalObj xs :=
  rfl

/-- Canonical isomorphism `evalObj (l₁ ++ l₂) ≅ evalObj l₁ ⊗ evalObj l₂`. -/
def evalAppend : ∀ (l₁ l₂ : List C), evalObj (l₁ ++ l₂) ≅ evalObj l₁ ⊗ evalObj l₂
  | [], l₂ => (λ_ (evalObj l₂)).symm
  | X :: xs, l₂ =>
    whiskerLeftIso X (evalAppend xs l₂) ≪≫ (α_ X (evalObj xs) (evalObj l₂)).symm

@[simp]
theorem evalAppend_nil_left (l : List C) :
    evalAppend ([] : List C) l = (λ_ (evalObj l)).symm :=
  rfl

@[simp]
theorem evalAppend_cons (X : C) (xs l₂ : List C) :
    evalAppend (X :: xs) l₂ =
      whiskerLeftIso X (evalAppend xs l₂) ≪≫ (α_ X (evalObj xs) (evalObj l₂)).symm :=
  rfl

/-- Right unitality of `evalAppend`: appending `[]` on the right agrees with `ρ_`. -/
theorem evalAppend_nil_right (l : List C) :
    (evalAppend l []).hom ≫ (ρ_ (evalObj l)).hom =
      eqToHom (congrArg evalObj (List.append_nil l)) := by
  induction l with
  | nil =>
    change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).hom = 𝟙 (𝟙_ C)
    rw [← unitors_equal]
    exact (λ_ (𝟙_ C)).inv_hom_id
  | cons X xs ih =>
    have hρ : (α_ X (evalObj xs) (𝟙_ C)).inv ≫ (ρ_ (X ⊗ evalObj xs)).hom =
        X ◁ (ρ_ (evalObj xs)).hom := by
      monoidal
    have hcast : ∀ {a b : List C} (h : a = b),
        X ◁ eqToHom (congrArg evalObj h) =
          eqToHom (congrArg evalObj (congrArg (X :: ·) h)) := by
      rintro a _ rfl
      simp only [eqToHom_refl, whiskerLeft_id]
    change (X ◁ (evalAppend xs []).hom ≫ (α_ X (evalObj xs) (evalObj [])).inv) ≫
        (ρ_ (X ⊗ evalObj xs)).hom =
      eqToHom (congrArg evalObj (congrArg (X :: ·) (List.append_nil xs)))
    rw [Category.assoc]
    have hρ' : (α_ X (evalObj xs) (evalObj [])).inv ≫ (ρ_ (X ⊗ evalObj xs)).hom =
        X ◁ (ρ_ (evalObj xs)).hom := hρ
    rw [hρ', ← whiskerLeft_comp, ih]
    exact hcast (List.append_nil xs)

/-- Associativity coherence of `evalAppend`. -/
theorem evalAppend_assoc (l₁ l₂ l₃ : List C) :
    eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃)) ≫
        (evalAppend l₁ (l₂ ++ l₃)).hom ≫ evalObj l₁ ◁ (evalAppend l₂ l₃).hom =
      (evalAppend (l₁ ++ l₂) l₃).hom ≫ (evalAppend l₁ l₂).hom ▷ evalObj l₃ ≫
        (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).hom := by
  induction l₁ with
  | nil =>
    change 𝟙 (evalObj (l₂ ++ l₃)) ≫ (λ_ (evalObj (l₂ ++ l₃))).inv ≫
        𝟙_ C ◁ (evalAppend l₂ l₃).hom =
      (evalAppend l₂ l₃).hom ≫ (λ_ (evalObj l₂)).inv ▷ evalObj l₃ ≫
        (α_ (𝟙_ C) (evalObj l₂) (evalObj l₃)).hom
    rw [Category.id_comp, ← leftUnitor_inv_naturality]
    congr 1
    monoidal
  | cons X xs ih =>
    have hcast : ∀ {a b : List C} (h : a = b),
        eqToHom (congrArg evalObj (congrArg (X :: ·) h)) =
          X ◁ eqToHom (congrArg evalObj h) := by
      rintro a _ rfl
      simp only [eqToHom_refl, whiskerLeft_id]
    change eqToHom (congrArg evalObj (congrArg (X :: ·) (List.append_assoc xs l₂ l₃))) ≫
        (X ◁ (evalAppend xs (l₂ ++ l₃)).hom ≫ (α_ X (evalObj xs) (evalObj (l₂ ++ l₃))).inv) ≫
        (X ⊗ evalObj xs) ◁ (evalAppend l₂ l₃).hom =
      (X ◁ (evalAppend (xs ++ l₂) l₃).hom ≫ (α_ X (evalObj (xs ++ l₂)) (evalObj l₃)).inv) ≫
        (X ◁ (evalAppend xs l₂).hom ≫ (α_ X (evalObj xs) (evalObj l₂)).inv) ▷ evalObj l₃ ≫
        (α_ (X ⊗ evalObj xs) (evalObj l₂) (evalObj l₃)).hom
    rw [hcast (List.append_assoc xs l₂ l₃)]
    simp only [Category.assoc]
    rw [← associator_inv_naturality_right]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc (eqToHom _), ih]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
    congr 1
    rw [← associator_inv_naturality_middle_assoc]
    congr 1
    monoidal

/-- Forward form of `evalAppend_assoc` rewriting `eqToHom ≫ (evalAppend l₁ (l₂ ++ l₃)).hom`. -/
theorem eqToHom_assoc_evalAppend (l₁ l₂ l₃ : List C) :
    eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃)) ≫ (evalAppend l₁ (l₂ ++ l₃)).hom =
      (evalAppend (l₁ ++ l₂) l₃).hom ≫ (evalAppend l₁ l₂).hom ▷ evalObj l₃ ≫
        (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).hom ≫
        evalObj l₁ ◁ (evalAppend l₂ l₃).inv := by
  have h := congrArg (· ≫ evalObj l₁ ◁ (evalAppend l₂ l₃).inv) (evalAppend_assoc l₁ l₂ l₃)
  simpa only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
    Category.comp_id] using h

/-- Inverse form of `evalAppend_assoc` pulling `(evalAppend (l₁ ++ l₂) l₃).inv` across `eqToHom`. -/
@[reassoc]
theorem evalAppend_inv_eqToHom_assoc (l₁ l₂ l₃ : List C) :
    (evalAppend (l₁ ++ l₂) l₃).inv ≫ eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃)) =
      (evalAppend l₁ l₂).hom ▷ evalObj l₃ ≫
        (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).hom ≫
        evalObj l₁ ◁ (evalAppend l₂ l₃).inv ≫ (evalAppend l₁ (l₂ ++ l₃)).inv := by
  have h := congrArg (fun f => (evalAppend (l₁ ++ l₂) l₃).inv ≫ f ≫
      (evalAppend l₁ (l₂ ++ l₃)).inv) (eqToHom_assoc_evalAppend l₁ l₂ l₃)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

/-- Symmetric forward form of `evalAppend_assoc`. -/
theorem eqToHom_assoc_symm_evalAppend (l₁ l₂ l₃ : List C) :
    eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃).symm) ≫ (evalAppend (l₁ ++ l₂) l₃).hom =
      (evalAppend l₁ (l₂ ++ l₃)).hom ≫ evalObj l₁ ◁ (evalAppend l₂ l₃).hom ≫
        (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).inv ≫ (evalAppend l₁ l₂).inv ▷ evalObj l₃ := by
  have h := congrArg (fun f => eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃).symm) ≫ f ≫
    (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).inv ≫ (evalAppend l₁ l₂).inv ▷ evalObj l₃)
    (evalAppend_assoc l₁ l₂ l₃)
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
    Category.comp_id] using h.symm

/-- Symmetric inverse form of `evalAppend_assoc`. -/
@[reassoc]
theorem evalAppend_inv_eqToHom_assoc_symm (l₁ l₂ l₃ : List C) :
    (evalAppend l₁ (l₂ ++ l₃)).inv ≫ eqToHom (congrArg evalObj (List.append_assoc l₁ l₂ l₃).symm) =
      evalObj l₁ ◁ (evalAppend l₂ l₃).hom ≫
        (α_ (evalObj l₁) (evalObj l₂) (evalObj l₃)).inv ≫
        (evalAppend l₁ l₂).inv ▷ evalObj l₃ ≫ (evalAppend (l₁ ++ l₂) l₃).inv := by
  have h := congrArg (fun f => (evalAppend l₁ (l₂ ++ l₃)).inv ≫ f ≫
      (evalAppend (l₁ ++ l₂) l₃).inv) (eqToHom_assoc_symm_evalAppend l₁ l₂ l₃)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.inv_hom_id_assoc] using h

/-- Unitarity of `evalAppend` in any dagger monoidal category. -/
theorem evalAppend_isUnitary [DaggerCategory C] [DaggerMonoidalCategory C] (l₁ l₂ : List C) :
    DaggerCategory.Iso.IsUnitary (evalAppend l₁ l₂) := by
  induction l₁ with
  | nil =>
    change (λ_ (evalObj l₂)).inv† = (λ_ (evalObj l₂)).hom
    exact DaggerMonoidalCategory.dagger_leftUnitor_inv (evalObj l₂)
  | cons X xs ih =>
    change (X ◁ (evalAppend xs l₂).hom ≫ (α_ X (evalObj xs) (evalObj l₂)).inv)† =
      (α_ X (evalObj xs) (evalObj l₂)).hom ≫ X ◁ (evalAppend xs l₂).inv
    rw [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_associator_inv,
      DaggerMonoidalCategory.dagger_whiskerLeft, ih]

end Eval

/-! ### Category and Strict Monoidal Structure on `Strictify C` -/

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

instance : Category.{v} (Strictify C) where
  Hom L₁ L₂ := evalObj L₁.toList ⟶ evalObj L₂.toList
  id L := 𝟙 (evalObj L.toList)
  comp f g := f ≫ g

/-- View a morphism in `Strictify C` explicitly as a morphism in `C`. -/
abbrev toEval {L₁ L₂ : Strictify C} (f : L₁ ⟶ L₂) : evalObj L₁.toList ⟶ evalObj L₂.toList := f

/-- Conjugate a morphism `evalObj l₁ ⊗ evalObj l₂ ⟶ evalObj m₁ ⊗ evalObj m₂` in `C` by
`evalAppend` to obtain a morphism `⟨l₁ ++ l₂⟩ ⟶ ⟨m₁ ++ m₂⟩` in `Strictify C`. -/
abbrev conjAppend {l₁ l₂ m₁ m₂ : List C}
    (h : evalObj l₁ ⊗ evalObj l₂ ⟶ evalObj m₁ ⊗ evalObj m₂) :
    (⟨l₁ ++ l₂⟩ : Strictify C) ⟶ ⟨m₁ ++ m₂⟩ :=
  CategoryStruct.comp (obj := C) (evalAppend l₁ l₂).hom
    (CategoryStruct.comp (obj := C) h (evalAppend m₁ m₂).inv)

/-- Lift an isomorphism `evalObj L₁.toList ≅ evalObj L₂.toList` in `C` to an isomorphism
`L₁ ≅ L₂` in `Strictify C`. -/
@[simps]
def isoOfEval {L₁ L₂ : Strictify C} (e : evalObj L₁.toList ≅ evalObj L₂.toList) : L₁ ≅ L₂ where
  hom := e.hom
  inv := e.inv
  hom_inv_id := e.hom_inv_id
  inv_hom_id := e.inv_hom_id

theorem eqToHom_eq {L₁ L₂ : Strictify C} (h : L₁ = L₂) :
    (eqToHom h : L₁ ⟶ L₂) = CategoryTheory.eqToHom (congrArg (fun L => evalObj L.toList) h) := by
  subst h
  rfl

instance : MonoidalCategoryStruct (Strictify C) where
  tensorObj L₁ L₂ := ⟨L₁.toList ++ L₂.toList⟩
  whiskerLeft L₁ _ _ f := conjAppend (evalObj L₁.toList ◁ toEval f)
  whiskerRight f L₂ := conjAppend (toEval f ▷ evalObj L₂.toList)
  tensorHom f g := conjAppend (toEval f ⊗ₘ toEval g)
  tensorUnit := ⟨[]⟩
  associator L₁ L₂ L₃ := eqToIso (Strictify.ext (List.append_assoc L₁.toList L₂.toList L₃.toList))
  leftUnitor L := eqToIso (Strictify.ext (List.nil_append L.toList))
  rightUnitor L := eqToIso (Strictify.ext (List.append_nil L.toList))

theorem eqToHom_whiskerRight {A B : Strictify C} (h : A = B) (D : Strictify C) :
    (eqToHom h ▷ D : A ⊗ D ⟶ B ⊗ D) = eqToHom (congrArg (· ⊗ D) h) := by
  subst h
  change (evalAppend A.toList D.toList).hom ≫ (𝟙 (evalObj A.toList) ▷ evalObj D.toList) ≫
      (evalAppend A.toList D.toList).inv = 𝟙 (evalObj (A.toList ++ D.toList))
  simp

theorem eqToHom_whiskerLeft (D : Strictify C) {A B : Strictify C} (h : A = B) :
    (D ◁ eqToHom h : D ⊗ A ⟶ D ⊗ B) = eqToHom (congrArg (D ⊗ ·) h) := by
  subst h
  change (evalAppend D.toList A.toList).hom ≫ (evalObj D.toList ◁ 𝟙 (evalObj A.toList)) ≫
      (evalAppend D.toList A.toList).inv = 𝟙 (evalObj (D.toList ++ A.toList))
  simp

instance : MonoidalCategory (Strictify C) where
  tensorHom_def f g := by
    change (evalAppend _ _).hom ≫ (toEval f ⊗ₘ toEval g) ≫ (evalAppend _ _).inv =
      ((evalAppend _ _).hom ≫ (toEval f ▷ _) ≫ (evalAppend _ _).inv) ≫
      ((evalAppend _ _).hom ≫ (_ ◁ toEval g) ≫ (evalAppend _ _).inv)
    simp [Category.assoc, tensorHom_def]
  id_tensorHom_id L₁ L₂ := by
    change (evalAppend L₁.toList L₂.toList).hom ≫
        (𝟙 (evalObj L₁.toList) ⊗ₘ 𝟙 (evalObj L₂.toList)) ≫
        (evalAppend L₁.toList L₂.toList).inv = 𝟙 (evalObj (L₁.toList ++ L₂.toList))
    simp
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change ((evalAppend _ _).hom ≫ (toEval f₁ ⊗ₘ toEval f₂) ≫ (evalAppend _ _).inv) ≫
        ((evalAppend _ _).hom ≫ (toEval g₁ ⊗ₘ toEval g₂) ≫ (evalAppend _ _).inv) =
      (evalAppend _ _).hom ≫ ((toEval f₁ ≫ toEval g₁) ⊗ₘ (toEval f₂ ≫ toEval g₂)) ≫
        (evalAppend _ _).inv
    simp [Category.assoc]
  whiskerLeft_id L₁ L₂ := by
    change (evalAppend L₁.toList L₂.toList).hom ≫ (evalObj L₁.toList ◁ 𝟙 (evalObj L₂.toList)) ≫
        (evalAppend L₁.toList L₂.toList).inv = 𝟙 (evalObj (L₁.toList ++ L₂.toList))
    simp
  id_whiskerRight L₁ L₂ := by
    change (evalAppend L₁.toList L₂.toList).hom ≫ (𝟙 (evalObj L₁.toList) ▷ evalObj L₂.toList) ≫
        (evalAppend L₁.toList L₂.toList).inv = 𝟙 (evalObj (L₁.toList ++ L₂.toList))
    simp
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    let g₁ : evalObj X₁.toList ⟶ evalObj Y₁.toList := f₁
    let g₂ : evalObj X₂.toList ⟶ evalObj Y₂.toList := f₂
    let g₃ : evalObj X₃.toList ⟶ evalObj Y₃.toList := f₃
    have hEq :
        ((evalAppend (X₁.toList ++ X₂.toList) X₃.toList).hom ≫
          (((evalAppend X₁.toList X₂.toList).hom ≫ (g₁ ⊗ₘ g₂) ≫
            (evalAppend Y₁.toList Y₂.toList).inv) ⊗ₘ g₃) ≫
          (evalAppend (Y₁.toList ++ Y₂.toList) Y₃.toList).inv) ≫
          eqToHom (congrArg evalObj (List.append_assoc Y₁.toList Y₂.toList Y₃.toList)) =
        eqToHom (congrArg evalObj (List.append_assoc X₁.toList X₂.toList X₃.toList)) ≫
          ((evalAppend X₁.toList (X₂.toList ++ X₃.toList)).hom ≫
            (g₁ ⊗ₘ ((evalAppend X₂.toList X₃.toList).hom ≫ (g₂ ⊗ₘ g₃) ≫
              (evalAppend Y₂.toList Y₃.toList).inv)) ≫
            (evalAppend Y₁.toList (Y₂.toList ++ Y₃.toList)).inv) := by
      have hfL : (((evalAppend X₁.toList X₂.toList).hom ≫ (g₁ ⊗ₘ g₂) ≫
            (evalAppend Y₁.toList Y₂.toList).inv) ⊗ₘ g₃) =
          (evalAppend X₁.toList X₂.toList).hom ▷ evalObj X₃.toList ≫
            ((g₁ ⊗ₘ g₂) ⊗ₘ g₃) ≫
            (evalAppend Y₁.toList Y₂.toList).inv ▷ evalObj Y₃.toList := by
        rw [tensorHom_def, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc]
        congr 1
        rw [← whisker_exchange, ← tensorHom_def_assoc]
      have hfR : (g₁ ⊗ₘ ((evalAppend X₂.toList X₃.toList).hom ≫ (g₂ ⊗ₘ g₃) ≫
            (evalAppend Y₂.toList Y₃.toList).inv)) =
          evalObj X₁.toList ◁ (evalAppend X₂.toList X₃.toList).hom ≫
            (g₁ ⊗ₘ (g₂ ⊗ₘ g₃)) ≫
            evalObj Y₁.toList ◁ (evalAppend Y₂.toList Y₃.toList).inv := by
        rw [tensorHom_def', whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc]
        congr 1
        rw [whisker_exchange, ← tensorHom_def'_assoc]
      rw [hfL, hfR]
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc Y₁.toList Y₂.toList Y₃.toList]
      simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      rw [associator_naturality_assoc]
      have hX := (evalAppend_assoc X₁.toList X₂.toList X₃.toList).symm
      slice_lhs 1 3 => rw [hX]
      simp only [Category.assoc]
    rw [← eqToHom_eq (Strictify.ext (List.append_assoc Y₁.toList Y₂.toList Y₃.toList)),
      ← eqToHom_eq (Strictify.ext (List.append_assoc X₁.toList X₂.toList X₃.toList))] at hEq
    exact hEq
  leftUnitor_naturality {X Y} f := by
    let g : evalObj X.toList ⟶ evalObj Y.toList := f
    have hEq :
        ((λ_ (evalObj X.toList)).inv ≫ 𝟙_ C ◁ g ≫ (λ_ (evalObj Y.toList)).hom) ≫
          𝟙 (evalObj Y.toList) = 𝟙 (evalObj X.toList) ≫ g := by
      rw [Category.comp_id, Category.id_comp, leftUnitor_naturality, Iso.inv_hom_id_assoc]
    exact hEq
  rightUnitor_naturality {X Y} f := by
    let g : evalObj X.toList ⟶ evalObj Y.toList := f
    have hEq :
        ((evalAppend X.toList []).hom ≫ (g ▷ 𝟙_ C) ≫ (evalAppend Y.toList []).inv) ≫
          eqToHom (congrArg evalObj (List.append_nil Y.toList)) =
        eqToHom (congrArg evalObj (List.append_nil X.toList)) ≫ g := by
      have hX := evalAppend_nil_right X.toList
      have hY := evalAppend_nil_right Y.toList
      have hY' : (evalAppend Y.toList []).inv ≫
          eqToHom (congrArg evalObj (List.append_nil Y.toList)) = (ρ_ (evalObj Y.toList)).hom := by
        rw [Iso.inv_comp_eq]; exact hY.symm
      rw [Category.assoc, Category.assoc, hY', rightUnitor_naturality, ← Category.assoc, hX]
    rw [← eqToHom_eq (Strictify.ext (List.append_nil Y.toList)),
      ← eqToHom_eq (Strictify.ext (List.append_nil X.toList))] at hEq
    exact hEq
  pentagon W X Y Z := by
    change eqToHom (Strictify.ext (List.append_assoc W.toList X.toList Y.toList)) ▷ Z ≫
        eqToHom (Strictify.ext (List.append_assoc W.toList (X.toList ++ Y.toList) Z.toList)) ≫
        W ◁ eqToHom (Strictify.ext (List.append_assoc X.toList Y.toList Z.toList)) =
      eqToHom (Strictify.ext (List.append_assoc (W.toList ++ X.toList) Y.toList Z.toList)) ≫
        eqToHom (Strictify.ext (List.append_assoc W.toList X.toList (Y.toList ++ Z.toList)))
    rw [eqToHom_whiskerRight, eqToHom_whiskerLeft]
    simp
  triangle X Y := by
    cases X with | mk l₁ =>
    cases Y with | mk l₂ =>
    change eqToHom (Strictify.ext (List.append_assoc l₁ [] l₂)) ≫
        (⟨l₁⟩ : Strictify C) ◁ eqToHom (Strictify.ext (List.nil_append l₂)) =
      eqToHom (Strictify.ext (List.append_nil l₁)) ▷ (⟨l₂⟩ : Strictify C)
    rw [eqToHom_whiskerLeft, eqToHom_whiskerRight, eqToHom_trans]

@[simp]
theorem tensorObj_toList (L₁ L₂ : Strictify C) : (L₁ ⊗ L₂).toList = L₁.toList ++ L₂.toList :=
  rfl

@[simp]
theorem tensorUnit_toList : (𝟙_ (Strictify C)).toList = [] :=
  rfl

@[simp]
theorem associator_eqToIso (L₁ L₂ L₃ : Strictify C) :
    α_ L₁ L₂ L₃ = eqToIso (Strictify.ext (List.append_assoc L₁.toList L₂.toList L₃.toList)) :=
  rfl

@[simp]
theorem leftUnitor_eqToIso (L : Strictify C) :
    λ_ L = eqToIso (Strictify.ext (List.nil_append L.toList)) :=
  rfl

@[simp]
theorem rightUnitor_eqToIso (L : Strictify C) :
    ρ_ L = eqToIso (Strictify.ext (List.append_nil L.toList)) :=
  rfl

theorem associator_hom_eq (L₁ L₂ L₃ : Strictify C) :
    ((α_ L₁ L₂ L₃).hom : evalObj ((L₁.toList ++ L₂.toList) ++ L₃.toList) ⟶
        evalObj (L₁.toList ++ (L₂.toList ++ L₃.toList))) =
      eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₂.toList L₃.toList)) := by
  rw [associator_eqToIso, eqToIso.hom, eqToHom_eq]

theorem associator_inv_eq (L₁ L₂ L₃ : Strictify C) :
    ((α_ L₁ L₂ L₃).inv : evalObj (L₁.toList ++ (L₂.toList ++ L₃.toList)) ⟶
        evalObj ((L₁.toList ++ L₂.toList) ++ L₃.toList)) =
      eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₂.toList L₃.toList).symm) := by
  rw [associator_eqToIso, eqToIso.inv, eqToHom_eq]

theorem rightUnitor_hom_eq (L : Strictify C) :
    ((ρ_ L).hom : evalObj (L.toList ++ []) ⟶ evalObj L.toList) =
      eqToHom (congrArg evalObj (List.append_nil L.toList)) := by
  rw [rightUnitor_eqToIso, eqToIso.hom, eqToHom_eq]

theorem rightUnitor_inv_eq (L : Strictify C) :
    ((ρ_ L).inv : evalObj L.toList ⟶ evalObj (L.toList ++ [])) =
      eqToHom (congrArg evalObj (List.append_nil L.toList).symm) := by
  rw [rightUnitor_eqToIso, eqToIso.inv, eqToHom_eq]

end Monoidal

/-! ### Braided and Symmetric Structure on `Strictify C` -/

section Braided

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Braiding isomorphism on `Strictify C` conjugated through `evalAppend`. -/
def braidIso (L₁ L₂ : Strictify C) : L₁ ⊗ L₂ ≅ L₂ ⊗ L₁ :=
  isoOfEval (evalAppend L₁.toList L₂.toList ≪≫ β_ (evalObj L₁.toList) (evalObj L₂.toList) ≪≫
    (evalAppend L₂.toList L₁.toList).symm)

instance : BraidedCategory (Strictify C) where
  braiding := braidIso
  braiding_naturality_right L₁ {L₂ L₃} f := by
    let g : evalObj L₂.toList ⟶ evalObj L₃.toList := f
    have hEq :
        ((evalAppend L₁.toList L₂.toList).hom ≫ (evalObj L₁.toList ◁ g) ≫
          (evalAppend L₁.toList L₃.toList).inv) ≫
        ((evalAppend L₁.toList L₃.toList).hom ≫ (β_ (evalObj L₁.toList) (evalObj L₃.toList)).hom ≫
          (evalAppend L₃.toList L₁.toList).inv) =
        ((evalAppend L₁.toList L₂.toList).hom ≫ (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
          (evalAppend L₂.toList L₁.toList).inv) ≫
        ((evalAppend L₂.toList L₁.toList).hom ≫ (g ▷ evalObj L₁.toList) ≫
          (evalAppend L₃.toList L₁.toList).inv) := by
      simp [Category.assoc, braiding_naturality_right_assoc]
    exact hEq
  braiding_naturality_left {L₁ L₂} f L₃ := by
    let g : evalObj L₁.toList ⟶ evalObj L₂.toList := f
    have hEq :
        ((evalAppend L₁.toList L₃.toList).hom ≫ (g ▷ evalObj L₃.toList) ≫
          (evalAppend L₂.toList L₃.toList).inv) ≫
        ((evalAppend L₂.toList L₃.toList).hom ≫ (β_ (evalObj L₂.toList) (evalObj L₃.toList)).hom ≫
          (evalAppend L₃.toList L₂.toList).inv) =
        ((evalAppend L₁.toList L₃.toList).hom ≫ (β_ (evalObj L₁.toList) (evalObj L₃.toList)).hom ≫
          (evalAppend L₃.toList L₁.toList).inv) ≫
        ((evalAppend L₃.toList L₁.toList).hom ≫ (evalObj L₃.toList ◁ g) ≫
          (evalAppend L₃.toList L₂.toList).inv) := by
      simp [Category.assoc, braiding_naturality_left_assoc]
    exact hEq
  hexagon_forward L₁ L₂ L₃ := by
    have hEq :
        eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₂.toList L₃.toList)) ≫
        ((evalAppend L₁.toList (L₂.toList ++ L₃.toList)).hom ≫
          (β_ (evalObj L₁.toList) (evalObj (L₂.toList ++ L₃.toList))).hom ≫
          (evalAppend (L₂.toList ++ L₃.toList) L₁.toList).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L₂.toList L₃.toList L₁.toList)) =
        ((evalAppend (L₁.toList ++ L₂.toList) L₃.toList).hom ≫
          (((evalAppend L₁.toList L₂.toList).hom ≫
            (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
            (evalAppend L₂.toList L₁.toList).inv) ▷ evalObj L₃.toList) ≫
          (evalAppend (L₂.toList ++ L₁.toList) L₃.toList).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L₂.toList L₁.toList L₃.toList)) ≫
        ((evalAppend L₂.toList (L₁.toList ++ L₃.toList)).hom ≫
          (evalObj L₂.toList ◁ ((evalAppend L₁.toList L₃.toList).hom ≫
            (β_ (evalObj L₁.toList) (evalObj L₃.toList)).hom ≫
            (evalAppend L₃.toList L₁.toList).inv)) ≫
          (evalAppend L₂.toList (L₃.toList ++ L₁.toList)).inv) := by
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc L₂.toList L₃.toList L₁.toList,
        evalAppend_inv_eqToHom_assoc_assoc L₂.toList L₁.toList L₃.toList]
      slice_lhs 1 2 => rw [eqToHom_assoc_evalAppend L₁.toList L₂.toList L₃.toList]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← braiding_naturality_right_assoc]
      simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        id_whiskerRight, whiskerLeft_id, Category.id_comp]
      rw [hexagon_forward_assoc]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← associator_hom_eq L₁ L₂ L₃, ← associator_hom_eq L₂ L₃ L₁,
      ← associator_hom_eq L₂ L₁ L₃] at hEq
    exact hEq
  hexagon_reverse L₁ L₂ L₃ := by
    have hEq :
        eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₂.toList L₃.toList).symm) ≫
        ((evalAppend (L₁.toList ++ L₂.toList) L₃.toList).hom ≫
          (β_ (evalObj (L₁.toList ++ L₂.toList)) (evalObj L₃.toList)).hom ≫
          (evalAppend L₃.toList (L₁.toList ++ L₂.toList)).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L₃.toList L₁.toList L₂.toList).symm) =
        ((evalAppend L₁.toList (L₂.toList ++ L₃.toList)).hom ≫
          (evalObj L₁.toList ◁ ((evalAppend L₂.toList L₃.toList).hom ≫
            (β_ (evalObj L₂.toList) (evalObj L₃.toList)).hom ≫
            (evalAppend L₃.toList L₂.toList).inv)) ≫
          (evalAppend L₁.toList (L₃.toList ++ L₂.toList)).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₃.toList L₂.toList).symm) ≫
        ((evalAppend (L₁.toList ++ L₃.toList) L₂.toList).hom ≫
          (((evalAppend L₁.toList L₃.toList).hom ≫
            (β_ (evalObj L₁.toList) (evalObj L₃.toList)).hom ≫
            (evalAppend L₃.toList L₁.toList).inv) ▷ evalObj L₂.toList) ≫
          (evalAppend (L₃.toList ++ L₁.toList) L₂.toList).inv) := by
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc_symm L₃.toList L₁.toList L₂.toList,
        evalAppend_inv_eqToHom_assoc_symm_assoc L₁.toList L₃.toList L₂.toList]
      slice_lhs 1 2 => rw [eqToHom_assoc_symm_evalAppend L₁.toList L₂.toList L₃.toList]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← braiding_naturality_left_assoc]
      simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        id_whiskerRight, whiskerLeft_id, Category.id_comp]
      rw [hexagon_reverse_assoc]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← associator_inv_eq L₁ L₂ L₃, ← associator_inv_eq L₃ L₁ L₂,
      ← associator_inv_eq L₁ L₃ L₂] at hEq
    exact hEq

end Braided

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

instance : SymmetricCategory (Strictify C) where
  symmetry L₁ L₂ := by
    have hEq :
        ((evalAppend L₁.toList L₂.toList).hom ≫
          (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
          (evalAppend L₂.toList L₁.toList).inv) ≫
        ((evalAppend L₂.toList L₁.toList).hom ≫
          (β_ (evalObj L₂.toList) (evalObj L₁.toList)).hom ≫
          (evalAppend L₁.toList L₂.toList).inv) = 𝟙 (evalObj (L₁.toList ++ L₂.toList)) := by
      simp [Category.assoc]
    exact hEq

end Symmetric

/-! ### Dagger Structure on `Strictify C` -/

section Dagger

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]

instance : DaggerCategory (Strictify C) where
  dagger f := DaggerCategory.dagger (C := C) f
  dagger_id L := DaggerCategory.dagger_id (evalObj L.toList)
  dagger_comp f g := DaggerCategory.dagger_comp (C := C) f g
  dagger_dagger f := DaggerCategory.dagger_dagger (C := C) f

instance [DaggerMonoidalCategory C] : DaggerMonoidalCategory (Strictify C) where
  dagger_tensorHom {X₁ Y₁ X₂ Y₂} f g := by
    let f' : evalObj X₁.toList ⟶ evalObj Y₁.toList := f
    let g' : evalObj X₂.toList ⟶ evalObj Y₂.toList := g
    have hEq :
        DaggerCategory.dagger (C := C) ((evalAppend X₁.toList X₂.toList).hom ≫ (f' ⊗ₘ g') ≫
          (evalAppend Y₁.toList Y₂.toList).inv) =
        (evalAppend Y₁.toList Y₂.toList).hom ≫
          (DaggerCategory.dagger (C := C) f' ⊗ₘ DaggerCategory.dagger (C := C) g') ≫
          (evalAppend X₁.toList X₂.toList).inv := by
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
        DaggerMonoidalCategory.dagger_tensorHom,
        (evalAppend_isUnitary Y₁.toList Y₂.toList).dagger_inv,
        evalAppend_isUnitary X₁.toList X₂.toList, Category.assoc]
    exact hEq
  associator_isUnitary L₁ L₂ L₃ := by
    simp only [associator_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]
  leftUnitor_isUnitary L := by
    simp only [leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]
  rightUnitor_isUnitary L := by
    simp only [rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]

instance [BraidedCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C] :
    DaggerBraidedCategory (Strictify C) where
  braiding_isUnitary L₁ L₂ := by
    have hEq :
        DaggerCategory.dagger (C := C) ((evalAppend L₁.toList L₂.toList).hom ≫
          (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
          (evalAppend L₂.toList L₁.toList).inv) =
        ((evalAppend L₂.toList L₁.toList).hom ≫
          (β_ (evalObj L₁.toList) (evalObj L₂.toList)).inv) ≫
          (evalAppend L₁.toList L₂.toList).inv := by
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
        DaggerBraidedCategory.braiding_isUnitary,
        (evalAppend_isUnitary L₂.toList L₁.toList).dagger_inv,
        evalAppend_isUnitary L₁.toList L₂.toList]
    exact hEq

end Dagger

/-! ### Compact Closed and Self-Dual Lifting to `Strictify C` -/

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Coevaluation morphism in `C` used to lift `RightRigidCategory` to `Strictify C`. -/
abbrev strictCoeval [RightRigidCategory C] (L : Strictify C) :
    𝟙_ C ⟶ evalObj (L.toList ++ [HasRightDual.rightDual (evalObj L.toList)]) :=
  η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) ≫
    evalObj L.toList ◁ (ρ_ (HasRightDual.rightDual (evalObj L.toList))).inv ≫
    (evalAppend L.toList [HasRightDual.rightDual (evalObj L.toList)]).inv

/-- Evaluation morphism in `C` used to lift `RightRigidCategory` to `Strictify C`. -/
abbrev strictEval [RightRigidCategory C] (L : Strictify C) :
    evalObj ([HasRightDual.rightDual (evalObj L.toList)] ++ L.toList) ⟶ 𝟙_ C :=
  (evalAppend [HasRightDual.rightDual (evalObj L.toList)] L.toList).hom ≫
    (ρ_ (HasRightDual.rightDual (evalObj L.toList))).hom ▷ evalObj L.toList ≫
    ε_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList))

/-- Lift `ExactPairing` from `C` to `Strictify C` via
`Lᘁ := ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩`. -/
@[instance_reducible]
def strictExactPairing [RightRigidCategory C] (L : Strictify C) :
    ExactPairing L ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩ where
  coevaluation' := strictCoeval L
  evaluation' := strictEval L
  coevaluation_evaluation' := by
    have hEq :
        ((evalAppend [HasRightDual.rightDual (evalObj L.toList)] []).hom ≫
          (evalObj [HasRightDual.rightDual (evalObj L.toList)] ◁
            (η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) ≫
              evalObj L.toList ◁ (ρ_ (HasRightDual.rightDual (evalObj L.toList))).inv ≫
              (evalAppend L.toList [HasRightDual.rightDual (evalObj L.toList)]).inv)) ≫
          (evalAppend [HasRightDual.rightDual (evalObj L.toList)]
            (L.toList ++ [HasRightDual.rightDual (evalObj L.toList)])).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc
          [HasRightDual.rightDual (evalObj L.toList)] L.toList
          [HasRightDual.rightDual (evalObj L.toList)]).symm) ≫
        ((evalAppend ([HasRightDual.rightDual (evalObj L.toList)] ++ L.toList)
            [HasRightDual.rightDual (evalObj L.toList)]).hom ≫
          (((evalAppend [HasRightDual.rightDual (evalObj L.toList)] L.toList).hom ≫
            (ρ_ (HasRightDual.rightDual (evalObj L.toList))).hom ▷ evalObj L.toList ≫
            ε_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList))) ▷
              evalObj [HasRightDual.rightDual (evalObj L.toList)]) ≫
          (evalAppend [] [HasRightDual.rightDual (evalObj L.toList)]).inv) =
        eqToHom (congrArg evalObj (List.append_nil [HasRightDual.rightDual (evalObj L.toList)])) ≫
          𝟙 (evalObj [HasRightDual.rightDual (evalObj L.toList)]) := by
      rw [Category.comp_id]
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc_symm_assoc
        [HasRightDual.rightDual (evalObj L.toList)] L.toList
        [HasRightDual.rightDual (evalObj L.toList)]]
      simp only [Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      simp only [← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
      rw [← evalAppend_nil_right [HasRightDual.rightDual (evalObj L.toList)]]
      simp only [evalAppend_nil_left, Iso.symm_inv]
      congr 1
      simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id_assoc]
      simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      rw [associator_inv_naturality_right_assoc]
      slice_lhs 3 4 => rw [whisker_exchange]
      slice_lhs 4 5 => rw [whisker_exchange]
      simp only [Category.assoc]
      have h1 : (HasRightDual.rightDual (evalObj L.toList) ⊗ 𝟙_ C) ◁
            η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) =
          (ρ_ (HasRightDual.rightDual (evalObj L.toList))).hom ▷ 𝟙_ C ≫
            HasRightDual.rightDual (evalObj L.toList) ◁
              η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) ≫
            (ρ_ (HasRightDual.rightDual (evalObj L.toList))).inv ▷
              (evalObj L.toList ⊗ HasRightDual.rightDual (evalObj L.toList)) := by
        rw [← whisker_exchange_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
          Category.comp_id]
      rw [h1]
      simp only [Category.assoc]
      rw [← associator_inv_naturality_left_assoc]
      simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
      rw [coevaluation_evaluation_assoc]
      monoidal
    rw [← associator_inv_eq ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩ L
        ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩,
      ← rightUnitor_hom_eq ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩] at hEq
    exact hEq
  evaluation_coevaluation' := by
    have hEq :
        ((evalAppend [] L.toList).hom ≫
          ((η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) ≫
            evalObj L.toList ◁ (ρ_ (HasRightDual.rightDual (evalObj L.toList))).inv ≫
            (evalAppend L.toList [HasRightDual.rightDual (evalObj L.toList)]).inv) ▷
              evalObj L.toList) ≫
          (evalAppend (L.toList ++ [HasRightDual.rightDual (evalObj L.toList)]) L.toList).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc
          L.toList [HasRightDual.rightDual (evalObj L.toList)] L.toList)) ≫
        ((evalAppend L.toList ([HasRightDual.rightDual (evalObj L.toList)] ++ L.toList)).hom ≫
          (evalObj L.toList ◁
            ((evalAppend [HasRightDual.rightDual (evalObj L.toList)] L.toList).hom ≫
            (ρ_ (HasRightDual.rightDual (evalObj L.toList))).hom ▷ evalObj L.toList ≫
            ε_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)))) ≫
          (evalAppend L.toList []).inv) =
        𝟙 (evalObj L.toList) ≫ eqToHom (congrArg evalObj (List.append_nil L.toList).symm) := by
      rw [Category.id_comp]
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc_assoc L.toList [HasRightDual.rightDual (evalObj L.toList)]
        L.toList]
      apply (cancel_mono (evalAppend L.toList []).hom).1
      have hLnil' : eqToHom (congrArg evalObj (List.append_nil L.toList).symm) ≫
          (evalAppend L.toList []).hom = (ρ_ (evalObj L.toList)).inv := by
        apply (cancel_mono (ρ_ (evalObj L.toList)).hom).1
        rw [Category.assoc, evalAppend_nil_right L.toList, eqToHom_trans, eqToHom_refl,
          Iso.inv_hom_id]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
        comp_whiskerRight, whiskerLeft_comp, hLnil']
      simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]
      simp only [evalAppend_nil_left, Iso.symm_hom, comp_whiskerRight, Category.assoc]
      rw [associator_naturality_middle_assoc]
      simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
        whiskerLeft_id, Category.id_comp]
      rw [evaluation_coevaluation, Iso.inv_hom_id_assoc]
    rw [← associator_hom_eq L ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩ L,
      ← rightUnitor_inv_eq L] at hEq
    exact hEq

instance [RightRigidCategory C] : RightRigidCategory (Strictify C) where
  rightDual L :=
    { rightDual := ⟨[HasRightDual.rightDual (evalObj L.toList)]⟩
      exact := strictExactPairing L }

instance [SymmetricCategory C] [RightRigidCategory C] [DaggerCategory C]
    [DaggerMonoidalCategory C] [DaggerBraidedCategory C] [DaggerCompactClosedCategory C] :
    DaggerCompactClosedCategory (Strictify C) where
  dagger_coevaluation L := by
    have hEq :
        DaggerCategory.dagger (C := C)
          (η_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList)) ≫
            evalObj L.toList ◁ (ρ_ (HasRightDual.rightDual (evalObj L.toList))).inv ≫
            (evalAppend L.toList [HasRightDual.rightDual (evalObj L.toList)]).inv) =
        ((evalAppend L.toList [HasRightDual.rightDual (evalObj L.toList)]).hom ≫
          (β_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList) ⊗ 𝟙_ C)).hom ≫
          (evalAppend [HasRightDual.rightDual (evalObj L.toList)] L.toList).inv) ≫
        ((evalAppend [HasRightDual.rightDual (evalObj L.toList)] L.toList).hom ≫
          (ρ_ (HasRightDual.rightDual (evalObj L.toList))).hom ▷ evalObj L.toList ≫
          ε_ (evalObj L.toList) (HasRightDual.rightDual (evalObj L.toList))) := by
      rw [DaggerCategory.dagger_comp, DaggerCategory.dagger_comp,
        (evalAppend_isUnitary L.toList [HasRightDual.rightDual (evalObj L.toList)]).dagger_inv,
        DaggerMonoidalCategory.dagger_whiskerLeft,
        DaggerMonoidalCategory.dagger_rightUnitor_inv,
        DaggerCompactClosed.dagger_coevaluation]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      rw [← braiding_naturality_right_assoc]
    exact hEq

/-- Cup morphism in `C` used to lift `SelfDualCompactCategory` to `Strictify C`. -/
abbrev strictCup [SymmetricCategory C] [SelfDualCompactCategory C] (L : Strictify C) :
    𝟙_ C ⟶ evalObj (L.toList ++ L.toList) :=
  SelfDualCompactCategory.cup (evalObj L.toList) ≫ (evalAppend L.toList L.toList).inv

/-- Cap morphism in `C` used to lift `SelfDualCompactCategory` to `Strictify C`. -/
abbrev strictCap [SymmetricCategory C] [SelfDualCompactCategory C] (L : Strictify C) :
    evalObj (L.toList ++ L.toList) ⟶ 𝟙_ C :=
  (evalAppend L.toList L.toList).hom ≫ SelfDualCompactCategory.cap (evalObj L.toList)

instance [SymmetricCategory C] [SelfDualCompactCategory C] :
    SelfDualCompactCategory (Strictify C) where
  cup L := strictCup L
  cap L := strictCap L
  cup_cap L := by
    have hEq :
        ((evalAppend L.toList []).hom ≫
          (evalObj L.toList ◁ (SelfDualCompactCategory.cup (evalObj L.toList) ≫
            (evalAppend L.toList L.toList).inv)) ≫
          (evalAppend L.toList (L.toList ++ L.toList)).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L.toList L.toList L.toList).symm) ≫
        ((evalAppend (L.toList ++ L.toList) L.toList).hom ≫
          (((evalAppend L.toList L.toList).hom ≫ SelfDualCompactCategory.cap (evalObj L.toList)) ▷
            evalObj L.toList) ≫
          (evalAppend [] L.toList).inv) =
        eqToHom (congrArg evalObj (List.append_nil L.toList)) ≫ 𝟙 (evalObj L.toList) := by
      rw [Category.comp_id]
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc_symm_assoc L.toList L.toList L.toList]
      simp only [Iso.inv_hom_id_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      simp only [← whiskerLeft_comp_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
        whiskerLeft_id, Category.id_comp, Iso.inv_hom_id_assoc]
      rw [← evalAppend_nil_right L.toList]
      simp only [evalAppend_nil_left, Iso.symm_inv]
      congr 1
      rw [SelfDualCompactCategory.cup_cap_assoc, Iso.inv_hom_id, Category.comp_id]
    rw [← associator_inv_eq L L L, ← rightUnitor_hom_eq L] at hEq
    exact hEq
  cap_cup L := by
    have hEq :
        ((evalAppend [] L.toList).hom ≫
          ((SelfDualCompactCategory.cup (evalObj L.toList) ≫
            (evalAppend L.toList L.toList).inv) ▷ evalObj L.toList) ≫
          (evalAppend (L.toList ++ L.toList) L.toList).inv) ≫
        eqToHom (congrArg evalObj (List.append_assoc L.toList L.toList L.toList)) ≫
        ((evalAppend L.toList (L.toList ++ L.toList)).hom ≫
          (evalObj L.toList ◁ ((evalAppend L.toList L.toList).hom ≫
            SelfDualCompactCategory.cap (evalObj L.toList))) ≫
          (evalAppend L.toList []).inv) =
        𝟙 (evalObj L.toList) ≫ eqToHom (congrArg evalObj (List.append_nil L.toList).symm) := by
      rw [Category.id_comp]
      simp only [Category.assoc]
      rw [evalAppend_inv_eqToHom_assoc_assoc L.toList L.toList L.toList]
      apply (cancel_mono (evalAppend L.toList []).hom).1
      have hLnil' : eqToHom (congrArg evalObj (List.append_nil L.toList).symm) ≫
          (evalAppend L.toList []).hom = (ρ_ (evalObj L.toList)).inv := by
        apply (cancel_mono (ρ_ (evalObj L.toList)).hom).1
        rw [Category.assoc, evalAppend_nil_right L.toList, eqToHom_trans, eqToHom_refl,
          Iso.inv_hom_id]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc,
        comp_whiskerRight, whiskerLeft_comp, hLnil']
      simp only [← comp_whiskerRight_assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id,
        id_whiskerRight, whiskerLeft_id, Category.id_comp]
      simp only [evalAppend_nil_left, Iso.symm_hom]
      rw [SelfDualCompactCategory.cap_cup, Iso.inv_hom_id_assoc]
    rw [← associator_hom_eq L L L, ← rightUnitor_inv_eq L] at hEq
    exact hEq
  cup_symm L := by
    set X : C := evalObj L.toList
    have hEq :
        (SelfDualCompactCategory.cup X ≫ (evalAppend L.toList L.toList).inv) ≫
          ((evalAppend L.toList L.toList).hom ≫ (β_ X X).hom ≫ (evalAppend L.toList L.toList).inv) =
        SelfDualCompactCategory.cup X ≫ (evalAppend L.toList L.toList).inv := by
      simp [Category.assoc]
    exact hEq

instance [SymmetricCategory C] [SelfDualCompactCategory C] [DaggerCategory C]
    [DaggerMonoidalCategory C] [DaggerBraidedCategory C] [SelfDualDaggerCompactCategory C] :
    SelfDualDaggerCompactCategory (Strictify C) where
  dagger_cup L := by
    have hEq :
        DaggerCategory.dagger (C := C)
          (SelfDualCompactCategory.cup (evalObj L.toList) ≫ (evalAppend L.toList L.toList).inv) =
        (evalAppend L.toList L.toList).hom ≫ SelfDualCompactCategory.cap (evalObj L.toList) := by
      rw [DaggerCategory.dagger_comp, (evalAppend_isUnitary L.toList L.toList).dagger_inv,
        SelfDualDaggerCompactCategory.dagger_cup_eq]
    exact hEq

end Rigid

/-! ### Strictification Functors and (Dagger) Symmetric Monoidal Equivalence -/

section Equivalence

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The evaluation functor `Strictify C ⥤ C` sending a list of objects to its right-associated
tensor product. -/
@[simps]
def evalFunctor : Strictify C ⥤ C where
  obj L := evalObj L.toList
  map f := f

/-- The singleton inclusion functor `C ⥤ Strictify C` sending `X ↦ ⟨[X]⟩` and `f ↦ f ▷ 𝟙_ C`. -/
@[simps]
def inclFunctor : C ⥤ Strictify C where
  obj X := ⟨[X]⟩
  map f := f ▷ 𝟙_ C
  map_id X := id_whiskerRight X (𝟙_ C)
  map_comp f g := comp_whiskerRight f g (𝟙_ C)

instance evalFunctor_full : (evalFunctor C).Full where
  map_surjective f := ⟨f, rfl⟩

instance evalFunctor_faithful : (evalFunctor C).Faithful where
  map_injective h := h

instance inclFunctor_full : (inclFunctor C).Full where
  map_surjective {X Y} f :=
    let f' : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C := f
    ⟨(ρ_ X).inv ≫ f' ≫ (ρ_ Y).hom, by
      change ((ρ_ X).inv ≫ f' ≫ (ρ_ Y).hom) ▷ 𝟙_ C = f'
      have h := rightUnitor_naturality ((ρ_ X).inv ≫ f' ≫ (ρ_ Y).hom)
      rw [Iso.hom_inv_id_assoc] at h
      have h' := congrArg (fun g => g ≫ (ρ_ Y).inv) h
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h'⟩

instance inclFunctor_faithful : (inclFunctor C).Faithful where
  map_injective {X Y} {f g} h := by
    have hf := rightUnitor_naturality f
    have hg := rightUnitor_naturality g
    have h' : (ρ_ X).hom ≫ f = (ρ_ X).hom ≫ g := by
      rw [← hf, ← hg]
      exact congrArg (· ≫ (ρ_ Y).hom) h
    exact (cancel_epi (ρ_ X).hom).1 h'

/-- `evalFunctor C` is a strong monoidal functor with coherence isomorphisms `Iso.refl` and
`(evalAppend _ _).symm`. -/
instance evalFunctor_monoidal : (evalFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso := fun L₁ L₂ => (evalAppend L₁.toList L₂.toList).symm
      μIso_hom_natural_left := fun f L₂ => by
        let g : evalObj _ ⟶ evalObj _ := f
        have hEq :
            (g ▷ evalObj L₂.toList) ≫ (evalAppend _ L₂.toList).inv =
            (evalAppend _ L₂.toList).inv ≫
              ((evalAppend _ L₂.toList).hom ≫ (g ▷ evalObj L₂.toList) ≫
                (evalAppend _ L₂.toList).inv) := by
          simp
        exact hEq
      μIso_hom_natural_right := fun L₁ f => by
        let g : evalObj _ ⟶ evalObj _ := f
        have hEq :
            (evalObj L₁.toList ◁ g) ≫ (evalAppend L₁.toList _).inv =
            (evalAppend L₁.toList _).inv ≫
              ((evalAppend L₁.toList _).hom ≫ (evalObj L₁.toList ◁ g) ≫
                (evalAppend L₁.toList _).inv) := by
          simp
        exact hEq
      associativity := fun L₁ L₂ L₃ => by
        have hEq :
            (evalAppend L₁.toList L₂.toList).inv ▷ evalObj L₃.toList ≫
              (evalAppend (L₁.toList ++ L₂.toList) L₃.toList).inv ≫
              eqToHom (congrArg evalObj (List.append_assoc L₁.toList L₂.toList L₃.toList)) =
            (α_ (evalObj L₁.toList) (evalObj L₂.toList) (evalObj L₃.toList)).hom ≫
              evalObj L₁.toList ◁ (evalAppend L₂.toList L₃.toList).inv ≫
              (evalAppend L₁.toList (L₂.toList ++ L₃.toList)).inv := by
          rw [evalAppend_inv_eqToHom_assoc]
          simp only [← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
        rw [← associator_hom_eq L₁ L₂ L₃] at hEq
        exact hEq
      left_unitality := fun L => by
        change (λ_ (evalObj L.toList)).hom =
          𝟙 (𝟙_ C) ▷ evalObj L.toList ≫ (evalAppend [] L.toList).inv ≫ 𝟙 (evalObj L.toList)
        simp
      right_unitality := fun L => by
        have hEq :
            (ρ_ (evalObj L.toList)).hom =
            evalObj L.toList ◁ 𝟙 (𝟙_ C) ≫ (evalAppend L.toList []).inv ≫
              eqToHom (congrArg evalObj (List.append_nil L.toList)) := by
          simp only [whiskerLeft_id, Category.id_comp]
          rw [Iso.eq_inv_comp]
          exact evalAppend_nil_right L.toList
        rw [← rightUnitor_hom_eq L] at hEq
        exact hEq }

instance evalFunctor_braided [BraidedCategory C] : (evalFunctor C).Braided where
  braided L₁ L₂ := by
    have hEq :
        (evalAppend L₁.toList L₂.toList).inv ≫
          ((evalAppend L₁.toList L₂.toList).hom ≫
            (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
            (evalAppend L₂.toList L₁.toList).inv) =
        (β_ (evalObj L₁.toList) (evalObj L₂.toList)).hom ≫
          (evalAppend L₂.toList L₁.toList).inv := by
      simp
    exact hEq

/-- `inclFunctor C` is a strong monoidal functor with `εIso := isoOfEval (ρ_ (𝟙_ C)).symm` and
`μIso X Y := isoOfEval (α_ X Y (𝟙_ C)).symm`. -/
instance inclFunctor_monoidal : (inclFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoOfEval (ρ_ (𝟙_ C)).symm
      μIso := fun X Y => isoOfEval (α_ X Y (𝟙_ C)).symm
      μIso_hom_natural_left := fun {X₁ X₂} f Y => by
        have hEq :
            ((evalAppend [X₁] [Y]).hom ≫ ((f ▷ 𝟙_ C) ▷ (Y ⊗ 𝟙_ C)) ≫
              (evalAppend [X₂] [Y]).inv) ≫ (α_ X₂ Y (𝟙_ C)).inv =
            (α_ X₁ Y (𝟙_ C)).inv ≫ ((f ▷ Y) ▷ 𝟙_ C) := by
          simp only [evalAppend_cons, evalAppend_nil_left, Iso.trans_hom, Iso.trans_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
          monoidal
        exact hEq
      μIso_hom_natural_right := fun X f => by
        have hEq :
            ((evalAppend [X] [_]).hom ≫ ((X ⊗ 𝟙_ C) ◁ (f ▷ 𝟙_ C)) ≫
              (evalAppend [X] [_]).inv) ≫ (α_ X _ (𝟙_ C)).inv =
            (α_ X _ (𝟙_ C)).inv ≫ ((X ◁ f) ▷ 𝟙_ C) := by
          simp only [evalAppend_cons, evalAppend_nil_left, Iso.trans_hom, Iso.trans_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
          monoidal
        exact hEq
      associativity := fun X Y Z => by
        have hEq :
            ((evalAppend [X, Y] [Z]).hom ≫ ((α_ X Y (𝟙_ C)).inv ▷ (Z ⊗ 𝟙_ C)) ≫
              (evalAppend [X ⊗ Y] [Z]).inv) ≫
            (α_ (X ⊗ Y) Z (𝟙_ C)).inv ≫ ((α_ X Y Z).hom ▷ 𝟙_ C) =
            𝟙 (evalObj [X, Y, Z]) ≫
              ((evalAppend [X] [Y, Z]).hom ≫ ((X ⊗ 𝟙_ C) ◁ (α_ Y Z (𝟙_ C)).inv) ≫
                (evalAppend [X] [Y ⊗ Z]).inv) ≫
              (α_ X (Y ⊗ Z) (𝟙_ C)).inv := by
          simp only [Category.id_comp, evalAppend_cons, evalAppend_nil_left, Iso.trans_hom,
            Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv,
            Category.assoc]
          monoidal
        exact hEq
      left_unitality := fun X => by
        have hEq :
            𝟙 (X ⊗ 𝟙_ C) =
            ((evalAppend [] [X]).hom ≫ ((ρ_ (𝟙_ C)).inv ▷ (X ⊗ 𝟙_ C)) ≫
              (evalAppend [𝟙_ C] [X]).inv) ≫
            (α_ (𝟙_ C) X (𝟙_ C)).inv ≫ ((λ_ X).hom ▷ 𝟙_ C) := by
          simp only [evalAppend_cons, evalAppend_nil_left, Iso.trans_inv, whiskerLeftIso_inv,
            Iso.symm_hom, Iso.symm_inv, Category.assoc]
          monoidal
        exact hEq
      right_unitality := fun X => by
        have hEq :
            𝟙 (X ⊗ 𝟙_ C) =
            ((evalAppend [X] []).hom ≫ ((X ⊗ 𝟙_ C) ◁ (ρ_ (𝟙_ C)).inv) ≫
              (evalAppend [X] [𝟙_ C]).inv) ≫
            (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ ((ρ_ X).hom ▷ 𝟙_ C) := by
          simp only [evalAppend_cons, evalAppend_nil_left, Iso.trans_hom, Iso.trans_inv,
            whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
          monoidal
        exact hEq }

instance inclFunctor_braided [BraidedCategory C] : (inclFunctor C).Braided where
  braided X Y := by
    have hEq :
        (α_ X Y (𝟙_ C)).inv ≫ ((β_ X Y).hom ▷ 𝟙_ C) =
        ((evalAppend [X] [Y]).hom ≫ (β_ (X ⊗ 𝟙_ C) (Y ⊗ 𝟙_ C)).hom ≫
          (evalAppend [Y] [X]).inv) ≫ (α_ Y X (𝟙_ C)).inv := by
      simp only [evalAppend_cons, evalAppend_nil_left, Iso.trans_hom, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
      have hbr : (β_ (X ⊗ 𝟙_ C) (Y ⊗ 𝟙_ C)).hom =
          ((ρ_ X).hom ⊗ₘ (ρ_ Y).hom) ≫ (β_ X Y).hom ≫ ((ρ_ Y).inv ⊗ₘ (ρ_ X).inv) := by
        rw [braiding_naturality_assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, Iso.hom_inv_id,
          id_tensorHom_id, Category.comp_id]
      rw [hbr, tensorHom_def, tensorHom_def]
      simp only [Category.assoc]
      have h1 : X ◁ (λ_ (Y ⊗ 𝟙_ C)).inv ≫ (α_ X (𝟙_ C) (Y ⊗ 𝟙_ C)).inv ≫
          (ρ_ X).hom ▷ (Y ⊗ 𝟙_ C) ≫ X ◁ (ρ_ Y).hom = (α_ X Y (𝟙_ C)).inv ≫ (ρ_ (X ⊗ Y)).hom := by
        monoidal
      have h2 : (ρ_ Y).inv ▷ X ≫ (Y ⊗ 𝟙_ C) ◁ (ρ_ X).inv ≫ (α_ Y (𝟙_ C) (X ⊗ 𝟙_ C)).hom ≫
          Y ◁ (λ_ (X ⊗ 𝟙_ C)).hom ≫ (α_ Y X (𝟙_ C)).inv = (ρ_ (Y ⊗ X)).inv := by
        monoidal
      slice_rhs 1 4 => rw [h1]
      slice_rhs 4 8 => rw [h2]
      rw [← rightUnitor_naturality_assoc, Iso.hom_inv_id, Category.comp_id]
    exact hEq

instance evalFunctor_isDagger [DaggerCategory C] : IsDaggerFunctor (evalFunctor C) where
  map_dagger _ := rfl

instance inclFunctor_isDagger [DaggerCategory C] [DaggerMonoidalCategory C] :
    IsDaggerFunctor (inclFunctor C) where
  map_dagger f := by
    change (f†) ▷ 𝟙_ C = DaggerCategory.dagger (C := C) (f ▷ 𝟙_ C)
    exact (DaggerMonoidalCategory.dagger_whiskerRight f (𝟙_ C)).symm

/-- The monoidal equivalence `Strictify C ≌ C`. -/
@[simps]
def equiv : Strictify C ≌ C where
  functor := evalFunctor C
  inverse := inclFunctor C
  unitIso :=
    NatIso.ofComponents (fun L => isoOfEval (ρ_ (evalObj L.toList)).symm)
      (fun f => rightUnitor_inv_naturality (C := C) f)
  counitIso :=
    NatIso.ofComponents (fun X => ρ_ X)
      (fun f => rightUnitor_naturality f)
  functor_unitIso_comp L := (ρ_ (evalObj L.toList)).inv_hom_id

/-- In a dagger monoidal category, `Strictify.equiv C` upgrades to a `DaggerEquivalence`. -/
def daggerEquiv [DaggerCategory C] [DaggerMonoidalCategory C] :
    DaggerEquivalence (Strictify C) C where
  toEquivalence := equiv C
  functor_isDagger := evalFunctor_isDagger C
  inverse_isDagger := inclFunctor_isDagger C
  unitIso_isUnitary L := DaggerMonoidalCategory.dagger_rightUnitor_inv (evalObj L.toList)
  counitIso_isUnitary X := DaggerMonoidalCategory.rightUnitor_isUnitary X

/-- Unitarity of the monoidal coherence isomorphisms of `evalFunctor C`. -/
theorem evalFunctor_μIso_isUnitary [DaggerCategory C] [DaggerMonoidalCategory C]
    (L₁ L₂ : Strictify C) :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.μIso (evalFunctor C) L₁ L₂) := by
  change (evalAppend L₁.toList L₂.toList).inv† = (evalAppend L₁.toList L₂.toList).hom
  exact (evalAppend_isUnitary L₁.toList L₂.toList).dagger_inv

/-- Unitarity of the monoidal unit coherence isomorphism of `evalFunctor C`. -/
theorem evalFunctor_εIso_isUnitary [DaggerCategory C] [DaggerMonoidalCategory C] :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.εIso (evalFunctor C)) := by
  change (𝟙 (𝟙_ C))† = 𝟙 (𝟙_ C)
  exact DaggerCategory.dagger_id (𝟙_ C)

/-- Unitarity of the monoidal coherence isomorphisms of `inclFunctor C`. -/
theorem inclFunctor_μIso_isUnitary [DaggerCategory C] [DaggerMonoidalCategory C] (X Y : C) :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.μIso (inclFunctor C) X Y) := by
  change (α_ X Y (𝟙_ C)).inv† = (α_ X Y (𝟙_ C)).hom
  exact DaggerMonoidalCategory.dagger_associator_inv X Y (𝟙_ C)

/-- Unitarity of the monoidal unit coherence isomorphism of `inclFunctor C`. -/
theorem inclFunctor_εIso_isUnitary [DaggerCategory C] [DaggerMonoidalCategory C] :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.εIso (inclFunctor C)) := by
  change (ρ_ (𝟙_ C)).inv† = (ρ_ (𝟙_ C)).hom
  exact DaggerMonoidalCategory.dagger_rightUnitor_inv (𝟙_ C)

end Equivalence

end Strictify

end CoherenceTheorems
