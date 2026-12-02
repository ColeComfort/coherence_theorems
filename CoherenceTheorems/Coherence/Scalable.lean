/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import CoherenceTheorems.Basic.Dagger
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Coherence.SpanFinSet
public import CoherenceTheorems.Coherence.DecoratedCospan
public import CoherenceTheorems.Semantics.MatPROP

/-!
# Scalable Construction `S(P)` for PROPs and Dagger PROPs

This file formalizes the Carette–Horsman–Perdrix–Vilmart scalable construction `S(P)` for any
bundled `PROP` (and `DaggerPROP`), allowing diagrams to bundle parallel wires into "thick wires"
of arbitrary natural-number width `n : ℕ`.

## Main definitions & results
* `ScalableObj P`: objects are finite lists `widths : List ℕ` of wire widths; morphisms `X ⟶ Y`
  are morphisms `P.Hom X.widths.sum Y.widths.sum`.
* Full Mathlib instances on `ScalableObj P`: `Category`, strict `MonoidalCategory` (with `eqToIso`
  associators and unitors), `BraidedCategory`, `SymmetricCategory`, `DaggerCategory`,
  `DaggerMonoidalCategory`, `DaggerBraidedCategory`, `SelfDualCompactCategory`, and
  `SelfDualDaggerCompactCategory`.
* `Scalable.divide`, `Scalable.gather`, `Scalable.emptyWire`: canonical divider, gatherer, and
  empty-wire isomorphisms satisfying associativity, unitality, braiding compatibility, and
  unitarity in any `DaggerPROP`.
* `Scalable.thickMap`: `n`-fold parallel tensor `f^{\otimes n}` on a thick wire of width `n`,
  with functoriality, divider sliding, and dagger compatibility.
* `Scalable.matArrowOf` and `Scalable.matArrow`: thick-wire matrix arrows `Matrix (Fin n) (Fin m) R`
  for any `CommSemiring R` and `PROPFunctor (MatAddPROP R) P` (specializing to `ℕ`-matrices for any
  `CommBialgInPROP P`), functorial with respect to identity, multiplication, block-diagonal
  decomposition, and block wire swaps.
* `Scalable.thickSpider`: parallel phase spiders `Fin n → G` for any `PhaseFrobInPROP G P`,
  satisfying zero, pointwise addition, and divider sliding laws.
* `Scalable.scalableEquiv`, `Scalable.scalableDaggerEquiv`, and `Scalable.scalable_conservative`:
  (dagger) symmetric monoidal equivalence `ScalableObj P ≌ P.Obj` and the conservative extension
  theorem transferring equations soundly and completely between `P` and `S(P)`.
-/

@[expose] public section

universe u w

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-- An object of the scalable category `S(P)` over a PROP `P`: a finite tuple of thick-wire
widths `[n₁, ..., n_k]`. -/
structure ScalableObj (_P : PROP.{u}) where
  widths : List ℕ
deriving DecidableEq

namespace Scalable

/-! ### Helper Lemmas on `List.sum`, `homCast`, and `eqToHom` in `P.Obj` -/

theorem sum_nil' : ([] : List ℕ).sum = 0 := List.sum_nil

theorem sum_singleton' (m : ℕ) : ([m] : List ℕ).sum = m := List.sum_singleton

theorem sum_pair (m n : ℕ) : ([m, n] : List ℕ).sum = m + n := by
  simp

theorem dagger_homCast {D : DaggerPROP.{u}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : D.Hom m₁ n₁) :
    D.dagger (homCast hm hn f) = homCast hn hm (D.dagger f) := by
  subst hm; subst hn; rfl

@[ext]
theorem obj_ext {P : PROP.{u}} {X Y : ScalableObj P} (h : X.widths = Y.widths) : X = Y := by
  cases X; cases Y; exact congrArg ScalableObj.mk h

theorem objAppendEq (P : PROP.{u}) (X Y : ScalableObj P) :
    (⟨(X.widths ++ Y.widths).sum⟩ : P.Obj) = (⟨X.widths.sum⟩ : P.Obj) ⊗ ⟨Y.widths.sum⟩ :=
  PROP.obj_ext P List.sum_append

theorem objUnitEq (P : PROP.{u}) :
    (⟨([] : List ℕ).sum⟩ : P.Obj) = 𝟙_ P.Obj :=
  PROP.obj_ext P sum_nil'

theorem eqToHom_tensorHom_left {P : PROP.{u}} {A A' B B' C D : P.Obj}
    (hA : A' = A) (hB : B = B') (f : A ⟶ B) (g : C ⟶ D) :
    (eqToHom hA ≫ f ≫ eqToHom hB) ⊗ₘ g =
      eqToHom (congrArg (· ⊗ C) hA) ≫ (f ⊗ₘ g) ≫ eqToHom (congrArg (· ⊗ D) hB) := by
  subst hA; subst hB; simp

theorem eqToHom_tensorHom_right {P : PROP.{u}} {A B C C' D D' : P.Obj}
    (hC : C' = C) (hD : D = D') (f : A ⟶ B) (g : C ⟶ D) :
    f ⊗ₘ (eqToHom hC ≫ g ≫ eqToHom hD) =
      eqToHom (congrArg (A ⊗ ·) hC) ≫ (f ⊗ₘ g) ≫ eqToHom (congrArg (B ⊗ ·) hD) := by
  subst hC; subst hD; simp

theorem eqToHom_tensorHom_both {P : PROP.{u}} {A A' B B' C C' D D' : P.Obj}
    (hA : A' = A) (hB : B = B') (hC : C' = C) (hD : D = D') (f : A ⟶ B) (g : C ⟶ D) :
    (eqToHom hA ≫ f ≫ eqToHom hB) ⊗ₘ (eqToHom hC ≫ g ≫ eqToHom hD) =
      eqToHom (congrArg₂ (· ⊗ ·) hA hC) ≫ (f ⊗ₘ g) ≫ eqToHom (congrArg₂ (· ⊗ ·) hB hD) := by
  subst hA; subst hB; subst hC; subst hD; simp

theorem eqToHom_id_tensorHom {P : PROP.{u}} {A A' B C : P.Obj} (h : A = A') (f : B ⟶ C) :
    (𝟙 A ⊗ₘ f) =
      eqToHom (congrArg (· ⊗ B) h) ≫ (A' ◁ f) ≫ eqToHom (congrArg (· ⊗ C) h.symm) := by
  subst h; simp

theorem eqToHom_tensorHom_id {P : PROP.{u}} {A B C C' : P.Obj} (h : C = C') (f : A ⟶ B) :
    (f ⊗ₘ 𝟙 C) =
      eqToHom (congrArg (A ⊗ ·) h) ≫ (f ▷ C') ≫ eqToHom (congrArg (B ⊗ ·) h.symm) := by
  subst h; simp

theorem eqToHom_whiskerLeft_obj {P : PROP.{u}} {A A' B C : P.Obj} (h : A = A') (f : B ⟶ C) :
    (A ◁ f) =
      eqToHom (congrArg (· ⊗ B) h) ≫ (A' ◁ f) ≫ eqToHom (congrArg (· ⊗ C) h.symm) := by
  subst h; simp

theorem eqToHom_whiskerRight_obj {P : PROP.{u}} {A B C C' : P.Obj} (h : C = C') (f : A ⟶ B) :
    (f ▷ C) =
      eqToHom (congrArg (A ⊗ ·) h) ≫ (f ▷ C') ≫ eqToHom (congrArg (B ⊗ ·) h.symm) := by
  subst h; simp

theorem eqToHom_braid_obj {P : PROP.{u}} {A A' B B' : P.Obj} (hA : A = A') (hB : B = B') :
    (β_ A B).hom =
      eqToHom (congrArg₂ (· ⊗ ·) hA hB) ≫ (β_ A' B').hom ≫
        eqToHom (congrArg₂ (· ⊗ ·) hB.symm hA.symm) := by
  subst hA; subst hB; simp

/-! ### Category, Strict Monoidal, Braided, and Symmetric Structure on `ScalableObj P` -/

section Monoidal

variable {P : PROP.{u}}

instance : Category.{u} (ScalableObj P) where
  Hom X Y := P.Hom X.widths.sum Y.widths.sum
  id X := P.id X.widths.sum
  comp f g := P.comp f g
  id_comp f := P.id_comp f
  comp_id f := P.comp_id f
  assoc f g h := P.assoc f g h

/-- View a morphism in `ScalableObj P` explicitly as a raw morphism in `P.Hom`. -/
abbrev toPropHom {X Y : ScalableObj P} (f : X ⟶ Y) : P.Hom X.widths.sum Y.widths.sum := f

/-- View a morphism in `ScalableObj P` explicitly as a morphism in `P.Obj`. -/
def toObjHom {X Y : ScalableObj P} (f : X ⟶ Y) :
    (⟨X.widths.sum⟩ : P.Obj) ⟶ ⟨Y.widths.sum⟩ := f

theorem toObjHom_injective {X Y : ScalableObj P} {f g : X ⟶ Y}
    (h : toObjHom f = toObjHom g) : f = g := h

theorem toObjHom_id (X : ScalableObj P) : toObjHom (𝟙 X) = 𝟙 (⟨X.widths.sum⟩ : P.Obj) := rfl

theorem toObjHom_comp {X Y Z : ScalableObj P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toObjHom (f ≫ g) = toObjHom f ≫ toObjHom g := rfl

theorem toObjHom_eqToHom {X Y : ScalableObj P} (h : X = Y) :
    toObjHom (eqToHom h : X ⟶ Y) =
      eqToHom (congrArg (fun Z : ScalableObj P => (⟨Z.widths.sum⟩ : P.Obj)) h) := by
  subst h; rfl

theorem toObjHom_homCast {X Y : ScalableObj P} {m n : ℕ}
    (hm : m = X.widths.sum) (hn : n = Y.widths.sum) (f : P.Hom m n) :
    toObjHom (homCast hm hn f : X ⟶ Y) =
      eqToHom (congrArg PROP.Obj.mk hm.symm) ≫ (f : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩) ≫
        eqToHom (congrArg PROP.Obj.mk hn) :=
  PROP.homCast_eq_eqToHom (P := P) hm hn f

theorem toObjHom_homCast_id {X Y : ScalableObj P} {m : ℕ}
    (hm : m = X.widths.sum) (hn : m = Y.widths.sum) :
    toObjHom (homCast hm hn (P.id m) : X ⟶ Y) =
      eqToHom (congrArg PROP.Obj.mk (hm.symm.trans hn)) := by
  rw [toObjHom_homCast]
  change eqToHom _ ≫ 𝟙 (⟨m⟩ : P.Obj) ≫ eqToHom _ = _
  simp only [Category.id_comp, eqToHom_trans]

/-- Helper tensor of morphisms in `ScalableObj P` using `P.tensor` and `homCast`. -/
def tensorHomAux {X₁ Y₁ X₂ Y₂ : ScalableObj P} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (⟨X₁.widths ++ X₂.widths⟩ : ScalableObj P) ⟶ ⟨Y₁.widths ++ Y₂.widths⟩ :=
  homCast List.sum_append.symm List.sum_append.symm (P.tensor (toPropHom f) (toPropHom g))

theorem toObjHom_tensorHomAux {X₁ Y₁ X₂ Y₂ : ScalableObj P} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toObjHom (tensorHomAux f g) =
      eqToHom (objAppendEq P X₁ X₂) ≫
        (toObjHom f ⊗ₘ toObjHom g) ≫
        eqToHom (objAppendEq P Y₁ Y₂).symm :=
  PROP.homCast_eq_eqToHom (P := P) List.sum_append.symm List.sum_append.symm
    (P.tensor (toPropHom f) (toPropHom g))

private theorem eqToHom_whiskerRight_aux {A B : ScalableObj P} (h : A = B) (C : ScalableObj P) :
    tensorHomAux (eqToHom h) (𝟙 C) =
      eqToHom (congrArg (fun Z : ScalableObj P => (⟨Z.widths ++ C.widths⟩ : ScalableObj P)) h) := by
  subst h
  change homCast List.sum_append.symm List.sum_append.symm
      (P.tensor (P.id A.widths.sum) (P.id C.widths.sum)) = P.id (A.widths ++ C.widths).sum
  rw [P.tensor_id, PermPROP.homCast_id]

private theorem eqToHom_whiskerLeft_aux (C : ScalableObj P) {A B : ScalableObj P} (h : A = B) :
    tensorHomAux (𝟙 C) (eqToHom h) =
      eqToHom (congrArg (fun Z : ScalableObj P => (⟨C.widths ++ Z.widths⟩ : ScalableObj P)) h) := by
  subst h
  change homCast List.sum_append.symm List.sum_append.symm
      (P.tensor (P.id C.widths.sum) (P.id A.widths.sum)) = P.id (C.widths ++ A.widths).sum
  rw [P.tensor_id, PermPROP.homCast_id]

instance : MonoidalCategory (ScalableObj P) where
  tensorObj X Y := ⟨X.widths ++ Y.widths⟩
  whiskerLeft X _ _ f := tensorHomAux (𝟙 X) f
  whiskerRight f Y := tensorHomAux f (𝟙 Y)
  tensorHom f g := tensorHomAux f g
  tensorUnit := ⟨[]⟩
  associator X Y Z := eqToIso (obj_ext (List.append_assoc X.widths Y.widths Z.widths))
  leftUnitor X := eqToIso (obj_ext (List.nil_append X.widths))
  rightUnitor X := eqToIso (obj_ext (List.append_nil X.widths))
  tensorHom_def f g := by
    apply toObjHom_injective
    rw [toObjHom_comp]
    rw [toObjHom_tensorHomAux, toObjHom_tensorHomAux, toObjHom_tensorHomAux,
      toObjHom_id, toObjHom_id]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      tensorHom_id, id_tensorHom, ← tensorHom_def_assoc]
  id_tensorHom_id X Y := by
    change homCast List.sum_append.symm List.sum_append.symm
        (P.tensor (P.id X.widths.sum) (P.id Y.widths.sum)) =
      P.id (X.widths ++ Y.widths).sum
    rw [P.tensor_id, PermPROP.homCast_id]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    apply toObjHom_injective
    rw [toObjHom_comp]
    rw [toObjHom_tensorHomAux, toObjHom_tensorHomAux, toObjHom_tensorHomAux,
      toObjHom_comp, toObjHom_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      tensorHom_comp_tensorHom_assoc]
  whiskerLeft_id X Y := by
    change homCast List.sum_append.symm List.sum_append.symm
        (P.tensor (P.id X.widths.sum) (P.id Y.widths.sum)) =
      P.id (X.widths ++ Y.widths).sum
    rw [P.tensor_id, PermPROP.homCast_id]
  id_whiskerRight X Y := by
    change homCast List.sum_append.symm List.sum_append.symm
        (P.tensor (P.id X.widths.sum) (P.id Y.widths.sum)) =
      P.id (X.widths ++ Y.widths).sum
    rw [P.tensor_id, PermPROP.homCast_id]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp]
    change toObjHom (tensorHomAux (tensorHomAux f₁ f₂) f₃) ≫
        toObjHom (eqToHom (obj_ext (List.append_assoc Y₁.widths Y₂.widths Y₃.widths))) =
      toObjHom (eqToHom (obj_ext (List.append_assoc X₁.widths X₂.widths X₃.widths))) ≫
        toObjHom (tensorHomAux f₁ (tensorHomAux f₂ f₃))
    rw [toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_tensorHomAux, toObjHom_tensorHomAux,
      toObjHom_tensorHomAux, toObjHom_tensorHomAux,
      eqToHom_tensorHom_left, eqToHom_tensorHom_right]
    have hnat := associator_naturality (toObjHom f₁) (toObjHom f₂) (toObjHom f₃)
    simp only [PROP.associator_eqToIso, eqToIso.hom] at hnat
    have hnat' := congrArg (fun k =>
      eqToHom ((objAppendEq P ⟨X₁.widths ++ X₂.widths⟩ X₃).trans
        (congrArg (· ⊗ ⟨X₃.widths.sum⟩) (objAppendEq P X₁ X₂))) ≫
      k ≫
      eqToHom ((congrArg (⟨Y₁.widths.sum⟩ ⊗ ·) (objAppendEq P Y₂ Y₃).symm).trans
        (objAppendEq P Y₁ ⟨Y₂.widths ++ Y₃.widths⟩).symm)) hnat
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hnat'
  leftUnitor_naturality {X Y} f := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp]
    change toObjHom (tensorHomAux (𝟙 (⟨[]⟩ : ScalableObj P)) f) ≫
        toObjHom (eqToHom (obj_ext (List.nil_append Y.widths))) =
      toObjHom (eqToHom (obj_ext (List.nil_append X.widths))) ≫ toObjHom f
    rw [toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_tensorHomAux, toObjHom_id,
      eqToHom_id_tensorHom (objUnitEq P)]
    have hnat := leftUnitor_naturality (toObjHom f)
    simp only [PROP.leftUnitor_eqToIso, eqToIso.hom] at hnat
    have hnat' := congrArg (fun k =>
      eqToHom ((objAppendEq P ⟨[]⟩ X).trans (congrArg (· ⊗ ⟨X.widths.sum⟩) (objUnitEq P))) ≫ k)
      hnat
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hnat'
  rightUnitor_naturality {X Y} f := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp]
    change toObjHom (tensorHomAux f (𝟙 (⟨[]⟩ : ScalableObj P))) ≫
        toObjHom (eqToHom (obj_ext (List.append_nil Y.widths))) =
      toObjHom (eqToHom (obj_ext (List.append_nil X.widths))) ≫ toObjHom f
    rw [toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_tensorHomAux, toObjHom_id,
      eqToHom_tensorHom_id (objUnitEq P)]
    have hnat := rightUnitor_naturality (toObjHom f)
    simp only [PROP.rightUnitor_eqToIso, eqToIso.hom] at hnat
    have hnat' := congrArg (fun k =>
      eqToHom ((objAppendEq P X ⟨[]⟩).trans (congrArg (⟨X.widths.sum⟩ ⊗ ·) (objUnitEq P))) ≫ k)
      hnat
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hnat'
  pentagon W X Y Z := by
    change tensorHomAux (eqToHom (obj_ext (List.append_assoc W.widths X.widths Y.widths))) (𝟙 Z) ≫
        eqToHom (obj_ext (List.append_assoc W.widths (X.widths ++ Y.widths) Z.widths)) ≫
        tensorHomAux (𝟙 W) (eqToHom (obj_ext (List.append_assoc X.widths Y.widths Z.widths))) =
      eqToHom (obj_ext (List.append_assoc (W.widths ++ X.widths) Y.widths Z.widths)) ≫
        eqToHom (obj_ext (List.append_assoc W.widths X.widths (Y.widths ++ Z.widths)))
    rw [eqToHom_whiskerRight_aux, eqToHom_whiskerLeft_aux]
    simp
  triangle X Y := by
    cases X with | mk w₁ =>
    cases Y with | mk w₂ =>
    change eqToHom (obj_ext (List.append_assoc w₁ [] w₂)) ≫
        tensorHomAux (𝟙 (⟨w₁⟩ : ScalableObj P)) (eqToHom (obj_ext (List.nil_append w₂))) =
      tensorHomAux (eqToHom (obj_ext (List.append_nil w₁))) (𝟙 (⟨w₂⟩ : ScalableObj P))
    rw [eqToHom_whiskerLeft_aux, eqToHom_whiskerRight_aux, eqToHom_trans]

@[simp]
theorem tensorObj_widths (X Y : ScalableObj P) : (X ⊗ Y).widths = X.widths ++ Y.widths := rfl

@[simp]
theorem tensorUnit_widths : (𝟙_ (ScalableObj P)).widths = [] := rfl

@[simp]
theorem associator_eqToIso (X Y Z : ScalableObj P) :
    α_ X Y Z = eqToIso (obj_ext (List.append_assoc X.widths Y.widths Z.widths)) := rfl

@[simp]
theorem leftUnitor_eqToIso (X : ScalableObj P) :
    λ_ X = eqToIso (obj_ext (List.nil_append X.widths)) := rfl

@[simp]
theorem rightUnitor_eqToIso (X : ScalableObj P) :
    ρ_ X = eqToIso (obj_ext (List.append_nil X.widths)) := rfl

theorem eqToHom_whiskerRight {A B : ScalableObj P} (h : A = B) (C : ScalableObj P) :
    (eqToHom h ▷ C : A ⊗ C ⟶ B ⊗ C) = eqToHom (congrArg (· ⊗ C) h) :=
  eqToHom_whiskerRight_aux h C

theorem eqToHom_whiskerLeft (C : ScalableObj P) {A B : ScalableObj P} (h : A = B) :
    (C ◁ eqToHom h : C ⊗ A ⟶ C ⊗ B) = eqToHom (congrArg (C ⊗ ·) h) :=
  eqToHom_whiskerLeft_aux C h

theorem toObjHom_tensorHom {X₁ Y₁ X₂ Y₂ : ScalableObj P} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toObjHom (f ⊗ₘ g) =
      eqToHom (objAppendEq P X₁ X₂) ≫
        (toObjHom f ⊗ₘ toObjHom g) ≫
        eqToHom (objAppendEq P Y₁ Y₂).symm :=
  toObjHom_tensorHomAux f g

theorem toObjHom_whiskerLeft (X : ScalableObj P) {Y₁ Y₂ : ScalableObj P} (f : Y₁ ⟶ Y₂) :
    toObjHom (X ◁ f) =
      eqToHom (objAppendEq P X Y₁) ≫
        ((⟨X.widths.sum⟩ : P.Obj) ◁ toObjHom f) ≫
        eqToHom (objAppendEq P X Y₂).symm := by
  simpa only [toObjHom_id, id_tensorHom] using toObjHom_tensorHom (𝟙 X) f

theorem toObjHom_whiskerRight {X₁ X₂ : ScalableObj P} (f : X₁ ⟶ X₂) (Y : ScalableObj P) :
    toObjHom (f ▷ Y) =
      eqToHom (objAppendEq P X₁ Y) ≫
        (toObjHom f ▷ (⟨Y.widths.sum⟩ : P.Obj)) ≫
        eqToHom (objAppendEq P X₂ Y).symm := by
  simpa only [toObjHom_id, tensorHom_id] using toObjHom_tensorHom f (𝟙 Y)

/-- The braiding isomorphism on `ScalableObj P` induced by `P.braid`. -/
def braidIso (X Y : ScalableObj P) : X ⊗ Y ≅ Y ⊗ X where
  hom := homCast List.sum_append.symm List.sum_append.symm (P.braid X.widths.sum Y.widths.sum)
  inv := homCast List.sum_append.symm List.sum_append.symm (P.braid Y.widths.sum X.widths.sum)
  hom_inv_id := by
    change P.comp
        (homCast List.sum_append.symm List.sum_append.symm (P.braid X.widths.sum Y.widths.sum))
        (homCast List.sum_append.symm List.sum_append.symm (P.braid Y.widths.sum X.widths.sum)) =
      P.id (X.widths ++ Y.widths).sum
    rw [PermPROP.homCast_comp, P.braid_symm, PermPROP.homCast_id]
  inv_hom_id := by
    change P.comp
        (homCast List.sum_append.symm List.sum_append.symm (P.braid Y.widths.sum X.widths.sum))
        (homCast List.sum_append.symm List.sum_append.symm (P.braid X.widths.sum Y.widths.sum)) =
      P.id (Y.widths ++ X.widths).sum
    rw [PermPROP.homCast_comp, P.braid_symm, PermPROP.homCast_id]

theorem toObjHom_braidIso (X Y : ScalableObj P) :
    toObjHom (braidIso X Y).hom =
      eqToHom (objAppendEq P X Y) ≫
        (β_ (⟨X.widths.sum⟩ : P.Obj) ⟨Y.widths.sum⟩).hom ≫
        eqToHom (objAppendEq P Y X).symm :=
  PROP.homCast_eq_eqToHom (P := P) List.sum_append.symm List.sum_append.symm
    (P.braid X.widths.sum Y.widths.sum)

theorem braidIso_hexagon_forward (X Y Z : ScalableObj P) :
    (α_ X Y Z).hom ≫ (braidIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (braidIso X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (braidIso X Z).hom := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, toObjHom_comp,
    associator_eqToIso, associator_eqToIso, associator_eqToIso,
    eqToIso.hom, eqToIso.hom, eqToIso.hom,
    toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_eqToHom,
    toObjHom_braidIso, toObjHom_whiskerRight, toObjHom_whiskerLeft,
    toObjHom_braidIso, toObjHom_braidIso]
  have hYZ : (⟨(Y ⊗ Z).widths.sum⟩ : P.Obj) = (⟨Y.widths.sum⟩ : P.Obj) ⊗ ⟨Z.widths.sum⟩ :=
    objAppendEq P Y Z
  rw [comp_whiskerRight, comp_whiskerRight, PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerRight,
    whiskerLeft_comp, whiskerLeft_comp, PROP.eqToHom_whiskerLeft, PROP.eqToHom_whiskerLeft,
    eqToHom_braid_obj rfl hYZ]
  have hhex := hexagon_forward (⟨X.widths.sum⟩ : P.Obj) ⟨Y.widths.sum⟩ ⟨Z.widths.sum⟩
  simp only [PROP.associator_eqToIso, eqToIso.hom] at hhex
  have hhex' := congrArg (fun k =>
    eqToHom ((objAppendEq P (X ⊗ Y) Z).trans
      (congrArg (· ⊗ ⟨Z.widths.sum⟩) (objAppendEq P X Y))) ≫
    k ≫
    eqToHom ((congrArg (⟨Y.widths.sum⟩ ⊗ ·) (objAppendEq P Z X).symm).trans
      (objAppendEq P Y (Z ⊗ X)).symm)) hhex
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hhex'

instance : BraidedCategory (ScalableObj P) where
  braiding := braidIso
  braiding_naturality_right X {Y Z} f := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp, toObjHom_whiskerLeft, toObjHom_whiskerRight,
      toObjHom_braidIso, toObjHom_braidIso]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [braiding_naturality_right_assoc]
  braiding_naturality_left {X Y} f Z := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp, toObjHom_whiskerLeft, toObjHom_whiskerRight,
      toObjHom_braidIso, toObjHom_braidIso]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [braiding_naturality_left_assoc]
  hexagon_forward := braidIso_hexagon_forward
  hexagon_reverse X Y Z := by
    have hf := braidIso_hexagon_forward Z X Y
    have hbraid : ∀ A B : ScalableObj P, (braidIso A B).hom ≫ (braidIso B A).hom = 𝟙 (A ⊗ B) :=
      fun A B => (braidIso A B).hom_inv_id
    have hinv : ((α_ Z X Y).hom ≫ (braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        ((α_ X Y Z).inv ≫ (braidIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) = 𝟙 _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      slice_lhs 2 3 => rw [hbraid Z (X ⊗ Y)]
      simp
    have hinv' : ((braidIso Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (braidIso Z Y).hom) ≫
        (X ◁ (braidIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidIso X Z).hom ▷ Y) = 𝟙 _ := by
      have h1 : (X ◁ (braidIso Z Y).hom) ≫ (X ◁ (braidIso Y Z).hom) = 𝟙 _ := by
        rw [← whiskerLeft_comp, hbraid Z Y, whiskerLeft_id]
      have h2 : ((braidIso Z X).hom ▷ Y) ≫ ((braidIso X Z).hom ▷ Y) = 𝟙 _ := by
        rw [← comp_whiskerRight, hbraid Z X, id_whiskerRight]
      calc
        _ = (braidIso Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
            ((X ◁ (braidIso Z Y).hom) ≫ (X ◁ (braidIso Y Z).hom)) ≫
            (α_ X Z Y).inv ≫ (braidIso X Z).hom ▷ Y := by simp only [Category.assoc]
        _ = ((braidIso Z X).hom ▷ Y) ≫ ((braidIso X Z).hom ▷ Y) := by
            rw [h1, Category.id_comp, Iso.hom_inv_id_assoc]
        _ = 𝟙 _ := h2
    have hEq : ((α_ Z X Y).hom ≫ (braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        ((α_ X Y Z).inv ≫ (braidIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) =
        ((α_ Z X Y).hom ≫ (braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        (X ◁ (braidIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (braidIso X Z).hom ▷ Y) := by
      rw [hinv, hf, hinv']
    exact (cancel_epi _).1 hEq

instance : SymmetricCategory (ScalableObj P) where
  symmetry X Y := (braidIso X Y).hom_inv_id

theorem toObjHom_braid (X Y : ScalableObj P) :
    toObjHom (β_ X Y).hom =
      eqToHom (objAppendEq P X Y) ≫
        (β_ (⟨X.widths.sum⟩ : P.Obj) ⟨Y.widths.sum⟩).hom ≫
        eqToHom (objAppendEq P Y X).symm :=
  toObjHom_braidIso X Y

end Monoidal

/-! ### Dagger Structure on `ScalableObj D.toPROP` -/

section Dagger

variable {D : DaggerPROP.{u}}

instance : DaggerCategory (ScalableObj D.toPROP) where
  dagger f := D.dagger f
  dagger_id X := D.dagger_id X.widths.sum
  dagger_comp f g := D.dagger_comp f g
  dagger_dagger f := D.dagger_dagger f

instance : DaggerMonoidalCategory (ScalableObj D.toPROP) where
  dagger_tensorHom f g := by
    change D.dagger (homCast List.sum_append.symm List.sum_append.symm
        (D.tensor (toPropHom f) (toPropHom g))) =
      homCast List.sum_append.symm List.sum_append.symm
        (D.tensor (D.dagger (toPropHom f)) (D.dagger (toPropHom g)))
    rw [dagger_homCast, D.dagger_tensor]
  associator_isUnitary X Y Z := by
    simp only [associator_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]
  leftUnitor_isUnitary X := by
    simp only [leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]
  rightUnitor_isUnitary X := by
    simp only [rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]

instance : DaggerBraidedCategory (ScalableObj D.toPROP) where
  braiding_isUnitary X Y := by
    change D.dagger (homCast List.sum_append.symm List.sum_append.symm
        (D.braid X.widths.sum Y.widths.sum)) =
      homCast List.sum_append.symm List.sum_append.symm (D.braid Y.widths.sum X.widths.sum)
    rw [dagger_homCast, D.dagger_braid]

end Dagger

/-! ### Self-Dual (Dagger) Compact Closed Lifting to `ScalableObj P` -/

section SelfDual

/-- Helper cup morphism for `ScalableObj P` when `P.Obj` is self-dual compact closed. -/
def scalableCup {P : PROP.{u}} [SelfDualCompactCategory P.Obj] (X : ScalableObj P) :
    𝟙_ (ScalableObj P) ⟶ X ⊗ X :=
  homCast sum_nil'.symm List.sum_append.symm
    (SelfDualCompactCategory.cup (⟨X.widths.sum⟩ : P.Obj))

/-- Helper cap morphism for `ScalableObj P` when `P.Obj` is self-dual compact closed. -/
def scalableCap {P : PROP.{u}} [SelfDualCompactCategory P.Obj] (X : ScalableObj P) :
    X ⊗ X ⟶ 𝟙_ (ScalableObj P) :=
  homCast List.sum_append.symm sum_nil'.symm
    (SelfDualCompactCategory.cap (⟨X.widths.sum⟩ : P.Obj))

theorem toObjHom_scalableCup {P : PROP.{u}} [SelfDualCompactCategory P.Obj] (X : ScalableObj P) :
    toObjHom (scalableCup X) =
      eqToHom (objUnitEq P) ≫
        SelfDualCompactCategory.cup (⟨X.widths.sum⟩ : P.Obj) ≫
        eqToHom (objAppendEq P X X).symm :=
  PROP.homCast_eq_eqToHom (P := P) sum_nil'.symm List.sum_append.symm
    (SelfDualCompactCategory.cup (⟨X.widths.sum⟩ : P.Obj))

theorem toObjHom_scalableCap {P : PROP.{u}} [SelfDualCompactCategory P.Obj] (X : ScalableObj P) :
    toObjHom (scalableCap X) =
      eqToHom (objAppendEq P X X) ≫
        SelfDualCompactCategory.cap (⟨X.widths.sum⟩ : P.Obj) ≫
        eqToHom (objUnitEq P).symm :=
  PROP.homCast_eq_eqToHom (P := P) List.sum_append.symm sum_nil'.symm
    (SelfDualCompactCategory.cap (⟨X.widths.sum⟩ : P.Obj))

instance {P : PROP.{u}} [SelfDualCompactCategory P.Obj] :
    SelfDualCompactCategory (ScalableObj P) where
  cup := scalableCup
  cap := scalableCap
  cup_cap X := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp, toObjHom_comp,
      associator_eqToIso, leftUnitor_eqToIso, rightUnitor_eqToIso,
      eqToIso.inv, eqToIso.hom, eqToIso.inv,
      toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_eqToHom,
      toObjHom_whiskerLeft, toObjHom_whiskerRight,
      toObjHom_scalableCup, toObjHom_scalableCap,
      whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight, comp_whiskerRight,
      PROP.eqToHom_whiskerLeft, PROP.eqToHom_whiskerLeft,
      PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerRight]
    have hbase := SelfDualCompactCategory.cup_cap (⟨X.widths.sum⟩ : P.Obj)
    simp only [PROP.associator_eqToIso, PROP.leftUnitor_eqToIso, PROP.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv] at hbase
    have hbase' := congrArg (fun k =>
      eqToHom ((objAppendEq P X (𝟙_ (ScalableObj P))).trans
        (congrArg (⟨X.widths.sum⟩ ⊗ ·) (objUnitEq P))) ≫
      k ≫
      eqToHom ((congrArg (· ⊗ ⟨X.widths.sum⟩) (objUnitEq P).symm).trans
        (objAppendEq P (𝟙_ (ScalableObj P)) X).symm)) hbase
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hbase'
  cap_cup X := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_comp, toObjHom_comp,
      associator_eqToIso, leftUnitor_eqToIso, rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.hom, eqToIso.inv,
      toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_eqToHom,
      toObjHom_whiskerLeft, toObjHom_whiskerRight,
      toObjHom_scalableCup, toObjHom_scalableCap,
      whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight, comp_whiskerRight,
      PROP.eqToHom_whiskerLeft, PROP.eqToHom_whiskerLeft,
      PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerRight]
    have hbase := SelfDualCompactCategory.cap_cup (⟨X.widths.sum⟩ : P.Obj)
    simp only [PROP.associator_eqToIso, PROP.leftUnitor_eqToIso, PROP.rightUnitor_eqToIso,
      eqToIso.hom, eqToIso.inv] at hbase
    have hbase' := congrArg (fun k =>
      eqToHom ((objAppendEq P (𝟙_ (ScalableObj P)) X).trans
        (congrArg (· ⊗ ⟨X.widths.sum⟩) (objUnitEq P))) ≫
      k ≫
      eqToHom ((congrArg (⟨X.widths.sum⟩ ⊗ ·) (objUnitEq P).symm).trans
        (objAppendEq P X (𝟙_ (ScalableObj P))).symm)) hbase
    simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hbase'
  cup_symm X := by
    apply toObjHom_injective
    rw [toObjHom_comp, toObjHom_braid, toObjHom_scalableCup]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [SelfDualCompactCategory.cup_symm_assoc]

instance {D : DaggerPROP.{u}} [SelfDualCompactCategory D.toPROP.Obj]
    [SelfDualDaggerCompactCategory D.toPROP.Obj] :
    SelfDualDaggerCompactCategory (ScalableObj D.toPROP) where
  dagger_cup X := by
    change D.dagger (homCast sum_nil'.symm List.sum_append.symm
        (SelfDualCompactCategory.cup (⟨X.widths.sum⟩ : D.toPROP.Obj))) =
      homCast List.sum_append.symm sum_nil'.symm
        (SelfDualCompactCategory.cap (⟨X.widths.sum⟩ : D.toPROP.Obj))
    rw [dagger_homCast]
    congr 1
    exact SelfDualDaggerCompactCategory.dagger_cup_eq (⟨X.widths.sum⟩ : D.toPROP.Obj)

end SelfDual

/-! ### Canonical Scalable Combinators: Dividers, Gatherers, Empty Wires -/

section Combinators

variable (P : PROP.{u})

/-- Divider isomorphism splitting a thick wire of width `m + n` into `[m, n]`. -/
def divide (m n : ℕ) : (⟨[m + n]⟩ : ScalableObj P) ≅ ⟨[m, n]⟩ where
  hom := homCast (sum_singleton' (m + n)).symm (sum_pair m n).symm (P.id (m + n))
  inv := homCast (sum_pair m n).symm (sum_singleton' (m + n)).symm (P.id (m + n))
  hom_inv_id := by
    change P.comp
        (homCast (sum_singleton' (m + n)).symm (sum_pair m n).symm (P.id (m + n)))
        (homCast (sum_pair m n).symm (sum_singleton' (m + n)).symm (P.id (m + n))) =
      P.id ([m + n] : List ℕ).sum
    rw [PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id]
  inv_hom_id := by
    change P.comp
        (homCast (sum_pair m n).symm (sum_singleton' (m + n)).symm (P.id (m + n)))
        (homCast (sum_singleton' (m + n)).symm (sum_pair m n).symm (P.id (m + n))) =
      P.id ([m, n] : List ℕ).sum
    rw [PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id]

/-- Gatherer isomorphism merging `[m, n]` into a single thick wire of width `m + n`. -/
def gather (m n : ℕ) : (⟨[m, n]⟩ : ScalableObj P) ≅ ⟨[m + n]⟩ :=
  (divide P m n).symm

/-- Empty-wire isomorphism identifying a `0`-width thick wire `[0]` with the monoidal unit `[]`. -/
def emptyWire : (⟨[0]⟩ : ScalableObj P) ≅ 𝟙_ (ScalableObj P) where
  hom := homCast (sum_singleton' 0).symm sum_nil'.symm (P.id 0)
  inv := homCast sum_nil'.symm (sum_singleton' 0).symm (P.id 0)
  hom_inv_id := by
    change P.comp
        (homCast (sum_singleton' 0).symm sum_nil'.symm (P.id 0))
        (homCast sum_nil'.symm (sum_singleton' 0).symm (P.id 0)) =
      P.id ([0] : List ℕ).sum
    rw [PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id]
  inv_hom_id := by
    change P.comp
        (homCast sum_nil'.symm (sum_singleton' 0).symm (P.id 0))
        (homCast (sum_singleton' 0).symm sum_nil'.symm (P.id 0)) =
      P.id ([] : List ℕ).sum
    rw [PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id]

theorem toObjHom_divide (m n : ℕ) :
    toObjHom (divide P m n).hom =
      eqToHom (congrArg PROP.Obj.mk ((sum_singleton' (m + n)).trans (sum_pair m n).symm)) :=
  toObjHom_homCast_id (sum_singleton' (m + n)).symm (sum_pair m n).symm

theorem toObjHom_gather (m n : ℕ) :
    toObjHom (gather P m n).hom =
      eqToHom (congrArg PROP.Obj.mk ((sum_pair m n).trans (sum_singleton' (m + n)).symm)) :=
  toObjHom_homCast_id (sum_pair m n).symm (sum_singleton' (m + n)).symm

theorem toObjHom_emptyWire :
    toObjHom (emptyWire P).hom =
      eqToHom (congrArg PROP.Obj.mk ((sum_singleton' 0).trans sum_nil'.symm)) :=
  toObjHom_homCast_id (sum_singleton' 0).symm sum_nil'.symm

theorem toObjHom_emptyWire_inv :
    toObjHom (emptyWire P).inv =
      eqToHom (congrArg PROP.Obj.mk (sum_nil'.trans (sum_singleton' 0).symm)) :=
  toObjHom_homCast_id sum_nil'.symm (sum_singleton' 0).symm

@[reassoc (attr := simp)]
theorem divide_gather (m n : ℕ) :
    (divide P m n).hom ≫ (gather P m n).hom = 𝟙 (⟨[m + n]⟩ : ScalableObj P) :=
  (divide P m n).hom_inv_id

@[reassoc (attr := simp)]
theorem gather_divide (m n : ℕ) :
    (gather P m n).hom ≫ (divide P m n).hom = 𝟙 (⟨[m, n]⟩ : ScalableObj P) :=
  (divide P m n).inv_hom_id

/-- Associativity (coassociativity) of dividers. -/
theorem divide_assoc (m n k : ℕ) :
    (divide P (m + n) k).hom ≫ ((divide P m n).hom ▷ (⟨[k]⟩ : ScalableObj P)) ≫
        (α_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩ ⟨[k]⟩).hom =
      eqToHom (obj_ext (congrArg (fun a => [a]) (Nat.add_assoc m n k))) ≫
        (divide P m (n + k)).hom ≫ ((⟨[m]⟩ : ScalableObj P) ◁ (divide P n k).hom) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, toObjHom_comp,
    associator_eqToIso, eqToIso.hom, toObjHom_eqToHom, toObjHom_eqToHom,
    toObjHom_whiskerRight, toObjHom_whiskerLeft,
    toObjHom_divide, toObjHom_divide, toObjHom_divide, toObjHom_divide,
    PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerLeft]
  simp only [eqToHom_trans]

/-- Associativity of gatherers. -/
theorem gather_assoc (m n k : ℕ) :
    ((gather P m n).hom ▷ (⟨[k]⟩ : ScalableObj P)) ≫ (gather P (m + n) k).hom =
      (α_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩ ⟨[k]⟩).hom ≫
        ((⟨[m]⟩ : ScalableObj P) ◁ (gather P n k).hom) ≫ (gather P m (n + k)).hom ≫
        eqToHom (obj_ext (congrArg (fun a => [a]) (Nat.add_assoc m n k).symm)) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, toObjHom_comp,
    associator_eqToIso, eqToIso.hom, toObjHom_eqToHom, toObjHom_eqToHom,
    toObjHom_whiskerRight, toObjHom_whiskerLeft,
    toObjHom_gather, toObjHom_gather, toObjHom_gather, toObjHom_gather,
    PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerLeft]
  simp only [eqToHom_trans]

/-- Left unitality of divider with `emptyWire`. -/
theorem divide_zero_left (n : ℕ) :
    eqToHom (obj_ext (congrArg (fun a => [a]) (Nat.zero_add n).symm)) ≫
        (divide P 0 n).hom ≫ ((emptyWire P).hom ▷ (⟨[n]⟩ : ScalableObj P)) ≫
        (λ_ (⟨[n]⟩ : ScalableObj P)).hom =
      𝟙 (⟨[n]⟩ : ScalableObj P) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, leftUnitor_eqToIso, eqToIso.hom,
    toObjHom_eqToHom, toObjHom_eqToHom, toObjHom_divide, toObjHom_whiskerRight,
    toObjHom_emptyWire, PROP.eqToHom_whiskerRight, toObjHom_id]
  simp only [Category.comp_id, eqToHom_trans, eqToHom_refl]

/-- Right unitality of divider with `emptyWire`. -/
theorem divide_zero_right (m : ℕ) :
    eqToHom (obj_ext (congrArg (fun a => [a]) (Nat.add_zero m).symm)) ≫
        (divide P m 0).hom ≫ ((⟨[m]⟩ : ScalableObj P) ◁ (emptyWire P).hom) ≫
        (ρ_ (⟨[m]⟩ : ScalableObj P)).hom =
      𝟙 (⟨[m]⟩ : ScalableObj P) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, rightUnitor_eqToIso, eqToIso.hom,
    toObjHom_eqToHom, toObjHom_divide, toObjHom_whiskerLeft,
    toObjHom_emptyWire, PROP.eqToHom_whiskerLeft, toObjHom_id]
  simp only [eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Dividing `m + n`, swapping the two thick wires, and gathering recovers `P.braid m n`. -/
theorem divide_symm (m n : ℕ) :
    (divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom =
      homCast (sum_singleton' (m + n)).symm (sum_singleton' (n + m)).symm (P.braid m n) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_braid, toObjHom_gather,
    toObjHom_homCast,
    eqToHom_braid_obj (congrArg PROP.Obj.mk (sum_singleton' m))
      (congrArg PROP.Obj.mk (sum_singleton' n))]
  change _ = eqToHom _ ≫ (β_ (⟨m⟩ : P.Obj) ⟨n⟩).hom ≫ eqToHom _
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Symmetry of thick-wire swap via divider and gatherer. -/
theorem divide_braid_gather_sq (m n : ℕ) :
    ((divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom) ≫
      ((divide P n m).hom ≫ (β_ (⟨[n]⟩ : ScalableObj P) ⟨[m]⟩).hom ≫ (gather P m n).hom) =
      𝟙 (⟨[m + n]⟩ : ScalableObj P) := by
  simp only [Category.assoc, gather_divide_assoc, SymmetricCategory.symmetry_assoc, divide_gather]

/-- Sliding a divider through a braiding splits into two braidings via the hexagon law. -/
theorem divide_braid_natural (m n k : ℕ) :
    (β_ (⟨[m + n]⟩ : ScalableObj P) ⟨[k]⟩).hom ≫ ((⟨[k]⟩ : ScalableObj P) ◁ (divide P m n).hom) =
      ((divide P m n).hom ▷ (⟨[k]⟩ : ScalableObj P)) ≫
        (α_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩ ⟨[k]⟩).hom ≫
        ((⟨[m]⟩ : ScalableObj P) ◁ (β_ (⟨[n]⟩ : ScalableObj P) ⟨[k]⟩).hom) ≫
        (α_ (⟨[m]⟩ : ScalableObj P) ⟨[k]⟩ ⟨[n]⟩).inv ≫
        ((β_ (⟨[m]⟩ : ScalableObj P) ⟨[k]⟩).hom ▷ (⟨[n]⟩ : ScalableObj P)) ≫
        (α_ (⟨[k]⟩ : ScalableObj P) ⟨[m]⟩ ⟨[n]⟩).hom := by
  rw [← braiding_naturality_left]
  congr 1
  change (β_ ((⟨[m]⟩ : ScalableObj P) ⊗ ⟨[n]⟩) ⟨[k]⟩).hom = _
  have hrev := hexagon_reverse (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩ ⟨[k]⟩
  have h := congrArg (fun f => (α_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩ ⟨[k]⟩).hom ≫ f ≫
      (α_ (⟨[k]⟩ : ScalableObj P) ⟨[m]⟩ ⟨[n]⟩).hom) hrev
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] using h

/-- In any dagger PROP, `divide` is unitary. -/
theorem divide_isUnitary (D : DaggerPROP.{u}) (m n : ℕ) :
    DaggerCategory.Iso.IsUnitary (divide D.toPROP m n) := by
  change D.dagger (homCast (sum_singleton' (m + n)).symm (sum_pair m n).symm (D.id (m + n))) =
    homCast (sum_pair m n).symm (sum_singleton' (m + n)).symm (D.id (m + n))
  rw [dagger_homCast, D.dagger_id]

/-- In any dagger PROP, `gather` is unitary. -/
theorem gather_isUnitary (D : DaggerPROP.{u}) (m n : ℕ) :
    DaggerCategory.Iso.IsUnitary (gather D.toPROP m n) :=
  (divide_isUnitary D m n).symm

/-- In any dagger PROP, `emptyWire` is unitary. -/
theorem emptyWire_isUnitary (D : DaggerPROP.{u}) :
    DaggerCategory.Iso.IsUnitary (emptyWire D.toPROP) := by
  change D.dagger (homCast (sum_singleton' 0).symm sum_nil'.symm (D.id 0)) =
    homCast sum_nil'.symm (sum_singleton' 0).symm (D.id 0)
  rw [dagger_homCast, D.dagger_id]

end Combinators

/-! ### Thick Maps: `n`-Fold Parallel Tensor of a 1-Wire Morphism -/

section ThickMap

/-- Iterated `n`-fold parallel tensor product `f^{\otimes n} : P.Hom n n`. -/
def iterTensor (P : PROP.{u}) (f : P.Hom 1 1) : ∀ (n : ℕ), P.Hom n n
  | 0 => P.id 0
  | n + 1 => P.tensor (iterTensor P f n) f

theorem iterTensor_id (P : PROP.{u}) (n : ℕ) : iterTensor P (P.id 1) n = P.id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [iterTensor]
    rw [ih, P.tensor_id]

theorem iterTensor_comp (P : PROP.{u}) (f g : P.Hom 1 1) (n : ℕ) :
    P.comp (iterTensor P f n) (iterTensor P g n) = iterTensor P (P.comp f g) n := by
  induction n with
  | zero => exact P.id_comp (P.id 0)
  | succ n ih =>
    dsimp only [iterTensor]
    rw [P.tensor_comp, ih]

theorem iterTensor_add (P : PROP.{u}) (f : P.Hom 1 1) (m n : ℕ) :
    iterTensor P f (m + n) = P.tensor (iterTensor P f m) (iterTensor P f n) := by
  induction n with
  | zero =>
    change iterTensor P f m = P.tensor (iterTensor P f m) (P.id 0)
    simpa only [homCast_rfl] using (P.tensor_zero_right (iterTensor P f m)).symm
  | succ n ih =>
    change P.tensor (iterTensor P f (m + n)) f =
      P.tensor (iterTensor P f m) (P.tensor (iterTensor P f n) f)
    rw [ih]
    simpa only [homCast_rfl] using P.tensor_assoc (iterTensor P f m) (iterTensor P f n) f

theorem iterTensor_dagger (D : DaggerPROP.{u}) (f : D.Hom 1 1) (n : ℕ) :
    D.dagger (iterTensor D.toPROP f n) = iterTensor D.toPROP (D.dagger f) n := by
  induction n with
  | zero => exact D.dagger_id 0
  | succ n ih =>
    dsimp only [iterTensor]
    rw [D.dagger_tensor, ih]

/-- Thick-wire map `f^{\otimes n} : ⟨[n]⟩ ⟶ ⟨[n]⟩` in `ScalableObj P`. -/
def thickMap (P : PROP.{u}) (f : P.Hom 1 1) (n : ℕ) :
    (⟨[n]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor P f n)

@[simp]
theorem thickMap_zero (P : PROP.{u}) (f : P.Hom 1 1) :
    thickMap P f 0 = 𝟙 (⟨[0]⟩ : ScalableObj P) := by
  unfold thickMap iterTensor
  exact PermPROP.homCast_id _

theorem thickMap_one (P : PROP.{u}) (f : P.Hom 1 1) :
    thickMap P f 1 = homCast (sum_singleton' 1).symm (sum_singleton' 1).symm f := by
  change homCast (sum_singleton' 1).symm (sum_singleton' 1).symm (P.tensor (P.id 0) f) =
    homCast (sum_singleton' 1).symm (sum_singleton' 1).symm f
  have h : homCast (sum_singleton' 1).symm (sum_singleton' 1).symm
      (homCast (Nat.zero_add 1) (Nat.zero_add 1) (P.tensor (P.id 0) f)) =
      homCast (sum_singleton' 1).symm (sum_singleton' 1).symm (P.tensor (P.id 0) f) :=
    homCast_trans (Nat.zero_add 1) (Nat.zero_add 1)
      (sum_singleton' 1).symm (sum_singleton' 1).symm (P.tensor (P.id 0) f)
  rw [← h, P.tensor_zero_left]

@[simp]
theorem thickMap_id (P : PROP.{u}) (n : ℕ) :
    thickMap P (P.id 1) n = 𝟙 (⟨[n]⟩ : ScalableObj P) := by
  change homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor P (P.id 1) n) =
    P.id ([n] : List ℕ).sum
  rw [iterTensor_id, PermPROP.homCast_id]

@[simp]
theorem thickMap_comp (P : PROP.{u}) (f g : P.Hom 1 1) (n : ℕ) :
    thickMap P f n ≫ thickMap P g n = thickMap P (P.comp f g) n := by
  change P.comp
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor P f n))
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor P g n)) =
    homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor P (P.comp f g) n)
  rw [PermPROP.homCast_comp, iterTensor_comp]

/-- `thickMap` slides across a divider into parallel thick maps. -/
theorem thickMap_divide (P : PROP.{u}) (f : P.Hom 1 1) (m n : ℕ) :
    thickMap P f (m + n) ≫ (divide P m n).hom =
      (divide P m n).hom ≫ (thickMap P f m ⊗ₘ thickMap P f n) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_tensorHom]
  unfold thickMap
  rw [toObjHom_homCast, toObjHom_homCast, toObjHom_homCast, eqToHom_tensorHom_both]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hadd : ((iterTensor P f m : (⟨m⟩ : P.Obj) ⟶ ⟨m⟩) ⊗ₘ
      (iterTensor P f n : (⟨n⟩ : P.Obj) ⟶ ⟨n⟩)) =
      eqToHom (PROP.obj_ext P rfl : ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨m + n⟩) ≫
        (iterTensor P f (m + n) : (⟨m + n⟩ : P.Obj) ⟶ ⟨m + n⟩) ≫
        eqToHom (PROP.obj_ext P rfl : (⟨m + n⟩ : P.Obj) = ⟨m⟩ ⊗ ⟨n⟩) := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (iterTensor_add P f m n).symm
  have hadd' := congrArg (fun k =>
    eqToHom (PROP.obj_ext P (sum_singleton' (m + n)) :
      (⟨([m + n] : List ℕ).sum⟩ : P.Obj) = (⟨m⟩ : P.Obj) ⊗ ⟨n⟩) ≫
    k ≫
    eqToHom (PROP.obj_ext P (sum_pair m n).symm :
      ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨([m, n] : List ℕ).sum⟩)) hadd.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hadd'

/-- `thickMap` slides across a gatherer from parallel thick maps. -/
theorem thickMap_gather (P : PROP.{u}) (f : P.Hom 1 1) (m n : ℕ) :
    (thickMap P f m ⊗ₘ thickMap P f n) ≫ (gather P m n).hom =
      (gather P m n).hom ≫ thickMap P f (m + n) := by
  have h := congrArg (fun k => (gather P m n).hom ≫ k ≫ (gather P m n).hom)
    (thickMap_divide P f m n)
  simpa only [Category.assoc, gather_divide_assoc, divide_gather, Category.comp_id] using h.symm

/-- Dagger of a thick map is the thick map of the dagger. -/
@[simp]
theorem thickMap_dagger (D : DaggerPROP.{u}) (f : D.Hom 1 1) (n : ℕ) :
    (thickMap D.toPROP f n)† = thickMap D.toPROP (D.dagger f) n := by
  change D.dagger (homCast (sum_singleton' n).symm (sum_singleton' n).symm
      (iterTensor D.toPROP f n)) =
    homCast (sum_singleton' n).symm (sum_singleton' n).symm (iterTensor D.toPROP (D.dagger f) n)
  rw [dagger_homCast, iterTensor_dagger]

end ThickMap

/-! ### Thick-Wire Matrix Arrows (`matArrowOf` over `CommSemiring R`, `ℕ` via `CommBialgInPROP`) -/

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

/-- Canonical `PROPFunctor MatNatPROP.toPROP P` induced by any commutative bialgebra
`B : CommBialgInPROP P`, factoring through `matNatToSpan` and `SpanFinSetPROP.elim B`. -/
noncomputable def matElim {P : PROP.{u}} (B : CommBialgInPROP P) :
    PROPFunctor MatNatPROP.toPROP P :=
  matNatToSpan.comp (SpanFinSetPROP.elim B)

/-- Thick-wire matrix arrow associated to an `n × m` natural-number matrix `A`. -/
noncomputable def matArrow {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) :
    (⟨[m]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  matArrowOf (matElim B) A

theorem matArrow_eq_matArrowOf {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) :
    matArrow B A = matArrowOf (matElim B) A :=
  rfl

@[simp]
theorem matArrow_id {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    matArrow B (1 : Matrix (Fin n) (Fin n) ℕ) = 𝟙 (⟨[n]⟩ : ScalableObj P) :=
  matArrowOf_one (matElim B) n

/-- Composition of thick-wire matrix arrows is matrix multiplication. -/
@[simp]
theorem matArrow_comp {P : PROP.{u}} (B : CommBialgInPROP P) {m n k : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) (C : Matrix (Fin k) (Fin n) ℕ) :
    matArrow B A ≫ matArrow B C = matArrow B (C * A) :=
  matArrowOf_mul (matElim B) A C

/-- Block-diagonal matrix arrow decomposes via divider and gatherer. -/
theorem matArrow_block {P : PROP.{u}} (B : CommBialgInPROP P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matArrow B (matNatTensor A C) =
      (divide P m₁ m₂).hom ≫ (matArrow B A ⊗ₘ matArrow B C) ≫ (gather P n₁ n₂).hom :=
  matArrowOf_block (matElim B) A C

/-- Equality between `matNatTensor A C` and Mathlib's reindexed `Matrix.fromBlocks A 0 0 C`. -/
theorem matNatTensor_eq_fromBlocks {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matNatTensor A C =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C) :=
  rfl

/-- Block-diagonal matrix arrow expressed with `Matrix.fromBlocks A 0 0 C`. -/
theorem matArrow_fromBlocks_diag {P : PROP.{u}} (B : CommBialgInPROP P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matArrow B (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C)) =
      (divide P m₁ m₂).hom ≫ (matArrow B A ⊗ₘ matArrow B C) ≫ (gather P n₁ n₂).hom :=
  matArrowOf_fromBlocks_diag (matElim B) A C

/-- Block swap permutation matrix arrow equals divider, braiding, and gatherer. -/
theorem matArrow_braid {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    matArrow B (matNatPermMatrix (finEquivBraid m n)) =
      (divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom :=
  matArrowOf_swap (matElim B) m n

end MatrixArrows

/-! ### Thick-Wire Phased Spiders (via `PhaseFrobInPROP`) -/

section PhasedSpiders

/-- Parallel 1-to-1 phase spider `F.phase (α 0) ⊗ ... ⊗ F.phase (α (n - 1))` on a thick wire
of width `n`. -/
def thickSpider {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) {n : ℕ}
    (α : Fin n → G) : (⟨[n]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  homCast (sum_singleton' n).symm (sum_singleton' n).symm (tensorPhase F n α)

@[simp]
theorem thickSpider_zero {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (n : ℕ) :
    thickSpider F (0 : Fin n → G) = 𝟙 (⟨[n]⟩ : ScalableObj P) := by
  unfold thickSpider
  change homCast (sum_singleton' n).symm (sum_singleton' n).symm (tensorPhase F n (fun _ => 0)) =
    P.id ([n] : List ℕ).sum
  rw [tensorPhase_zero, PermPROP.homCast_id]

/-- Sequential composition of thick-wire phase spiders adds their phase vectors pointwise. -/
@[simp]
theorem thickSpider_comp {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {n : ℕ} (α β : Fin n → G) :
    thickSpider F α ≫ thickSpider F β = thickSpider F (α + β) := by
  change P.comp
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (tensorPhase F n α))
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (tensorPhase F n β)) =
    homCast (sum_singleton' n).symm (sum_singleton' n).symm
      (tensorPhase F n (fun i => α i + β i))
  rw [PermPROP.homCast_comp, tensorPhase_add]

/-- A thick-wire phase spider on concatenated phases slides across a divider. -/
theorem thickSpider_divide {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (α : Fin m → G) (β : Fin n → G) :
    thickSpider F (Fin.addCases α β) ≫ (divide P m n).hom =
      (divide P m n).hom ≫ (thickSpider F α ⊗ₘ thickSpider F β) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_tensorHom]
  unfold thickSpider
  rw [toObjHom_homCast, toObjHom_homCast, toObjHom_homCast, eqToHom_tensorHom_both]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have happ : ((tensorPhase F m α : (⟨m⟩ : P.Obj) ⟶ ⟨m⟩) ⊗ₘ
      (tensorPhase F n β : (⟨n⟩ : P.Obj) ⟶ ⟨n⟩)) =
      eqToHom (PROP.obj_ext P rfl : ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨m + n⟩) ≫
        (tensorPhase F (m + n) (Fin.addCases α β) : (⟨m + n⟩ : P.Obj) ⟶ ⟨m + n⟩) ≫
        eqToHom (PROP.obj_ext P rfl : (⟨m + n⟩ : P.Obj) = ⟨m⟩ ⊗ ⟨n⟩) := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (tensorPhase_append F m n α β).symm
  have happ' := congrArg (fun k =>
    eqToHom (PROP.obj_ext P (sum_singleton' (m + n)) :
      (⟨([m + n] : List ℕ).sum⟩ : P.Obj) = (⟨m⟩ : P.Obj) ⊗ ⟨n⟩) ≫
    k ≫
    eqToHom (PROP.obj_ext P (sum_pair m n).symm :
      ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨([m, n] : List ℕ).sum⟩)) happ.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using happ'

/-- Constant-phase thick spider coincides with `thickMap P (F.phase g) n`. -/
theorem thickSpider_const {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (g : G) (n : ℕ) :
    thickSpider F (fun _ : Fin n => g) = thickMap P (F.phase g) n := by
  unfold thickSpider thickMap
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [tensorPhase, iterTensor]
    rw [ih]

end PhasedSpiders

/-! ### The Scalable Equivalence & Conservative Extension Theorem -/

section Equivalence

variable (P : PROP.{u})

/-- The wire-summing functor `ScalableObj P ⥤ P.Obj` sending `[n₁, ..., n_k] ↦ n₁ + ... + n_k`. -/
def sumFunctor : ScalableObj P ⥤ P.Obj where
  obj X := ⟨X.widths.sum⟩
  map f := toObjHom f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The singleton-wire inclusion functor `P.Obj ⥤ ScalableObj P` sending `n ↦ [n]`. -/
def singleFunctor : P.Obj ⥤ ScalableObj P where
  obj X := ⟨[X.val]⟩
  map {X Y} f := homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f
  map_id X := PermPROP.homCast_id (sum_singleton' X.val).symm
  map_comp {X Y Z} f g :=
    (PermPROP.homCast_comp (sum_singleton' X.val).symm (sum_singleton' Y.val).symm
      (sum_singleton' Z.val).symm f g).symm

@[simp]
theorem sumFunctor_obj (X : ScalableObj P) : (sumFunctor P).obj X = ⟨X.widths.sum⟩ := rfl

@[simp]
theorem sumFunctor_map {X Y : ScalableObj P} (f : X ⟶ Y) :
    (sumFunctor P).map f = toObjHom f := rfl

@[simp]
theorem singleFunctor_obj (X : P.Obj) : (singleFunctor P).obj X = ⟨[X.val]⟩ := rfl

@[simp]
theorem singleFunctor_map {X Y : P.Obj} (f : X ⟶ Y) :
    (singleFunctor P).map f =
      homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f := rfl

instance sumFunctor_full : (sumFunctor P).Full where
  map_surjective f := ⟨f, rfl⟩

instance sumFunctor_faithful : (sumFunctor P).Faithful where
  map_injective h := h

instance singleFunctor_full : (singleFunctor P).Full where
  map_surjective {X Y} f :=
    ⟨homCast (sum_singleton' X.val) (sum_singleton' Y.val) (toPropHom f), by
      change homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm
        (homCast (sum_singleton' X.val) (sum_singleton' Y.val) (toPropHom f)) = f
      rw [homCast_trans, homCast_rfl]⟩

instance singleFunctor_faithful : (singleFunctor P).Faithful where
  map_injective {X Y} {f g} h := by
    have h' := congrArg (homCast (sum_singleton' X.val) (sum_singleton' Y.val)) h
    simpa only [singleFunctor_map, homCast_trans, homCast_rfl] using h'

/-- `sumFunctor P` is a strong monoidal functor with coherence isomorphisms `eqToIso`. -/
instance sumFunctor_monoidal : (sumFunctor P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso (objUnitEq P).symm
      μIso := fun X Y => eqToIso (objAppendEq P X Y).symm
      μIso_hom_natural_left := fun f Y => by
        dsimp only [sumFunctor_obj, sumFunctor_map, eqToIso.hom]
        rw [toObjHom_whiskerRight]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      μIso_hom_natural_right := fun X f => by
        dsimp only [sumFunctor_obj, sumFunctor_map, eqToIso.hom]
        rw [toObjHom_whiskerLeft]
        simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      associativity := fun X Y Z => by
        dsimp only [sumFunctor_obj, sumFunctor_map, associator_eqToIso, PROP.associator_eqToIso,
          eqToIso.hom]
        rw [toObjHom_eqToHom, PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerLeft]
        simp only [eqToHom_trans]
      left_unitality := fun X => by
        dsimp only [sumFunctor_obj, sumFunctor_map, leftUnitor_eqToIso, PROP.leftUnitor_eqToIso,
          eqToIso.hom]
        rw [toObjHom_eqToHom, PROP.eqToHom_whiskerRight]
        simp only [eqToHom_trans]
      right_unitality := fun X => by
        dsimp only [sumFunctor_obj, sumFunctor_map, rightUnitor_eqToIso, PROP.rightUnitor_eqToIso,
          eqToIso.hom]
        rw [toObjHom_eqToHom, PROP.eqToHom_whiskerLeft]
        simp only [eqToHom_trans] }

instance sumFunctor_braided : (sumFunctor P).Braided where
  braided X Y := by
    change eqToHom (objAppendEq P X Y).symm ≫ toObjHom (β_ X Y).hom =
      (β_ (⟨X.widths.sum⟩ : P.Obj) ⟨Y.widths.sum⟩).hom ≫ eqToHom (objAppendEq P Y X).symm
    rw [toObjHom_braid]
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- Typed coherence isomorphism `εIso` for `singleFunctor P`. -/
def singleEpsIso : 𝟙_ (ScalableObj P) ≅ (singleFunctor P).obj (𝟙_ P.Obj) :=
  (emptyWire P).symm

/-- Typed coherence isomorphism `μIso` for `singleFunctor P`. -/
def singleMuIso (X Y : P.Obj) :
    (singleFunctor P).obj X ⊗ (singleFunctor P).obj Y ≅ (singleFunctor P).obj (X ⊗ Y) :=
  gather P X.val Y.val

theorem toObjHom_singleEpsIso :
    toObjHom (singleEpsIso P).hom =
      eqToHom (PROP.obj_ext P (sum_nil'.trans (sum_singleton' 0).symm) :
        (⟨(𝟙_ (ScalableObj P)).widths.sum⟩ : P.Obj) =
          ⟨((singleFunctor P).obj (𝟙_ P.Obj)).widths.sum⟩) :=
  toObjHom_emptyWire_inv P

theorem toObjHom_singleMuIso (X Y : P.Obj) :
    toObjHom (singleMuIso P X Y).hom =
      eqToHom (PROP.obj_ext P ((sum_pair X.val Y.val).trans (sum_singleton' (X.val + Y.val)).symm) :
        (⟨((singleFunctor P).obj X ⊗ (singleFunctor P).obj Y).widths.sum⟩ : P.Obj) =
          ⟨((singleFunctor P).obj (X ⊗ Y)).widths.sum⟩) :=
  toObjHom_gather P X.val Y.val

/-- Object equality identifying the wire sum of `(singleFunctor P).obj X` with `X`. -/
theorem singleObjSumEq (X : P.Obj) :
    (⟨((singleFunctor P).obj X).widths.sum⟩ : P.Obj) = X :=
  PROP.obj_ext P (sum_singleton' X.val)

theorem toObjHom_singleFunctor_map {X Y : P.Obj} (f : X ⟶ Y) :
    toObjHom ((singleFunctor P).map f) =
      eqToHom (singleObjSumEq P X) ≫ f ≫ eqToHom (singleObjSumEq P Y).symm :=
  toObjHom_homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f

/-- `singleFunctor P` is a strong monoidal functor with coherence isomorphisms
`εIso := (emptyWire P).symm` and `μIso X Y := gather P X.val Y.val`. -/
instance singleFunctor_monoidal : (singleFunctor P).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := singleEpsIso P
      μIso := singleMuIso P
      μIso_hom_natural_left := fun f Y => by
        apply toObjHom_injective
        rw [toObjHom_comp, toObjHom_comp, toObjHom_whiskerRight,
          toObjHom_singleMuIso, toObjHom_singleMuIso,
          toObjHom_singleFunctor_map, toObjHom_singleFunctor_map,
          comp_whiskerRight, comp_whiskerRight,
          PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerRight,
          eqToHom_whiskerRight_obj (PROP.obj_ext P (sum_singleton' Y.val) :
            (⟨((singleFunctor P).obj Y).widths.sum⟩ : P.Obj) = Y)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      μIso_hom_natural_right := fun X f => by
        apply toObjHom_injective
        rw [toObjHom_comp, toObjHom_comp, toObjHom_whiskerLeft,
          toObjHom_singleMuIso, toObjHom_singleMuIso,
          toObjHom_singleFunctor_map, toObjHom_singleFunctor_map,
          whiskerLeft_comp, whiskerLeft_comp,
          PROP.eqToHom_whiskerLeft, PROP.eqToHom_whiskerLeft,
          eqToHom_whiskerLeft_obj (PROP.obj_ext P (sum_singleton' X.val) :
            (⟨((singleFunctor P).obj X).widths.sum⟩ : P.Obj) = X)]
        simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
      associativity := fun X Y Z => by
        apply toObjHom_injective
        rw [toObjHom_comp, toObjHom_comp, toObjHom_comp, toObjHom_comp,
          associator_eqToIso, eqToIso.hom, toObjHom_eqToHom,
          toObjHom_whiskerRight, toObjHom_whiskerLeft,
          toObjHom_singleMuIso, toObjHom_singleMuIso, toObjHom_singleMuIso, toObjHom_singleMuIso,
          toObjHom_singleFunctor_map, PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerLeft]
        simp only [PROP.associator_eqToIso, eqToIso.hom, eqToHom_trans]
      left_unitality := fun X => by
        apply toObjHom_injective
        rw [toObjHom_comp, toObjHom_comp, leftUnitor_eqToIso, eqToIso.hom,
          toObjHom_eqToHom, toObjHom_whiskerRight, toObjHom_singleEpsIso,
          toObjHom_singleMuIso, toObjHom_singleFunctor_map, PROP.eqToHom_whiskerRight]
        simp only [PROP.leftUnitor_eqToIso, eqToIso.hom, eqToHom_trans]
      right_unitality := fun X => by
        apply toObjHom_injective
        rw [toObjHom_comp, toObjHom_comp, rightUnitor_eqToIso, eqToIso.hom,
          toObjHom_eqToHom, toObjHom_whiskerLeft, toObjHom_singleEpsIso,
          toObjHom_singleMuIso, toObjHom_singleFunctor_map, PROP.eqToHom_whiskerLeft]
        simp only [PROP.rightUnitor_eqToIso, eqToIso.hom, eqToHom_trans] }

instance singleFunctor_braided : (singleFunctor P).Braided where
  braided X Y := by
    have h := divide_symm P X.val Y.val
    have h' := congrArg (fun k => (gather P X.val Y.val).hom ≫ k) h
    have h'' : (gather P X.val Y.val).hom ≫
          homCast (sum_singleton' (X.val + Y.val)).symm (sum_singleton' (Y.val + X.val)).symm
            (P.braid X.val Y.val) =
        (β_ (⟨[X.val]⟩ : ScalableObj P) ⟨[Y.val]⟩).hom ≫ (gather P Y.val X.val).hom := by
      simpa only [Category.assoc, gather_divide_assoc] using h'.symm
    exact h''

instance sumFunctor_isDagger (D : DaggerPROP.{u}) : IsDaggerFunctor (sumFunctor D.toPROP) where
  map_dagger _ := rfl

instance singleFunctor_isDagger (D : DaggerPROP.{u}) :
    IsDaggerFunctor (singleFunctor D.toPROP) where
  map_dagger {X Y} f := by
    change homCast (sum_singleton' Y.val).symm (sum_singleton' X.val).symm (D.dagger f) =
      D.dagger (homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f)
    rw [dagger_homCast]

/-- Component isomorphism of the unit of `scalableEquiv`. -/
def scalableUnitComp (X : ScalableObj P) :
    X ≅ (singleFunctor P).obj ((sumFunctor P).obj X) where
  hom := homCast rfl (sum_singleton' X.widths.sum).symm (P.id X.widths.sum)
  inv := homCast (sum_singleton' X.widths.sum).symm rfl (P.id X.widths.sum)
  hom_inv_id := by
    change P.comp
        (homCast rfl (sum_singleton' X.widths.sum).symm (P.id X.widths.sum))
        (homCast (sum_singleton' X.widths.sum).symm rfl (P.id X.widths.sum)) =
      P.id X.widths.sum
    rw [PermPROP.homCast_comp, P.id_comp, homCast_rfl]
  inv_hom_id := by
    change P.comp
        (homCast (sum_singleton' X.widths.sum).symm rfl (P.id X.widths.sum))
        (homCast rfl (sum_singleton' X.widths.sum).symm (P.id X.widths.sum)) =
      P.id ([X.widths.sum] : List ℕ).sum
    rw [PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id]

/-- Object equality witnessing the unit of `scalableEquiv` under `sumFunctor P`. -/
theorem scalableUnitEq (X : ScalableObj P) :
    (sumFunctor P).obj X = (sumFunctor P).obj ((singleFunctor P).obj ((sumFunctor P).obj X)) :=
  PROP.obj_ext P (sum_singleton' X.widths.sum).symm

/-- Object equality witnessing the counit of `scalableEquiv`. -/
theorem scalableCounitEq (X : P.Obj) :
    (sumFunctor P).obj ((singleFunctor P).obj X) = X :=
  PROP.obj_ext P (sum_singleton' X.val)

theorem sumFunctor_map_scalableUnitComp (X : ScalableObj P) :
    (sumFunctor P).map (scalableUnitComp P X).hom = eqToHom (scalableUnitEq P X) :=
  toObjHom_homCast_id (X := X) (Y := (singleFunctor P).obj ((sumFunctor P).obj X))
    rfl (sum_singleton' X.widths.sum).symm

theorem sumFunctor_map_singleFunctor_map {X Y : P.Obj} (f : X ⟶ Y) :
    (sumFunctor P).map ((singleFunctor P).map f) =
      eqToHom (scalableCounitEq P X) ≫ f ≫ eqToHom (scalableCounitEq P Y).symm :=
  toObjHom_homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f

/-- The symmetric monoidal equivalence `ScalableObj P ≌ P.Obj`. -/
def scalableEquiv : ScalableObj P ≌ P.Obj where
  functor := sumFunctor P
  inverse := singleFunctor P
  unitIso :=
    NatIso.ofComponents (scalableUnitComp P) (fun {X Y} f => by
      apply (sumFunctor P).map_injective
      dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map]
      rw [Functor.map_comp, Functor.map_comp,
        sumFunctor_map_scalableUnitComp, sumFunctor_map_scalableUnitComp,
        sumFunctor_map_singleFunctor_map]
      simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp])
  counitIso :=
    NatIso.ofComponents
      (fun X => eqToIso (scalableCounitEq P X))
      (fun {X Y} f => by
        dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
          eqToIso.hom]
        rw [sumFunctor_map_singleFunctor_map]
        simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  functor_unitIso_comp X := by
    dsimp only [NatIso.ofComponents_hom_app, eqToIso.hom]
    rw [sumFunctor_map_scalableUnitComp]
    simp only [eqToHom_trans, eqToHom_refl]

/-- In any dagger PROP, `scalableEquiv` upgrades to a `DaggerEquivalence`. -/
def scalableDaggerEquiv (D : DaggerPROP.{u}) :
    DaggerEquivalence (ScalableObj D.toPROP) D.toPROP.Obj where
  toEquivalence := scalableEquiv D.toPROP
  functor_isDagger := sumFunctor_isDagger D
  inverse_isDagger := singleFunctor_isDagger D
  unitIso_isUnitary X := by
    change D.dagger (homCast rfl (sum_singleton' X.widths.sum).symm (D.id X.widths.sum)) =
      homCast (sum_singleton' X.widths.sum).symm rfl (D.id X.widths.sum)
    rw [dagger_homCast, D.dagger_id]
  counitIso_isUnitary X := by
    change (eqToHom (scalableCounitEq D.toPROP X))† = eqToHom (scalableCounitEq D.toPROP X).symm
    exact DaggerCategory.dagger_eqToHom _

/-- **Scalable Conservative Extension Theorem**: two morphisms in `P.Obj` are equal if and only if
their images under `singleFunctor P` in `ScalableObj P` are equal. -/
theorem scalable_conservative {X Y : P.Obj} (f g : X ⟶ Y) :
    (singleFunctor P).map f = (singleFunctor P).map g ↔ f = g :=
  ⟨fun h => (singleFunctor P).map_injective h, fun h => congrArg (singleFunctor P).map h⟩

/-- Conservative extension stated directly on raw `P.Hom m n` morphisms. -/
theorem scalable_conservative_hom {m n : ℕ} (f g : P.Hom m n) :
    (singleFunctor P).map (f : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩) =
      (singleFunctor P).map (g : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩) ↔ f = g :=
  scalable_conservative P f g

/-- Faithfulness of `sumFunctor P`: two morphisms in `ScalableObj P` are equal if and only if
their wire-summed images in `P.Obj` are equal. -/
theorem sumFunctor_map_eq_iff {X Y : ScalableObj P} (f g : X ⟶ Y) :
    (sumFunctor P).map f = (sumFunctor P).map g ↔ f = g :=
  ⟨fun h => (sumFunctor P).map_injective h, fun h => congrArg (sumFunctor P).map h⟩

end Equivalence

end Scalable

end CoherenceTheorems
