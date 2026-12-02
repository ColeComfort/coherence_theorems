/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import CoherenceTheorems.Basic.CompactClosed
public import CoherenceTheorems.Coherence.TracedSMC

/-!
# The Joyal–Street–Verity `Int C` Construction

Given any traced symmetric monoidal category `C`, constructs its free compact closed
completion `IntObj C` (Joyal–Street–Verity 1996):

* Objects: pairs `(pos, neg) : C × C` (written `(X⁺, X⁻)`).
* Morphisms `(X⁺, X⁻) ⟶ (Y⁺, Y⁻)`: morphisms `X⁺ ⊗ Y⁻ ⟶ Y⁺ ⊗ X⁻` in `C`.
* Composition: feedback via `TracedSymmetricCategory.trace`.
* Tensor product: `(X⁺ ⊗ Y⁺, Y⁻ ⊗ X⁻)` with unit `(𝟙_ C, 𝟙_ C)` (the standard JSV convention,
  for which left whiskering, coevaluation, and evaluation require zero braidings!).
* Symmetry & Right rigidity: dual `(X⁺, X⁻)ᘁ := (X⁻, X⁺)`, making `IntObj C` compact closed.
* Dagger lift: if `C` is a `DaggerTracedSymmetricCategory`, then `IntObj C` is a
  `DaggerCompactClosedCategory` with `f† := f†` (the underlying dagger in `C`).
* Full and faithful symmetric monoidal embedding `IntObj.embed : C ⥤ IntObj C`
  sending `X ↦ (X, 𝟙_ C)`.
-/

@[expose] public section

universe v u

namespace CoherenceTheorems

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing TracedSymmetricCategory

/-! ### Pure Symmetric Monoidal Wiring Helpers -/

section Helpers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Swap the second and third factors of a left-associated triple tensor:
`(A ⊗ B) ⊗ C' ≅ (A ⊗ C') ⊗ B`. -/
def swap23 (A B C' : C) : (A ⊗ B) ⊗ C' ≅ (A ⊗ C') ⊗ B where
  hom := (α_ A B C').hom ≫ A ◁ (β_ B C').hom ≫ (α_ A C' B).inv
  inv := (α_ A C' B).hom ≫ A ◁ (β_ C' B).hom ≫ (α_ A B C').inv
  hom_inv_id := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]
  inv_hom_id := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc,
      SymmetricCategory.symmetry, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id]

@[simp]
theorem swap23_inv (A B C' : C) : (swap23 A B C').inv = (swap23 A C' B).hom := rfl

@[reassoc (attr := simp)]
theorem swap23_hom_hom (A B C' : C) : (swap23 A B C').hom ≫ (swap23 A C' B).hom = 𝟙 _ :=
  (swap23 A B C').hom_inv_id

/-- Naturality of `swap23` in its first argument. -/
@[reassoc]
theorem swap23_natural_fst {A A' : C} (f : A ⟶ A') (B C' : C) :
    (f ▷ B) ▷ C' ≫ (swap23 A' B C').hom = (swap23 A B C').hom ≫ (f ▷ C') ▷ B := by
  unfold swap23
  simp only [Category.assoc]
  rw [associator_naturality_left_assoc]
  slice_lhs 2 3 => rw [← whisker_exchange]
  rw [← associator_inv_naturality_left]
  simp only [Category.assoc]

/-- Naturality of `swap23` in its second argument. -/
@[reassoc]
theorem swap23_natural_snd (A : C) {B B' : C} (g : B ⟶ B') (C' : C) :
    (A ◁ g) ▷ C' ≫ (swap23 A B' C').hom = (swap23 A B C').hom ≫ (A ⊗ C') ◁ g := by
  unfold swap23
  simp only [Category.assoc]
  rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_left,
    whiskerLeft_comp_assoc, associator_inv_naturality_right]

/-- Naturality of `swap23` in its third argument. -/
@[reassoc]
theorem swap23_natural_thd (A B : C) {C₁ C₂ : C} (h : C₁ ⟶ C₂) :
    (A ⊗ B) ◁ h ≫ (swap23 A B C₂).hom = (swap23 A B C₁).hom ≫ (A ◁ h) ▷ B := by
  unfold swap23
  simp only [Category.assoc]
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, braiding_naturality_right,
    whiskerLeft_comp_assoc, associator_inv_naturality_middle]

/-- Yang–Baxter equation for `swap23`: `s₁ s₂ s₁ = s₂ s₁ s₂` on `((A ⊗ B) ⊗ C') ⊗ D`. -/
theorem swap23_yang_baxter (A B C' D : C) :
    (swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫ (swap23 A C' D).hom ▷ B =
      (swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' ≫ (swap23 (A ⊗ D) B C').hom := by
  unfold swap23
  have hyb : (β_ B C').hom ▷ D ≫ (α_ C' B D).hom ≫ C' ◁ (β_ B D).hom ≫ (α_ C' D B).inv ≫
      (β_ C' D).hom ▷ B ≫ (α_ D C' B).hom =
      (α_ B C' D).hom ≫ B ◁ (β_ C' D).hom ≫ (α_ B D C').inv ≫ (β_ B D).hom ▷ C' ≫
        (α_ D B C').hom ≫ D ◁ (β_ B C').hom := by
    calc
      (β_ B C').hom ▷ D ≫ (α_ C' B D).hom ≫ C' ◁ (β_ B D).hom ≫ (α_ C' D B).inv ≫
          (β_ C' D).hom ▷ B ≫ (α_ D C' B).hom
        = ((β_ B C').hom ▷ D ≫ (α_ C' B D).hom ≫ C' ◁ (β_ B D).hom) ≫
            (α_ C' D B).inv ≫ (β_ C' D).hom ▷ B ≫ (α_ D C' B).hom := by simp only [Category.assoc]
      _ = ((α_ B C' D).hom ≫ (β_ B (C' ⊗ D)).hom ≫ (α_ C' D B).hom) ≫
            (α_ C' D B).inv ≫ (β_ C' D).hom ▷ B ≫ (α_ D C' B).hom := by rw [← hexagon_forward]
      _ = (α_ B C' D).hom ≫ ((β_ B (C' ⊗ D)).hom ≫ (β_ C' D).hom ▷ B) ≫ (α_ D C' B).hom := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ B C' D).hom ≫ B ◁ (β_ C' D).hom ≫
            ((β_ B (D ⊗ C')).hom ≫ (α_ D C' B).hom) := by
          rw [← braiding_naturality_right]; simp only [Category.assoc]
      _ = (α_ B C' D).hom ≫ B ◁ (β_ C' D).hom ≫ (α_ B D C').inv ≫
            ((α_ B D C').hom ≫ (β_ B (D ⊗ C')).hom ≫ (α_ D C' B).hom) := by
          simp only [Iso.inv_hom_id_assoc]
      _ = (α_ B C' D).hom ≫ B ◁ (β_ C' D).hom ≫ (α_ B D C').inv ≫
            (β_ B D).hom ▷ C' ≫ (α_ D B C').hom ≫ D ◁ (β_ B C').hom := by
          rw [hexagon_forward]
  calc
    ((α_ A B C').hom ≫ A ◁ (β_ B C').hom ≫ (α_ A C' B).inv) ▷ D ≫
        ((α_ (A ⊗ C') B D).hom ≫ (A ⊗ C') ◁ (β_ B D).hom ≫ (α_ (A ⊗ C') D B).inv) ≫
        ((α_ A C' D).hom ≫ A ◁ (β_ C' D).hom ≫ (α_ A D C').inv) ▷ B
      = (𝟙 _ ⊗≫ A ◁ ((β_ B C').hom ▷ D ≫ (α_ C' B D).hom ≫ C' ◁ (β_ B D).hom ≫
          (α_ C' D B).inv ≫ (β_ C' D).hom ▷ B ≫ (α_ D C' B).hom) ⊗≫ 𝟙 _) := by
        monoidal
    _ = (𝟙 _ ⊗≫ A ◁ ((α_ B C' D).hom ≫ B ◁ (β_ C' D).hom ≫ (α_ B D C').inv ≫
          (β_ B D).hom ▷ C' ≫ (α_ D B C').hom ≫ D ◁ (β_ B C').hom) ⊗≫ 𝟙 _) := by
        rw [hyb]
    _ = _ := by monoidal

/-- Corollary of `swap23_yang_baxter`: `s₁ s₂ s₁ s₂ = s₂ s₁`. -/
theorem swap23_yb_4 (A B C' D : C) :
    (swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫
      (swap23 A C' D).hom ▷ B ≫ (swap23 (A ⊗ D) C' B).hom =
      (swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' := by
  calc
    (swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫
        (swap23 A C' D).hom ▷ B ≫ (swap23 (A ⊗ D) C' B).hom
      = ((swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫ (swap23 A C' D).hom ▷ B) ≫
          (swap23 (A ⊗ D) C' B).hom := by simp only [Category.assoc]
    _ = ((swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' ≫ (swap23 (A ⊗ D) B C').hom) ≫
          (swap23 (A ⊗ D) C' B).hom := by rw [swap23_yang_baxter]
    _ = _ := by simp only [Category.assoc, swap23_hom_hom, Category.comp_id]

/-- Corollary of `swap23_yang_baxter`: `s₂ s₁ s₂ s₁ s₂ = s₁`. -/
theorem swap23_yb_5 (A B C' D : C) :
    (swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' ≫
      (swap23 (A ⊗ D) B C').hom ≫ (swap23 A D C').hom ▷ B ≫
      (swap23 (A ⊗ C') D B).hom = (swap23 A B C').hom ▷ D := by
  calc
    (swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' ≫
        (swap23 (A ⊗ D) B C').hom ≫ (swap23 A D C').hom ▷ B ≫ (swap23 (A ⊗ C') D B).hom
      = ((swap23 (A ⊗ B) C' D).hom ≫ (swap23 A B D).hom ▷ C' ≫ (swap23 (A ⊗ D) B C').hom) ≫
          (swap23 A D C').hom ▷ B ≫ (swap23 (A ⊗ C') D B).hom := by simp only [Category.assoc]
    _ = ((swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫ (swap23 A C' D).hom ▷ B) ≫
          (swap23 A D C').hom ▷ B ≫ (swap23 (A ⊗ C') D B).hom := by rw [← swap23_yang_baxter]
    _ = (swap23 A B C').hom ▷ D ≫ (swap23 (A ⊗ C') B D).hom ≫
          (((swap23 A C' D).hom ≫ (swap23 A D C').hom) ▷ B) ≫ (swap23 (A ⊗ C') D B).hom := by
        simp only [Category.assoc, comp_whiskerRight]
    _ = (swap23 A B C').hom ▷ D := by
        rw [swap23_hom_hom, id_whiskerRight, Category.id_comp, swap23_hom_hom, Category.comp_id]

/-- Helper: `swap23 (A ⊗ B) C' D` pulls `A ◁` outside `swap23 B C' D`. -/
theorem swap23_left_tensor (A B C' D : C) :
    (swap23 (A ⊗ B) C' D).hom =
      (α_ A B C').hom ▷ D ≫ (α_ A (B ⊗ C') D).hom ≫ A ◁ (swap23 B C' D).hom ≫
        (α_ A (B ⊗ D) C').inv ≫ (α_ A B D).inv ▷ C' := by
  unfold swap23
  monoidal

/-- Move an inner factor `U` rightward past `C'`: `(A ⊗ (B ⊗ U)) ⊗ C' ≅ ((A ⊗ B) ⊗ C') ⊗ U`. -/
def pullR (A B C' U : C) : (A ⊗ (B ⊗ U)) ⊗ C' ≅ ((A ⊗ B) ⊗ C') ⊗ U :=
  (whiskerRightIso (α_ A B U).symm C').trans (swap23 (A ⊗ B) U C')

/-- Pack two trailing factors `U, V` to the far right without swapping them:
`(A ⊗ (B ⊗ U)) ⊗ (C' ⊗ V) ≅ (((A ⊗ B) ⊗ C') ⊗ U) ⊗ V`. -/
def pack (A B C' U V : C) : (A ⊗ (B ⊗ U)) ⊗ (C' ⊗ V) ≅ (((A ⊗ B) ⊗ C') ⊗ U) ⊗ V :=
  (α_ (A ⊗ (B ⊗ U)) C' V).symm.trans (whiskerRightIso (pullR A B C' U) V)

theorem assoc_pack_hom (A B C' U V : C) :
    (α_ (A ⊗ (B ⊗ U)) C' V).hom ≫ (pack A B C' U V).hom = (pullR A B C' U).hom ▷ V := by
  simp [pack]

theorem pack_inv_assoc (A B C' U V : C) :
    (pack A B C' U V).inv ≫ (α_ (A ⊗ (B ⊗ U)) C' V).inv = (pullR A B C' U).inv ▷ V := by
  simp [pack]

/-- Core 4-wire braiding lemma: conjugating `β_ (B ⊗ U) (C' ⊗ V)` by moving `U` past `C'` and
`V` past `B` decomposes cleanly into `(β_ B C') ⊗ₘ (β_ U V)`. -/
theorem braid_pair_decomp (B C' U V : C) :
    (B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
      (α_ (B ⊗ U) C' V).hom ≫ (β_ (B ⊗ U) (C' ⊗ V)).hom ≫
      (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U =
      (α_ B C' U).inv ▷ V ≫ ((β_ B C').hom ▷ U) ▷ V ≫ (α_ (C' ⊗ B) U V).hom ≫
        (C' ⊗ B) ◁ (β_ U V).hom ≫ (α_ (C' ⊗ B) V U).inv ≫ (α_ C' B V).hom ▷ U := by
  have hhexR : (β_ (B ⊗ U) (C' ⊗ V)).hom =
      (α_ B U (C' ⊗ V)).hom ≫ B ◁ (β_ U (C' ⊗ V)).hom ≫ (α_ B (C' ⊗ V) U).inv ≫
        (β_ B (C' ⊗ V)).hom ▷ U ≫ (α_ (C' ⊗ V) B U).hom := by
    calc
      (β_ (B ⊗ U) (C' ⊗ V)).hom
        = (α_ B U (C' ⊗ V)).hom ≫
            ((α_ B U (C' ⊗ V)).inv ≫ (β_ (B ⊗ U) (C' ⊗ V)).hom ≫ (α_ (C' ⊗ V) B U).inv) ≫
            (α_ (C' ⊗ V) B U).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have hhexF1 : (β_ U (C' ⊗ V)).hom =
      (α_ U C' V).inv ≫ (β_ U C').hom ▷ V ≫ (α_ C' U V).hom ≫
        C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv := by
    calc
      (β_ U (C' ⊗ V)).hom
        = (α_ U C' V).inv ≫ ((α_ U C' V).hom ≫ (β_ U (C' ⊗ V)).hom ≫ (α_ C' V U).hom) ≫
            (α_ C' V U).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hhexF2 : (β_ B (C' ⊗ V)).hom =
      (α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom ≫
        C' ◁ (β_ B V).hom ≫ (α_ C' V B).inv := by
    calc
      (β_ B (C' ⊗ V)).hom
        = (α_ B C' V).inv ≫ ((α_ B C' V).hom ≫ (β_ B (C' ⊗ V)).hom ≫ (α_ C' V B).hom) ≫
            (α_ C' V B).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  rw [hhexR, hhexF1, hhexF2]
  have hstep1 :
      (B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
        (α_ (B ⊗ U) C' V).hom ≫ (α_ B U (C' ⊗ V)).hom ≫
        B ◁ ((α_ U C' V).inv ≫ (β_ U C').hom ▷ V ≫ (α_ C' U V).hom ≫
          C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv) =
      (α_ B C' U).inv ▷ V ≫ (α_ (B ⊗ C') U V).hom ≫
        (B ⊗ C') ◁ (β_ U V).hom ≫ (α_ B C' (V ⊗ U)).hom ≫ B ◁ (α_ C' V U).inv := by
    calc
      (B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
          (α_ (B ⊗ U) C' V).hom ≫ (α_ B U (C' ⊗ V)).hom ≫
          B ◁ ((α_ U C' V).inv ≫ (β_ U C').hom ▷ V ≫ (α_ C' U V).hom ≫
            C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv)
        = (𝟙 _ ⊗≫ B ◁ (((β_ C' U).hom ≫ (β_ U C').hom) ▷ V ≫ (α_ C' U V).hom ≫
            C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv) ⊗≫ 𝟙 _) := by monoidal
      _ = (𝟙 _ ⊗≫ B ◁ ((α_ C' U V).hom ≫ C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv) ⊗≫ 𝟙 _) := by
          rw [SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
      _ = _ := by monoidal
  have hstep2 :
      ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom ≫
        C' ◁ (β_ B V).hom ≫ (α_ C' V B).inv) ▷ U ≫ (α_ (C' ⊗ V) B U).hom ≫
        (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U =
      ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom) ▷ U := by
    calc
      ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom ≫
          C' ◁ (β_ B V).hom ≫ (α_ C' V B).inv) ▷ U ≫ (α_ (C' ⊗ V) B U).hom ≫
          (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U
        = ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom) ▷ U ≫
            (C' ◁ ((β_ B V).hom ≫ (β_ V B).hom)) ▷ U := by monoidal
      _ = _ := by rw [SymmetricCategory.symmetry, whiskerLeft_id, id_whiskerRight, Category.comp_id]
  calc
    (B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
        (α_ (B ⊗ U) C' V).hom ≫
        ((α_ B U (C' ⊗ V)).hom ≫
          B ◁ ((α_ U C' V).inv ≫ (β_ U C').hom ▷ V ≫ (α_ C' U V).hom ≫
            C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv) ≫
          (α_ B (C' ⊗ V) U).inv ≫
          ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom ≫
            C' ◁ (β_ B V).hom ≫ (α_ C' V B).inv) ▷ U ≫
          (α_ (C' ⊗ V) B U).hom) ≫
        (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U
      = ((B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
          (α_ (B ⊗ U) C' V).hom ≫ (α_ B U (C' ⊗ V)).hom ≫
          B ◁ ((α_ U C' V).inv ≫ (β_ U C').hom ▷ V ≫ (α_ C' U V).hom ≫
            C' ◁ (β_ U V).hom ≫ (α_ C' V U).inv)) ≫
        (α_ B (C' ⊗ V) U).inv ≫
        (((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom ≫
            C' ◁ (β_ B V).hom ≫ (α_ C' V B).inv) ▷ U ≫ (α_ (C' ⊗ V) B U).hom ≫
          (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U) := by
        simp only [Category.assoc]
    _ = ((α_ B C' U).inv ▷ V ≫ (α_ (B ⊗ C') U V).hom ≫
          (B ⊗ C') ◁ (β_ U V).hom ≫ (α_ B C' (V ⊗ U)).hom ≫ B ◁ (α_ C' V U).inv) ≫
        (α_ B (C' ⊗ V) U).inv ≫
        ((α_ B C' V).inv ≫ (β_ B C').hom ▷ V ≫ (α_ C' B V).hom) ▷ U := by
        rw [hstep1, hstep2]
    _ = (α_ B C' U).inv ▷ V ≫ (α_ (B ⊗ C') U V).hom ≫
          ((B ⊗ C') ◁ (β_ U V).hom ≫ (β_ B C').hom ▷ (V ⊗ U)) ≫
          (α_ (C' ⊗ B) V U).inv ≫ (α_ C' B V).hom ▷ U := by monoidal
    _ = (α_ B C' U).inv ▷ V ≫ (α_ (B ⊗ C') U V).hom ≫
          ((β_ B C').hom ▷ (U ⊗ V) ≫ (C' ⊗ B) ◁ (β_ U V).hom) ≫
          (α_ (C' ⊗ B) V U).inv ≫ (α_ C' B V).hom ▷ U := by
        rw [whisker_exchange]
    _ = _ := by monoidal

/-- Conjugating `swap23 A (B ⊗ U) (C' ⊗ V)` by `pack` decomposes into
`swap23 A B C'` on the left and `swap23 _ U V` on the right. -/
theorem pack_swap23 (A B C' U V : C) :
    (pack A B C' U V).inv ≫ (swap23 A (B ⊗ U) (C' ⊗ V)).hom ≫ (pack A C' B V U).hom =
      ((swap23 A B C').hom ▷ U) ▷ V ≫ (swap23 ((A ⊗ C') ⊗ B) U V).hom := by
  unfold pack pullR swap23
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, whiskerRightIso_inv,
    whiskerRightIso_hom, Category.assoc]
  calc
    ((α_ (A ⊗ B) C' U).hom ≫ (A ⊗ B) ◁ (β_ C' U).hom ≫ (α_ (A ⊗ B) U C').inv ≫
        (α_ A B U).hom ▷ C') ▷ V ≫
      (α_ (A ⊗ (B ⊗ U)) C' V).hom ≫
      (α_ A (B ⊗ U) (C' ⊗ V)).hom ≫ A ◁ (β_ (B ⊗ U) (C' ⊗ V)).hom ≫
      (α_ A (C' ⊗ V) (B ⊗ U)).inv ≫
      (α_ (A ⊗ (C' ⊗ V)) B U).inv ≫
      ((α_ A C' V).inv ▷ B ≫ (α_ (A ⊗ C') V B).hom ≫ (A ⊗ C') ◁ (β_ V B).hom ≫
        (α_ (A ⊗ C') B V).inv) ▷ U
      = (𝟙 _ ⊗≫ A ◁ ((B ◁ (β_ C' U).hom) ▷ V ≫ (α_ B U C').inv ▷ V ≫
          (α_ (B ⊗ U) C' V).hom ≫ (β_ (B ⊗ U) (C' ⊗ V)).hom ≫
          (α_ (C' ⊗ V) B U).inv ≫ (α_ C' V B).hom ▷ U ≫ (C' ◁ (β_ V B).hom) ▷ U) ⊗≫ 𝟙 _) := by
        monoidal
    _ = (𝟙 _ ⊗≫ A ◁ ((α_ B C' U).inv ▷ V ≫ ((β_ B C').hom ▷ U) ▷ V ≫ (α_ (C' ⊗ B) U V).hom ≫
          (C' ⊗ B) ◁ (β_ U V).hom ≫ (α_ (C' ⊗ B) V U).inv ≫ (α_ C' B V).hom ▷ U) ⊗≫ 𝟙 _) := by
        rw [braid_pair_decomp]
    _ = _ := by monoidal

/-- Tracing `swap23 A U U` along `U` gives `𝟙 (A ⊗ U)` (yanking + superposing). -/
theorem trace_swap23 [TracedSymmetricCategory C] (A U : C) :
    trace (U := U) (swap23 A U U).hom = 𝟙 (A ⊗ U) := by
  unfold swap23
  rw [← trace_superposing, trace_yanking, whiskerLeft_id]

/-- Unitarity of `swap23` in a dagger symmetric monoidal category. -/
theorem dagger_swap23 [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C]
    (A B C' : C) :
    (swap23 A B C').hom† = (swap23 A C' B).hom := by
  unfold swap23
  simp [← SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc]

end Helpers

/-! ### Objects and Category Structure of `Int C` -/

/-- Objects of the Joyal–Street–Verity `Int C` construction: pairs `(pos, neg)` in `C`. -/
@[ext]
structure IntObj (C : Type u) where
  pos : C
  neg : C

namespace IntObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [TracedSymmetricCategory C]

/-- Morphisms in `Int C`: `(X⁺, X⁻) ⟶ (Y⁺, Y⁻)` is `X⁺ ⊗ Y⁻ ⟶ Y⁺ ⊗ X⁻` in `C`. -/
abbrev Hom (X Y : IntObj C) : Type v :=
  X.pos ⊗ Y.neg ⟶ Y.pos ⊗ X.neg

/-- Composition in `Int C` via feedback trace along `Y.neg`. -/
def comp {X Y Z : IntObj C} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  trace (U := Y.neg)
    ((swap23 X.pos Z.neg Y.neg).hom ≫ f ▷ Z.neg ≫ (swap23 Y.pos X.neg Z.neg).hom ≫
      g ▷ X.neg ≫ (swap23 Z.pos Y.neg X.neg).hom)

theorem id_comp {X Y : IntObj C} (g : Hom X Y) :
    comp (𝟙 (X.pos ⊗ X.neg)) g = g := by
  unfold comp
  rw [id_whiskerRight, Category.id_comp, swap23_hom_hom_assoc]
  rw [trace_tightening_left, trace_swap23, Category.comp_id]

theorem comp_id {X Y : IntObj C} (f : Hom X Y) :
    comp f (𝟙 (Y.pos ⊗ Y.neg)) = f := by
  unfold comp
  rw [id_whiskerRight, Category.id_comp, swap23_hom_hom, Category.comp_id]
  rw [trace_tightening_right, trace_swap23, Category.id_comp]

/-- Helper expressing `trace_superposing_right` cleanly via `swap23`. -/
theorem trace_whiskerRight {A B W U : C} (f : A ⊗ U ⟶ B ⊗ U) :
    trace f ▷ W = trace (U := U) ((swap23 A W U).hom ≫ f ▷ W ≫ (swap23 B U W).hom) := by
  simpa only [swap23, Category.assoc] using trace_superposing_right f

/-- Helper: rewriting iterated trace `trace U (trace V F)` into a single trace along `U ⊗ V`. -/
theorem trace_trace_eq {A B U V : C} (F : (A ⊗ U) ⊗ V ⟶ (B ⊗ U) ⊗ V) :
    trace (U := U) (trace (U := V) F) =
      trace (U := U ⊗ V) ((α_ A U V).inv ≫ F ≫ (α_ B U V).hom) := by
  rw [trace_vanishing_tensor]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Associativity of composition in `Int C` via vanishing II, superposing, sliding, and
Yang–Baxter for `swap23`. -/
theorem assoc {X Y Z W : IntObj C} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W) :
    comp (comp f g) h = comp f (comp g h) := by
  have hL : comp (comp f g) h =
      trace (U := Z.neg ⊗ Y.neg)
        ((α_ (X.pos ⊗ W.neg) Z.neg Y.neg).inv ≫
          ((swap23 X.pos W.neg Z.neg).hom ▷ Y.neg ≫ (swap23 (X.pos ⊗ Z.neg) W.neg Y.neg).hom ≫
            (swap23 X.pos Z.neg Y.neg).hom ▷ W.neg) ≫
          (f ▷ Z.neg) ▷ W.neg ≫
          (swap23 Y.pos X.neg Z.neg).hom ▷ W.neg ≫
          (g ▷ X.neg) ▷ W.neg ≫
          ((swap23 Z.pos Y.neg X.neg).hom ▷ W.neg ≫ (swap23 (Z.pos ⊗ X.neg) Y.neg W.neg).hom ≫
            (swap23 Z.pos X.neg W.neg).hom ▷ Y.neg) ≫
          (h ▷ X.neg) ▷ Y.neg ≫
          (swap23 W.pos Z.neg X.neg).hom ▷ Y.neg ≫
          (α_ (W.pos ⊗ X.neg) Z.neg Y.neg).hom) := by
    unfold comp
    rw [trace_whiskerRight]
    simp only [comp_whiskerRight, Category.assoc]
    rw [← trace_tightening_right, ← trace_tightening_left]
    rw [trace_trace_eq]
    simp only [comp_whiskerRight, Category.assoc]
  have hR : comp f (comp g h) =
      trace (U := Z.neg ⊗ Y.neg)
        ((X.pos ⊗ W.neg) ◁ (β_ Z.neg Y.neg).hom ≫
          (α_ (X.pos ⊗ W.neg) Y.neg Z.neg).inv ≫
          (swap23 X.pos W.neg Y.neg).hom ▷ Z.neg ≫
          (f ▷ W.neg) ▷ Z.neg ≫
          ((swap23 Y.pos X.neg W.neg).hom ▷ Z.neg ≫ (swap23 (Y.pos ⊗ W.neg) X.neg Z.neg).hom ≫
            (swap23 Y.pos W.neg Z.neg).hom ▷ X.neg) ≫
          (g ▷ W.neg) ▷ X.neg ≫
          (swap23 Z.pos Y.neg W.neg).hom ▷ X.neg ≫
          (h ▷ Y.neg) ▷ X.neg ≫
          ((swap23 W.pos Z.neg Y.neg).hom ▷ X.neg ≫ (swap23 (W.pos ⊗ Y.neg) Z.neg X.neg).hom ≫
            (swap23 W.pos Y.neg X.neg).hom ▷ Z.neg) ≫
          (α_ (W.pos ⊗ X.neg) Y.neg Z.neg).hom ≫
          (W.pos ⊗ X.neg) ◁ (β_ Y.neg Z.neg).hom) := by
    have hR0 : comp f (comp g h) =
        trace (U := Y.neg ⊗ Z.neg)
          ((α_ (X.pos ⊗ W.neg) Y.neg Z.neg).inv ≫
            (swap23 X.pos W.neg Y.neg).hom ▷ Z.neg ≫
            (f ▷ W.neg) ▷ Z.neg ≫
            ((swap23 Y.pos X.neg W.neg).hom ▷ Z.neg ≫ (swap23 (Y.pos ⊗ W.neg) X.neg Z.neg).hom ≫
              (swap23 Y.pos W.neg Z.neg).hom ▷ X.neg) ≫
            (g ▷ W.neg) ▷ X.neg ≫
            (swap23 Z.pos Y.neg W.neg).hom ▷ X.neg ≫
            (h ▷ Y.neg) ▷ X.neg ≫
            ((swap23 W.pos Z.neg Y.neg).hom ▷ X.neg ≫ (swap23 (W.pos ⊗ Y.neg) Z.neg X.neg).hom ≫
              (swap23 W.pos Y.neg X.neg).hom ▷ Z.neg) ≫
            (α_ (W.pos ⊗ X.neg) Y.neg Z.neg).hom) := by
      unfold comp
      rw [trace_whiskerRight]
      simp only [comp_whiskerRight, Category.assoc]
      rw [← trace_tightening_right, ← trace_tightening_left, ← trace_tightening_left,
        ← trace_tightening_left]
      rw [trace_trace_eq]
      simp only [Category.assoc]
    rw [hR0, ← trace_conj_iso (β_ Z.neg Y.neg)]
    simp only [SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc]
  rw [hL, hR]
  congr 1
  have hLeftEdge : (X.pos ⊗ W.neg) ◁ (β_ Z.neg Y.neg).hom ≫
      (α_ (X.pos ⊗ W.neg) Y.neg Z.neg).inv =
      (α_ (X.pos ⊗ W.neg) Z.neg Y.neg).inv ≫ (swap23 (X.pos ⊗ W.neg) Z.neg Y.neg).hom := by
    simp [swap23, Category.assoc]
  have hRightEdge : (α_ (W.pos ⊗ X.neg) Y.neg Z.neg).hom ≫
      (W.pos ⊗ X.neg) ◁ (β_ Y.neg Z.neg).hom =
      (swap23 (W.pos ⊗ X.neg) Y.neg Z.neg).hom ≫ (α_ (W.pos ⊗ X.neg) Z.neg Y.neg).hom := by
    simp [swap23, Category.assoc]
  slice_rhs 1 2 => rw [hLeftEdge]
  slice_rhs 14 15 => rw [hRightEdge]
  simp only [Category.assoc]
  congr 1
  have hMid :
      ((swap23 X.pos W.neg Z.neg).hom ▷ Y.neg ≫ (swap23 (X.pos ⊗ Z.neg) W.neg Y.neg).hom ≫
        (swap23 X.pos Z.neg Y.neg).hom ▷ W.neg) ≫
      (f ▷ Z.neg) ▷ W.neg ≫
      (swap23 Y.pos X.neg Z.neg).hom ▷ W.neg ≫
      (g ▷ X.neg) ▷ W.neg ≫
      ((swap23 Z.pos Y.neg X.neg).hom ▷ W.neg ≫ (swap23 (Z.pos ⊗ X.neg) Y.neg W.neg).hom ≫
        (swap23 Z.pos X.neg W.neg).hom ▷ Y.neg) ≫
      (h ▷ X.neg) ▷ Y.neg ≫
      (swap23 W.pos Z.neg X.neg).hom ▷ Y.neg =
      (swap23 (X.pos ⊗ W.neg) Z.neg Y.neg).hom ≫
      (swap23 X.pos W.neg Y.neg).hom ▷ Z.neg ≫
      (f ▷ W.neg) ▷ Z.neg ≫
      ((swap23 Y.pos X.neg W.neg).hom ▷ Z.neg ≫ (swap23 (Y.pos ⊗ W.neg) X.neg Z.neg).hom ≫
        (swap23 Y.pos W.neg Z.neg).hom ▷ X.neg) ≫
      (g ▷ W.neg) ▷ X.neg ≫
      (swap23 Z.pos Y.neg W.neg).hom ▷ X.neg ≫
      (h ▷ Y.neg) ▷ X.neg ≫
      ((swap23 W.pos Z.neg Y.neg).hom ▷ X.neg ≫ (swap23 (W.pos ⊗ Y.neg) Z.neg X.neg).hom ≫
        (swap23 W.pos Y.neg X.neg).hom ▷ Z.neg) ≫
      (swap23 (W.pos ⊗ X.neg) Y.neg Z.neg).hom := by
    have hf : (f ▷ Z.neg) ▷ W.neg =
        (swap23 (X.pos ⊗ Y.neg) Z.neg W.neg).hom ≫ (f ▷ W.neg) ▷ Z.neg ≫
          (swap23 (Y.pos ⊗ X.neg) W.neg Z.neg).hom := by
      rw [← swap23_natural_fst_assoc, swap23_hom_hom, Category.comp_id]
    have hg : (g ▷ X.neg) ▷ W.neg =
        (swap23 (Y.pos ⊗ Z.neg) X.neg W.neg).hom ≫ (g ▷ W.neg) ▷ X.neg ≫
          (swap23 (Z.pos ⊗ Y.neg) W.neg X.neg).hom := by
      rw [← swap23_natural_fst_assoc, swap23_hom_hom, Category.comp_id]
    have hh : (h ▷ X.neg) ▷ Y.neg =
        (swap23 (Z.pos ⊗ W.neg) X.neg Y.neg).hom ≫ (h ▷ Y.neg) ▷ X.neg ≫
          (swap23 (W.pos ⊗ Z.neg) Y.neg X.neg).hom := by
      rw [← swap23_natural_fst_assoc, swap23_hom_hom, Category.comp_id]
    rw [hf, hg, hh]
    simp only [Category.assoc]
    slice_lhs 1 4 => rw [swap23_yb_4]
    slice_lhs 4 6 => rw [← swap23_yang_baxter]
    slice_lhs 8 12 => rw [swap23_yb_5]
    slice_lhs 10 11 => rw [← swap23_yb_4]
  simpa only [Category.assoc] using congrArg (· ≫ (α_ (W.pos ⊗ X.neg) Z.neg Y.neg).hom) hMid

instance : Category.{v} (IntObj C) where
  Hom := IntObj.Hom
  id X := 𝟙 (X.pos ⊗ X.neg)
  comp f g := IntObj.comp f g
  id_comp f := IntObj.id_comp f
  comp_id f := IntObj.comp_id f
  assoc f g h := IntObj.assoc f g h

/-- View a morphism in `IntObj C` explicitly as a morphism in `C`. -/
abbrev toC {X Y : IntObj C} (f : X ⟶ Y) : X.pos ⊗ Y.neg ⟶ Y.pos ⊗ X.neg := f

/-! ### Split Morphisms (`u ⊗ₘ v`) and Trace-Free Composition Laws -/

/-- A split morphism `splitHom u v : X ⟶ Y` in `IntObj C` acts covariantly by `u : X⁺ ⟶ Y⁺`
and contravariantly by `v : Y⁻ ⟶ X⁻`. -/
def splitHom {X Y : IntObj C} (u : X.pos ⟶ Y.pos) (v : Y.neg ⟶ X.neg) : X ⟶ Y :=
  u ⊗ₘ v

theorem splitHom_id (X : IntObj C) : splitHom (𝟙 X.pos) (𝟙 X.neg) = 𝟙 X :=
  id_tensorHom_id X.pos X.neg

/-- Pre-composing with `splitHom u v` eliminates the trace completely. -/
theorem splitHom_comp {X Y Z : IntObj C} (u : X.pos ⟶ Y.pos) (v : Y.neg ⟶ X.neg) (g : Y ⟶ Z) :
    splitHom u v ≫ g = (u ▷ Z.neg) ≫ toC g ≫ (Z.pos ◁ v) := by
  let g' : Y.pos ⊗ Z.neg ⟶ Z.pos ⊗ Y.neg := g
  change IntObj.comp (u ⊗ₘ v) g' = (u ▷ Z.neg) ≫ g' ≫ (Z.pos ◁ v)
  unfold IntObj.comp
  rw [tensorHom_def, comp_whiskerRight]
  calc
    trace (U := Y.neg)
        ((swap23 X.pos Z.neg Y.neg).hom ≫ ((u ▷ Y.neg) ▷ Z.neg ≫ (Y.pos ◁ v) ▷ Z.neg) ≫
          (swap23 Y.pos X.neg Z.neg).hom ≫ g' ▷ X.neg ≫ (swap23 Z.pos Y.neg X.neg).hom)
      = trace (U := Y.neg)
          (((u ▷ Z.neg) ▷ Y.neg ≫ (swap23 Y.pos Z.neg Y.neg).hom) ≫
            (Y.pos ◁ v) ▷ Z.neg ≫ (swap23 Y.pos X.neg Z.neg).hom ≫
            g' ▷ X.neg ≫ (swap23 Z.pos Y.neg X.neg).hom) := by
        congr 1
        simp only [Category.assoc]
        slice_lhs 1 2 => rw [← swap23_natural_fst]
        simp only [Category.assoc]
    _ = (u ▷ Z.neg) ≫ trace (U := Y.neg)
          ((swap23 Y.pos Z.neg Y.neg).hom ≫
            ((swap23 Y.pos Y.neg Z.neg).hom ≫ (Y.pos ⊗ Z.neg) ◁ v) ≫
            g' ▷ X.neg ≫ (swap23 Z.pos Y.neg X.neg).hom) := by
        simp only [Category.assoc]
        rw [trace_tightening_left]
        congr 2
        rw [swap23_natural_snd_assoc]
    _ = (u ▷ Z.neg) ≫ trace (U := Y.neg)
          ((g' ▷ Y.neg ≫ (Z.pos ⊗ Y.neg) ◁ v) ≫ (swap23 Z.pos Y.neg X.neg).hom) := by
        simp only [swap23_hom_hom_assoc, ← whisker_exchange_assoc, Category.assoc]
    _ = (u ▷ Z.neg) ≫ trace (U := Y.neg)
          (g' ▷ Y.neg ≫ (swap23 Z.pos Y.neg Y.neg).hom ≫ (Z.pos ◁ v) ▷ Y.neg) := by
        rw [Category.assoc, swap23_natural_thd]
    _ = (u ▷ Z.neg) ≫ g' ≫ (Z.pos ◁ v) := by
        rw [← Category.assoc (g' ▷ Y.neg), trace_tightening_right, trace_tightening_left,
          trace_swap23, Category.comp_id]

/-- Post-composing with `splitHom u v` eliminates the trace completely. -/
theorem comp_splitHom {X Y Z : IntObj C} (f : X ⟶ Y) (u : Y.pos ⟶ Z.pos) (v : Z.neg ⟶ Y.neg) :
    f ≫ splitHom u v = (X.pos ◁ v) ≫ toC f ≫ (u ▷ X.neg) := by
  let f' : X.pos ⊗ Y.neg ⟶ Y.pos ⊗ X.neg := f
  change IntObj.comp f' (u ⊗ₘ v) = (X.pos ◁ v) ≫ f' ≫ (u ▷ X.neg)
  unfold IntObj.comp
  rw [tensorHom_def', comp_whiskerRight]
  calc
    trace (U := Y.neg)
        ((swap23 X.pos Z.neg Y.neg).hom ≫ f' ▷ Z.neg ≫ (swap23 Y.pos X.neg Z.neg).hom ≫
          ((Y.pos ◁ v) ▷ X.neg ≫ (u ▷ Y.neg) ▷ X.neg) ≫ (swap23 Z.pos Y.neg X.neg).hom)
      = trace (U := Y.neg)
          ((swap23 X.pos Z.neg Y.neg).hom ≫ f' ▷ Z.neg ≫
            ((Y.pos ⊗ X.neg) ◁ v ≫ (swap23 Y.pos X.neg Y.neg).hom) ≫
            (swap23 Y.pos Y.neg X.neg).hom ≫ (u ▷ X.neg) ▷ Y.neg) := by
        congr 1
        simp only [Category.assoc]
        slice_lhs 3 4 => rw [← swap23_natural_thd]
        slice_lhs 5 6 => rw [swap23_natural_fst]
    _ = trace (U := Y.neg)
          (((swap23 X.pos Z.neg Y.neg).hom ≫ (X.pos ⊗ Y.neg) ◁ v) ≫
            f' ▷ Y.neg ≫ (u ▷ X.neg) ▷ Y.neg) := by
        congr 1
        simp only [swap23_hom_hom_assoc, Category.assoc]
        slice_lhs 2 3 => rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = trace (U := Y.neg)
          ((X.pos ◁ v) ▷ Y.neg ≫ (swap23 X.pos Y.neg Y.neg).hom ≫
            (f' ≫ u ▷ X.neg) ▷ Y.neg) := by
        rw [← swap23_natural_snd, comp_whiskerRight]
        simp only [Category.assoc]
    _ = (X.pos ◁ v) ≫ f' ≫ (u ▷ X.neg) := by
        rw [trace_tightening_left, trace_tightening_right, trace_swap23, Category.id_comp]

theorem splitHom_comp_splitHom {X Y Z : IntObj C}
    (u₁ : X.pos ⟶ Y.pos) (v₁ : Y.neg ⟶ X.neg)
    (u₂ : Y.pos ⟶ Z.pos) (v₂ : Z.neg ⟶ Y.neg) :
    splitHom u₁ v₁ ≫ splitHom u₂ v₂ = splitHom (u₁ ≫ u₂) (v₂ ≫ v₁) := by
  rw [splitHom_comp]
  unfold splitHom
  rw [tensorHom_def, tensorHom_def, comp_whiskerRight, whiskerLeft_comp]
  simp only [Category.assoc]

/-- Build an isomorphism in `IntObj C` from isomorphisms on `pos` and `neg`. -/
def splitIso {X Y : IntObj C} (u : X.pos ≅ Y.pos) (v : Y.neg ≅ X.neg) : X ≅ Y where
  hom := splitHom u.hom v.hom
  inv := splitHom u.inv v.inv
  hom_inv_id := by rw [splitHom_comp_splitHom, u.hom_inv_id, v.inv_hom_id, splitHom_id]
  inv_hom_id := by rw [splitHom_comp_splitHom, u.inv_hom_id, v.hom_inv_id, splitHom_id]

/-! ### Monoidal and Symmetric Structure (JSV Convention `(X⁺ ⊗ Y⁺, Y⁻ ⊗ X⁻)`) -/

/-- Tensor product of objects in `IntObj C`: `(X⁺ ⊗ Y⁺, Y⁻ ⊗ X⁻)`. -/
abbrev tensorObj (X Y : IntObj C) : IntObj C :=
  ⟨X.pos ⊗ Y.pos, Y.neg ⊗ X.neg⟩

/-- Tensor unit in `IntObj C`: `(𝟙_ C, 𝟙_ C)`. -/
abbrev tensorUnit : IntObj C :=
  ⟨𝟙_ C, 𝟙_ C⟩

/-- Left whiskering in `IntObj C` — completely braiding-free under `(X⁺ ⊗ Y⁺, Y⁻ ⊗ X⁻)`! -/
def whiskerLeft (X : IntObj C) {Y Z : IntObj C} (f : Y ⟶ Z) :
    tensorObj X Y ⟶ tensorObj X Z :=
  ((α_ X.pos Y.pos (Z.neg ⊗ X.neg)).hom ≫
    X.pos ◁ ((α_ Y.pos Z.neg X.neg).inv ≫ (toC f) ▷ X.neg ≫ (α_ Z.pos Y.neg X.neg).hom) ≫
    (α_ X.pos Z.pos (Y.neg ⊗ X.neg)).inv :
      (X.pos ⊗ Y.pos) ⊗ (Z.neg ⊗ X.neg) ⟶ (X.pos ⊗ Z.pos) ⊗ (Y.neg ⊗ X.neg))

/-- Braiding isomorphism `X ⊗ Y ≅ Y ⊗ X` in `IntObj C`. -/
def braidIso (X Y : IntObj C) : tensorObj X Y ≅ tensorObj Y X :=
  splitIso (β_ X.pos Y.pos) (β_ X.neg Y.neg)

theorem braidIso_hom_hom (X Y : IntObj C) :
    (braidIso X Y).hom ≫ (braidIso Y X).hom = 𝟙 (tensorObj X Y) := by
  unfold braidIso splitIso
  rw [splitHom_comp_splitHom, SymmetricCategory.symmetry, SymmetricCategory.symmetry, splitHom_id]

/-- Right whiskering in `IntObj C` defined via symmetry conjugation of `whiskerLeft`. -/
def whiskerRight {X Y : IntObj C} (f : X ⟶ Y) (W : IntObj C) :
    tensorObj X W ⟶ tensorObj Y W :=
  (braidIso X W).hom ≫ whiskerLeft W f ≫ (braidIso W Y).hom

/-- Explicit closed form of `whiskerRight f W` in `C` (zero trace, via `splitHom`). -/
theorem whiskerRight_eq {X Y : IntObj C} (f : X ⟶ Y) (W : IntObj C) :
    toC (whiskerRight f W) =
      ((β_ X.pos W.pos).hom ▷ (W.neg ⊗ Y.neg)) ≫
        ((W.pos ⊗ X.pos) ◁ (β_ W.neg Y.neg).hom) ≫
        toC (whiskerLeft W f) ≫
        ((W.pos ⊗ Y.pos) ◁ (β_ X.neg W.neg).hom) ≫
        ((β_ W.pos Y.pos).hom ▷ (W.neg ⊗ X.neg)) := by
  unfold whiskerRight braidIso splitIso
  rw [splitHom_comp, comp_splitHom]
  dsimp only [toC]
  simp only [Category.assoc]
  slice_lhs 4 5 => rw [← whisker_exchange]

theorem whiskerLeft_id (X Y : IntObj C) : whiskerLeft X (𝟙 Y) = 𝟙 (tensorObj X Y) := by
  change (α_ X.pos Y.pos (Y.neg ⊗ X.neg)).hom ≫
      X.pos ◁ ((α_ Y.pos Y.neg X.neg).inv ≫ 𝟙 (Y.pos ⊗ Y.neg) ▷ X.neg ≫
        (α_ Y.pos Y.neg X.neg).hom) ≫
      (α_ X.pos Y.pos (Y.neg ⊗ X.neg)).inv = 𝟙 ((X.pos ⊗ Y.pos) ⊗ (Y.neg ⊗ X.neg))
  monoidal

theorem id_whiskerRight (X W : IntObj C) : whiskerRight (𝟙 X) W = 𝟙 (tensorObj X W) := by
  unfold whiskerRight
  rw [whiskerLeft_id, Category.id_comp, braidIso_hom_hom]

theorem whiskerLeft_splitHom (X : IntObj C) {Y Z : IntObj C}
    (u : Y.pos ⟶ Z.pos) (v : Z.neg ⟶ Y.neg) :
    whiskerLeft X (splitHom u v) = splitHom (X.pos ◁ u) (v ▷ X.neg) := by
  change (α_ X.pos Y.pos (Z.neg ⊗ X.neg)).hom ≫
      X.pos ◁ ((α_ Y.pos Z.neg X.neg).inv ≫ (u ⊗ₘ v) ▷ X.neg ≫ (α_ Z.pos Y.neg X.neg).hom) ≫
      (α_ X.pos Z.pos (Y.neg ⊗ X.neg)).inv =
    (X.pos ◁ u) ⊗ₘ (v ▷ X.neg)
  simp only [tensorHom_def]
  monoidal

theorem whiskerRight_splitHom {X Y : IntObj C} (u : X.pos ⟶ Y.pos) (v : Y.neg ⟶ X.neg)
    (W : IntObj C) :
    whiskerRight (splitHom u v) W = splitHom (u ▷ W.pos) (W.neg ◁ v) := by
  unfold whiskerRight braidIso splitIso
  dsimp only
  rw [whiskerLeft_splitHom, splitHom_comp_splitHom, splitHom_comp_splitHom]
  congr 1
  · rw [braiding_naturality_right, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  · rw [Category.assoc, braiding_naturality_left, ← Category.assoc, SymmetricCategory.symmetry,
      Category.id_comp]

/-- Conjugating `whiskerLeft X f ▷ (W ⊗ U)` by `pack` strips away the trailing `X.neg, U` wires. -/
private theorem pack_whiskerLeft (X : IntObj C) {Y Z : IntObj C} (f : Y ⟶ Z) (W U : C) :
    (pack (X.pos ⊗ Y.pos) Z.neg W X.neg U).inv ≫
      (toC (whiskerLeft X f)) ▷ (W ⊗ U) ≫
      (pack (X.pos ⊗ Z.pos) Y.neg W X.neg U).hom =
    ((((α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv) ▷ W) ▷
      X.neg) ▷ U := by
  have h1 :
      (α_ (X.pos ⊗ Y.pos) Z.neg X.neg).hom ≫
        toC (whiskerLeft X f) ≫
        (α_ (X.pos ⊗ Z.pos) Y.neg X.neg).inv =
      ((α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv) ▷ X.neg := by
    unfold whiskerLeft
    monoidal
  have hpull :
      (pullR (X.pos ⊗ Y.pos) Z.neg W X.neg).inv ≫
        (toC (whiskerLeft X f)) ▷ W ≫
        (pullR (X.pos ⊗ Z.pos) Y.neg W X.neg).hom =
      (((α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv) ▷ W) ▷
        X.neg := by
    unfold pullR
    simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
      Iso.symm_inv, Iso.symm_hom, Category.assoc]
    have h1w :
        (α_ (X.pos ⊗ Y.pos) Z.neg X.neg).hom ▷ W ≫
          (toC (whiskerLeft X f)) ▷ W ≫
          (α_ (X.pos ⊗ Z.pos) Y.neg X.neg).inv ▷ W =
        (((α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv) ▷ X.neg) ▷
          W := by
      rw [← comp_whiskerRight, ← comp_whiskerRight, h1]
    slice_lhs 2 4 => rw [h1w]
    rw [swap23_inv, swap23_natural_fst, swap23_hom_hom_assoc]
  unfold pack
  simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
    Iso.symm_inv, Iso.symm_hom, Category.assoc]
  rw [← associator_naturality_left_assoc]
  have hmid :
      (pullR (X.pos ⊗ Y.pos) Z.neg W X.neg).inv ▷ U ≫
        ((toC (whiskerLeft X f)) ▷ W) ▷ U ≫
        (α_ ((X.pos ⊗ Z.pos) ⊗ (Y.neg ⊗ X.neg)) W U).hom ≫
        (α_ ((X.pos ⊗ Z.pos) ⊗ (Y.neg ⊗ X.neg)) W U).inv ≫
        (pullR (X.pos ⊗ Z.pos) Y.neg W X.neg).hom ▷ U =
      ((((α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv) ▷ W) ▷
        X.neg) ▷ U := by
    simp only [Iso.hom_inv_id_assoc, ← comp_whiskerRight, hpull]
  simpa only [comp_whiskerRight, Category.assoc] using hmid

/-- Left whiskering commutes with composition in `IntObj C`. -/
theorem whiskerLeft_comp (X : IntObj C) {Y Z W : IntObj C} (f : Y ⟶ Z) (g : Z ⟶ W) :
    whiskerLeft X (f ≫ g) = whiskerLeft X f ≫ whiskerLeft X g := by
  symm
  change IntObj.comp (whiskerLeft X f) (whiskerLeft X g) = whiskerLeft X (IntObj.comp f g)
  unfold IntObj.comp
  rw [trace_vanishing_tensor]
  conv_rhs => unfold whiskerLeft
  rw [trace_whiskerRight]
  rw [← trace_tightening_right, ← trace_tightening_left]
  rw [trace_superposing]
  rw [← trace_tightening_right, ← trace_tightening_left]
  congr 1
  let fX : (X.pos ⊗ Y.pos) ⊗ Z.neg ⟶ (X.pos ⊗ Z.pos) ⊗ Y.neg :=
    (α_ X.pos Y.pos Z.neg).hom ≫ X.pos ◁ (toC f) ≫ (α_ X.pos Z.pos Y.neg).inv
  let gX : (X.pos ⊗ Z.pos) ⊗ W.neg ⟶ (X.pos ⊗ W.pos) ⊗ Z.neg :=
    (α_ X.pos Z.pos W.neg).hom ≫ X.pos ◁ (toC g) ≫ (α_ X.pos W.pos Z.neg).inv
  have hBody :
      (α_ ((X.pos ⊗ Y.pos) ⊗ (W.neg ⊗ X.neg)) Z.neg X.neg).hom ≫
        (swap23 (X.pos ⊗ Y.pos) (W.neg ⊗ X.neg) (Z.neg ⊗ X.neg)).hom ≫
        (toC (whiskerLeft X f)) ▷ (W.neg ⊗ X.neg) ≫
        (swap23 (X.pos ⊗ Z.pos) (Y.neg ⊗ X.neg) (W.neg ⊗ X.neg)).hom ≫
        (toC (whiskerLeft X g)) ▷ (Y.neg ⊗ X.neg) ≫
        (swap23 (X.pos ⊗ W.pos) (Z.neg ⊗ X.neg) (Y.neg ⊗ X.neg)).hom ≫
        (α_ ((X.pos ⊗ W.pos) ⊗ (Y.neg ⊗ X.neg)) Z.neg X.neg).inv =
      (pullR (X.pos ⊗ Y.pos) W.neg Z.neg X.neg).hom ▷ X.neg ≫
        (((swap23 (X.pos ⊗ Y.pos) W.neg Z.neg).hom ≫
          fX ▷ W.neg ≫
          (swap23 (X.pos ⊗ Z.pos) Y.neg W.neg).hom ≫
          gX ▷ Y.neg ≫
          (swap23 (X.pos ⊗ W.pos) Z.neg Y.neg).hom) ▷ X.neg) ▷ X.neg ≫
        (swap23 (((X.pos ⊗ W.pos) ⊗ Y.neg) ⊗ Z.neg) X.neg X.neg).hom ≫
        (pullR (X.pos ⊗ W.pos) Y.neg Z.neg X.neg).inv ▷ X.neg := by
    have h1 := pack_swap23 (X.pos ⊗ Y.pos) W.neg Z.neg X.neg X.neg
    have h2 := pack_whiskerLeft X f W.neg X.neg
    have h3 := pack_swap23 (X.pos ⊗ Z.pos) Y.neg W.neg X.neg X.neg
    have h4 := pack_whiskerLeft X g Y.neg X.neg
    have h5 := pack_swap23 (X.pos ⊗ W.pos) Z.neg Y.neg X.neg X.neg
    have h1' :
        (α_ ((X.pos ⊗ Y.pos) ⊗ (W.neg ⊗ X.neg)) Z.neg X.neg).hom ≫
          (swap23 (X.pos ⊗ Y.pos) (W.neg ⊗ X.neg) (Z.neg ⊗ X.neg)).hom =
        (pullR (X.pos ⊗ Y.pos) W.neg Z.neg X.neg).hom ▷ X.neg ≫
          ((swap23 (X.pos ⊗ Y.pos) W.neg Z.neg).hom ▷ X.neg) ▷ X.neg ≫
          (swap23 (((X.pos ⊗ Y.pos) ⊗ Z.neg) ⊗ W.neg) X.neg X.neg).hom ≫
          (pack (X.pos ⊗ Y.pos) Z.neg W.neg X.neg X.neg).inv := by
      rw [← assoc_pack_hom]
      have := congrArg (fun k => (pack (X.pos ⊗ Y.pos) W.neg Z.neg X.neg X.neg).hom ≫ k ≫
        (pack (X.pos ⊗ Y.pos) Z.neg W.neg X.neg X.neg).inv) h1
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using
        congrArg ((α_ ((X.pos ⊗ Y.pos) ⊗ (W.neg ⊗ X.neg)) Z.neg X.neg).hom ≫ ·) this
    have h3' :
        (pack (X.pos ⊗ Z.pos) Y.neg W.neg X.neg X.neg).inv ≫
          (swap23 (X.pos ⊗ Z.pos) (Y.neg ⊗ X.neg) (W.neg ⊗ X.neg)).hom =
        ((swap23 (X.pos ⊗ Z.pos) Y.neg W.neg).hom ▷ X.neg) ▷ X.neg ≫
          (swap23 (((X.pos ⊗ Z.pos) ⊗ W.neg) ⊗ Y.neg) X.neg X.neg).hom ≫
          (pack (X.pos ⊗ Z.pos) W.neg Y.neg X.neg X.neg).inv := by
      have := congrArg (· ≫ (pack (X.pos ⊗ Z.pos) W.neg Y.neg X.neg X.neg).inv) h3
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    have h5' :
        (pack (X.pos ⊗ W.pos) Z.neg Y.neg X.neg X.neg).inv ≫
          (swap23 (X.pos ⊗ W.pos) (Z.neg ⊗ X.neg) (Y.neg ⊗ X.neg)).hom ≫
          (α_ ((X.pos ⊗ W.pos) ⊗ (Y.neg ⊗ X.neg)) Z.neg X.neg).inv =
        ((swap23 (X.pos ⊗ W.pos) Z.neg Y.neg).hom ▷ X.neg) ▷ X.neg ≫
          (swap23 (((X.pos ⊗ W.pos) ⊗ Y.neg) ⊗ Z.neg) X.neg X.neg).hom ≫
          (pullR (X.pos ⊗ W.pos) Y.neg Z.neg X.neg).inv ▷ X.neg := by
      rw [← pack_inv_assoc]
      have := congrArg (· ≫ (pack (X.pos ⊗ W.pos) Y.neg Z.neg X.neg X.neg).inv ≫
        (α_ ((X.pos ⊗ W.pos) ⊗ (Y.neg ⊗ X.neg)) Z.neg X.neg).inv) h5
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
    slice_lhs 1 2 => rw [h1']
    simp only [Category.assoc]
    have h2' :
        (pack (X.pos ⊗ Y.pos) Z.neg W.neg X.neg X.neg).inv ≫
          (toC (whiskerLeft X f)) ▷ (W.neg ⊗ X.neg) =
        ((fX ▷ W.neg) ▷ X.neg) ▷ X.neg ≫
          (pack (X.pos ⊗ Z.pos) Y.neg W.neg X.neg X.neg).inv := by
      have := congrArg (· ≫ (pack (X.pos ⊗ Z.pos) Y.neg W.neg X.neg X.neg).inv) h2
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    have h4' :
        (pack (X.pos ⊗ Z.pos) W.neg Y.neg X.neg X.neg).inv ≫
          (toC (whiskerLeft X g)) ▷ (Y.neg ⊗ X.neg) =
        ((gX ▷ Y.neg) ▷ X.neg) ▷ X.neg ≫
          (pack (X.pos ⊗ W.pos) Z.neg Y.neg X.neg X.neg).inv := by
      have := congrArg (· ≫ (pack (X.pos ⊗ W.pos) Z.neg Y.neg X.neg X.neg).inv) h4
      simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
    slice_lhs 4 5 => rw [h2']
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [h3']
    simp only [Category.assoc]
    slice_lhs 7 8 => rw [h4']
    simp only [Category.assoc]
    slice_lhs 8 10 => rw [h5']
    slice_lhs 3 4 => rw [← swap23_natural_fst]
    slice_lhs 4 5 => rw [← swap23_natural_fst]
    slice_lhs 5 6 => rw [swap23_hom_hom]
    simp only [Category.id_comp, comp_whiskerRight, Category.assoc]
  conv_lhs => arg 1; simp only [Category.assoc]
  rw [hBody, trace_tightening_left, trace_tightening_left, trace_tightening_right,
    trace_swap23, Category.id_comp]
  have hInner :
      (swap23 (X.pos ⊗ Y.pos) W.neg Z.neg).hom ≫
        fX ▷ W.neg ≫
        (swap23 (X.pos ⊗ Z.pos) Y.neg W.neg).hom ≫
        gX ▷ Y.neg ≫
        (swap23 (X.pos ⊗ W.pos) Z.neg Y.neg).hom =
      (α_ X.pos Y.pos W.neg).hom ▷ Z.neg ≫ (α_ X.pos (Y.pos ⊗ W.neg) Z.neg).hom ≫
        X.pos ◁ ((swap23 Y.pos W.neg Z.neg).hom ≫ (toC f) ▷ W.neg ≫ (swap23 Z.pos Y.neg W.neg).hom ≫
          (toC g) ▷ Y.neg ≫ (swap23 W.pos Z.neg Y.neg).hom) ≫
        (α_ X.pos (W.pos ⊗ Y.neg) Z.neg).inv ≫ (α_ X.pos W.pos Y.neg).inv ▷ Z.neg := by
    rw [swap23_left_tensor X.pos Y.pos W.neg Z.neg,
      swap23_left_tensor X.pos Z.pos Y.neg W.neg,
      swap23_left_tensor X.pos W.pos Z.neg Y.neg]
    dsimp only [fX, gX]
    monoidal
  rw [hInner]
  set M : (Y.pos ⊗ W.neg) ⊗ Z.neg ⟶ (W.pos ⊗ Y.neg) ⊗ Z.neg :=
    (swap23 Y.pos W.neg Z.neg).hom ≫ (toC f) ▷ W.neg ≫ (swap23 Z.pos Y.neg W.neg).hom ≫
      (toC g) ▷ Y.neg ≫ (swap23 W.pos Z.neg Y.neg).hom
  change (pullR (X.pos ⊗ Y.pos) W.neg Z.neg X.neg).hom ≫
      ((α_ X.pos Y.pos W.neg).hom ▷ Z.neg ≫ (α_ X.pos (Y.pos ⊗ W.neg) Z.neg).hom ≫
        X.pos ◁ M ≫ (α_ X.pos (W.pos ⊗ Y.neg) Z.neg).inv ≫
        (α_ X.pos W.pos Y.neg).inv ▷ Z.neg) ▷ X.neg ≫
      (pullR (X.pos ⊗ W.pos) Y.neg Z.neg X.neg).inv =
    (α_ X.pos Y.pos (W.neg ⊗ X.neg)).hom ▷ Z.neg ≫
      ((α_ X.pos (Y.pos ⊗ (W.neg ⊗ X.neg)) Z.neg).hom ≫
        X.pos ◁ ((α_ Y.pos W.neg X.neg).inv ▷ Z.neg ≫
          ((swap23 (Y.pos ⊗ W.neg) X.neg Z.neg).hom ≫ M ▷ X.neg ≫
            (swap23 (W.pos ⊗ Y.neg) Z.neg X.neg).hom) ≫
          (α_ W.pos Y.neg X.neg).hom ▷ Z.neg) ≫
        (α_ X.pos (W.pos ⊗ (Y.neg ⊗ X.neg)) Z.neg).inv) ≫
      (α_ X.pos W.pos (Y.neg ⊗ X.neg)).inv ▷ Z.neg
  unfold pullR swap23
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Category.assoc]
  monoidal

/-- Right whiskering commutes with composition in `IntObj C`. -/
theorem comp_whiskerRight {X Y Z : IntObj C} (f : X ⟶ Y) (g : Y ⟶ Z) (W : IntObj C) :
    whiskerRight (f ≫ g) W = whiskerRight f W ≫ whiskerRight g W := by
  unfold whiskerRight
  rw [whiskerLeft_comp]
  simp only [Category.assoc]
  slice_rhs 3 4 => rw [braidIso_hom_hom]
  simp only [Category.id_comp]

/-! ### Grouping Isomorphism and `whisker_exchange` -/

/-- Group outer and inner factors of a 4-fold tensor:
`(A ⊗ B) ⊗ (C' ⊗ D) ≅ (A ⊗ D) ⊗ (B ⊗ C')`. -/
def grp (A B C' D : C) : (A ⊗ B) ⊗ (C' ⊗ D) ≅ (A ⊗ D) ⊗ (B ⊗ C') :=
  (α_ A B (C' ⊗ D)).trans <|
    (whiskerLeftIso A ((α_ B C' D).symm.trans (β_ (B ⊗ C') D))).trans
      (α_ A D (B ⊗ C')).symm

/-- `whiskerLeft X f` conjugated by `grp` is simply `(X⁺ ⊗ X⁻) ◁ f`. -/
private theorem whiskerLeft_eq_grp (X : IntObj C) {Y Z : IntObj C} (f : Y ⟶ Z) :
    toC (whiskerLeft X f) =
      (grp X.pos Y.pos Z.neg X.neg).hom ≫ (X.pos ⊗ X.neg) ◁ (toC f) ≫
        (grp X.pos Z.pos Y.neg X.neg).inv := by
  unfold whiskerLeft grp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Category.assoc]
  have hbr : (β_ (Y.pos ⊗ Z.neg) X.neg).hom ≫ X.neg ◁ (toC f) ≫
      (β_ (Z.pos ⊗ Y.neg) X.neg).inv = (toC f) ▷ X.neg := by
    rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  calc
    (α_ X.pos Y.pos (Z.neg ⊗ X.neg)).hom ≫
        X.pos ◁ ((α_ Y.pos Z.neg X.neg).inv ≫ (toC f) ▷ X.neg ≫ (α_ Z.pos Y.neg X.neg).hom) ≫
        (α_ X.pos Z.pos (Y.neg ⊗ X.neg)).inv
      = (α_ X.pos Y.pos (Z.neg ⊗ X.neg)).hom ≫
          X.pos ◁ ((α_ Y.pos Z.neg X.neg).inv ≫
            ((β_ (Y.pos ⊗ Z.neg) X.neg).hom ≫ X.neg ◁ (toC f) ≫ (β_ (Z.pos ⊗ Y.neg) X.neg).inv) ≫
            (α_ Z.pos Y.neg X.neg).hom) ≫
          (α_ X.pos Z.pos (Y.neg ⊗ X.neg)).inv := by rw [hbr]
    _ = _ := by monoidal

omit [TracedSymmetricCategory C] in
/-- Conjugating `β_ A B ⊗ₘ β_ C' D` by `grp` produces `β_ (A ⊗ D) (B ⊗ C')`. -/
private theorem grp_braid (A B C' D : C) :
    (grp A B C' D).inv ≫ ((β_ A B).hom ▷ (C' ⊗ D) ≫ (B ⊗ A) ◁ (β_ C' D).hom) ≫
      (grp B A D C').hom = (β_ (A ⊗ D) (B ⊗ C')).hom := by
  have h1 : (β_ (A ⊗ D) (B ⊗ C')).hom =
      (α_ A D (B ⊗ C')).hom ≫ A ◁ (β_ D (B ⊗ C')).hom ≫ (α_ A (B ⊗ C') D).inv ≫
        (β_ A (B ⊗ C')).hom ▷ D ≫ (α_ (B ⊗ C') A D).hom := by
    calc
      (β_ (A ⊗ D) (B ⊗ C')).hom
        = (α_ A D (B ⊗ C')).hom ≫
            ((α_ A D (B ⊗ C')).inv ≫ (β_ (A ⊗ D) (B ⊗ C')).hom ≫ (α_ (B ⊗ C') A D).inv) ≫
            (α_ (B ⊗ C') A D).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have h2 : (β_ A (B ⊗ C')).hom =
      (α_ A B C').inv ≫ (β_ A B).hom ▷ C' ≫ (α_ B A C').hom ≫
        B ◁ (β_ A C').hom ≫ (α_ B C' A).inv := by
    calc
      (β_ A (B ⊗ C')).hom
        = (α_ A B C').inv ≫ ((α_ A B C').hom ≫ (β_ A (B ⊗ C')).hom ≫ (α_ B C' A).hom) ≫
            (α_ B C' A).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have h3 : (β_ (A ⊗ D) C').hom =
      (α_ A D C').hom ≫ A ◁ (β_ D C').hom ≫ (α_ A C' D).inv ≫
        (β_ A C').hom ▷ D ≫ (α_ C' A D).hom := by
    calc
      (β_ (A ⊗ D) C').hom
        = (α_ A D C').hom ≫ ((α_ A D C').inv ≫ (β_ (A ⊗ D) C').hom ≫ (α_ C' A D).inv) ≫
            (α_ C' A D).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  unfold grp
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h1, h2, ← SymmetricCategory.braiding_swap_eq_inv_braiding]
  have hright :
      ((β_ A B).hom ▷ (C' ⊗ D) ≫ (B ⊗ A) ◁ (β_ C' D).hom) ≫
        (α_ B A (D ⊗ C')).hom ≫ B ◁ (α_ A D C').inv ≫ B ◁ (β_ (A ⊗ D) C').hom ≫
        (α_ B C' (A ⊗ D)).inv =
      (α_ A B (C' ⊗ D)).hom ≫ A ◁ (α_ B C' D).inv ≫ (α_ A (B ⊗ C') D).inv ≫
        ((α_ A B C').inv ≫ (β_ A B).hom ▷ C' ≫ (α_ B A C').hom ≫ B ◁ (β_ A C').hom ≫
          (α_ B C' A).inv) ▷ D ≫ (α_ (B ⊗ C') A D).hom := by
    rw [h3]
    calc
      ((β_ A B).hom ▷ (C' ⊗ D) ≫ (B ⊗ A) ◁ (β_ C' D).hom) ≫
          (α_ B A (D ⊗ C')).hom ≫ B ◁ (α_ A D C').inv ≫
          B ◁ ((α_ A D C').hom ≫ A ◁ (β_ D C').hom ≫ (α_ A C' D).inv ≫
            (β_ A C').hom ▷ D ≫ (α_ C' A D).hom) ≫
          (α_ B C' (A ⊗ D)).inv
        = (β_ A B).hom ▷ (C' ⊗ D) ≫ (α_ B A (C' ⊗ D)).hom ≫
            B ◁ (A ◁ ((β_ C' D).hom ≫ (β_ D C').hom) ≫ (α_ A C' D).inv ≫
              (β_ A C').hom ▷ D ≫ (α_ C' A D).hom) ≫
            (α_ B C' (A ⊗ D)).inv := by monoidal
      _ = (β_ A B).hom ▷ (C' ⊗ D) ≫ (α_ B A (C' ⊗ D)).hom ≫
            B ◁ ((α_ A C' D).inv ≫ (β_ A C').hom ▷ D ≫ (α_ C' A D).hom) ≫
            (α_ B C' (A ⊗ D)).inv := by
          rw [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      _ = _ := by monoidal
  calc
    (α_ A D (B ⊗ C')).hom ≫ A ◁ (β_ D (B ⊗ C')).hom ≫ A ◁ (α_ B C' D).hom ≫
        (α_ A B (C' ⊗ D)).inv ≫
        (β_ A B).hom ▷ (C' ⊗ D) ≫ (B ⊗ A) ◁ (β_ C' D).hom ≫
        (α_ B A (D ⊗ C')).hom ≫ B ◁ (α_ A D C').inv ≫ B ◁ (β_ (A ⊗ D) C').hom ≫
        (α_ B C' (A ⊗ D)).inv
      = (α_ A D (B ⊗ C')).hom ≫ A ◁ (β_ D (B ⊗ C')).hom ≫ A ◁ (α_ B C' D).hom ≫
          (α_ A B (C' ⊗ D)).inv ≫
          (((β_ A B).hom ▷ (C' ⊗ D) ≫ (B ⊗ A) ◁ (β_ C' D).hom) ≫
            (α_ B A (D ⊗ C')).hom ≫ B ◁ (α_ A D C').inv ≫ B ◁ (β_ (A ⊗ D) C').hom ≫
            (α_ B C' (A ⊗ D)).inv) := by simp only [Category.assoc]
    _ = (α_ A D (B ⊗ C')).hom ≫ A ◁ (β_ D (B ⊗ C')).hom ≫ A ◁ (α_ B C' D).hom ≫
          (α_ A B (C' ⊗ D)).inv ≫
          ((α_ A B (C' ⊗ D)).hom ≫ A ◁ (α_ B C' D).inv ≫ (α_ A (B ⊗ C') D).inv ≫
            ((α_ A B C').inv ≫ (β_ A B).hom ▷ C' ≫ (α_ B A C').hom ≫ B ◁ (β_ A C').hom ≫
              (α_ B C' A).inv) ▷ D ≫ (α_ (B ⊗ C') A D).hom) := by rw [hright]
    _ = _ := by monoidal

/-- `whiskerRight f W` conjugated by `grp` is simply `f ▷ (W⁺ ⊗ W⁻)`. -/
private theorem whiskerRight_eq_grp {X Y : IntObj C} (f : X ⟶ Y) (W : IntObj C) :
    toC (whiskerRight f W) =
      (grp X.pos W.pos W.neg Y.neg).hom ≫ (toC f) ▷ (W.pos ⊗ W.neg) ≫
        (grp Y.pos W.pos W.neg X.neg).inv := by
  rw [whiskerRight_eq, whiskerLeft_eq_grp]
  have hL : (β_ X.pos W.pos).hom ▷ (W.neg ⊗ Y.neg) ≫ (W.pos ⊗ X.pos) ◁ (β_ W.neg Y.neg).hom ≫
      (grp W.pos X.pos Y.neg W.neg).hom =
      (grp X.pos W.pos W.neg Y.neg).hom ≫ (β_ (X.pos ⊗ Y.neg) (W.pos ⊗ W.neg)).hom := by
    have := congrArg ((grp X.pos W.pos W.neg Y.neg).hom ≫ ·) (grp_braid X.pos W.pos W.neg Y.neg)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
  have hR : (grp W.pos Y.pos X.neg W.neg).inv ≫ (W.pos ⊗ Y.pos) ◁ (β_ X.neg W.neg).hom ≫
      (β_ W.pos Y.pos).hom ▷ (W.neg ⊗ X.neg) =
      (β_ (W.pos ⊗ W.neg) (Y.pos ⊗ X.neg)).hom ≫ (grp Y.pos W.pos W.neg X.neg).inv := by
    have hsw : (W.pos ⊗ Y.pos) ◁ (β_ X.neg W.neg).hom ≫ (β_ W.pos Y.pos).hom ▷ (W.neg ⊗ X.neg) =
        (β_ W.pos Y.pos).hom ▷ (X.neg ⊗ W.neg) ≫ (Y.pos ⊗ W.pos) ◁ (β_ X.neg W.neg).hom := by
      rw [MonoidalCategory.whisker_exchange]
    rw [hsw]
    have := congrArg (· ≫ (grp Y.pos W.pos W.neg X.neg).inv) (grp_braid W.pos Y.pos X.neg W.neg)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  calc
    (β_ X.pos W.pos).hom ▷ (W.neg ⊗ Y.neg) ≫ (W.pos ⊗ X.pos) ◁ (β_ W.neg Y.neg).hom ≫
        ((grp W.pos X.pos Y.neg W.neg).hom ≫ (W.pos ⊗ W.neg) ◁ (toC f) ≫
          (grp W.pos Y.pos X.neg W.neg).inv) ≫
        (W.pos ⊗ Y.pos) ◁ (β_ X.neg W.neg).hom ≫ (β_ W.pos Y.pos).hom ▷ (W.neg ⊗ X.neg)
      = ((β_ X.pos W.pos).hom ▷ (W.neg ⊗ Y.neg) ≫ (W.pos ⊗ X.pos) ◁ (β_ W.neg Y.neg).hom ≫
          (grp W.pos X.pos Y.neg W.neg).hom) ≫
        (W.pos ⊗ W.neg) ◁ (toC f) ≫
        ((grp W.pos Y.pos X.neg W.neg).inv ≫ (W.pos ⊗ Y.pos) ◁ (β_ X.neg W.neg).hom ≫
          (β_ W.pos Y.pos).hom ▷ (W.neg ⊗ X.neg)) := by simp only [Category.assoc]
    _ = (grp X.pos W.pos W.neg Y.neg).hom ≫
        ((β_ (X.pos ⊗ Y.neg) (W.pos ⊗ W.neg)).hom ≫ (W.pos ⊗ W.neg) ◁ (toC f) ≫
          (β_ (W.pos ⊗ W.neg) (Y.pos ⊗ X.neg)).hom) ≫
        (grp Y.pos W.pos W.neg X.neg).inv := by rw [hL, hR]; simp only [Category.assoc]
    _ = _ := by
        rw [braiding_naturality_right, SymmetricCategory.symmetry_assoc]

/-- Swap the inner pair `(C', D)` with `(E, F)` in `((A ⊗ D) ⊗ (B ⊗ C')) ⊗ (E ⊗ F)`
via `grp` and `swap23`. -/
private def midIso (A B C' D E F : C) :
    ((A ⊗ D) ⊗ (B ⊗ C')) ⊗ (E ⊗ F) ≅ ((A ⊗ F) ⊗ (B ⊗ E)) ⊗ (C' ⊗ D) :=
  (whiskerRightIso (grp A B C' D).symm (E ⊗ F)).trans <|
    (swap23 (A ⊗ B) (C' ⊗ D) (E ⊗ F)).trans
      (whiskerRightIso (grp A B E F) (C' ⊗ D))

omit [TracedSymmetricCategory C] in
private theorem midIso_hom_hom (A B C' D E F : C) :
    (midIso A B C' D E F).hom ≫ (midIso A B E F C' D).hom = 𝟙 _ := by
  unfold midIso
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  have h1 : (grp A B E F).hom ▷ (C' ⊗ D) ≫ (grp A B E F).inv ▷ (C' ⊗ D) = 𝟙 _ := by
    rw [← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
  slice_lhs 3 4 => rw [h1]
  rw [Category.id_comp, swap23_hom_hom_assoc, ← MonoidalCategory.comp_whiskerRight,
    Iso.inv_hom_id, MonoidalCategory.id_whiskerRight]

/-- Swap middle two factors of a 4-fold tensor: `(B ⊗ C') ⊗ (E ⊗ F) ≅ (B ⊗ E) ⊗ (C' ⊗ F)`. -/
private def swapMid4 (B C' E F : C) : (B ⊗ C') ⊗ (E ⊗ F) ≅ (B ⊗ E) ⊗ (C' ⊗ F) :=
  (α_ B C' (E ⊗ F)).trans <|
    (whiskerLeftIso B ((α_ C' E F).symm.trans <|
      (whiskerRightIso (β_ C' E) F).trans (α_ E C' F))).trans
      (α_ B E (C' ⊗ F)).symm

omit [TracedSymmetricCategory C] in
/-- Pure 4-wire helper: pulling `D` across `(B ⊗ C') ⊗ W` equals moving `D` across `B ⊗ C'`
followed by swapping `(C' ⊗ D)` with `W` and undoing `C'` across `W`. -/
private theorem braid_D_past_pair (B C' D W : C) :
    (β_ D (B ⊗ C')).hom ▷ W ≫ (α_ B C' D).hom ▷ W ≫ (α_ B (C' ⊗ D) W).hom ≫
      B ◁ (β_ (C' ⊗ D) W).hom ≫ (α_ B W (C' ⊗ D)).inv ≫ (α_ (B ⊗ W) C' D).inv =
    (α_ D (B ⊗ C') W).hom ≫ (β_ D ((B ⊗ C') ⊗ W)).hom ≫
      ((α_ B C' W).hom ≫ B ◁ (β_ C' W).hom ≫ (α_ B W C').inv) ▷ D := by
  have h1 : (β_ D ((B ⊗ C') ⊗ W)).hom =
      (α_ D (B ⊗ C') W).inv ≫ (β_ D (B ⊗ C')).hom ▷ W ≫ (α_ (B ⊗ C') D W).hom ≫
        (B ⊗ C') ◁ (β_ D W).hom ≫ (α_ (B ⊗ C') W D).inv := by
    calc
      (β_ D ((B ⊗ C') ⊗ W)).hom
        = (α_ D (B ⊗ C') W).inv ≫
            ((α_ D (B ⊗ C') W).hom ≫ (β_ D ((B ⊗ C') ⊗ W)).hom ≫ (α_ (B ⊗ C') W D).hom) ≫
            (α_ (B ⊗ C') W D).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have h2 : (β_ (C' ⊗ D) W).hom =
      (α_ C' D W).hom ≫ C' ◁ (β_ D W).hom ≫ (α_ C' W D).inv ≫
        (β_ C' W).hom ▷ D ≫ (α_ W C' D).hom := by
    calc
      (β_ (C' ⊗ D) W).hom
        = (α_ C' D W).hom ≫
            ((α_ C' D W).inv ≫ (β_ (C' ⊗ D) W).hom ≫ (α_ W C' D).inv) ≫
            (α_ W C' D).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  rw [h1, h2]
  monoidal

omit [TracedSymmetricCategory C] in
/-- Pure 4-wire helper (inverse direction): swapping `W'` with `C' ⊗ D` then moving `D` back
across `B' ⊗ C'` equals swapping `W'` past `C'` then moving `D` across `(B' ⊗ C') ⊗ W'`. -/
private theorem braid_D_back_pair (B' C' D W' : C) :
    (α_ (B' ⊗ W') C' D).hom ≫ (α_ B' W' (C' ⊗ D)).hom ≫ B' ◁ (β_ W' (C' ⊗ D)).hom ≫
      (α_ B' (C' ⊗ D) W').inv ≫ (α_ B' C' D).inv ▷ W' ≫ (β_ (B' ⊗ C') D).hom ▷ W' =
    ((α_ B' W' C').hom ≫ B' ◁ (β_ W' C').hom ≫ (α_ B' C' W').inv) ▷ D ≫
      (β_ ((B' ⊗ C') ⊗ W') D).hom ≫ (α_ D (B' ⊗ C') W').inv := by
  have h1 : (β_ ((B' ⊗ C') ⊗ W') D).hom =
      (α_ (B' ⊗ C') W' D).hom ≫ (B' ⊗ C') ◁ (β_ W' D).hom ≫ (α_ (B' ⊗ C') D W').inv ≫
        (β_ (B' ⊗ C') D).hom ▷ W' ≫ (α_ D (B' ⊗ C') W').hom := by
    calc
      (β_ ((B' ⊗ C') ⊗ W') D).hom
        = (α_ (B' ⊗ C') W' D).hom ≫
            ((α_ (B' ⊗ C') W' D).inv ≫ (β_ ((B' ⊗ C') ⊗ W') D).hom ≫ (α_ D (B' ⊗ C') W').inv) ≫
            (α_ D (B' ⊗ C') W').hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have h2 : (β_ W' (C' ⊗ D)).hom =
      (α_ W' C' D).inv ≫ (β_ W' C').hom ▷ D ≫ (α_ C' W' D).hom ≫
        C' ◁ (β_ W' D).hom ≫ (α_ C' D W').inv := by
    calc
      (β_ W' (C' ⊗ D)).hom
        = (α_ W' C' D).inv ≫
            ((α_ W' C' D).hom ≫ (β_ W' (C' ⊗ D)).hom ≫ (α_ C' D W').hom) ≫
            (α_ C' D W').inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  rw [h1, h2]
  monoidal

omit [TracedSymmetricCategory C] in
/-- Core 4-wire helper without `A` or `D`: swapping `C'` past `E ⊗ F`, applying `g ▷ F`,
and swapping `C'' ⊗ F` back past `C'` cancels `β_ C' F ≫ β_ F C'` and leaves `swapMid4`. -/
private theorem swap_CF_cancel (B B' C' C'' E F : C) (g : B ⊗ E ⟶ B' ⊗ C'') :
    (α_ B C' (E ⊗ F)).hom ≫ B ◁ (β_ C' (E ⊗ F)).hom ≫ (α_ B (E ⊗ F) C').inv ≫
      ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ C' ≫
      (α_ B' (C'' ⊗ F) C').hom ≫ B' ◁ (β_ (C'' ⊗ F) C').hom ≫ (α_ B' C' (C'' ⊗ F)).inv =
    (swapMid4 B C' E F).hom ≫ g ▷ (C' ⊗ F) ≫ (swapMid4 B' C' C'' F).inv := by
  have h1 : (β_ C' (E ⊗ F)).hom =
      (α_ C' E F).inv ≫ (β_ C' E).hom ▷ F ≫ (α_ E C' F).hom ≫
        E ◁ (β_ C' F).hom ≫ (α_ E F C').inv := by
    calc
      (β_ C' (E ⊗ F)).hom
        = (α_ C' E F).inv ≫ ((α_ C' E F).hom ≫ (β_ C' (E ⊗ F)).hom ≫ (α_ E F C').hom) ≫
            (α_ E F C').inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have h2 : (β_ (C'' ⊗ F) C').hom =
      (α_ C'' F C').hom ≫ C'' ◁ (β_ F C').hom ≫ (α_ C'' C' F).inv ≫
        (β_ C'' C').hom ▷ F ≫ (α_ C' C'' F).hom := by
    calc
      (β_ (C'' ⊗ F) C').hom
        = (α_ C'' F C').hom ≫ ((α_ C'' F C').inv ≫ (β_ (C'' ⊗ F) C').hom ≫ (α_ C' C'' F).inv) ≫
            (α_ C' C'' F).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  rw [h1, h2]
  unfold swapMid4
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc]
  calc
    (α_ B C' (E ⊗ F)).hom ≫
        B ◁ ((α_ C' E F).inv ≫ (β_ C' E).hom ▷ F ≫ (α_ E C' F).hom ≫
          E ◁ (β_ C' F).hom ≫ (α_ E F C').inv) ≫
        (α_ B (E ⊗ F) C').inv ≫
        ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ C' ≫
        (α_ B' (C'' ⊗ F) C').hom ≫
        B' ◁ ((α_ C'' F C').hom ≫ C'' ◁ (β_ F C').hom ≫ (α_ C'' C' F).inv ≫
          (β_ C'' C').hom ▷ F ≫ (α_ C' C'' F).hom) ≫
        (α_ B' C' (C'' ⊗ F)).inv
      = (α_ B C' (E ⊗ F)).hom ≫ B ◁ (α_ C' E F).inv ≫ B ◁ (β_ C' E).hom ▷ F ≫
          B ◁ (α_ E C' F).hom ≫ (α_ B E (C' ⊗ F)).inv ≫
          ((B ⊗ E) ◁ (β_ C' F).hom ≫ g ▷ (F ⊗ C')) ≫
          (B' ⊗ C'') ◁ (β_ F C').hom ≫ (α_ B' C'' (C' ⊗ F)).hom ≫
          B' ◁ (α_ C'' C' F).inv ≫ B' ◁ (β_ C'' C').hom ▷ F ≫
          B' ◁ (α_ C' C'' F).hom ≫ (α_ B' C' (C'' ⊗ F)).inv := by monoidal
    _ = (α_ B C' (E ⊗ F)).hom ≫ B ◁ (α_ C' E F).inv ≫ B ◁ (β_ C' E).hom ▷ F ≫
          B ◁ (α_ E C' F).hom ≫ (α_ B E (C' ⊗ F)).inv ≫
          (g ▷ (C' ⊗ F) ≫ (B' ⊗ C'') ◁ (β_ C' F).hom) ≫
          (B' ⊗ C'') ◁ (β_ F C').hom ≫ (α_ B' C'' (C' ⊗ F)).hom ≫
          B' ◁ (α_ C'' C' F).inv ≫ B' ◁ (β_ C'' C').hom ▷ F ≫
          B' ◁ (α_ C' C'' F).hom ≫ (α_ B' C' (C'' ⊗ F)).inv := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (α_ B C' (E ⊗ F)).hom ≫ B ◁ (α_ C' E F).inv ≫ B ◁ (β_ C' E).hom ▷ F ≫
          B ◁ (α_ E C' F).hom ≫ (α_ B E (C' ⊗ F)).inv ≫
          g ▷ (C' ⊗ F) ≫
          (B' ⊗ C'') ◁ ((β_ C' F).hom ≫ (β_ F C').hom) ≫
          (α_ B' C'' (C' ⊗ F)).hom ≫ B' ◁ (α_ C'' C' F).inv ≫
          B' ◁ (β_ C'' C').hom ▷ F ≫ B' ◁ (α_ C' C'' F).hom ≫
          (α_ B' C' (C'' ⊗ F)).inv := by
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp]
        monoidal

omit [TracedSymmetricCategory C] in
/-- Key 6-wire lemma: sandwiching `((A ⊗ F) ◁ g) ▷ (C' ⊗ D)` between two `midIso`s leaves
`(A ⊗ D)` completely untouched! -/
private theorem midIso_whisker_midIso (A B B' C' C'' D E F : C) (g : B ⊗ E ⟶ B' ⊗ C'') :
    (midIso A B C' D E F).hom ≫ ((A ⊗ F) ◁ g) ▷ (C' ⊗ D) ≫ (midIso A B' C'' F C' D).hom =
      (α_ (A ⊗ D) (B ⊗ C') (E ⊗ F)).hom ≫
        (A ⊗ D) ◁ ((swapMid4 B C' E F).hom ≫ g ▷ (C' ⊗ F) ≫ (swapMid4 B' C' C'' F).inv) ≫
        (α_ (A ⊗ D) (B' ⊗ C') (C'' ⊗ F)).inv := by
  have hmid :
      (grp A B E F).hom ≫ (A ⊗ F) ◁ g ≫ (grp A B' C'' F).inv =
      (α_ A B (E ⊗ F)).hom ≫ A ◁ ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ≫
        (α_ A B' (C'' ⊗ F)).inv := by
    unfold grp
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    have hbr : (β_ (B ⊗ E) F).hom ≫ F ◁ g ≫ (β_ (B' ⊗ C'') F).inv = g ▷ F := by
      rw [← braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
    calc
      (α_ A B (E ⊗ F)).hom ≫ A ◁ (α_ B E F).inv ≫ A ◁ (β_ (B ⊗ E) F).hom ≫
          (α_ A F (B ⊗ E)).inv ≫ (A ⊗ F) ◁ g ≫ (α_ A F (B' ⊗ C'')).hom ≫
          A ◁ (β_ (B' ⊗ C'') F).inv ≫ A ◁ (α_ B' C'' F).hom ≫ (α_ A B' (C'' ⊗ F)).inv
        = (α_ A B (E ⊗ F)).hom ≫ A ◁ ((α_ B E F).inv ≫
            ((β_ (B ⊗ E) F).hom ≫ F ◁ g ≫ (β_ (B' ⊗ C'') F).inv) ≫
            (α_ B' C'' F).hom) ≫ (α_ A B' (C'' ⊗ F)).inv := by monoidal
      _ = _ := by rw [hbr]; simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  unfold midIso
  simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Category.assoc]
  have hmidw :
      (grp A B E F).hom ▷ (C' ⊗ D) ≫ ((A ⊗ F) ◁ g) ▷ (C' ⊗ D) ≫
        (grp A B' C'' F).inv ▷ (C' ⊗ D) =
      ((α_ A B (E ⊗ F)).hom ≫ A ◁ ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ≫
        (α_ A B' (C'' ⊗ F)).inv) ▷ (C' ⊗ D) := by
    rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight, hmid]
  slice_lhs 3 5 => rw [hmidw]
  rw [swap23_left_tensor A B (C' ⊗ D) (E ⊗ F), swap23_left_tensor A B' (C'' ⊗ F) (C' ⊗ D)]
  unfold grp swap23
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    Category.assoc]
  set M : (B ⊗ C') ⊗ (E ⊗ F) ⟶ (B' ⊗ C') ⊗ (C'' ⊗ F) :=
    (swapMid4 B C' E F).hom ≫ g ▷ (C' ⊗ F) ≫ (swapMid4 B' C' C'' F).inv
  have h5 :
      (β_ D (B ⊗ C')).hom ▷ (E ⊗ F) ≫ (α_ B C' D).hom ▷ (E ⊗ F) ≫
        (α_ B (C' ⊗ D) (E ⊗ F)).hom ≫ B ◁ (β_ (C' ⊗ D) (E ⊗ F)).hom ≫
        (α_ B (E ⊗ F) (C' ⊗ D)).inv ≫
        ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ (C' ⊗ D) ≫
        (α_ B' (C'' ⊗ F) (C' ⊗ D)).hom ≫ B' ◁ (β_ (C'' ⊗ F) (C' ⊗ D)).hom ≫
        (α_ B' (C' ⊗ D) (C'' ⊗ F)).inv ≫ (α_ B' C' D).inv ▷ (C'' ⊗ F) ≫
        (β_ (B' ⊗ C') D).hom ▷ (C'' ⊗ F) =
      (α_ D (B ⊗ C') (E ⊗ F)).hom ≫ D ◁ M ≫ (α_ D (B' ⊗ C') (C'' ⊗ F)).inv := by
    have hM :
        ((α_ B C' (E ⊗ F)).hom ≫ B ◁ (β_ C' (E ⊗ F)).hom ≫ (α_ B (E ⊗ F) C').inv) ▷ D ≫
          ((((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ C') ▷ D) ≫
          ((α_ B' (C'' ⊗ F) C').hom ≫ B' ◁ (β_ (C'' ⊗ F) C').hom ≫
            (α_ B' C' (C'' ⊗ F)).inv) ▷ D =
        M ▷ D := by
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.comp_whiskerRight]
      congr 1
      simpa only [Category.assoc] using swap_CF_cancel B B' C' C'' E F g
    calc
      (β_ D (B ⊗ C')).hom ▷ (E ⊗ F) ≫ (α_ B C' D).hom ▷ (E ⊗ F) ≫
          (α_ B (C' ⊗ D) (E ⊗ F)).hom ≫ B ◁ (β_ (C' ⊗ D) (E ⊗ F)).hom ≫
          (α_ B (E ⊗ F) (C' ⊗ D)).inv ≫
          ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ (C' ⊗ D) ≫
          (α_ B' (C'' ⊗ F) (C' ⊗ D)).hom ≫ B' ◁ (β_ (C'' ⊗ F) (C' ⊗ D)).hom ≫
          (α_ B' (C' ⊗ D) (C'' ⊗ F)).inv ≫ (α_ B' C' D).inv ▷ (C'' ⊗ F) ≫
          (β_ (B' ⊗ C') D).hom ▷ (C'' ⊗ F)
        = ((β_ D (B ⊗ C')).hom ▷ (E ⊗ F) ≫ (α_ B C' D).hom ▷ (E ⊗ F) ≫
            (α_ B (C' ⊗ D) (E ⊗ F)).hom ≫ B ◁ (β_ (C' ⊗ D) (E ⊗ F)).hom ≫
            (α_ B (E ⊗ F) (C' ⊗ D)).inv ≫ (α_ (B ⊗ (E ⊗ F)) C' D).inv) ≫
          ((((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ C') ▷ D) ≫
          ((α_ (B' ⊗ (C'' ⊗ F)) C' D).hom ≫ (α_ B' (C'' ⊗ F) (C' ⊗ D)).hom ≫
            B' ◁ (β_ (C'' ⊗ F) (C' ⊗ D)).hom ≫ (α_ B' (C' ⊗ D) (C'' ⊗ F)).inv ≫
            (α_ B' C' D).inv ▷ (C'' ⊗ F) ≫ (β_ (B' ⊗ C') D).hom ▷ (C'' ⊗ F)) := by
          monoidal
      _ = ((α_ D (B ⊗ C') (E ⊗ F)).hom ≫ (β_ D ((B ⊗ C') ⊗ (E ⊗ F))).hom ≫
            ((α_ B C' (E ⊗ F)).hom ≫ B ◁ (β_ C' (E ⊗ F)).hom ≫ (α_ B (E ⊗ F) C').inv) ▷ D) ≫
          ((((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ C') ▷ D) ≫
          (((α_ B' (C'' ⊗ F) C').hom ≫ B' ◁ (β_ (C'' ⊗ F) C').hom ≫
            (α_ B' C' (C'' ⊗ F)).inv) ▷ D ≫
            (β_ ((B' ⊗ C') ⊗ (C'' ⊗ F)) D).hom ≫ (α_ D (B' ⊗ C') (C'' ⊗ F)).inv) := by
          rw [braid_D_past_pair, braid_D_back_pair]
      _ = (α_ D (B ⊗ C') (E ⊗ F)).hom ≫
            ((β_ D ((B ⊗ C') ⊗ (E ⊗ F))).hom ≫
              M ▷ D ≫
              (β_ ((B' ⊗ C') ⊗ (C'' ⊗ F)) D).hom) ≫
            (α_ D (B' ⊗ C') (C'' ⊗ F)).inv := by
          have := congrArg (fun k => (α_ D (B ⊗ C') (E ⊗ F)).hom ≫
            (β_ D ((B ⊗ C') ⊗ (E ⊗ F))).hom ≫ k ≫
            (β_ ((B' ⊗ C') ⊗ (C'' ⊗ F)) D).hom ≫ (α_ D (B' ⊗ C') (C'' ⊗ F)).inv) hM
          simpa only [Category.assoc] using this
      _ = (α_ D (B ⊗ C') (E ⊗ F)).hom ≫ D ◁ M ≫ (α_ D (B' ⊗ C') (C'' ⊗ F)).inv := by
          rw [braiding_naturality_left, SymmetricCategory.symmetry_assoc]
  calc
    ((α_ A D (B ⊗ C')).hom ≫ A ◁ ((β_ D (B ⊗ C')).hom ≫ (α_ B C' D).hom) ≫
        (α_ A B (C' ⊗ D)).inv) ▷ (E ⊗ F) ≫
      (α_ A B (C' ⊗ D)).hom ▷ (E ⊗ F) ≫ (α_ A (B ⊗ (C' ⊗ D)) (E ⊗ F)).hom ≫
      A ◁ ((α_ B (C' ⊗ D) (E ⊗ F)).hom ≫ B ◁ (β_ (C' ⊗ D) (E ⊗ F)).hom ≫
        (α_ B (E ⊗ F) (C' ⊗ D)).inv) ≫
      (α_ A (B ⊗ (E ⊗ F)) (C' ⊗ D)).inv ≫ (α_ A B (E ⊗ F)).inv ▷ (C' ⊗ D) ≫
      ((α_ A B (E ⊗ F)).hom ≫ A ◁ ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ≫
        (α_ A B' (C'' ⊗ F)).inv) ▷ (C' ⊗ D) ≫
      (α_ A B' (C'' ⊗ F)).hom ▷ (C' ⊗ D) ≫ (α_ A (B' ⊗ (C'' ⊗ F)) (C' ⊗ D)).hom ≫
      A ◁ ((α_ B' (C'' ⊗ F) (C' ⊗ D)).hom ≫ B' ◁ (β_ (C'' ⊗ F) (C' ⊗ D)).hom ≫
        (α_ B' (C' ⊗ D) (C'' ⊗ F)).inv) ≫
      (α_ A (B' ⊗ (C' ⊗ D)) (C'' ⊗ F)).inv ≫ (α_ A B' (C' ⊗ D)).inv ▷ (C'' ⊗ F) ≫
      ((α_ A B' (C' ⊗ D)).hom ≫ A ◁ ((α_ B' C' D).inv ≫ (β_ (B' ⊗ C') D).hom) ≫
        (α_ A D (B' ⊗ C')).inv) ▷ (C'' ⊗ F)
      = (𝟙 _ ⊗≫ A ◁ ((β_ D (B ⊗ C')).hom ▷ (E ⊗ F) ≫ (α_ B C' D).hom ▷ (E ⊗ F) ≫
          (α_ B (C' ⊗ D) (E ⊗ F)).hom ≫ B ◁ (β_ (C' ⊗ D) (E ⊗ F)).hom ≫
          (α_ B (E ⊗ F) (C' ⊗ D)).inv ≫
          ((α_ B E F).inv ≫ g ▷ F ≫ (α_ B' C'' F).hom) ▷ (C' ⊗ D) ≫
          (α_ B' (C'' ⊗ F) (C' ⊗ D)).hom ≫ B' ◁ (β_ (C'' ⊗ F) (C' ⊗ D)).hom ≫
          (α_ B' (C' ⊗ D) (C'' ⊗ F)).inv ≫ (α_ B' C' D).inv ▷ (C'' ⊗ F) ≫
          (β_ (B' ⊗ C') D).hom ▷ (C'' ⊗ F)) ⊗≫ 𝟙 _) := by monoidal
    _ = (𝟙 _ ⊗≫ A ◁ ((α_ D (B ⊗ C') (E ⊗ F)).hom ≫ D ◁ M ≫
          (α_ D (B' ⊗ C') (C'' ⊗ F)).inv) ⊗≫ 𝟙 _) := by rw [h5]
    _ = _ := by monoidal

/-- Closed-form trace-free tensor product of morphisms in `IntObj C`. -/
def tensorHom {X₁ Y₁ X₂ Y₂ : IntObj C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    tensorObj X₁ X₂ ⟶ tensorObj Y₁ Y₂ :=
  ((grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫ (toC f₁ ⊗ₘ toC f₂) ≫
    (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv :
      (X₁.pos ⊗ X₂.pos) ⊗ (Y₂.neg ⊗ Y₁.neg) ⟶ (Y₁.pos ⊗ Y₂.pos) ⊗ (X₂.neg ⊗ X₁.neg))

theorem whiskerLeft_comp_whiskerRight {X₁ Y₁ X₂ Y₂ : IntObj C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    whiskerLeft X₁ f₂ ≫ whiskerRight f₁ Y₂ = tensorHom f₁ f₂ := by
  let U : C := Y₂.neg ⊗ X₁.neg
  let S₁ : (X₁.pos ⊗ X₂.pos) ⊗ (Y₂.neg ⊗ Y₁.neg) ⟶ (Y₁.pos ⊗ X₂.pos) ⊗ U :=
    (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫ (toC f₁) ▷ (X₂.pos ⊗ Y₂.neg) ≫
      (grp Y₁.pos X₂.pos Y₂.neg X₁.neg).inv
  let S₃ : (Y₁.pos ⊗ X₂.pos) ⊗ U ⟶ (Y₁.pos ⊗ Y₂.pos) ⊗ (X₂.neg ⊗ X₁.neg) :=
    (grp Y₁.pos X₂.pos Y₂.neg X₁.neg).hom ≫ (Y₁.pos ⊗ X₁.neg) ◁ (toC f₂) ≫
      (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv
  have hS : (S₁ ≫ S₃ : (X₁.pos ⊗ X₂.pos) ⊗ (Y₂.neg ⊗ Y₁.neg) ⟶ _) = tensorHom f₁ f₂ := by
    dsimp only [S₁, S₃, tensorHom, toC]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← tensorHom_def_assoc]
  rw [← hS]
  change trace
      ((swap23 (X₁.pos ⊗ X₂.pos) (Y₂.neg ⊗ Y₁.neg) U).hom ≫
        (toC (whiskerLeft X₁ f₂)) ▷ (Y₂.neg ⊗ Y₁.neg) ≫
        (swap23 (X₁.pos ⊗ Y₂.pos) (X₂.neg ⊗ X₁.neg) (Y₂.neg ⊗ Y₁.neg)).hom ≫
        (toC (whiskerRight f₁ Y₂)) ▷ (X₂.neg ⊗ X₁.neg) ≫
        (swap23 (Y₁.pos ⊗ Y₂.pos) U (X₂.neg ⊗ X₁.neg)).hom) = S₁ ≫ S₃
  have hBody :
      (swap23 (X₁.pos ⊗ X₂.pos) (Y₂.neg ⊗ Y₁.neg) U).hom ≫
        (toC (whiskerLeft X₁ f₂)) ▷ (Y₂.neg ⊗ Y₁.neg) ≫
        (swap23 (X₁.pos ⊗ Y₂.pos) (X₂.neg ⊗ X₁.neg) (Y₂.neg ⊗ Y₁.neg)).hom ≫
        (toC (whiskerRight f₁ Y₂)) ▷ (X₂.neg ⊗ X₁.neg) ≫
        (swap23 (Y₁.pos ⊗ Y₂.pos) U (X₂.neg ⊗ X₁.neg)).hom =
      S₁ ▷ U ≫ (swap23 (Y₁.pos ⊗ X₂.pos) U U).hom ≫ S₃ ▷ U := by
    rw [whiskerLeft_eq_grp, whiskerRight_eq_grp]
    have hcore :
        (midIso X₁.pos X₂.pos Y₂.neg Y₁.neg Y₂.neg X₁.neg).hom ≫
          ((X₁.pos ⊗ X₁.neg) ◁ (toC f₂)) ▷ (Y₂.neg ⊗ Y₁.neg) ≫
          (midIso X₁.pos Y₂.pos X₂.neg X₁.neg Y₂.neg Y₁.neg).hom ≫
          ((toC f₁) ▷ (Y₂.pos ⊗ Y₂.neg)) ▷ (X₂.neg ⊗ X₁.neg) ≫
          (midIso Y₁.pos Y₂.pos Y₂.neg X₁.neg X₂.neg X₁.neg).hom =
        ((toC f₁) ▷ (X₂.pos ⊗ Y₂.neg)) ▷ U ≫
          (midIso Y₁.pos X₂.pos Y₂.neg X₁.neg Y₂.neg X₁.neg).hom ≫
          ((Y₁.pos ⊗ X₁.neg) ◁ (toC f₂)) ▷ U := by
      have hL := midIso_whisker_midIso X₁.pos X₂.pos Y₂.pos Y₂.neg X₂.neg Y₁.neg Y₂.neg X₁.neg
        (toC f₂)
      have hR := midIso_whisker_midIso Y₁.pos X₂.pos Y₂.pos Y₂.neg X₂.neg X₁.neg Y₂.neg X₁.neg
        (toC f₂)
      have hR' :
          (α_ (Y₁.pos ⊗ X₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
            (Y₁.pos ⊗ X₁.neg) ◁
              ((swapMid4 X₂.pos Y₂.neg Y₂.neg X₁.neg).hom ≫ (toC f₂) ▷ U ≫
                (swapMid4 Y₂.pos Y₂.neg X₂.neg X₁.neg).inv) ≫
            (α_ (Y₁.pos ⊗ X₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv ≫
          (midIso Y₁.pos Y₂.pos Y₂.neg X₁.neg X₂.neg X₁.neg).hom =
          (midIso Y₁.pos X₂.pos Y₂.neg X₁.neg Y₂.neg X₁.neg).hom ≫
            ((Y₁.pos ⊗ X₁.neg) ◁ (toC f₂)) ▷ U := by
        have := congrArg (· ≫ (midIso Y₁.pos Y₂.pos Y₂.neg X₁.neg X₂.neg X₁.neg).hom) hR.symm
        simpa only [Category.assoc, midIso_hom_hom, Category.comp_id] using this
      slice_lhs 1 3 => rw [hL]
      simp only [Category.assoc]
      rw [← hR']
      set F₁ : X₁.pos ⊗ Y₁.neg ⟶ Y₁.pos ⊗ X₁.neg := f₁
      set Q : (X₂.pos ⊗ Y₂.neg) ⊗ U ⟶ (Y₂.pos ⊗ Y₂.neg) ⊗ (X₂.neg ⊗ X₁.neg) :=
        (swapMid4 X₂.pos Y₂.neg Y₂.neg X₁.neg).hom ≫ (toC f₂) ▷ U ≫
          (swapMid4 Y₂.pos Y₂.neg X₂.neg X₁.neg).inv
      have hex :
          (α_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
            (X₁.pos ⊗ Y₁.neg) ◁ Q ≫
            (α_ (X₁.pos ⊗ Y₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv ≫
            (F₁ ▷ (Y₂.pos ⊗ Y₂.neg)) ▷ (X₂.neg ⊗ X₁.neg) =
          (F₁ ▷ (X₂.pos ⊗ Y₂.neg)) ▷ U ≫
            (α_ (Y₁.pos ⊗ X₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
            (Y₁.pos ⊗ X₁.neg) ◁ Q ≫
            (α_ (Y₁.pos ⊗ X₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv := by
        calc
          (α_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
              (X₁.pos ⊗ Y₁.neg) ◁ Q ≫
              (α_ (X₁.pos ⊗ Y₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv ≫
              (F₁ ▷ (Y₂.pos ⊗ Y₂.neg)) ▷ (X₂.neg ⊗ X₁.neg)
            = (α_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
                ((X₁.pos ⊗ Y₁.neg) ◁ Q ≫
                  F₁ ▷ ((Y₂.pos ⊗ Y₂.neg) ⊗ (X₂.neg ⊗ X₁.neg))) ≫
                (α_ (Y₁.pos ⊗ X₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv := by
              rw [← associator_inv_naturality_left, Category.assoc]
          _ = (α_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg) U).hom ≫
                (F₁ ▷ ((X₂.pos ⊗ Y₂.neg) ⊗ U) ≫ (Y₁.pos ⊗ X₁.neg) ◁ Q) ≫
                (α_ (Y₁.pos ⊗ X₁.neg) (Y₂.pos ⊗ Y₂.neg) (X₂.neg ⊗ X₁.neg)).inv := by
              rw [MonoidalCategory.whisker_exchange]
          _ = _ := by
              rw [← Category.assoc, ← Category.assoc, ← associator_naturality_left,
                Category.assoc, Category.assoc]
      have := congrArg (· ≫ (midIso Y₁.pos Y₂.pos Y₂.neg X₁.neg X₂.neg X₁.neg).hom) hex
      simpa only [Category.assoc] using this
    have hLcancel :
        (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ▷ U ≫
          (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).inv ▷ U = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
    have hRcancel :
        (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).hom ▷ U ≫
          (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv ▷ U = 𝟙 _ := by
      rw [← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id, MonoidalCategory.id_whiskerRight]
    calc
      (swap23 (X₁.pos ⊗ X₂.pos) (Y₂.neg ⊗ Y₁.neg) U).hom ≫
          ((grp X₁.pos X₂.pos Y₂.neg X₁.neg).hom ≫ (X₁.pos ⊗ X₁.neg) ◁ toC f₂ ≫
            (grp X₁.pos Y₂.pos X₂.neg X₁.neg).inv) ▷ (Y₂.neg ⊗ Y₁.neg) ≫
          (swap23 (X₁.pos ⊗ Y₂.pos) (X₂.neg ⊗ X₁.neg) (Y₂.neg ⊗ Y₁.neg)).hom ≫
          ((grp X₁.pos Y₂.pos Y₂.neg Y₁.neg).hom ≫ toC f₁ ▷ (Y₂.pos ⊗ Y₂.neg) ≫
            (grp Y₁.pos Y₂.pos Y₂.neg X₁.neg).inv) ▷ (X₂.neg ⊗ X₁.neg) ≫
          (swap23 (Y₁.pos ⊗ Y₂.pos) U (X₂.neg ⊗ X₁.neg)).hom
        = (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ▷ U ≫
            ((midIso X₁.pos X₂.pos Y₂.neg Y₁.neg Y₂.neg X₁.neg).hom ≫
              ((X₁.pos ⊗ X₁.neg) ◁ toC f₂) ▷ (Y₂.neg ⊗ Y₁.neg) ≫
              (midIso X₁.pos Y₂.pos X₂.neg X₁.neg Y₂.neg Y₁.neg).hom ≫
              (toC f₁ ▷ (Y₂.pos ⊗ Y₂.neg)) ▷ (X₂.neg ⊗ X₁.neg) ≫
              (midIso Y₁.pos Y₂.pos Y₂.neg X₁.neg X₂.neg X₁.neg).hom) ≫
            (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv ▷ U := by
          dsimp only [midIso, U]
          simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
            MonoidalCategory.comp_whiskerRight, Category.assoc]
          rw [← Category.assoc ((grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ▷ _), hLcancel,
            Category.id_comp]
          have htail :
              (swap23 (Y₁.pos ⊗ Y₂.pos) (Y₂.neg ⊗ X₁.neg) (X₂.neg ⊗ X₁.neg)).hom ≫
                (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).hom ▷ (Y₂.neg ⊗ X₁.neg) ≫
                (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv ▷ (Y₂.neg ⊗ X₁.neg) =
              (swap23 (Y₁.pos ⊗ Y₂.pos) (Y₂.neg ⊗ X₁.neg) (X₂.neg ⊗ X₁.neg)).hom := by
            rw [hRcancel, Category.comp_id]
          rw [htail]
      _ = (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ▷ U ≫
            (((toC f₁) ▷ (X₂.pos ⊗ Y₂.neg)) ▷ U ≫
              (midIso Y₁.pos X₂.pos Y₂.neg X₁.neg Y₂.neg X₁.neg).hom ≫
              ((Y₁.pos ⊗ X₁.neg) ◁ (toC f₂)) ▷ U) ≫
            (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv ▷ U := by rw [hcore]
      _ = S₁ ▷ U ≫ (swap23 (Y₁.pos ⊗ X₂.pos) U U).hom ≫ S₃ ▷ U := by
          dsimp only [midIso, S₁, S₃, U]
          simp only [Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
            MonoidalCategory.comp_whiskerRight, Category.assoc]
  rw [hBody, trace_tightening_left, trace_tightening_right, trace_swap23, Category.id_comp]

/-- Exchange law for left and right whiskering in `IntObj C`. -/
theorem whisker_exchange {X₁ Y₁ X₂ Y₂ : IntObj C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    whiskerLeft X₁ f₂ ≫ whiskerRight f₁ Y₂ = whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂ := by
  rw [whiskerLeft_comp_whiskerRight]
  have h2 := whiskerLeft_comp_whiskerRight f₂ f₁
  have hconj := congrArg
    (fun k => (braidIso X₁ X₂).hom ≫ k ≫ (braidIso Y₂ Y₁).hom) h2
  have hLHS :
      (braidIso X₁ X₂).hom ≫ (whiskerLeft X₂ f₁ ≫ whiskerRight f₂ Y₁) ≫ (braidIso Y₂ Y₁).hom =
      whiskerRight f₁ X₂ ≫ whiskerLeft Y₁ f₂ := by
    unfold whiskerRight
    simp only [Category.assoc]
    slice_lhs 5 6 => rw [braidIso_hom_hom]
    simp only [Category.comp_id]
  rw [hLHS] at hconj
  rw [hconj]
  unfold braidIso splitIso
  rw [splitHom_comp, comp_splitHom]
  dsimp only [tensorHom, toC]
  have h1 :
      (X₁.pos ⊗ X₂.pos) ◁ (β_ Y₂.neg Y₁.neg).hom ≫
        (β_ X₁.pos X₂.pos).hom ▷ (Y₁.neg ⊗ Y₂.neg) ≫
        (grp X₂.pos X₁.pos Y₁.neg Y₂.neg).hom =
      (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫
        (β_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg)).hom := by
    rw [MonoidalCategory.whisker_exchange_assoc]
    have := congrArg ((grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫ ·)
      (grp_braid X₁.pos X₂.pos Y₂.neg Y₁.neg)
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using this
  have h2' :
      (grp Y₂.pos Y₁.pos X₁.neg X₂.neg).inv ≫
        (Y₂.pos ⊗ Y₁.pos) ◁ (β_ X₁.neg X₂.neg).hom ≫
        (β_ Y₂.pos Y₁.pos).hom ▷ (X₂.neg ⊗ X₁.neg) =
      (β_ (Y₂.pos ⊗ X₂.neg) (Y₁.pos ⊗ X₁.neg)).hom ≫
        (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv := by
    rw [MonoidalCategory.whisker_exchange]
    have := congrArg (· ≫ (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv)
      (grp_braid Y₂.pos Y₁.pos X₁.neg X₂.neg)
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using this
  calc
    (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫ (toC f₁ ⊗ₘ toC f₂) ≫
        (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv
      = (grp X₁.pos X₂.pos Y₂.neg Y₁.neg).hom ≫
          ((β_ (X₁.pos ⊗ Y₁.neg) (X₂.pos ⊗ Y₂.neg)).hom ≫ (toC f₂ ⊗ₘ toC f₁) ≫
            (β_ (Y₂.pos ⊗ X₂.neg) (Y₁.pos ⊗ X₁.neg)).hom) ≫
          (grp Y₁.pos Y₂.pos X₂.neg X₁.neg).inv := by
        rw [braiding_naturality, SymmetricCategory.symmetry_assoc]
    _ = ((X₁.pos ⊗ X₂.pos) ◁ (β_ Y₂.neg Y₁.neg).hom ≫
          (β_ X₁.pos X₂.pos).hom ▷ (Y₁.neg ⊗ Y₂.neg) ≫
          (grp X₂.pos X₁.pos Y₁.neg Y₂.neg).hom) ≫
        (toC f₂ ⊗ₘ toC f₁) ≫
        ((grp Y₂.pos Y₁.pos X₁.neg X₂.neg).inv ≫
          (Y₂.pos ⊗ Y₁.pos) ◁ (β_ X₁.neg X₂.neg).hom ≫
          (β_ Y₂.pos Y₁.pos).hom ▷ (X₂.neg ⊗ X₁.neg)) := by
        rw [h1, h2']; simp only [Category.assoc]
    _ = _ := by
        simp only [Category.assoc]
        slice_lhs 1 2 => rw [MonoidalCategory.whisker_exchange]
        slice_lhs 6 7 => rw [MonoidalCategory.whisker_exchange]

/-! ### `MonoidalCategory` and `SymmetricCategory` Instances -/

/-- Associator isomorphism `(X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)` in `IntObj C`. -/
def associator (X Y Z : IntObj C) :
    tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z) :=
  splitIso (α_ X.pos Y.pos Z.pos) (α_ Z.neg Y.neg X.neg)

/-- Left unitor isomorphism `𝟙 ⊗ X ≅ X` in `IntObj C`. -/
def leftUnitor (X : IntObj C) : tensorObj tensorUnit X ≅ X :=
  splitIso (λ_ X.pos) (ρ_ X.neg).symm

/-- Right unitor isomorphism `X ⊗ 𝟙 ≅ X` in `IntObj C`. -/
def rightUnitor (X : IntObj C) : tensorObj X tensorUnit ≅ X :=
  splitIso (ρ_ X.pos) (λ_ X.neg).symm

theorem associator_naturality_right (X₁ X₂ : IntObj C) {X₃ Y₃ : IntObj C}
    (f₃ : X₃ ⟶ Y₃) :
    whiskerLeft (tensorObj X₁ X₂) f₃ ≫ (associator X₁ X₂ Y₃).hom =
      (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (whiskerLeft X₂ f₃) := by
  unfold associator splitIso
  rw [comp_splitHom, splitHom_comp]
  unfold whiskerLeft
  set f' : X₃.pos ⊗ Y₃.neg ⟶ Y₃.pos ⊗ X₃.neg := f₃
  change ((X₁.pos ⊗ X₂.pos) ⊗ X₃.pos) ◁ (α_ Y₃.neg X₂.neg X₁.neg).hom ≫
      ((α_ (X₁.pos ⊗ X₂.pos) X₃.pos (Y₃.neg ⊗ (X₂.neg ⊗ X₁.neg))).hom ≫
        (X₁.pos ⊗ X₂.pos) ◁ ((α_ X₃.pos Y₃.neg (X₂.neg ⊗ X₁.neg)).inv ≫
          f' ▷ (X₂.neg ⊗ X₁.neg) ≫ (α_ Y₃.pos X₃.neg (X₂.neg ⊗ X₁.neg)).hom) ≫
        (α_ (X₁.pos ⊗ X₂.pos) Y₃.pos (X₃.neg ⊗ (X₂.neg ⊗ X₁.neg))).inv) ≫
      (α_ X₁.pos X₂.pos Y₃.pos).hom ▷ (X₃.neg ⊗ (X₂.neg ⊗ X₁.neg)) =
    (α_ X₁.pos X₂.pos X₃.pos).hom ▷ ((Y₃.neg ⊗ X₂.neg) ⊗ X₁.neg) ≫
      ((α_ X₁.pos (X₂.pos ⊗ X₃.pos) ((Y₃.neg ⊗ X₂.neg) ⊗ X₁.neg)).hom ≫
        X₁.pos ◁ ((α_ (X₂.pos ⊗ X₃.pos) (Y₃.neg ⊗ X₂.neg) X₁.neg).inv ≫
          ((α_ X₂.pos X₃.pos (Y₃.neg ⊗ X₂.neg)).hom ≫
            X₂.pos ◁ ((α_ X₃.pos Y₃.neg X₂.neg).inv ≫ f' ▷ X₂.neg ≫ (α_ Y₃.pos X₃.neg X₂.neg).hom) ≫
            (α_ X₂.pos Y₃.pos (X₃.neg ⊗ X₂.neg)).inv) ▷ X₁.neg ≫
          (α_ (X₂.pos ⊗ Y₃.pos) (X₃.neg ⊗ X₂.neg) X₁.neg).hom) ≫
        (α_ X₁.pos (X₂.pos ⊗ Y₃.pos) ((X₃.neg ⊗ X₂.neg) ⊗ X₁.neg)).inv) ≫
      (X₁.pos ⊗ (X₂.pos ⊗ Y₃.pos)) ◁ (α_ X₃.neg X₂.neg X₁.neg).hom
  monoidal

theorem braidIso_hexagon_forward (X Y Z : IntObj C) :
    (associator X Y Z).hom ≫ (braidIso X (tensorObj Y Z)).hom ≫ (associator Y Z X).hom =
      whiskerRight (braidIso X Y).hom Z ≫ (associator Y X Z).hom ≫
        whiskerLeft Y (braidIso X Z).hom := by
  unfold associator braidIso splitIso
  dsimp only
  rw [whiskerRight_splitHom, whiskerLeft_splitHom]
  simp only [splitHom_comp_splitHom]
  congr 1
  · exact hexagon_forward X.pos Y.pos Z.pos
  · simpa only [Category.assoc] using hexagon_forward X.neg Z.neg Y.neg

theorem braidIso_hexagon_reverse (X Y Z : IntObj C) :
    (associator X Y Z).inv ≫ (braidIso (tensorObj X Y) Z).hom ≫ (associator Z X Y).inv =
      whiskerLeft X (braidIso Y Z).hom ≫ (associator X Z Y).inv ≫
        whiskerRight (braidIso X Z).hom Y := by
  unfold associator braidIso splitIso
  dsimp only
  rw [whiskerRight_splitHom, whiskerLeft_splitHom]
  simp only [splitHom_comp_splitHom]
  congr 1
  · exact hexagon_reverse X.pos Y.pos Z.pos
  · simpa only [Category.assoc] using hexagon_reverse Y.neg X.neg Z.neg

theorem braidIso_naturality_right (X : IntObj C) {Y Z : IntObj C} (f : Y ⟶ Z) :
    whiskerLeft X f ≫ (braidIso X Z).hom = (braidIso X Y).hom ≫ whiskerRight f X := by
  unfold whiskerRight
  simp only [← Category.assoc, braidIso_hom_hom, Category.id_comp]

theorem braidIso_naturality_left {X Y : IntObj C} (f : X ⟶ Y) (Z : IntObj C) :
    whiskerRight f Z ≫ (braidIso Y Z).hom = (braidIso X Z).hom ≫ whiskerLeft Z f := by
  unfold whiskerRight
  simp only [Category.assoc, braidIso_hom_hom, Category.comp_id]

private theorem associator_naturality_middle (X₁ : IntObj C) {X₂ Y₂ : IntObj C} (f₂ : X₂ ⟶ Y₂)
    (X₃ : IntObj C) :
    whiskerRight (whiskerLeft X₁ f₂) X₃ ≫ (associator X₁ Y₂ X₃).hom =
      (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (whiskerRight f₂ X₃) := by
  have hnat : whiskerLeft (tensorObj X₁ X₃) f₂ ≫ (associator X₁ X₃ Y₂).hom =
      (associator X₁ X₃ X₂).hom ≫ whiskerLeft X₁ (whiskerLeft X₃ f₂) :=
    associator_naturality_right X₁ X₃ f₂
  have h1 := braidIso_hexagon_reverse X₁ X₂ X₃
  have h2 := braidIso_hexagon_reverse X₁ Y₂ X₃
  calc
    whiskerRight (whiskerLeft X₁ f₂) X₃ ≫ (associator X₁ Y₂ X₃).hom
      = (braidIso (tensorObj X₁ X₂) X₃).hom ≫ whiskerLeft X₃ (whiskerLeft X₁ f₂) ≫
          (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫ (associator X₁ Y₂ X₃).hom := by
        unfold whiskerRight; simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (braidIso X₂ X₃).hom ≫
          (associator X₁ X₃ X₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom X₂ ≫
          (associator X₃ X₁ X₂).hom ≫ whiskerLeft X₃ (whiskerLeft X₁ f₂) ≫
          (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫ (associator X₁ Y₂ X₃).hom := by
        have h1' : (braidIso (tensorObj X₁ X₂) X₃).hom =
            (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (braidIso X₂ X₃).hom ≫
              (associator X₁ X₃ X₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom X₂ ≫
              (associator X₃ X₁ X₂).hom := by
          have := congrArg (fun k => (associator X₁ X₂ X₃).hom ≫ k ≫ (associator X₃ X₁ X₂).hom) h1
          simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
            using this
        rw [h1']; simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (braidIso X₂ X₃).hom ≫
          (associator X₁ X₃ X₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom X₂ ≫
          whiskerLeft (tensorObj X₃ X₁) f₂ ≫ (associator X₃ X₁ Y₂).hom ≫
          (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫ (associator X₁ Y₂ X₃).hom := by
        slice_lhs 5 6 => rw [← associator_naturality_right]
        simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (braidIso X₂ X₃).hom ≫
          (associator X₁ X₃ X₂).inv ≫ whiskerLeft (tensorObj X₁ X₃) f₂ ≫
          whiskerRight (braidIso X₁ X₃).hom Y₂ ≫ (associator X₃ X₁ Y₂).hom ≫
          (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫ (associator X₁ Y₂ X₃).hom := by
        slice_lhs 4 5 => rw [← whisker_exchange]
        simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (braidIso X₂ X₃).hom ≫
          whiskerLeft X₁ (whiskerLeft X₃ f₂) ≫ (associator X₁ X₃ Y₂).inv ≫
          whiskerRight (braidIso X₁ X₃).hom Y₂ ≫ (associator X₃ X₁ Y₂).hom ≫
          (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫ (associator X₁ Y₂ X₃).hom := by
        have hnat' : (associator X₁ X₃ X₂).inv ≫ whiskerLeft (tensorObj X₁ X₃) f₂ =
            whiskerLeft X₁ (whiskerLeft X₃ f₂) ≫ (associator X₁ X₃ Y₂).inv := by
          have := congrArg
            (fun k => (associator X₁ X₃ X₂).inv ≫ k ≫ (associator X₁ X₃ Y₂).inv) hnat
          simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
            using this
        slice_lhs 3 4 => rw [hnat']
        simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ whiskerLeft X₁ (whiskerRight f₂ X₃) := by
        have h2' : (associator X₁ X₃ Y₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom Y₂ ≫
            (associator X₃ X₁ Y₂).hom ≫ (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫
            (associator X₁ Y₂ X₃).hom = whiskerLeft X₁ (braidIso X₃ Y₂).hom := by
          calc
            (associator X₁ X₃ Y₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom Y₂ ≫
                (associator X₃ X₁ Y₂).hom ≫ (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫
                (associator X₁ Y₂ X₃).hom
              = (whiskerLeft X₁ (braidIso X₃ Y₂).hom ≫ whiskerLeft X₁ (braidIso Y₂ X₃).hom) ≫
                  (associator X₁ X₃ Y₂).inv ≫ whiskerRight (braidIso X₁ X₃).hom Y₂ ≫
                  (associator X₃ X₁ Y₂).hom ≫ (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫
                  (associator X₁ Y₂ X₃).hom := by
                rw [← whiskerLeft_comp, braidIso_hom_hom, whiskerLeft_id, Category.id_comp]
            _ = whiskerLeft X₁ (braidIso X₃ Y₂).hom ≫
                  ((associator X₁ Y₂ X₃).inv ≫ (braidIso (tensorObj X₁ Y₂) X₃).hom ≫
                    (associator X₃ X₁ Y₂).inv) ≫
                  (associator X₃ X₁ Y₂).hom ≫ (braidIso X₃ (tensorObj X₁ Y₂)).hom ≫
                  (associator X₁ Y₂ X₃).hom := by
                simp only [Category.assoc]
                slice_lhs 2 4 => rw [← h2]
                simp only [Category.assoc]
            _ = whiskerLeft X₁ (braidIso X₃ Y₂).hom := by
                simp only [Category.assoc, Iso.inv_hom_id_assoc]
                slice_lhs 3 4 => rw [braidIso_hom_hom]
                simp only [Category.id_comp, Iso.inv_hom_id, Category.comp_id]
        slice_lhs 4 8 => rw [h2']
        simp only [← whiskerLeft_comp, whiskerRight]

private theorem associator_naturality_left {X₁ Y₁ : IntObj C} (f₁ : X₁ ⟶ Y₁) (X₂ X₃ : IntObj C) :
    whiskerRight (whiskerRight f₁ X₂) X₃ ≫ (associator Y₁ X₂ X₃).hom =
      (associator X₁ X₂ X₃).hom ≫ whiskerRight f₁ (tensorObj X₂ X₃) := by
  have h1 := braidIso_hexagon_forward X₁ X₂ X₃
  have h2 := braidIso_hexagon_forward Y₁ X₂ X₃
  have h1' : whiskerRight (braidIso X₁ X₂).hom X₃ ≫ (associator X₂ X₁ X₃).hom =
      (associator X₁ X₂ X₃).hom ≫ (braidIso X₁ (tensorObj X₂ X₃)).hom ≫
        (associator X₂ X₃ X₁).hom ≫ whiskerLeft X₂ (braidIso X₃ X₁).hom := by
    have := congrArg (· ≫ whiskerLeft X₂ (braidIso X₃ X₁).hom) h1.symm
    simpa only [Category.assoc, ← whiskerLeft_comp, braidIso_hom_hom, whiskerLeft_id,
      Category.comp_id] using this
  have h2' : whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
      whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom =
      (associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom := by
    have hstep := congrArg
      (fun k => (associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom ≫
        (associator Y₁ X₂ X₃).inv ≫ k ≫ whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫
        (associator X₂ Y₁ X₃).inv ≫ whiskerRight (braidIso X₂ Y₁).hom X₃ ≫
        (associator Y₁ X₂ X₃).hom) h2
    have hL : (associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom ≫
        (associator Y₁ X₂ X₃).inv ≫
        ((associator Y₁ X₂ X₃).hom ≫ (braidIso Y₁ (tensorObj X₂ X₃)).hom ≫
          (associator X₂ X₃ Y₁).hom) = 𝟙 _ := by
      simp only [Iso.inv_hom_id_assoc]
      slice_lhs 2 3 => rw [braidIso_hom_hom]
      simp only [Category.id_comp, Iso.inv_hom_id]
    have hR : (whiskerRight (braidIso Y₁ X₂).hom X₃ ≫ (associator X₂ Y₁ X₃).hom ≫
        whiskerLeft X₂ (braidIso Y₁ X₃).hom) ≫
        (whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
          whiskerRight (braidIso X₂ Y₁).hom X₃) = 𝟙 _ := by
      simp only [Category.assoc]
      slice_lhs 3 4 => rw [← whiskerLeft_comp, braidIso_hom_hom, whiskerLeft_id]
      simp only [Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight, braidIso_hom_hom,
        id_whiskerRight]
    have hstep' : whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
        whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom =
        (associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom ≫
        (associator Y₁ X₂ X₃).inv ≫ (associator Y₁ X₂ X₃).hom := by
      calc
        whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
            whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom
          = ((associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom ≫
              (associator Y₁ X₂ X₃).inv ≫
              ((associator Y₁ X₂ X₃).hom ≫ (braidIso Y₁ (tensorObj X₂ X₃)).hom ≫
                (associator X₂ X₃ Y₁).hom)) ≫
            whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
            whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom := by
            rw [hL, Category.id_comp]
        _ = (associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom ≫
            (associator Y₁ X₂ X₃).inv ≫
            ((whiskerRight (braidIso Y₁ X₂).hom X₃ ≫ (associator X₂ Y₁ X₃).hom ≫
              whiskerLeft X₂ (braidIso Y₁ X₃).hom) ≫
              (whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
                whiskerRight (braidIso X₂ Y₁).hom X₃)) ≫
            (associator Y₁ X₂ X₃).hom := by
            simpa only [Category.assoc] using hstep
        _ = _ := by rw [hR, Category.id_comp]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hstep'
  have hm := associator_naturality_middle X₂ f₁ X₃
  have hm' : (associator X₂ X₁ X₃).inv ≫ whiskerRight (whiskerLeft X₂ f₁) X₃ =
      whiskerLeft X₂ (whiskerRight f₁ X₃) ≫ (associator X₂ Y₁ X₃).inv := by
    have := congrArg
      (fun k => (associator X₂ X₁ X₃).inv ≫ k ≫ (associator X₂ Y₁ X₃).inv) hm
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using this
  calc
    whiskerRight (whiskerRight f₁ X₂) X₃ ≫ (associator Y₁ X₂ X₃).hom
      = whiskerRight (braidIso X₁ X₂).hom X₃ ≫ (associator X₂ X₁ X₃).hom ≫
          ((associator X₂ X₁ X₃).inv ≫ whiskerRight (whiskerLeft X₂ f₁) X₃) ≫
          whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom := by
        have hw : whiskerRight f₁ X₂ =
            (braidIso X₁ X₂).hom ≫ whiskerLeft X₂ f₁ ≫ (braidIso X₂ Y₁).hom := rfl
        rw [hw]
        simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = ((associator X₁ X₂ X₃).hom ≫ (braidIso X₁ (tensorObj X₂ X₃)).hom ≫
          (associator X₂ X₃ X₁).hom ≫ whiskerLeft X₂ (braidIso X₃ X₁).hom) ≫
          (whiskerLeft X₂ (whiskerRight f₁ X₃) ≫ (associator X₂ Y₁ X₃).inv) ≫
          whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom := by
        rw [← Category.assoc (whiskerRight (braidIso X₁ X₂).hom X₃), h1', hm']
    _ = (associator X₁ X₂ X₃).hom ≫ (braidIso X₁ (tensorObj X₂ X₃)).hom ≫
          (associator X₂ X₃ X₁).hom ≫
          whiskerLeft X₂ ((braidIso X₃ X₁).hom ≫ whiskerRight f₁ X₃) ≫
          (associator X₂ Y₁ X₃).inv ≫ whiskerRight (braidIso X₂ Y₁).hom X₃ ≫
          (associator Y₁ X₂ X₃).hom := by
        simp only [Category.assoc]
        slice_lhs 4 5 => rw [← whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ (braidIso X₁ (tensorObj X₂ X₃)).hom ≫
          ((associator X₂ X₃ X₁).hom ≫ whiskerLeft X₂ (whiskerLeft X₃ f₁)) ≫
          (whiskerLeft X₂ (braidIso X₃ Y₁).hom ≫ (associator X₂ Y₁ X₃).inv ≫
            whiskerRight (braidIso X₂ Y₁).hom X₃ ≫ (associator Y₁ X₂ X₃).hom) := by
        rw [← braidIso_naturality_right, whiskerLeft_comp]
        simp only [Category.assoc]
    _ = (associator X₁ X₂ X₃).hom ≫ (braidIso X₁ (tensorObj X₂ X₃)).hom ≫
          (whiskerLeft (tensorObj X₂ X₃) f₁ ≫ (associator X₂ X₃ Y₁).hom) ≫
          ((associator X₂ X₃ Y₁).inv ≫ (braidIso (tensorObj X₂ X₃) Y₁).hom) := by
        rw [← associator_naturality_right, h2']
    _ = _ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rfl

theorem leftUnitor_naturality {X Y : IntObj C} (f : X ⟶ Y) :
    whiskerLeft tensorUnit f ≫ (leftUnitor Y).hom = (leftUnitor X).hom ≫ f := by
  unfold leftUnitor splitIso
  rw [comp_splitHom, splitHom_comp]
  unfold whiskerLeft
  set f' : X.pos ⊗ Y.neg ⟶ Y.pos ⊗ X.neg := f
  change (𝟙_ C ⊗ X.pos) ◁ (ρ_ Y.neg).inv ≫
      ((α_ (𝟙_ C) X.pos (Y.neg ⊗ 𝟙_ C)).hom ≫
        𝟙_ C ◁ ((α_ X.pos Y.neg (𝟙_ C)).inv ≫ f' ▷ 𝟙_ C ≫ (α_ Y.pos X.neg (𝟙_ C)).hom) ≫
        (α_ (𝟙_ C) Y.pos (X.neg ⊗ 𝟙_ C)).inv) ≫
      (λ_ Y.pos).hom ▷ (X.neg ⊗ 𝟙_ C) =
    (λ_ X.pos).hom ▷ Y.neg ≫ f' ≫ Y.pos ◁ (ρ_ X.neg).inv
  monoidal

theorem rightUnitor_naturality {X Y : IntObj C} (f : X ⟶ Y) :
    whiskerRight f tensorUnit ≫ (rightUnitor Y).hom = (rightUnitor X).hom ≫ f := by
  have hlu (Z : IntObj C) : (braidIso Z tensorUnit).hom ≫ (leftUnitor Z).hom =
      (rightUnitor Z).hom := by
    unfold braidIso leftUnitor rightUnitor splitIso
    dsimp only
    rw [splitHom_comp_splitHom]
    congr 1
    · exact braiding_leftUnitor Z.pos
    · dsimp only [Iso.symm_hom]
      rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
      exact braiding_leftUnitor Z.neg
  calc
    whiskerRight f tensorUnit ≫ (rightUnitor Y).hom
      = (braidIso X tensorUnit).hom ≫ whiskerLeft tensorUnit f ≫
          ((braidIso tensorUnit Y).hom ≫ (rightUnitor Y).hom) := by
        unfold whiskerRight; simp only [Category.assoc]
    _ = (braidIso X tensorUnit).hom ≫ whiskerLeft tensorUnit f ≫ (leftUnitor Y).hom := by
        have hY : (braidIso tensorUnit Y).hom ≫ (rightUnitor Y).hom = (leftUnitor Y).hom := by
          rw [← hlu Y, ← Category.assoc, braidIso_hom_hom, Category.id_comp]
        rw [hY]
    _ = (braidIso X tensorUnit).hom ≫ (leftUnitor X).hom ≫ f := by
        rw [leftUnitor_naturality]
    _ = (rightUnitor X).hom ≫ f := by rw [← Category.assoc, hlu X]

instance : MonoidalCategoryStruct (IntObj C) where
  tensorObj := IntObj.tensorObj
  whiskerLeft X _ _ f := IntObj.whiskerLeft X f
  whiskerRight f W := IntObj.whiskerRight f W
  tensorHom f₁ f₂ := IntObj.tensorHom f₁ f₂
  tensorUnit := IntObj.tensorUnit
  associator := IntObj.associator
  leftUnitor := IntObj.leftUnitor
  rightUnitor := IntObj.rightUnitor

instance : MonoidalCategory (IntObj C) where
  tensorHom_def f₁ f₂ := by
    change IntObj.tensorHom f₁ f₂ = IntObj.whiskerRight f₁ _ ≫ IntObj.whiskerLeft _ f₂
    rw [← IntObj.whisker_exchange, IntObj.whiskerLeft_comp_whiskerRight]
  id_tensorHom_id X₁ X₂ := by
    change IntObj.tensorHom (𝟙 X₁) (𝟙 X₂) = 𝟙 (IntObj.tensorObj X₁ X₂)
    rw [← IntObj.whiskerLeft_comp_whiskerRight, IntObj.whiskerLeft_id, IntObj.id_whiskerRight,
      Category.id_comp]
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := by
    change IntObj.tensorHom f₁ f₂ ≫ IntObj.tensorHom g₁ g₂ =
      IntObj.tensorHom (f₁ ≫ g₁) (f₂ ≫ g₂)
    simp only [← IntObj.whiskerLeft_comp_whiskerRight, IntObj.whiskerLeft_comp,
      IntObj.comp_whiskerRight, Category.assoc]
    congr 1
    rw [← Category.assoc (IntObj.whiskerRight f₁ _), ← IntObj.whisker_exchange, Category.assoc]
  whiskerLeft_id := IntObj.whiskerLeft_id
  id_whiskerRight := IntObj.id_whiskerRight
  associator_naturality f₁ f₂ f₃ := by
    change IntObj.tensorHom (IntObj.tensorHom f₁ f₂) f₃ ≫ (IntObj.associator _ _ _).hom =
      (IntObj.associator _ _ _).hom ≫ IntObj.tensorHom f₁ (IntObj.tensorHom f₂ f₃)
    simp only [← IntObj.whiskerLeft_comp_whiskerRight, IntObj.whiskerLeft_comp,
      IntObj.comp_whiskerRight, Category.assoc]
    rw [IntObj.associator_naturality_left]
    slice_lhs 2 3 => rw [IntObj.associator_naturality_middle]
    simp only [← Category.assoc]
    rw [IntObj.associator_naturality_right]
  leftUnitor_naturality := IntObj.leftUnitor_naturality
  rightUnitor_naturality := IntObj.rightUnitor_naturality
  pentagon W X Y Z := by
    change IntObj.whiskerRight (IntObj.associator W X Y).hom Z ≫
        (IntObj.associator W (IntObj.tensorObj X Y) Z).hom ≫
        IntObj.whiskerLeft W (IntObj.associator X Y Z).hom =
      (IntObj.associator (IntObj.tensorObj W X) Y Z).hom ≫
        (IntObj.associator W X (IntObj.tensorObj Y Z)).hom
    unfold IntObj.associator splitIso
    dsimp only
    rw [IntObj.whiskerRight_splitHom, IntObj.whiskerLeft_splitHom]
    simp only [splitHom_comp_splitHom]
    congr 1
    · exact MonoidalCategory.pentagon W.pos X.pos Y.pos Z.pos
    · simpa only [Category.assoc] using MonoidalCategory.pentagon Z.neg Y.neg X.neg W.neg
  triangle X Y := by
    change (IntObj.associator X IntObj.tensorUnit Y).hom ≫
        IntObj.whiskerLeft X (IntObj.leftUnitor Y).hom =
      IntObj.whiskerRight (IntObj.rightUnitor X).hom Y
    unfold IntObj.associator IntObj.leftUnitor IntObj.rightUnitor splitIso
    dsimp only
    rw [IntObj.whiskerLeft_splitHom, IntObj.whiskerRight_splitHom, splitHom_comp_splitHom]
    congr 1
    · exact MonoidalCategory.triangle X.pos Y.pos
    · dsimp only [Iso.symm_hom, Iso.symm_inv]
      monoidal

instance : BraidedCategory (IntObj C) where
  braiding := IntObj.braidIso
  braiding_naturality_left := IntObj.braidIso_naturality_left
  braiding_naturality_right := IntObj.braidIso_naturality_right
  hexagon_forward := IntObj.braidIso_hexagon_forward
  hexagon_reverse := IntObj.braidIso_hexagon_reverse

instance : SymmetricCategory (IntObj C) where
  symmetry := IntObj.braidIso_hom_hom

/-! ### Compact Closed Structure (`RightRigidCategory (IntObj C)`) -/

/-- Dual object `(X⁺, X⁻)ᘁ := (X⁻, X⁺)` in `IntObj C`. -/
abbrev dual (X : IntObj C) : IntObj C := ⟨X.neg, X.pos⟩

/-- Coevaluation `η : 𝟙 ⟶ X ⊗ Xᘁ` in `IntObj C` (braiding-free!). -/
def coeval (X : IntObj C) : tensorUnit ⟶ tensorObj X (dual X) :=
  ((λ_ (X.pos ⊗ X.neg)).hom ≫ (ρ_ (X.pos ⊗ X.neg)).inv :
    𝟙_ C ⊗ (X.pos ⊗ X.neg) ⟶ (X.pos ⊗ X.neg) ⊗ 𝟙_ C)

/-- Evaluation `ε : Xᘁ ⊗ X ⟶ 𝟙` in `IntObj C` (braiding-free!). -/
def eval (X : IntObj C) : tensorObj (dual X) X ⟶ tensorUnit :=
  ((ρ_ (X.neg ⊗ X.pos)).hom ≫ (λ_ (X.neg ⊗ X.pos)).inv :
    (X.neg ⊗ X.pos) ⊗ 𝟙_ C ⟶ 𝟙_ C ⊗ (X.neg ⊗ X.pos))

omit [TracedSymmetricCategory C] in
private theorem braid_unit_hom (W : C) :
    (β_ W (𝟙_ C)).hom = (ρ_ W).hom ≫ (λ_ W).inv := by
  rw [Iso.eq_comp_inv]
  exact braiding_leftUnitor W

omit [TracedSymmetricCategory C] in
private theorem braid_unit_inv (W : C) :
    (β_ W (𝟙_ C)).inv = (λ_ W).hom ≫ (ρ_ W).inv := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding, Iso.eq_comp_inv]
  exact braiding_rightUnitor W

omit [TracedSymmetricCategory C] in
/-- 4-wire helper for `snake1_wiring`: moving `B₁` past `B₂ ⊗ W`, then `A ⊗ B₂` past `W`,
then swapping `B₂` and `B₁` simply moves `W` past `(A ⊗ B) ⊗ B`! -/
private theorem snake1_steps123 (A B W : C) :
    (α_ (A ⊗ B) B W).hom ≫
      (swap23 A B (B ⊗ W)).hom ≫
      ((α_ A B W).inv ≫ (β_ (A ⊗ B) W).hom ≫ (α_ W A B).inv) ▷ B ≫
      (swap23 (W ⊗ A) B B).hom =
    (β_ ((A ⊗ B) ⊗ B) W).hom ≫ (α_ W (A ⊗ B) B).inv ≫ (α_ W A B).inv ▷ B := by
  have hhex1 : (β_ B (B ⊗ W)).hom =
      (α_ B B W).inv ≫ (β_ B B).hom ▷ W ≫ (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫
        (α_ B W B).inv := by
    calc
      (β_ B (B ⊗ W)).hom
        = (α_ B B W).inv ≫ ((α_ B B W).hom ≫ (β_ B (B ⊗ W)).hom ≫ (α_ B W B).hom) ≫
            (α_ B W B).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hhex2 : (β_ (A ⊗ B) W).hom =
      (α_ A B W).hom ≫ A ◁ (β_ B W).hom ≫ (α_ A W B).inv ≫ (β_ A W).hom ▷ B ≫
        (α_ W A B).hom := by
    calc
      (β_ (A ⊗ B) W).hom
        = (α_ A B W).hom ≫ ((α_ A B W).inv ≫ (β_ (A ⊗ B) W).hom ≫ (α_ W A B).inv) ≫
            (α_ W A B).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have hhexR : (β_ ((A ⊗ B) ⊗ B) W).hom =
      (α_ (A ⊗ B) B W).hom ≫ (A ⊗ B) ◁ (β_ B W).hom ≫ (α_ (A ⊗ B) W B).inv ≫
        (β_ (A ⊗ B) W).hom ▷ B ≫ (α_ W (A ⊗ B) B).hom := by
    calc
      (β_ ((A ⊗ B) ⊗ B) W).hom
        = (α_ (A ⊗ B) B W).hom ≫
            ((α_ (A ⊗ B) B W).inv ≫ (β_ ((A ⊗ B) ⊗ B) W).hom ≫ (α_ W (A ⊗ B) B).inv) ≫
            (α_ W (A ⊗ B) B).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have hnat : (β_ B B).hom ▷ W ≫ (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫ (α_ B W B).inv ≫
        (β_ B W).hom ▷ B ≫ (α_ W B B).hom =
      (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫ (α_ B W B).inv ≫ (β_ B W).hom ▷ B ≫
        (α_ W B B).hom ≫ W ◁ (β_ B B).hom := by
    have hBBW : (β_ (B ⊗ B) W).hom =
        (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫ (α_ B W B).inv ≫ (β_ B W).hom ▷ B ≫
          (α_ W B B).hom := by
      calc
        (β_ (B ⊗ B) W).hom
          = (α_ B B W).hom ≫ ((α_ B B W).inv ≫ (β_ (B ⊗ B) W).hom ≫ (α_ W B B).inv) ≫
              (α_ W B B).hom := by simp
        _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
    simpa only [hBBW, Category.assoc] using braiding_naturality_left (β_ B B).hom W
  unfold swap23
  simp only [Category.assoc]
  rw [hhex1, hhexR, hhex2]
  calc
    (α_ (A ⊗ B) B W).hom ≫ (α_ A B (B ⊗ W)).hom ≫
        A ◁ ((α_ B B W).inv ≫ (β_ B B).hom ▷ W ≫ (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫
          (α_ B W B).inv) ≫
        (α_ A (B ⊗ W) B).inv ≫
        ((α_ A B W).inv ≫ ((α_ A B W).hom ≫ A ◁ (β_ B W).hom ≫ (α_ A W B).inv ≫
          (β_ A W).hom ▷ B ≫ (α_ W A B).hom) ≫ (α_ W A B).inv) ▷ B ≫
        (α_ (W ⊗ A) B B).hom ≫ (W ⊗ A) ◁ (β_ B B).hom ≫ (α_ (W ⊗ A) B B).inv
      = (α_ (A ⊗ B) B W).hom ≫ (α_ A B (B ⊗ W)).hom ≫
          A ◁ ((α_ B B W).inv ≫
            ((β_ B B).hom ▷ W ≫ (α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫ (α_ B W B).inv ≫
              (β_ B W).hom ▷ B ≫ (α_ W B B).hom) ≫
            (α_ W B B).inv) ≫
          (α_ A (W ⊗ B) B).inv ≫ ((α_ A W B).inv ≫ (β_ A W).hom ▷ B) ▷ B ≫
          (α_ (W ⊗ A) B B).hom ≫ (W ⊗ A) ◁ (β_ B B).hom ≫ (α_ (W ⊗ A) B B).inv := by monoidal
    _ = (α_ (A ⊗ B) B W).hom ≫ (α_ A B (B ⊗ W)).hom ≫
          A ◁ ((α_ B B W).inv ≫
            ((α_ B B W).hom ≫ B ◁ (β_ B W).hom ≫ (α_ B W B).inv ≫ (β_ B W).hom ▷ B ≫
              (α_ W B B).hom ≫ W ◁ (β_ B B).hom) ≫
            (α_ W B B).inv) ≫
          (α_ A (W ⊗ B) B).inv ≫ ((α_ A W B).inv ≫ (β_ A W).hom ▷ B) ▷ B ≫
          (α_ (W ⊗ A) B B).hom ≫ (W ⊗ A) ◁ (β_ B B).hom ≫ (α_ (W ⊗ A) B B).inv := by rw [hnat]
    _ = (α_ (A ⊗ B) B W).hom ≫ (A ⊗ B) ◁ (β_ B W).hom ≫ (α_ (A ⊗ B) W B).inv ≫
          ((α_ A B W).hom ≫ A ◁ (β_ B W).hom ≫ (α_ A W B).inv) ▷ B ≫
          (α_ (A ⊗ W) B B).hom ≫
          ((A ⊗ W) ◁ (β_ B B).hom ≫ (β_ A W).hom ▷ (B ⊗ B)) ≫
          (W ⊗ A) ◁ (β_ B B).hom ≫ (α_ (W ⊗ A) B B).inv := by monoidal
    _ = (α_ (A ⊗ B) B W).hom ≫ (A ⊗ B) ◁ (β_ B W).hom ≫ (α_ (A ⊗ B) W B).inv ≫
          ((α_ A B W).hom ≫ A ◁ (β_ B W).hom ≫ (α_ A W B).inv) ▷ B ≫
          (α_ (A ⊗ W) B B).hom ≫
          ((β_ A W).hom ▷ (B ⊗ B) ≫ (W ⊗ A) ◁ (β_ B B).hom) ≫
          (W ⊗ A) ◁ (β_ B B).hom ≫ (α_ (W ⊗ A) B B).inv := by
        rw [MonoidalCategory.whisker_exchange]
    _ = (α_ (A ⊗ B) B W).hom ≫ (A ⊗ B) ◁ (β_ B W).hom ≫ (α_ (A ⊗ B) W B).inv ≫
          ((α_ A B W).hom ≫ A ◁ (β_ B W).hom ≫ (α_ A W B).inv ≫ (β_ A W).hom ▷ B ≫
            (α_ W A B).hom) ▷ B ≫
          (α_ W A B).inv ▷ B ≫ (α_ (W ⊗ A) B B).hom ≫
          (W ⊗ A) ◁ ((β_ B B).hom ≫ (β_ B B).hom) ≫ (α_ (W ⊗ A) B B).inv := by monoidal
    _ = _ := by
          rw [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp]
          monoidal

omit [TracedSymmetricCategory C] in
private theorem snake1_wiring (A B : C) :
    (α_ (A ⊗ B) B (A ⊗ B)).hom ≫
      (swap23 A B (B ⊗ (A ⊗ B))).hom ≫
      ((α_ A B (A ⊗ B)).inv ≫ (β_ (A ⊗ B) (A ⊗ B)).hom ≫ (α_ (A ⊗ B) A B).inv) ▷ B ≫
      (swap23 ((A ⊗ B) ⊗ A) B B).hom ≫
      ((α_ A B A).hom ▷ B ≫ (α_ A (B ⊗ A) B).hom ≫ A ◁ (α_ B A B).hom) ▷ B ≫
      (swap23 A (B ⊗ (A ⊗ B)) B).hom ≫
      (α_ (A ⊗ B) B (A ⊗ B)).inv =
    (β_ (A ⊗ B) B).hom ▷ (A ⊗ B) ≫
      (swap23 B (A ⊗ B) (A ⊗ B)).hom ≫
      ((α_ B A B).inv ≫ (β_ B A).hom ▷ B) ▷ (A ⊗ B) := by
  have hs := snake1_steps123 A B (A ⊗ B)
  have hLHS :
      (α_ (A ⊗ B) B (A ⊗ B)).hom ≫
        (swap23 A B (B ⊗ (A ⊗ B))).hom ≫
        ((α_ A B (A ⊗ B)).inv ≫ (β_ (A ⊗ B) (A ⊗ B)).hom ≫ (α_ (A ⊗ B) A B).inv) ▷ B ≫
        (swap23 ((A ⊗ B) ⊗ A) B B).hom ≫
        ((α_ A B A).hom ▷ B ≫ (α_ A (B ⊗ A) B).hom ≫ A ◁ (α_ B A B).hom) ▷ B ≫
        (swap23 A (B ⊗ (A ⊗ B)) B).hom ≫
        (α_ (A ⊗ B) B (A ⊗ B)).inv =
      (β_ ((A ⊗ B) ⊗ B) (A ⊗ B)).hom ≫
        ((α_ A B ((A ⊗ B) ⊗ B)).hom ≫ A ◁ (α_ B (A ⊗ B) B).inv ≫ (α_ A (B ⊗ (A ⊗ B)) B).inv) ≫
        (swap23 A (B ⊗ (A ⊗ B)) B).hom ≫
        (α_ (A ⊗ B) B (A ⊗ B)).inv := by
    have hstep := congrArg
      (· ≫ ((α_ A B A).hom ▷ B ≫ (α_ A (B ⊗ A) B).hom ≫ A ◁ (α_ B A B).hom) ▷ B ≫
        (swap23 A (B ⊗ (A ⊗ B)) B).hom ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv) hs
    simp only [Category.assoc] at hstep
    rw [hstep]
    monoidal
  rw [hLHS]
  have hB : (β_ B (A ⊗ B)).hom =
      (α_ B A B).inv ≫ (β_ B A).hom ▷ B ≫ (α_ A B B).hom ≫ A ◁ (β_ B B).hom ≫
        (α_ A B B).inv := by
    calc
      (β_ B (A ⊗ B)).hom
        = (α_ B A B).inv ≫ ((α_ B A B).hom ≫ (β_ B (A ⊗ B)).hom ≫ (α_ A B B).hom) ≫
            (α_ A B B).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hC : (β_ (B ⊗ (A ⊗ B)) B).hom =
      (α_ B (A ⊗ B) B).hom ≫ B ◁ (β_ (A ⊗ B) B).hom ≫ (α_ B B (A ⊗ B)).inv ≫
        (β_ B B).hom ▷ (A ⊗ B) ≫ (α_ B B (A ⊗ B)).hom := by
    calc
      (β_ (B ⊗ (A ⊗ B)) B).hom
        = (α_ B (A ⊗ B) B).hom ≫
            ((α_ B (A ⊗ B) B).inv ≫ (β_ (B ⊗ (A ⊗ B)) B).hom ≫ (α_ B B (A ⊗ B)).inv) ≫
            (α_ B B (A ⊗ B)).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have hD : (β_ (B ⊗ (A ⊗ B)) (A ⊗ B)).hom =
      (α_ B (A ⊗ B) (A ⊗ B)).hom ≫ B ◁ (β_ (A ⊗ B) (A ⊗ B)).hom ≫
        (α_ B (A ⊗ B) (A ⊗ B)).inv ≫ (β_ B (A ⊗ B)).hom ▷ (A ⊗ B) ≫
        (α_ (A ⊗ B) B (A ⊗ B)).hom := by
    calc
      (β_ (B ⊗ (A ⊗ B)) (A ⊗ B)).hom
        = (α_ B (A ⊗ B) (A ⊗ B)).hom ≫
            ((α_ B (A ⊗ B) (A ⊗ B)).inv ≫ (β_ (B ⊗ (A ⊗ B)) (A ⊗ B)).hom ≫
              (α_ (A ⊗ B) B (A ⊗ B)).inv) ≫
            (α_ (A ⊗ B) B (A ⊗ B)).hom := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  unfold swap23
  simp only [Category.assoc]
  rw [hC]
  calc
    (β_ ((A ⊗ B) ⊗ B) (A ⊗ B)).hom ≫ (α_ A B ((A ⊗ B) ⊗ B)).hom ≫ A ◁ (α_ B (A ⊗ B) B).inv ≫
        (α_ A (B ⊗ (A ⊗ B)) B).inv ≫ (α_ A (B ⊗ (A ⊗ B)) B).hom ≫
        A ◁ ((α_ B (A ⊗ B) B).hom ≫ B ◁ (β_ (A ⊗ B) B).hom ≫ (α_ B B (A ⊗ B)).inv ≫
          (β_ B B).hom ▷ (A ⊗ B) ≫ (α_ B B (A ⊗ B)).hom) ≫
        (α_ A B (B ⊗ (A ⊗ B))).inv ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv
      = ((β_ ((A ⊗ B) ⊗ B) (A ⊗ B)).hom ≫ (A ⊗ B) ◁ (β_ (A ⊗ B) B).hom) ≫
          (α_ A B (B ⊗ (A ⊗ B))).hom ≫ A ◁ (α_ B B (A ⊗ B)).inv ≫
          A ◁ ((β_ B B).hom ▷ (A ⊗ B)) ≫ A ◁ (α_ B B (A ⊗ B)).hom ≫
          (α_ A B (B ⊗ (A ⊗ B))).inv ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv := by monoidal
    _ = ((β_ (A ⊗ B) B).hom ▷ (A ⊗ B) ≫ (β_ (B ⊗ (A ⊗ B)) (A ⊗ B)).hom) ≫
          (α_ A B (B ⊗ (A ⊗ B))).hom ≫ A ◁ (α_ B B (A ⊗ B)).inv ≫
          A ◁ ((β_ B B).hom ▷ (A ⊗ B)) ≫ A ◁ (α_ B B (A ⊗ B)).hom ≫
          (α_ A B (B ⊗ (A ⊗ B))).inv ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv := by
        rw [← braiding_naturality_left]
    _ = (β_ (A ⊗ B) B).hom ▷ (A ⊗ B) ≫
          (α_ B (A ⊗ B) (A ⊗ B)).hom ≫ B ◁ (β_ (A ⊗ B) (A ⊗ B)).hom ≫
          (α_ B (A ⊗ B) (A ⊗ B)).inv ≫
          ((α_ B A B).inv ≫ (β_ B A).hom ▷ B) ▷ (A ⊗ B) ≫
          (α_ A B B).hom ▷ (A ⊗ B) ≫ (α_ A (B ⊗ B) (A ⊗ B)).hom ≫
          A ◁ (((β_ B B).hom ≫ (β_ B B).hom) ▷ (A ⊗ B) ≫ (α_ B B (A ⊗ B)).hom) ≫
          (α_ A B (B ⊗ (A ⊗ B))).inv ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv := by
        rw [hD, hB]
        monoidal
    _ = _ := by
        rw [SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.id_comp]
        monoidal

omit [TracedSymmetricCategory C] in
/-- 4-wire helper for `snake2_wiring`: swapping `A₃` and `A₁`, then moving `V` past `B ⊗ A₁`,
then moving `A₁ ⊗ V` past `A₃` simply moves `V` past `(B ⊗ A) ⊗ A`! -/
private theorem snake2_steps345 (V B A : C) :
    (swap23 (V ⊗ B) A A).hom ≫
      ((α_ V B A).hom ≫ (β_ V (B ⊗ A)).hom ≫ (α_ B A V).hom) ▷ A ≫
      (swap23 B (A ⊗ V) A).hom =
    (α_ V B A).hom ▷ A ≫ (α_ V (B ⊗ A) A).hom ≫ (β_ V ((B ⊗ A) ⊗ A)).hom ≫
      (α_ (B ⊗ A) A V).hom := by
  have h1 : (β_ (A ⊗ V) A).hom =
      (α_ A V A).hom ≫ A ◁ (β_ V A).hom ≫ (α_ A A V).inv ≫ (β_ A A).hom ▷ V ≫
        (α_ A A V).hom := by
    calc
      (β_ (A ⊗ V) A).hom
        = (α_ A V A).hom ≫ ((α_ A V A).inv ≫ (β_ (A ⊗ V) A).hom ≫ (α_ A A V).inv) ≫
            (α_ A A V).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have h2 : (β_ V ((B ⊗ A) ⊗ A)).hom =
      (α_ V (B ⊗ A) A).inv ≫ (β_ V (B ⊗ A)).hom ▷ A ≫ (α_ (B ⊗ A) V A).hom ≫
        (B ⊗ A) ◁ (β_ V A).hom ≫ (α_ (B ⊗ A) A V).inv := by
    calc
      (β_ V ((B ⊗ A) ⊗ A)).hom
        = (α_ V (B ⊗ A) A).inv ≫
            ((α_ V (B ⊗ A) A).hom ≫ (β_ V ((B ⊗ A) ⊗ A)).hom ≫ (α_ (B ⊗ A) A V).hom) ≫
            (α_ (B ⊗ A) A V).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hnat : (α_ V B A).hom ▷ A ≫ (α_ V (B ⊗ A) A).hom ≫ V ◁ (α_ B A A).hom ≫
        V ◁ B ◁ (β_ A A).hom ≫ V ◁ (α_ B A A).inv ≫ (α_ V (B ⊗ A) A).inv ≫
        (β_ V (B ⊗ A)).hom ▷ A ≫ (α_ (B ⊗ A) V A).hom ≫ (B ⊗ A) ◁ (β_ V A).hom =
      (α_ V B A).hom ▷ A ≫ (β_ V (B ⊗ A)).hom ▷ A ≫ (α_ (B ⊗ A) V A).hom ≫
        (B ⊗ A) ◁ (β_ V A).hom ≫ (α_ (B ⊗ A) A V).inv ≫ (α_ B A A).hom ▷ V ≫
        (B ◁ (β_ A A).hom) ▷ V ≫ (α_ B A A).inv ▷ V ≫ (α_ (B ⊗ A) A V).hom := by
    have hV : V ◁ ((α_ B A A).hom ≫ B ◁ (β_ A A).hom ≫ (α_ B A A).inv) ≫
          (β_ V ((B ⊗ A) ⊗ A)).hom =
        (β_ V ((B ⊗ A) ⊗ A)).hom ≫
          ((α_ B A A).hom ≫ B ◁ (β_ A A).hom ≫ (α_ B A A).inv) ▷ V :=
      braiding_naturality_right V _
    rw [h2] at hV
    have hV' := congrArg
      (fun k => (α_ V B A).hom ▷ A ≫ (α_ V (B ⊗ A) A).hom ≫ k ≫ (α_ (B ⊗ A) A V).hom) hV
    simpa only [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.comp_whiskerRight,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
      Category.comp_id] using hV'
  unfold swap23
  simp only [Category.assoc]
  rw [h1, h2]
  calc
    (α_ (V ⊗ B) A A).hom ≫ (V ⊗ B) ◁ (β_ A A).hom ≫ (α_ (V ⊗ B) A A).inv ≫
        ((α_ V B A).hom ≫ (β_ V (B ⊗ A)).hom ≫ (α_ B A V).hom) ▷ A ≫
        (α_ B (A ⊗ V) A).hom ≫
        B ◁ ((α_ A V A).hom ≫ A ◁ (β_ V A).hom ≫ (α_ A A V).inv ≫ (β_ A A).hom ▷ V ≫
          (α_ A A V).hom) ≫
        (α_ B A (A ⊗ V)).inv
      = ((α_ V B A).hom ▷ A ≫ (α_ V (B ⊗ A) A).hom ≫ V ◁ (α_ B A A).hom ≫
            V ◁ B ◁ (β_ A A).hom ≫ V ◁ (α_ B A A).inv ≫ (α_ V (B ⊗ A) A).inv ≫
            (β_ V (B ⊗ A)).hom ▷ A ≫ (α_ (B ⊗ A) V A).hom ≫ (B ⊗ A) ◁ (β_ V A).hom) ≫
          (α_ (B ⊗ A) A V).inv ≫ (α_ B A A).hom ▷ V ≫ (B ◁ (β_ A A).hom) ▷ V ≫
          (α_ B A A).inv ▷ V ≫ (α_ (B ⊗ A) A V).hom := by monoidal
    _ = ((α_ V B A).hom ▷ A ≫ (β_ V (B ⊗ A)).hom ▷ A ≫ (α_ (B ⊗ A) V A).hom ≫
            (B ⊗ A) ◁ (β_ V A).hom ≫ (α_ (B ⊗ A) A V).inv ≫ (α_ B A A).hom ▷ V ≫
            (B ◁ (β_ A A).hom) ▷ V ≫ (α_ B A A).inv ▷ V ≫ (α_ (B ⊗ A) A V).hom) ≫
          (α_ (B ⊗ A) A V).inv ≫ (α_ B A A).hom ▷ V ≫ (B ◁ (β_ A A).hom) ▷ V ≫
          (α_ B A A).inv ▷ V ≫ (α_ (B ⊗ A) A V).hom := by rw [hnat]
    _ = (α_ V B A).hom ▷ A ≫ (β_ V (B ⊗ A)).hom ▷ A ≫
          (α_ (B ⊗ A) V A).hom ≫ (B ⊗ A) ◁ (β_ V A).hom ≫ (α_ (B ⊗ A) A V).inv ≫
          (α_ B A A).hom ▷ V ≫ (B ◁ ((β_ A A).hom ≫ (β_ A A).hom)) ▷ V ≫
          (α_ B A A).inv ▷ V ≫ (α_ (B ⊗ A) A V).hom := by monoidal
    _ = _ := by
          rw [SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id,
            MonoidalCategory.id_whiskerRight, Category.id_comp]
          monoidal

omit [TracedSymmetricCategory C] in
private theorem snake2_wiring (B A : C) :
    (α_ (B ⊗ A) A (B ⊗ A)).hom ≫
      (swap23 B A (A ⊗ (B ⊗ A))).hom ≫
      (B ◁ (α_ A B A).inv ≫ (α_ B (A ⊗ B) A).inv ≫ (α_ B A B).inv ▷ A) ▷ A ≫
      (swap23 ((B ⊗ A) ⊗ B) A A).hom ≫
      ((α_ (B ⊗ A) B A).hom ≫ (β_ (B ⊗ A) (B ⊗ A)).hom ≫ (α_ B A (B ⊗ A)).hom) ▷ A ≫
      (swap23 B (A ⊗ (B ⊗ A)) A).hom ≫
      (α_ (B ⊗ A) A (B ⊗ A)).inv =
    ((swap23 B A A).hom ≫ (β_ (B ⊗ A) A).hom) ▷ (B ⊗ A) ≫
      (swap23 A (B ⊗ A) (B ⊗ A)).hom ≫
      (β_ A (B ⊗ A)).hom ▷ (B ⊗ A) := by
  have h345 := snake2_steps345 (B ⊗ A) B A
  have h1 : (β_ A (A ⊗ (B ⊗ A))).hom =
      (α_ A A (B ⊗ A)).inv ≫ (β_ A A).hom ▷ (B ⊗ A) ≫ (α_ A A (B ⊗ A)).hom ≫
        A ◁ (β_ A (B ⊗ A)).hom ≫ (α_ A (B ⊗ A) A).inv := by
    calc
      (β_ A (A ⊗ (B ⊗ A))).hom
        = (α_ A A (B ⊗ A)).inv ≫
            ((α_ A A (B ⊗ A)).hom ≫ (β_ A (A ⊗ (B ⊗ A))).hom ≫ (α_ A (B ⊗ A) A).hom) ≫
            (α_ A (B ⊗ A) A).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have h2 : (β_ (B ⊗ A) (A ⊗ (B ⊗ A))).hom =
      (α_ (B ⊗ A) A (B ⊗ A)).inv ≫ (β_ (B ⊗ A) A).hom ▷ (B ⊗ A) ≫
        (α_ A (B ⊗ A) (B ⊗ A)).hom ≫ A ◁ (β_ (B ⊗ A) (B ⊗ A)).hom ≫
        (α_ A (B ⊗ A) (B ⊗ A)).inv := by
    calc
      (β_ (B ⊗ A) (A ⊗ (B ⊗ A))).hom
        = (α_ (B ⊗ A) A (B ⊗ A)).inv ≫
            ((α_ (B ⊗ A) A (B ⊗ A)).hom ≫ (β_ (B ⊗ A) (A ⊗ (B ⊗ A))).hom ≫
              (α_ A (B ⊗ A) (B ⊗ A)).hom) ≫
            (α_ A (B ⊗ A) (B ⊗ A)).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hsub := congrArg
    (fun k => (α_ (B ⊗ A) A (B ⊗ A)).hom ≫ (swap23 B A (A ⊗ (B ⊗ A))).hom ≫
      (B ◁ (α_ A B A).inv ≫ (α_ B (A ⊗ B) A).inv ≫ (α_ B A B).inv ▷ A) ▷ A ≫
      k ≫ (α_ (B ⊗ A) A (B ⊗ A)).inv) h345
  simp only [Category.assoc] at hsub
  rw [hsub]
  unfold swap23
  simp only [Category.assoc]
  rw [h1]
  calc
    (α_ (B ⊗ A) A (B ⊗ A)).hom ≫
        (α_ B A (A ⊗ (B ⊗ A))).hom ≫
        B ◁ ((α_ A A (B ⊗ A)).inv ≫ (β_ A A).hom ▷ (B ⊗ A) ≫ (α_ A A (B ⊗ A)).hom ≫
          A ◁ (β_ A (B ⊗ A)).hom ≫ (α_ A (B ⊗ A) A).inv) ≫
        (α_ B (A ⊗ (B ⊗ A)) A).inv ≫
        (B ◁ (α_ A B A).inv ≫ (α_ B (A ⊗ B) A).inv ≫ (α_ B A B).inv ▷ A) ▷ A ≫
        (α_ (B ⊗ A) B A).hom ▷ A ≫ (α_ (B ⊗ A) (B ⊗ A) A).hom ≫
        (β_ (B ⊗ A) ((B ⊗ A) ⊗ A)).hom ≫
        (α_ (B ⊗ A) A (B ⊗ A)).hom ≫ (α_ (B ⊗ A) A (B ⊗ A)).inv
      = ((α_ B A A).hom ≫ B ◁ (β_ A A).hom ≫ (α_ B A A).inv) ▷ (B ⊗ A) ≫
          (α_ (B ⊗ A) A (B ⊗ A)).hom ≫
          ((B ⊗ A) ◁ (β_ A (B ⊗ A)).hom ≫ (β_ (B ⊗ A) ((B ⊗ A) ⊗ A)).hom) := by monoidal
    _ = ((α_ B A A).hom ≫ B ◁ (β_ A A).hom ≫ (α_ B A A).inv) ▷ (B ⊗ A) ≫
          (α_ (B ⊗ A) A (B ⊗ A)).hom ≫
          ((β_ (B ⊗ A) (A ⊗ (B ⊗ A))).hom ≫ (β_ A (B ⊗ A)).hom ▷ (B ⊗ A)) := by
        rw [braiding_naturality_right]
    _ = _ := by
        rw [h2]
        monoidal

theorem evaluation_coevaluation_int (X : IntObj C) :
    whiskerRight (coeval X) X ≫ (associator X (dual X) X).hom ≫ whiskerLeft X (eval X) =
      (leftUnitor X).hom ≫ (rightUnitor X).inv := by
  let A : C := X.pos
  let B : C := X.neg
  let f : tensorObj tensorUnit X ⟶ tensorObj (tensorObj X (dual X)) X :=
    whiskerRight (coeval X) X
  let g : tensorObj (tensorObj X (dual X)) X ⟶ tensorObj X tensorUnit :=
    (associator X (dual X) X).hom ≫ whiskerLeft X (eval X)
  have h1 : toC f =
      (λ_ A).hom ▷ (B ⊗ (A ⊗ B)) ≫ (α_ A B (A ⊗ B)).inv ≫ (β_ (A ⊗ B) (A ⊗ B)).hom ≫
        (α_ (A ⊗ B) A B).inv ≫ ((A ⊗ B) ⊗ A) ◁ (ρ_ B).inv := by
    dsimp only [f]
    rw [whiskerRight_eq_grp]
    unfold coeval grp
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, braid_unit_inv, Category.assoc]
    monoidal
  have h2 : toC g =
      (α_ A B A).hom ▷ (𝟙_ C ⊗ B) ≫ (A ⊗ (B ⊗ A)) ◁ (λ_ B).hom ≫ (α_ A (B ⊗ A) B).hom ≫
        (ρ_ A).inv ▷ ((B ⊗ A) ⊗ B) ≫ (A ⊗ 𝟙_ C) ◁ (α_ B A B).hom := by
    dsimp only [g]
    unfold associator splitIso
    rw [splitHom_comp]
    unfold whiskerLeft eval
    monoidal
  have hRHS : toC ((leftUnitor X).hom ≫ (rightUnitor X).inv) =
      ((λ_ A).hom ⊗ₘ (λ_ B).hom) ≫ ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) := by
    unfold leftUnitor rightUnitor splitIso
    dsimp only [Iso.symm_hom, Iso.symm_inv]
    rw [splitHom_comp_splitHom]
    unfold splitHom
    monoidal
  change toC (f ≫ g) = toC ((leftUnitor X).hom ≫ (rightUnitor X).inv)
  rw [hRHS]
  change trace
      ((swap23 (𝟙_ C ⊗ A) (𝟙_ C ⊗ B) (B ⊗ (A ⊗ B))).hom ≫
        (toC f) ▷ (𝟙_ C ⊗ B) ≫
        (swap23 ((A ⊗ B) ⊗ A) (B ⊗ 𝟙_ C) (𝟙_ C ⊗ B)).hom ≫
        (toC g) ▷ (B ⊗ 𝟙_ C) ≫
        (swap23 (A ⊗ 𝟙_ C) (B ⊗ (A ⊗ B)) (B ⊗ 𝟙_ C)).hom) =
    ((λ_ A).hom ⊗ₘ (λ_ B).hom) ≫ ((ρ_ A).inv ⊗ₘ (ρ_ B).inv)
  let U : C := B ⊗ (A ⊗ B)
  let core₁ : (A ⊗ B) ⊗ U ⟶ (A ⊗ B) ⊗ U :=
    (swap23 A B U).hom ≫
      ((α_ A B (A ⊗ B)).inv ≫ (β_ (A ⊗ B) (A ⊗ B)).hom ≫ (α_ (A ⊗ B) A B).inv) ▷ B ≫
      (swap23 ((A ⊗ B) ⊗ A) B B).hom ≫
      ((α_ A B A).hom ▷ B ≫ (α_ A (B ⊗ A) B).hom ≫ A ◁ (α_ B A B).hom) ▷ B ≫
      (swap23 A U B).hom
  have hBody :
      (swap23 (𝟙_ C ⊗ A) (𝟙_ C ⊗ B) U).hom ≫
        (toC f) ▷ (𝟙_ C ⊗ B) ≫
        (swap23 ((A ⊗ B) ⊗ A) (B ⊗ 𝟙_ C) (𝟙_ C ⊗ B)).hom ≫
        (toC g) ▷ (B ⊗ 𝟙_ C) ≫
        (swap23 (A ⊗ 𝟙_ C) U (B ⊗ 𝟙_ C)).hom =
      ((λ_ A).hom ⊗ₘ (λ_ B).hom) ▷ U ≫ core₁ ≫ ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ▷ U := by
    rw [h1, h2]
    dsimp only [core₁, U]
    have hba1 : (β_ (𝟙_ C ⊗ B) U).hom =
        (λ_ B).hom ▷ U ≫ (β_ B U).hom ≫ U ◁ (λ_ B).inv := by
      have := congrArg (· ≫ U ◁ (λ_ B).inv) (braiding_naturality_left (λ_ B).hom U)
      simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id] using this.symm
    have hba2 : (β_ (B ⊗ 𝟙_ C) (𝟙_ C ⊗ B)).hom =
        (ρ_ B).hom ▷ (𝟙_ C ⊗ B) ≫ B ◁ (λ_ B).hom ≫ (β_ B B).hom ≫
          (λ_ B).inv ▷ B ≫ (𝟙_ C ⊗ B) ◁ (ρ_ B).inv := by
      have := braiding_naturality (ρ_ B).hom (λ_ B).hom
      have h' : (β_ (B ⊗ 𝟙_ C) (𝟙_ C ⊗ B)).hom ≫ ((λ_ B).hom ⊗ₘ (ρ_ B).hom) =
          ((ρ_ B).hom ⊗ₘ (λ_ B).hom) ≫ (β_ B B).hom := this.symm
      have h'' := congrArg (· ≫ ((λ_ B).inv ⊗ₘ (ρ_ B).inv)) h'
      simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
        Category.comp_id] at h''
      simpa only [tensorHom_def, Category.assoc] using h''
    have hba3 : (β_ U (B ⊗ 𝟙_ C)).hom =
        U ◁ (ρ_ B).hom ≫ (β_ U B).hom ≫ (ρ_ B).inv ▷ U := by
      have := congrArg (· ≫ (ρ_ B).inv ▷ U) (braiding_naturality_right U (ρ_ B).hom)
      simpa only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.comp_id] using this.symm
    unfold swap23
    simp only [Category.assoc]
    rw [hba1, hba2, hba3]
    monoidal
  have hCore : trace core₁ = 𝟙 (A ⊗ B) := by
    change trace (U := B ⊗ (A ⊗ B)) core₁ = 𝟙 (A ⊗ B)
    rw [trace_vanishing_tensor]
    have hW : (α_ (A ⊗ B) B (A ⊗ B)).hom ≫ core₁ ≫ (α_ (A ⊗ B) B (A ⊗ B)).inv =
        (β_ (A ⊗ B) B).hom ▷ (A ⊗ B) ≫ (swap23 B (A ⊗ B) (A ⊗ B)).hom ≫
          ((α_ B A B).inv ≫ (β_ B A).hom ▷ B) ▷ (A ⊗ B) := by
      simpa only [core₁, U, Category.assoc] using snake1_wiring A B
    rw [hW, trace_tightening_left, trace_tightening_right, trace_swap23, Category.id_comp]
    have hLR : (β_ (A ⊗ B) B).hom ≫ (α_ B A B).inv ≫ (β_ B A).hom ▷ B =
        (swap23 A B B).hom := by
      have hhex : (β_ (A ⊗ B) B).hom =
          (α_ A B B).hom ≫ A ◁ (β_ B B).hom ≫ (α_ A B B).inv ≫ (β_ A B).hom ▷ B ≫
            (α_ B A B).hom := by
        calc
          (β_ (A ⊗ B) B).hom
            = (α_ A B B).hom ≫ ((α_ A B B).inv ≫ (β_ (A ⊗ B) B).hom ≫ (α_ B A B).inv) ≫
                (α_ B A B).hom := by simp
          _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
      rw [hhex]
      unfold swap23
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.comp_whiskerRight,
        SymmetricCategory.symmetry, MonoidalCategory.id_whiskerRight, Category.comp_id]
    rw [hLR, trace_swap23]
  rw [hBody, trace_tightening_left, trace_tightening_right, hCore, Category.id_comp]

theorem coevaluation_evaluation_int (X : IntObj C) :
    whiskerLeft (dual X) (coeval X) ≫ (associator (dual X) X (dual X)).inv ≫
        whiskerRight (eval X) (dual X) =
      (rightUnitor (dual X)).hom ≫ (leftUnitor (dual X)).inv := by
  let B : C := X.neg
  let A : C := X.pos
  let f : tensorObj (dual X) tensorUnit ⟶ tensorObj (tensorObj (dual X) X) (dual X) :=
    whiskerLeft (dual X) (coeval X) ≫ (associator (dual X) X (dual X)).inv
  let g : tensorObj (tensorObj (dual X) X) (dual X) ⟶ tensorObj tensorUnit (dual X) :=
    whiskerRight (eval X) (dual X)
  have h1 : toC f =
      (B ⊗ 𝟙_ C) ◁ (α_ A B A).inv ≫ (ρ_ B).hom ▷ ((A ⊗ B) ⊗ A) ≫ (α_ B (A ⊗ B) A).inv ≫
        (α_ B A B).inv ▷ A ≫ ((B ⊗ A) ⊗ B) ◁ (λ_ A).inv := by
    dsimp only [f]
    unfold associator splitIso
    rw [comp_splitHom]
    unfold whiskerLeft coeval
    monoidal
  have h2 : toC g =
      ((B ⊗ A) ⊗ B) ◁ (ρ_ A).hom ≫ (α_ (B ⊗ A) B A).hom ≫ (β_ (B ⊗ A) (B ⊗ A)).hom ≫
        (α_ B A (B ⊗ A)).hom ≫ (λ_ B).inv ▷ (A ⊗ (B ⊗ A)) := by
    dsimp only [g]
    rw [whiskerRight_eq_grp]
    unfold eval grp
    simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      whiskerLeftIso_hom, whiskerLeftIso_inv, braid_unit_hom,
      ← SymmetricCategory.braiding_swap_eq_inv_braiding, Category.assoc]
    monoidal
  have hRHS : toC ((rightUnitor (dual X)).hom ≫ (leftUnitor (dual X)).inv) =
      ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) ≫ ((λ_ B).inv ⊗ₘ (λ_ A).inv) := by
    unfold rightUnitor leftUnitor splitIso
    dsimp only [Iso.symm_hom, Iso.symm_inv]
    rw [splitHom_comp_splitHom]
    unfold splitHom
    monoidal
  rw [← Category.assoc]
  change toC (f ≫ g) = toC ((rightUnitor (dual X)).hom ≫ (leftUnitor (dual X)).inv)
  rw [hRHS]
  change trace
      ((swap23 (B ⊗ 𝟙_ C) (A ⊗ 𝟙_ C) (A ⊗ (B ⊗ A))).hom ≫
        (toC f) ▷ (A ⊗ 𝟙_ C) ≫
        (swap23 ((B ⊗ A) ⊗ B) (𝟙_ C ⊗ A) (A ⊗ 𝟙_ C)).hom ≫
        (toC g) ▷ (𝟙_ C ⊗ A) ≫
        (swap23 (𝟙_ C ⊗ B) (A ⊗ (B ⊗ A)) (𝟙_ C ⊗ A)).hom) =
    ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) ≫ ((λ_ B).inv ⊗ₘ (λ_ A).inv)
  let U : C := A ⊗ (B ⊗ A)
  let core₂ : (B ⊗ A) ⊗ U ⟶ (B ⊗ A) ⊗ U :=
    (swap23 B A U).hom ≫
      (B ◁ (α_ A B A).inv ≫ (α_ B (A ⊗ B) A).inv ≫ (α_ B A B).inv ▷ A) ▷ A ≫
      (swap23 ((B ⊗ A) ⊗ B) A A).hom ≫
      ((α_ (B ⊗ A) B A).hom ≫ (β_ (B ⊗ A) (B ⊗ A)).hom ≫ (α_ B A (B ⊗ A)).hom) ▷ A ≫
      (swap23 B U A).hom
  have hBody :
      (swap23 (B ⊗ 𝟙_ C) (A ⊗ 𝟙_ C) U).hom ≫
        (toC f) ▷ (A ⊗ 𝟙_ C) ≫
        (swap23 ((B ⊗ A) ⊗ B) (𝟙_ C ⊗ A) (A ⊗ 𝟙_ C)).hom ≫
        (toC g) ▷ (𝟙_ C ⊗ A) ≫
        (swap23 (𝟙_ C ⊗ B) U (𝟙_ C ⊗ A)).hom =
      ((ρ_ B).hom ⊗ₘ (ρ_ A).hom) ▷ U ≫ core₂ ≫ ((λ_ B).inv ⊗ₘ (λ_ A).inv) ▷ U := by
    rw [h1, h2]
    dsimp only [core₂, U]
    have hba1 : (β_ (A ⊗ 𝟙_ C) U).hom =
        (ρ_ A).hom ▷ U ≫ (β_ A U).hom ≫ U ◁ (ρ_ A).inv := by
      have := congrArg (· ≫ U ◁ (ρ_ A).inv) (braiding_naturality_left (ρ_ A).hom U)
      simpa only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.comp_id] using this.symm
    have hba2 : (β_ (𝟙_ C ⊗ A) (A ⊗ 𝟙_ C)).hom =
        (λ_ A).hom ▷ (A ⊗ 𝟙_ C) ≫ A ◁ (ρ_ A).hom ≫ (β_ A A).hom ≫
          (ρ_ A).inv ▷ A ≫ (A ⊗ 𝟙_ C) ◁ (λ_ A).inv := by
      have := braiding_naturality (λ_ A).hom (ρ_ A).hom
      have h' : (β_ (𝟙_ C ⊗ A) (A ⊗ 𝟙_ C)).hom ≫ ((ρ_ A).hom ⊗ₘ (λ_ A).hom) =
          ((λ_ A).hom ⊗ₘ (ρ_ A).hom) ≫ (β_ A A).hom := this.symm
      have h'' := congrArg (· ≫ ((ρ_ A).inv ⊗ₘ (λ_ A).inv)) h'
      simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
        Category.comp_id] at h''
      simpa only [tensorHom_def, Category.assoc] using h''
    have hba3 : (β_ U (𝟙_ C ⊗ A)).hom =
        U ◁ (λ_ A).hom ≫ (β_ U A).hom ≫ (λ_ A).inv ▷ U := by
      have := congrArg (· ≫ (λ_ A).inv ▷ U) (braiding_naturality_right U (λ_ A).hom)
      simpa only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
        MonoidalCategory.id_whiskerRight, Category.comp_id] using this.symm
    unfold swap23
    simp only [Category.assoc]
    rw [hba1, hba2, hba3]
    monoidal
  have hCore : trace core₂ = 𝟙 (B ⊗ A) := by
    change trace (U := A ⊗ (B ⊗ A)) core₂ = 𝟙 (B ⊗ A)
    rw [trace_vanishing_tensor]
    have hW : (α_ (B ⊗ A) A (B ⊗ A)).hom ≫ core₂ ≫ (α_ (B ⊗ A) A (B ⊗ A)).inv =
        ((swap23 B A A).hom ≫ (β_ (B ⊗ A) A).hom) ▷ (B ⊗ A) ≫
          (swap23 A (B ⊗ A) (B ⊗ A)).hom ≫
          (β_ A (B ⊗ A)).hom ▷ (B ⊗ A) := by
      simpa only [core₂, U, Category.assoc] using snake2_wiring B A
    rw [hW, trace_tightening_left, trace_tightening_right, trace_swap23, Category.id_comp,
      Category.assoc, SymmetricCategory.symmetry, Category.comp_id, trace_swap23]
  rw [hBody, trace_tightening_left, trace_tightening_right, hCore, Category.id_comp]

instance exactPairingInt (X : IntObj C) : ExactPairing X (dual X) where
  coevaluation' := coeval X
  evaluation' := eval X
  coevaluation_evaluation' := coevaluation_evaluation_int X
  evaluation_coevaluation' := evaluation_coevaluation_int X

instance : RightRigidCategory (IntObj C) where
  rightDual X := ⟨dual X⟩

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








