/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import CoherenceTheorems.Basic.CompactClosed
public import CoherenceTheorems.Basic.PROP

/-!
# Traced Symmetric Monoidal Categories and Traced PROPs

Formalizes the Joyal–Street–Verity (1996) axioms for traced symmetric monoidal categories
as a zero-diamond mixin typeclass `TracedSymmetricCategory`, together with:

* `TracedSymmetricCategory` — mixin over `[Category C] [MonoidalCategory C] [SymmetricCategory C]`
* `DaggerTracedSymmetricCategory` — Prop mixin requiring `(trace f)† = trace (f†)`
* `TracedPROP` / `DaggerTracedPROP` — strict PROP counterparts with bridge instances to
  `TracedSymmetricCategory P.Obj` and `DaggerTracedSymmetricCategory D.toPROP.Obj`
* Scoped canonical `TracedSymmetricCategory` (and `DaggerTracedSymmetricCategory`) instances
  for every compact closed category (`[SymmetricCategory C] [RightRigidCategory C]`) via
  `CompactClosed.trace`.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

/-! ### Traced Symmetric Monoidal Categories (Joyal–Street–Verity) -/

/-- A traced symmetric monoidal category (Joyal–Street–Verity) layered as a mixin over
`[Category C] [MonoidalCategory C] [SymmetricCategory C]`. -/
class TracedSymmetricCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] where
  /-- The categorical trace `Tr^U_{X,Y} : (X ⊗ U ⟶ Y ⊗ U) → (X ⟶ Y)`. -/
  trace : ∀ {X Y U : C}, (X ⊗ U ⟶ Y ⊗ U) → (X ⟶ Y)
  /-- Left tightening (naturality in `X`). -/
  trace_tightening_left : ∀ {X' X Y U : C} (g : X' ⟶ X) (f : X ⊗ U ⟶ Y ⊗ U),
    trace (g ▷ U ≫ f) = g ≫ trace f
  /-- Right tightening (naturality in `Y`). -/
  trace_tightening_right : ∀ {X Y Y' U : C} (f : X ⊗ U ⟶ Y ⊗ U) (h : Y ⟶ Y'),
    trace (f ≫ h ▷ U) = trace f ≫ h
  /-- Vanishing I: tracing along the tensor unit `𝟙_ C` is conjugation by right unitors. -/
  trace_vanishing_unit : ∀ {X Y : C} (f : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C),
    trace f = (ρ_ X).inv ≫ f ≫ (ρ_ Y).hom
  /-- Vanishing II: tracing along `U ⊗ V` is iterated tracing along `V` then `U`. -/
  trace_vanishing_tensor : ∀ {X Y U V : C} (f : X ⊗ (U ⊗ V) ⟶ Y ⊗ (U ⊗ V)),
    trace (U := U ⊗ V) f =
      trace (U := U) (trace (U := V) ((α_ X U V).hom ≫ f ≫ (α_ Y U V).inv))
  /-- Superposing: left whiskering commutes with trace up to associators. -/
  trace_superposing : ∀ {W X Y U : C} (f : X ⊗ U ⟶ Y ⊗ U),
    W ◁ trace f = trace (U := U) ((α_ W X U).hom ≫ W ◁ f ≫ (α_ W Y U).inv)
  /-- Yanking: tracing the self-braiding `(β_ U U).hom` yields `𝟙 U`. -/
  trace_yanking : ∀ (U : C), trace (U := U) (β_ U U).hom = 𝟙 U
  /-- Sliding (dinaturality in the traced object `U`). -/
  trace_sliding : ∀ {X Y U V : C} (f : X ⊗ U ⟶ Y ⊗ V) (g : V ⟶ U),
    trace (U := U) (f ≫ Y ◁ g) = trace (U := V) (X ◁ g ≫ f)

namespace TracedSymmetricCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [TracedSymmetricCategory C]

attribute [simp] trace_yanking

/-- Sliding stated with `𝟙 _ ⊗ₘ g` in place of left whiskering. -/
theorem trace_sliding_tensorHom {X Y U V : C} (f : X ⊗ U ⟶ Y ⊗ V) (g : V ⟶ U) :
    trace (U := U) (f ≫ (𝟙 Y ⊗ₘ g)) = trace (U := V) ((𝟙 X ⊗ₘ g) ≫ f) := by
  simpa only [id_tensorHom] using trace_sliding f g

/-- Tensoring a morphism `g : A ⟶ B` on the left with a traced morphism `trace f`. -/
theorem tensorHom_trace {A B X Y U : C} (g : A ⟶ B) (f : X ⊗ U ⟶ Y ⊗ U) :
    g ⊗ₘ trace f = trace (U := U) ((α_ A X U).hom ≫ (g ⊗ₘ f) ≫ (α_ B Y U).inv) := by
  rw [tensorHom_def, trace_superposing, ← trace_tightening_left]
  congr 1
  rw [tensorHom_def, Category.assoc, associator_naturality_left_assoc]

/-- Conjugating the traced wire by an isomorphism `e : U ≅ V` leaves the trace invariant. -/
theorem trace_conj_iso {X Y U V : C} (e : U ≅ V) (f : X ⊗ V ⟶ Y ⊗ V) :
    trace (U := U) (X ◁ e.hom ≫ f ≫ Y ◁ e.inv) = trace (U := V) f := by
  rw [← Category.assoc, trace_sliding (X ◁ e.hom ≫ f) e.inv]
  rw [← Category.assoc, ← whiskerLeft_comp, e.inv_hom_id, whiskerLeft_id, Category.id_comp]

/-- Right superposing: right whiskering commutes with trace via braiding the traced wire. -/
theorem trace_superposing_right {X Y W U : C} (f : X ⊗ U ⟶ Y ⊗ U) :
    trace f ▷ W =
      trace (U := U) ((α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫ (α_ X U W).inv ≫
        f ▷ W ≫ (α_ Y U W).hom ≫ Y ◁ (β_ U W).hom ≫ (α_ Y W U).inv) := by
  have h1 : trace f ▷ W = (β_ X W).hom ≫ W ◁ trace f ≫ (β_ W Y).hom := by
    rw [braiding_naturality_right, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  rw [h1, trace_superposing, ← trace_tightening_right, ← trace_tightening_left]
  congr 1
  have hrevL : (β_ X W).hom ▷ U ≫ (α_ W X U).hom =
      (α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫ (α_ X U W).inv ≫ (β_ (X ⊗ U) W).hom := by
    have hr := hexagon_reverse X U W
    calc
      (β_ X W).hom ▷ U ≫ (α_ W X U).hom
        = (α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫
            (X ◁ (β_ U W).hom ≫ (α_ X W U).inv ≫ (β_ X W).hom ▷ U) ≫ (α_ W X U).hom := by
          simp only [← whiskerLeft_comp_assoc, SymmetricCategory.symmetry, whiskerLeft_id,
            Category.id_comp, Iso.hom_inv_id_assoc, Category.assoc]
      _ = (α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫
            ((α_ X U W).inv ≫ (β_ (X ⊗ U) W).hom ≫ (α_ W X U).inv) ≫ (α_ W X U).hom := by
          rw [← hr]
      _ = _ := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hrevR : (β_ (Y ⊗ U) W).hom ≫ (α_ W Y U).inv ≫ (β_ W Y).hom ▷ U =
      (α_ Y U W).hom ≫ Y ◁ (β_ U W).hom ≫ (α_ Y W U).inv := by
    have hr := hexagon_reverse Y U W
    calc
      (β_ (Y ⊗ U) W).hom ≫ (α_ W Y U).inv ≫ (β_ W Y).hom ▷ U
        = (α_ Y U W).hom ≫ ((α_ Y U W).inv ≫ (β_ (Y ⊗ U) W).hom ≫ (α_ W Y U).inv) ≫
            (β_ W Y).hom ▷ U := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (α_ Y U W).hom ≫ (Y ◁ (β_ U W).hom ≫ (α_ Y W U).inv ≫ (β_ Y W).hom ▷ U) ≫
            (β_ W Y).hom ▷ U := by rw [hr]
      _ = _ := by
          simp only [Category.assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
            id_whiskerRight, Category.comp_id]
  calc
    (β_ X W).hom ▷ U ≫ ((α_ W X U).hom ≫ W ◁ f ≫ (α_ W Y U).inv) ≫ (β_ W Y).hom ▷ U
      = ((β_ X W).hom ▷ U ≫ (α_ W X U).hom) ≫ W ◁ f ≫ (α_ W Y U).inv ≫ (β_ W Y).hom ▷ U := by
        simp only [Category.assoc]
    _ = (α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫ (α_ X U W).inv ≫
          ((β_ (X ⊗ U) W).hom ≫ W ◁ f) ≫ (α_ W Y U).inv ≫ (β_ W Y).hom ▷ U := by
        rw [hrevL]; simp only [Category.assoc]
    _ = (α_ X W U).hom ≫ X ◁ (β_ W U).hom ≫ (α_ X U W).inv ≫
          f ▷ W ≫ ((β_ (Y ⊗ U) W).hom ≫ (α_ W Y U).inv ≫ (β_ W Y).hom ▷ U) := by
        rw [← braiding_naturality_left]; simp only [Category.assoc]
    _ = _ := by rw [hrevR]

end TracedSymmetricCategory

/-! ### Dagger Traced Symmetric Monoidal Categories -/

/-- A dagger traced symmetric monoidal category: a dagger symmetric monoidal category with a
trace satisfying `(trace f)† = trace (f†)`. -/
class DaggerTracedSymmetricCategory (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [TracedSymmetricCategory C]
    [DaggerCategory C] [DaggerMonoidalCategory C] [DaggerBraidedCategory C] : Prop where
  /-- Dagger commutes with categorical trace. -/
  dagger_trace : ∀ {X Y U : C} (f : X ⊗ U ⟶ Y ⊗ U),
    (TracedSymmetricCategory.trace f)† = TracedSymmetricCategory.trace (f†)

attribute [simp] DaggerTracedSymmetricCategory.dagger_trace

/-! ### Traced PROPs and Dagger Traced PROPs -/

/-- A traced PROP: a monochrome PROP `P` equipped with a trace operation
`trace : P.Hom (m + u) (n + u) → P.Hom m n` satisfying the strict Joyal–Street–Verity axioms. -/
class TracedPROP (P : PROP.{u}) where
  /-- Partial trace along the rightmost `u` wires. -/
  trace : ∀ {m n u : ℕ}, P.Hom (m + u) (n + u) → P.Hom m n
  /-- Left tightening. -/
  trace_tightening_left : ∀ {m' m n u : ℕ} (g : P.Hom m' m) (f : P.Hom (m + u) (n + u)),
    trace (P.comp (P.tensor g (P.id u)) f) = P.comp g (trace f)
  /-- Right tightening. -/
  trace_tightening_right : ∀ {m n n' u : ℕ} (f : P.Hom (m + u) (n + u)) (h : P.Hom n n'),
    trace (P.comp f (P.tensor h (P.id u))) = P.comp (trace f) h
  /-- Vanishing I (tracing 0 wires). -/
  trace_vanishing_unit : ∀ {m n : ℕ} (f : P.Hom (m + 0) (n + 0)),
    trace (u := 0) f = homCast (Nat.add_zero m) (Nat.add_zero n) f
  /-- Vanishing II (tracing `u + v` wires = trace `v` then trace `u`). -/
  trace_vanishing_tensor : ∀ {m n u v : ℕ} (f : P.Hom (m + (u + v)) (n + (u + v))),
    trace (u := u + v) f =
      trace (u := u) (trace (u := v)
        (homCast (Nat.add_assoc m u v).symm (Nat.add_assoc n u v).symm f))
  /-- Superposing (tensoring `id w` on the left). -/
  trace_superposing : ∀ {w m n u : ℕ} (f : P.Hom (m + u) (n + u)),
    P.tensor (P.id w) (trace f) =
      trace (u := u) (homCast (Nat.add_assoc w m u).symm (Nat.add_assoc w n u).symm
        (P.tensor (P.id w) f))
  /-- Yanking (tracing `braid u u` gives `id u`). -/
  trace_yanking : ∀ (u : ℕ), trace (u := u) (P.braid u u) = P.id u
  /-- Sliding (dinaturality along `g : v ⟶ u`). -/
  trace_sliding : ∀ {m n u v : ℕ} (f : P.Hom (m + u) (n + v)) (g : P.Hom v u),
    trace (u := u) (P.comp f (P.tensor (P.id n) g)) =
      trace (u := v) (P.comp (P.tensor (P.id m) g) f)

/-- A dagger traced PROP: a `DaggerPROP` whose underlying `PROP` is traced and satisfies
`(trace f)† = trace (f†)`. -/
class DaggerTracedPROP (D : DaggerPROP.{u}) [TracedPROP D.toPROP] : Prop where
  /-- Dagger commutes with PROP trace. -/
  dagger_trace : ∀ {m n u : ℕ} (f : D.Hom (m + u) (n + u)),
    D.dagger (TracedPROP.trace f) = TracedPROP.trace (D.dagger f)

namespace TracedPROP

/-- Bridge from `TracedPROP P` to `TracedSymmetricCategory P.Obj`. -/
instance toTracedSymmetricCategory (P : PROP.{u}) [TracedPROP P] :
    TracedSymmetricCategory P.Obj where
  trace {_ _ _} f := TracedPROP.trace (P := P) f
  trace_tightening_left g f := TracedPROP.trace_tightening_left (P := P) g f
  trace_tightening_right f h := TracedPROP.trace_tightening_right (P := P) f h
  trace_vanishing_unit {X Y} f := by
    have h := TracedPROP.trace_vanishing_unit (P := P) (m := X.val) (n := Y.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_vanishing_tensor {X Y U V} f := by
    have h := TracedPROP.trace_vanishing_tensor (P := P)
      (m := X.val) (n := Y.val) (u := U.val) (v := V.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_superposing {W X Y U} f := by
    have h := TracedPROP.trace_superposing (P := P)
      (w := W.val) (m := X.val) (n := Y.val) (u := U.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_yanking U := TracedPROP.trace_yanking (P := P) U.val
  trace_sliding f g := TracedPROP.trace_sliding (P := P) f g

end TracedPROP

namespace DaggerTracedPROP

/-- Bridge from `DaggerTracedPROP D` to `DaggerTracedSymmetricCategory D.toPROP.Obj`. -/
instance toDaggerTracedSymmetricCategory (D : DaggerPROP.{u}) [TracedPROP D.toPROP]
    [DaggerTracedPROP D] :
    DaggerTracedSymmetricCategory D.toPROP.Obj where
  dagger_trace f := DaggerTracedPROP.dagger_trace (D := D) f

end DaggerTracedPROP

/-! ### Canonical Trace on Compact Closed Categories -/

namespace CompactClosed

section TracedInstance

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- Partial trace formula with respect to an arbitrary `ExactPairing U U'`. -/
def traceWith {X Y U U' : C} [ExactPairing U U'] (f : X ⊗ U ⟶ Y ⊗ U) : X ⟶ Y :=
  (ρ_ X).inv ≫ X ◁ η_ U U' ≫ (α_ X U U').inv ≫ f ▷ U' ≫ (α_ Y U U').hom ≫
    Y ◁ ((β_ U U').hom ≫ ε_ U U') ≫ (ρ_ Y).hom

/-- `traceWith` is independent of the choice of right dual `U'` of `U`. -/
theorem traceWith_eq_traceWith {X Y U U₁ U₂ : C} (p₁ : ExactPairing U U₁) (p₂ : ExactPairing U U₂)
    (f : X ⊗ U ⟶ Y ⊗ U) :
    @traceWith C _ _ _ X Y U U₁ p₁ f = @traceWith C _ _ _ X Y U U₂ p₂ f := by
  let e : U₁ ≅ U₂ := rightDualIso p₁ p₂
  have hη : @coevaluation C _ _ U U₁ p₁ ≫ U ◁ e.hom = @coevaluation C _ _ U U₂ p₂ := by
    have h := @coevaluation_comp_rightAdjointMate C _ _ U U ⟨U₂⟩ ⟨U₁⟩ (𝟙 U)
    simpa [e, rightDualIso] using h
  have hε : e.hom ▷ U ≫ @evaluation C _ _ U U₂ p₂ = @evaluation C _ _ U U₁ p₁ := by
    have h := @rightAdjointMate_comp_evaluation C _ _ U U ⟨U₂⟩ ⟨U₁⟩ (𝟙 U)
    simpa [e, rightDualIso] using h
  unfold traceWith
  calc
    (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁) ≫ (α_ X U U₁).inv ≫ f ▷ U₁ ≫
        (α_ Y U U₁).hom ≫ Y ◁ ((β_ U U₁).hom ≫ @evaluation C _ _ U U₁ p₁) ≫ (ρ_ Y).hom
      = (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁) ≫ (α_ X U U₁).inv ≫ f ▷ U₁ ≫
          (α_ Y U U₁).hom ≫
          Y ◁ ((β_ U U₁).hom ≫ e.hom ▷ U ≫ @evaluation C _ _ U U₂ p₂) ≫ (ρ_ Y).hom := by
        rw [hε]
    _ = (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁) ≫ (α_ X U U₁).inv ≫ f ▷ U₁ ≫
          (α_ Y U U₁).hom ≫
          Y ◁ (U ◁ e.hom ≫ (β_ U U₂).hom ≫ @evaluation C _ _ U U₂ p₂) ≫ (ρ_ Y).hom := by
        rw [braiding_naturality_right_assoc]
    _ = (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁) ≫ (α_ X U U₁).inv ≫
          (f ▷ U₁ ≫ (Y ⊗ U) ◁ e.hom) ≫ (α_ Y U U₂).hom ≫
          Y ◁ ((β_ U U₂).hom ≫ @evaluation C _ _ U U₂ p₂) ≫ (ρ_ Y).hom := by
        monoidal
    _ = (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁) ≫ (α_ X U U₁).inv ≫
          ((X ⊗ U) ◁ e.hom ≫ f ▷ U₂) ≫ (α_ Y U U₂).hom ≫
          Y ◁ ((β_ U U₂).hom ≫ @evaluation C _ _ U U₂ p₂) ≫ (ρ_ Y).hom := by
        rw [whisker_exchange]
    _ = (ρ_ X).inv ≫ X ◁ (@coevaluation C _ _ U U₁ p₁ ≫ U ◁ e.hom) ≫ (α_ X U U₂).inv ≫
          f ▷ U₂ ≫ (α_ Y U U₂).hom ≫ Y ◁ ((β_ U U₂).hom ≫ @evaluation C _ _ U U₂ p₂) ≫
          (ρ_ Y).hom := by
        monoidal
    _ = _ := by rw [hη]

/-- Vanishing I for `traceWith` using `exactPairingUnit`. -/
theorem traceWith_unit {X Y : C} (f : X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C) :
    @traceWith C _ _ _ X Y (𝟙_ C) (𝟙_ C) exactPairingUnit f =
      (ρ_ X).inv ≫ f ≫ (ρ_ Y).hom := by
  unfold traceWith
  change (ρ_ X).inv ≫ X ◁ (ρ_ (𝟙_ C)).inv ≫ (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
      (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ Y ◁ ((β_ (𝟙_ C) (𝟙_ C)).hom ≫ (ρ_ (𝟙_ C)).hom) ≫
      (ρ_ Y).hom = (ρ_ X).inv ≫ f ≫ (ρ_ Y).hom
  have hβ : (β_ (𝟙_ C) (𝟙_ C)).hom = 𝟙 (𝟙_ C ⊗ 𝟙_ C) := by
    rw [braiding_tensorUnit_left]
    simp [unitors_equal]
  rw [hβ, Category.id_comp]
  monoidal

/-- Helper: evaluating `(β_ (U ⊗ V) (V' ⊗ U')).hom ≫ ε_{U⊗V, V'⊗U'}` collapses into sequential
evaluations of `V` then `U`. -/
private theorem braiding_comp_evaluation_tensor {U V U' V' : C}
    [ExactPairing U U'] [ExactPairing V V'] :
    (β_ (U ⊗ V) (V' ⊗ U')).hom ≫ (@evaluation C _ _ (U ⊗ V) (V' ⊗ U') ExactPairing.tensor) =
      (𝟙 _ ⊗≫ U ◁ ((β_ V V').hom ≫ ε_ V V') ▷ U' ⊗≫ ((β_ U U').hom ≫ ε_ U U')) := by
  let cU : U ⊗ U' ⟶ 𝟙_ C := (β_ U U').hom ≫ ε_ U U'
  have h1 : (β_ (U ⊗ V) (V' ⊗ U')).hom =
      (α_ U V (V' ⊗ U')).hom ≫ U ◁ (β_ V (V' ⊗ U')).hom ≫ (α_ U (V' ⊗ U') V).inv ≫
        (β_ U (V' ⊗ U')).hom ▷ V ≫ (α_ (V' ⊗ U') U V).hom := by
    calc
      (β_ (U ⊗ V) (V' ⊗ U')).hom
        = (α_ U V (V' ⊗ U')).hom ≫ ((α_ U V (V' ⊗ U')).inv ≫
            (β_ (U ⊗ V) (V' ⊗ U')).hom ≫ (α_ (V' ⊗ U') U V).inv) ≫
            (α_ (V' ⊗ U') U V).hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have h2 : ∀ A : C, (β_ A (V' ⊗ U')).hom =
      (α_ A V' U').inv ≫ (β_ A V').hom ▷ U' ≫ (α_ V' A U').hom ≫
        V' ◁ (β_ A U').hom ≫ (α_ V' U' A).inv := by
    intro A
    calc
      (β_ A (V' ⊗ U')).hom
        = (α_ A V' U').inv ≫ ((α_ A V' U').hom ≫ (β_ A (V' ⊗ U')).hom ≫
            (α_ V' U' A).hom) ≫ (α_ V' U' A).inv := by simp
      _ = _ := by rw [hexagon_forward]; simp only [Category.assoc]
  have hcU_slide : cU ▷ V = (β_ (U ⊗ U') V).hom ≫ V ◁ cU ≫ (β_ V (𝟙_ C)).hom := by
    rw [braiding_naturality_right, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
  have hβUUV : (β_ (U ⊗ U') V).hom =
      (α_ U U' V).hom ≫ U ◁ (β_ U' V).hom ≫ (α_ U V U').inv ≫
        (β_ U V).hom ▷ U' ≫ (α_ V U U').hom := by
    calc
      (β_ (U ⊗ U') V).hom
        = (α_ U U' V).hom ≫ ((α_ U U' V).inv ≫ (β_ (U ⊗ U') V).hom ≫ (α_ V U U').inv) ≫
            (α_ V U U').hom := by simp
      _ = _ := by rw [hexagon_reverse]; simp only [Category.assoc]
  have hβUV'V : (β_ U V').hom ▷ V ≫ (α_ V' U V).hom ≫ V' ◁ (β_ U V).hom =
      (α_ U V' V).hom ≫ (β_ U (V' ⊗ V)).hom ≫ (α_ V' V U).hom :=
    (hexagon_forward U V' V).symm
  have hβU_eps : (β_ U (V' ⊗ V)).hom ≫ ε_ V V' ▷ U = U ◁ ε_ V V' ≫ (β_ U (𝟙_ C)).hom :=
    (braiding_naturality_right U (ε_ V V')).symm
  have hswap1 : (β_ U V').hom ▷ (U' ⊗ V) ≫ (V' ⊗ U) ◁ (β_ U' V).hom =
      (U ⊗ V') ◁ (β_ U' V).hom ≫ (β_ U V').hom ▷ (V ⊗ U') :=
    (whisker_exchange (β_ U V').hom (β_ U' V).hom).symm
  have hswap2 : (V' ⊗ V) ◁ cU ≫ ε_ V V' ▷ 𝟙_ C = ε_ V V' ▷ (U ⊗ U') ≫ (𝟙_ C) ◁ cU :=
    whisker_exchange (ε_ V V') cU
  calc
    (β_ (U ⊗ V) (V' ⊗ U')).hom ≫ (@evaluation C _ _ (U ⊗ V) (V' ⊗ U') ExactPairing.tensor)
      = (𝟙 _ ⊗≫ (U ◁ (β_ V V').hom) ▷ U' ⊗≫
          ((U ◁ V' ◁ (β_ V U').hom) ⊗≫ ((β_ U V').hom ▷ (U' ⊗ V))) ⊗≫
          V' ◁ (cU ▷ V) ⊗≫ ε_ V V') := by
        change (β_ (U ⊗ V) (V' ⊗ U')).hom ≫ (𝟙 _ ⊗≫ V' ◁ (ε_ U U' ▷ V) ⊗≫ ε_ V V') = _
        rw [h1, h2 V, h2 U]
        monoidal
    _ = (𝟙 _ ⊗≫ (U ◁ (β_ V V').hom) ▷ U' ⊗≫
          (U ◁ V' ◁ (β_ V U').hom) ⊗≫
          ((β_ U V').hom ▷ (U' ⊗ V) ≫ (V' ⊗ U) ◁ (β_ U' V).hom) ⊗≫
          V' ◁ ((β_ U V).hom ▷ U') ⊗≫ ((V' ⊗ V) ◁ cU ≫ ε_ V V' ▷ 𝟙_ C) ⊗≫ 𝟙 _) := by
        rw [hcU_slide, hβUUV]
        have hβV1 : (β_ V (𝟙_ C)).hom = (ρ_ V).hom ≫ (λ_ V).inv := braiding_tensorUnit_right V
        rw [hβV1]
        monoidal
    _ = (𝟙 _ ⊗≫ (U ◁ (β_ V V').hom) ▷ U' ⊗≫
          (U ◁ V' ◁ ((β_ V U').hom ≫ (β_ U' V).hom)) ⊗≫
          ((β_ U V').hom ▷ V ≫ (α_ V' U V).hom ≫ V' ◁ (β_ U V).hom) ▷ U' ⊗≫
          (ε_ V V' ▷ (U ⊗ U') ≫ (𝟙_ C) ◁ cU) ⊗≫ 𝟙 _) := by
        rw [hswap1, hswap2]
        monoidal
    _ = (𝟙 _ ⊗≫ (U ◁ (β_ V V').hom) ▷ U' ⊗≫
          ((β_ U (V' ⊗ V)).hom ≫ ε_ V V' ▷ U) ▷ U' ⊗≫ cU) := by
        rw [SymmetricCategory.symmetry, hβUV'V]
        monoidal
    _ = (𝟙 _ ⊗≫ U ◁ ((β_ V V').hom ≫ ε_ V V') ▷ U' ⊗≫ cU) := by
        rw [hβU_eps]
        have hβU1 : (β_ U (𝟙_ C)).hom = (ρ_ U).hom ≫ (λ_ U).inv := braiding_tensorUnit_right U
        rw [hβU1]
        monoidal

/-- Vanishing II for `traceWith` using `ExactPairing.tensor`. -/
theorem traceWith_tensor {X Y U V U' V' : C} [ExactPairing U U'] [ExactPairing V V']
    (f : X ⊗ (U ⊗ V) ⟶ Y ⊗ (U ⊗ V)) :
    @traceWith C _ _ _ X Y (U ⊗ V) (V' ⊗ U') ExactPairing.tensor f =
      traceWith (U := U) (U' := U')
        (traceWith (U := V) (U' := V') ((α_ X U V).hom ≫ f ≫ (α_ Y U V).inv)) := by
  unfold traceWith
  rw [braiding_comp_evaluation_tensor]
  change (ρ_ X).inv ≫ X ◁ (η_ U U' ⊗≫ (U ◁ η_ V V') ▷ U' ⊗≫ 𝟙 _) ≫
      (α_ X (U ⊗ V) (V' ⊗ U')).inv ≫ f ▷ (V' ⊗ U') ≫ (α_ Y (U ⊗ V) (V' ⊗ U')).hom ≫
      Y ◁ (𝟙 _ ⊗≫ U ◁ ((β_ V V').hom ≫ ε_ V V') ▷ U' ⊗≫ ((β_ U U').hom ≫ ε_ U U')) ≫
      (ρ_ Y).hom = _
  monoidal

variable [RightRigidCategory C]

/-- `CompactClosed.trace` agrees with `traceWith` for `HasRightDual.exact`. -/
theorem trace_eq_traceWith {X Y : C} (U : C) (f : X ⊗ U ⟶ Y ⊗ U) :
    CompactClosed.trace U f = @traceWith C _ _ _ X Y U Uᘁ HasRightDual.exact f :=
  rfl

/-- Scoped canonical `TracedSymmetricCategory` instance on any compact closed category via
`CompactClosed.trace`. -/
@[instance_reducible]
noncomputable scoped instance tracedSymmetricCategory : TracedSymmetricCategory C where
  trace {_ _ U} f := CompactClosed.trace U f
  trace_tightening_left g f := CompactClosed.trace_comp_left _ g f
  trace_tightening_right f h := CompactClosed.trace_comp_right _ f h
  trace_vanishing_unit {X Y} f :=
    (traceWith_eq_traceWith (@HasRightDual.exact C _ _ (𝟙_ C)
      (RightRigidCategory.rightDual (𝟙_ C))) exactPairingUnit f).trans (traceWith_unit f)
  trace_vanishing_tensor {X Y U V} f :=
    (traceWith_eq_traceWith (@HasRightDual.exact C _ _ (U ⊗ V)
      (RightRigidCategory.rightDual (U ⊗ V))) ExactPairing.tensor f).trans (traceWith_tensor f)
  trace_superposing {W X Y U} f := by
    unfold CompactClosed.trace
    simp only [whiskerLeft_comp, Category.assoc]
    monoidal
  trace_yanking U := by
    unfold CompactClosed.trace
    calc
      (ρ_ U).inv ≫ U ◁ η_ U Uᘁ ≫ (α_ U U Uᘁ).inv ≫ (β_ U U).hom ▷ Uᘁ ≫
          (α_ U U Uᘁ).hom ≫ U ◁ ((β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (ρ_ U).hom
        = (ρ_ U).inv ≫ U ◁ η_ U Uᘁ ≫ (α_ U U Uᘁ).inv ≫
            ((β_ U U).hom ▷ Uᘁ ≫ (α_ U U Uᘁ).hom ≫ U ◁ (β_ U Uᘁ).hom) ≫
            U ◁ ε_ U Uᘁ ≫ (ρ_ U).hom := by
          simp only [whiskerLeft_comp, Category.assoc]
      _ = (ρ_ U).inv ≫ U ◁ η_ U Uᘁ ≫ (α_ U U Uᘁ).inv ≫
            ((α_ U U Uᘁ).hom ≫ (β_ U (U ⊗ Uᘁ)).hom ≫ (α_ U Uᘁ U).hom) ≫
            U ◁ ε_ U Uᘁ ≫ (ρ_ U).hom := by
          rw [← hexagon_forward]
      _ = (ρ_ U).inv ≫ (U ◁ η_ U Uᘁ ≫ (β_ U (U ⊗ Uᘁ)).hom) ≫
            (α_ U Uᘁ U).hom ≫ U ◁ ε_ U Uᘁ ≫ (ρ_ U).hom := by
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
      _ = ((ρ_ U).inv ≫ (β_ U (𝟙_ C)).hom) ≫
            (η_ U Uᘁ ▷ U ≫ (α_ U Uᘁ U).hom ≫ U ◁ ε_ U Uᘁ) ≫ (ρ_ U).hom := by
          rw [braiding_naturality_right]
          simp only [Category.assoc]
      _ = (λ_ U).inv ≫ ((λ_ U).hom ≫ (ρ_ U).inv) ≫ (ρ_ U).hom := by
          rw [evaluation_coevaluation, braiding_tensorUnit_right]
          simp only [Iso.inv_hom_id_assoc]
      _ = 𝟙 U := by simp
  trace_sliding {X Y U V} f g := by
    unfold CompactClosed.trace
    calc
      (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ (f ≫ Y ◁ g) ▷ Uᘁ ≫
          (α_ Y U Uᘁ).hom ≫ Y ◁ ((β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (ρ_ Y).hom
        = (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ f ▷ Uᘁ ≫
            (α_ Y V Uᘁ).hom ≫ Y ◁ (g ▷ Uᘁ ≫ (β_ U Uᘁ).hom ≫ ε_ U Uᘁ) ≫ (ρ_ Y).hom := by
          rw [comp_whiskerRight]
          slice_lhs 5 7 =>
            rw [associator_naturality_middle_assoc, ← whiskerLeft_comp]
          simp only [Category.assoc]
      _ = (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ f ▷ Uᘁ ≫
            (α_ Y V Uᘁ).hom ≫ Y ◁ ((β_ V Uᘁ).hom ≫ Uᘁ ◁ g ≫ ε_ U Uᘁ) ≫ (ρ_ Y).hom := by
          rw [braiding_naturality_left_assoc]
      _ = (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ f ▷ Uᘁ ≫
            (α_ Y V Uᘁ).hom ≫ Y ◁ ((β_ V Uᘁ).hom ≫ gᘁ ▷ V ≫ ε_ V Vᘁ) ≫ (ρ_ Y).hom := by
          rw [rightAdjointMate_comp_evaluation]
      _ = (ρ_ X).inv ≫ X ◁ η_ U Uᘁ ≫ (α_ X U Uᘁ).inv ≫ f ▷ Uᘁ ≫
            (α_ Y V Uᘁ).hom ≫ Y ◁ (V ◁ gᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Y).hom := by
          rw [braiding_naturality_right_assoc]
      _ = (ρ_ X).inv ≫ X ◁ (η_ U Uᘁ ≫ U ◁ gᘁ) ≫ (α_ X U Vᘁ).inv ≫ f ▷ Vᘁ ≫
            (α_ Y V Vᘁ).hom ≫ Y ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Y).hom := by
          simp only [whiskerLeft_comp, Category.assoc]
          slice_lhs 5 6 => rw [← associator_naturality_right]
          slice_lhs 4 5 => rw [← whisker_exchange]
          slice_lhs 3 4 => rw [← associator_inv_naturality_right]
          simp only [Category.assoc]
      _ = (ρ_ X).inv ≫ X ◁ (η_ V Vᘁ ≫ g ▷ Vᘁ) ≫ (α_ X U Vᘁ).inv ≫ f ▷ Vᘁ ≫
            (α_ Y V Vᘁ).hom ≫ Y ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Y).hom := by
          rw [coevaluation_comp_rightAdjointMate]
      _ = (ρ_ X).inv ≫ X ◁ η_ V Vᘁ ≫ (α_ X V Vᘁ).inv ≫ (X ◁ g ≫ f) ▷ Vᘁ ≫
            (α_ Y V Vᘁ).hom ≫ Y ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ≫ (ρ_ Y).hom := by
          rw [whiskerLeft_comp, comp_whiskerRight]
          slice_lhs 3 4 => rw [associator_inv_naturality_middle]
          simp only [Category.assoc]

/-- Scoped canonical `DaggerTracedSymmetricCategory` instance on any dagger compact closed
category. -/
scoped instance daggerTracedSymmetricCategory [DaggerCategory C] [DaggerMonoidalCategory C]
    [DaggerBraidedCategory C] [DaggerCompactClosedCategory C] :
    DaggerTracedSymmetricCategory C where
  dagger_trace {X Y U} f := by
    change (CompactClosed.trace U f)† = CompactClosed.trace U (f†)
    unfold CompactClosed.trace
    simp only [DaggerCategory.dagger_comp, DaggerMonoidalCategory.dagger_whiskerLeft,
      DaggerMonoidalCategory.dagger_whiskerRight, DaggerMonoidalCategory.rightUnitor_isUnitary,
      DaggerMonoidalCategory.dagger_rightUnitor_inv, DaggerMonoidalCategory.associator_isUnitary,
      DaggerMonoidalCategory.dagger_associator_inv, DaggerCompactClosed.dagger_coevaluation,
      DaggerCompactClosed.dagger_evaluation, dagger_braiding_symm, Category.assoc]
    have hsym : (β_ U Uᘁ).hom ≫ (β_ Uᘁ U).hom = 𝟙 (U ⊗ Uᘁ) :=
      SymmetricCategory.symmetry U Uᘁ
    rw [hsym, Category.comp_id]

end TracedInstance

end CompactClosed

end CoherenceTheorems
