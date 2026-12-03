/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.Dagger
public import CoherenceTheorems.CategoryTheory.SelfDual
public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.Semantics.Linear.FreeMod

/-!
# Linear Span Semantics: `LinSpanMod`, `LinSpanFGFree`, and `SpanMatPROP`

This file constructs the three-layer linear span semantics on top of `FreeMod.lean`:

1. **Non-strict `LinSpanMod.{u} R`** over any commutative ring `R`:
   - Objects wrap `ModuleCat.{u} R` (avoiding any typeclass diamond with `ModuleCat`'s `⊗ₜ`).
   - Morphisms `X ⟶ Y` are isomorphism classes of spans `X ← Z → Y` in `ModuleCat.{u} R`,
     composed via the pullback submodule `{(z₁, z₂) ∈ Z₁ × Z₂ | g₁ z₁ = f₂ z₂}`.
   - Full direct-sum `MonoidalCategory`, `SymmetricCategory`, `DaggerCategory`,
     `DaggerMonoidalCategory`, `DaggerBraidedCategory`, `SelfDualCompactCategory`, and
     `SelfDualDaggerCompactCategory` structure, plus faithful `graphFunctor` and `cographFunctor`.

2. **Non-strict finite-dimensional `LinSpanFGFree.{u} R`** over a PID `R`:
   - Objects wrap `FGFreeMod.{u} R`; morphisms are isomorphism classes of spans in `FGFreeMod.{u} R`
     composed via `FGFreeMod.pullback`.
   - Full dagger symmetric monoidal and self-dual dagger compact closed structure, inherited cleanly
     along the faithful strong symmetric monoidal dagger embedding
     `LinSpanFGFree.toLinSpanMod : LinSpanFGFree.{u} R ⥤ LinSpanMod.{u} R` (which preserves
     composition, tensor, braiding, dagger, cups, and caps, and is full onto spans with finitely
     generated free apex).
   - Faithful `graphFunctor : FGFreeMod.{u} R ⥤ LinSpanFGFree.{u} R` and
     `cographFunctor : (FGFreeMod.{u} R)ᵒᵖ ⥤ LinSpanFGFree.{u} R`.

3. **Strict dagger PROP `SpanMatPROP R`** over a PID `R`:
   - Morphisms `m ⟶ n` are isomorphism classes of matrix spans `(k, L, R')` modulo invertible
     change of basis on the apex, composed via `Matrix.pidPullbackData`.
   - `SelfDualPROP (SpanMatPROP R).toPROP` and `SelfDualDaggerPROP (SpanMatPROP R)`.
   - `SpanMatPROP.graph`, `SpanMatPROP.cograph`, `SpanMatPROP.dagger_graph`,
     `SpanMatPROP.dagger_cograph`, `SpanMatPROP.ofSpan_eq_comp`,
     `SpanMatPROP.comp_graph_cograph_of_pullback`, `SpanMatPROP.bone`, and `SpanMatPROP.bone_eq`.
   - Equivalence `spanMatEquivLinSpanFGFree : (SpanMatPROP R).toPROP.Obj ≌ LinSpanFGFree.{u} R`
     (strong symmetric monoidal and `DaggerEquivalence`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

/-! ### 1. Non-Strict Linear Spans of Modules (`LinSpanMod.{u} R`) -/

/-- A wrapper over `ModuleCat.{u} R` serving as the object type of the linear span category
`LinSpanMod.{u} R`. Wrapping `ModuleCat.{u} R` avoids typeclass diamonds with Mathlib's tensor
product `⊗ₜ` on `ModuleCat.{u} R`. -/
structure LinSpanMod (R : Type u) [CommRing R] where
  /-- The underlying object in `ModuleCat.{u} R`. -/
  carrier : ModuleCat.{u} R

namespace LinSpanMod

section Basic

variable {R : Type u} [CommRing R]

/-- Underlying type of an object of `LinSpanMod.{u} R`. -/
@[reducible]
def type (X : LinSpanMod.{u} R) : Type u :=
  X.carrier.carrier

instance : CoeSort (LinSpanMod.{u} R) (Type u) :=
  ⟨LinSpanMod.type⟩

/-- Lift an unbundled `R`-module into `LinSpanMod.{u} R`. -/
abbrev of (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    LinSpanMod.{u} R :=
  ⟨ModuleCat.of R M⟩

/-- Convert a `LinearEquiv` between objects of `ModuleCat.{u} R` to a categorical isomorphism. -/
@[simps]
def modLinearEquivToIso {X Y : ModuleCat.{u} R} (e : X ≃ₗ[R] Y) : X ≅ Y where
  hom := ModuleCat.ofHom e.toLinearMap
  inv := ModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x => e.symm_apply_apply x)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun y => e.apply_symm_apply y)

/-- Convert an isomorphism in `ModuleCat.{u} R` to a `LinearEquiv`. -/
def modIsoToLinearEquiv {X Y : ModuleCat.{u} R} (e : X ≅ Y) : X ≃ₗ[R] Y where
  toLinearMap := e.hom.hom
  invFun := e.inv.hom
  left_inv x := congrArg (fun k : X ⟶ X => k.hom x) e.hom_inv_id
  right_inv y := congrArg (fun k : Y ⟶ Y => k.hom y) e.inv_hom_id

/-- The pullback submodule `{(x, y) ∈ X × Y | f x = g y}` of a cospan in `ModuleCat.{u} R`. -/
def modPullbackSubmodule {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Submodule R (X × Y) :=
  LinearMap.ker (f.hom.comp (LinearMap.fst R X Y) - g.hom.comp (LinearMap.snd R X Y))

@[simp]
theorem mem_modPullbackSubmodule {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : X × Y) :
    p ∈ modPullbackSubmodule f g ↔ f.hom p.1 = g.hom p.2 := by
  simp [modPullbackSubmodule, LinearMap.mem_ker, sub_eq_zero]

/-- Pullback object in `ModuleCat.{u} R`. -/
def modPullback {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) : ModuleCat.{u} R :=
  ModuleCat.of R (modPullbackSubmodule f g)

/-- First projection from `modPullback f g`. -/
def modPullbackFst {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    modPullback f g ⟶ X :=
  ModuleCat.ofHom ((LinearMap.fst R X Y).comp (modPullbackSubmodule f g).subtype)

/-- Second projection from `modPullback f g`. -/
def modPullbackSnd {X Y Z : ModuleCat.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    modPullback f g ⟶ Y :=
  ModuleCat.ofHom ((LinearMap.snd R X Y).comp (modPullbackSubmodule f g).subtype)

/-- A concrete span `X ← apex → Y` in `ModuleCat.{u} R`. -/
structure RawModSpan (X Y : LinSpanMod.{u} R) where
  /-- The apex module of the span. -/
  apex : ModuleCat.{u} R
  /-- The left leg `apex ⟶ X`. -/
  left : apex ⟶ X.carrier
  /-- The right leg `apex ⟶ Y`. -/
  right : apex ⟶ Y.carrier

namespace RawModSpan

/-- Span isomorphism equivalence relation on `RawModSpan X Y`. -/
def Rel {X Y : LinSpanMod.{u} R} (s₁ s₂ : RawModSpan X Y) : Prop :=
  ∃ e : s₁.apex ≅ s₂.apex, e.hom ≫ s₂.left = s₁.left ∧ e.hom ≫ s₂.right = s₁.right

theorem rel_refl {X Y : LinSpanMod.{u} R} (s : RawModSpan X Y) : Rel s s :=
  ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩

theorem rel_symm {X Y : LinSpanMod.{u} R} {s₁ s₂ : RawModSpan X Y} (h : Rel s₁ s₂) :
    Rel s₂ s₁ := by
  obtain ⟨e, hl, hr⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · simp [← hl]
  · simp [← hr]

theorem rel_trans {X Y : LinSpanMod.{u} R} {s₁ s₂ s₃ : RawModSpan X Y}
    (h₁ : Rel s₁ s₂) (h₂ : Rel s₂ s₃) : Rel s₁ s₃ := by
  obtain ⟨e₁, hl₁, hr₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂⟩ := h₂
  refine ⟨e₁ ≪≫ e₂, ?_, ?_⟩
  · rw [Iso.trans_hom, Category.assoc, hl₂, hl₁]
  · rw [Iso.trans_hom, Category.assoc, hr₂, hr₁]

/-- Setoid of spans modulo span isomorphism. -/
def setoid (X Y : LinSpanMod.{u} R) : Setoid (RawModSpan X Y) where
  r := Rel
  iseqv := ⟨rel_refl, rel_symm, rel_trans⟩

/-- Construct a `RawModSpan.Rel` witness from a `LinearEquiv` intertwining both legs pointwise. -/
theorem rel_of_linearEquiv {X Y : LinSpanMod.{u} R} {s₁ s₂ : RawModSpan X Y}
    (e : s₁.apex ≃ₗ[R] s₂.apex)
    (hl : ∀ z, s₂.left.hom (e z) = s₁.left.hom z)
    (hr : ∀ z, s₂.right.hom (e z) = s₁.right.hom z) :
    Rel s₁ s₂ :=
  ⟨modLinearEquivToIso e,
    ModuleCat.hom_ext (LinearMap.ext hl),
    ModuleCat.hom_ext (LinearMap.ext hr)⟩

/-- Identity span `(X, id, id)`. -/
def id (X : LinSpanMod.{u} R) : RawModSpan X X where
  apex := X.carrier
  left := 𝟙 X.carrier
  right := 𝟙 X.carrier

/-- Composition of raw spans via pullback in `ModuleCat.{u} R`. -/
def comp {X Y Z : LinSpanMod.{u} R} (s₁ : RawModSpan X Y) (s₂ : RawModSpan Y Z) :
    RawModSpan X Z where
  apex := modPullback s₁.right s₂.left
  left := modPullbackFst s₁.right s₂.left ≫ s₁.left
  right := modPullbackSnd s₁.right s₂.left ≫ s₂.right

/-- Direct-sum tensor product of raw spans. -/
def tensor {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R}
    (s₁ : RawModSpan X₁ Y₁) (s₂ : RawModSpan X₂ Y₂) :
    RawModSpan (of R (X₁ × X₂)) (of R (Y₁ × Y₂)) where
  apex := ModuleCat.of R (s₁.apex × s₂.apex)
  left := ModuleCat.ofHom (LinearMap.prodMap s₁.left.hom s₂.left.hom)
  right := ModuleCat.ofHom (LinearMap.prodMap s₁.right.hom s₂.right.hom)

/-- Dagger (leg-swap) of a raw span. -/
def dagger {X Y : LinSpanMod.{u} R} (s : RawModSpan X Y) : RawModSpan Y X where
  apex := s.apex
  left := s.right
  right := s.left

/-- Graph raw span `(X, id, f)`. -/
def graph {X Y : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier) : RawModSpan X Y where
  apex := X.carrier
  left := 𝟙 X.carrier
  right := f

/-- Cograph raw span `(Y, f, id)`. -/
def cograph {X Y : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier) : RawModSpan X Y where
  apex := Y.carrier
  left := f
  right := 𝟙 Y.carrier

theorem comp_resp {X Y Z : LinSpanMod.{u} R}
    {s₁ s₁' : RawModSpan X Y} {s₂ s₂' : RawModSpan Y Z}
    (h₁ : Rel s₁ s₁') (h₂ : Rel s₂ s₂') :
    Rel (comp s₁ s₂) (comp s₁' s₂') := by
  obtain ⟨e₁, hl₁, hr₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂⟩ := h₂
  let f₁ := modIsoToLinearEquiv e₁
  let f₂ := modIsoToLinearEquiv e₂
  have hmem : ∀ p : modPullbackSubmodule s₁.right s₂.left,
      (f₁ p.1.1, f₂ p.1.2) ∈ modPullbackSubmodule s₁'.right s₂'.left := fun p => by
    rw [mem_modPullbackSubmodule]
    have h1 : s₁'.right.hom (f₁ p.1.1) = s₁.right.hom p.1.1 :=
      congrArg (fun k : s₁.apex ⟶ Y.carrier => k.hom p.1.1) hr₁
    have h2 : s₂'.left.hom (f₂ p.1.2) = s₂.left.hom p.1.2 :=
      congrArg (fun k : s₂.apex ⟶ Y.carrier => k.hom p.1.2) hl₂
    rw [h1, h2]
    exact (mem_modPullbackSubmodule s₁.right s₂.left p.1).mp p.2
  have hmem_inv : ∀ q : modPullbackSubmodule s₁'.right s₂'.left,
      (f₁.symm q.1.1, f₂.symm q.1.2) ∈ modPullbackSubmodule s₁.right s₂.left := fun q => by
    rw [mem_modPullbackSubmodule]
    have h1 : s₁'.right.hom (f₁ (f₁.symm q.1.1)) = s₁.right.hom (f₁.symm q.1.1) :=
      congrArg (fun k : s₁.apex ⟶ Y.carrier => k.hom (f₁.symm q.1.1)) hr₁
    have h2 : s₂'.left.hom (f₂ (f₂.symm q.1.2)) = s₂.left.hom (f₂.symm q.1.2) :=
      congrArg (fun k : s₂.apex ⟶ Y.carrier => k.hom (f₂.symm q.1.2)) hl₂
    rw [← h1, ← h2, f₁.apply_symm_apply, f₂.apply_symm_apply]
    exact (mem_modPullbackSubmodule s₁'.right s₂'.left q.1).mp q.2
  let e : modPullbackSubmodule s₁.right s₂.left ≃ₗ[R]
      modPullbackSubmodule s₁'.right s₂'.left :=
    { toFun := fun p => ⟨(f₁ p.1.1, f₂ p.1.2), hmem p⟩
      invFun := fun q => ⟨(f₁.symm q.1.1, f₂.symm q.1.2), hmem_inv q⟩
      map_add' := fun p q => Subtype.ext (Prod.ext (map_add f₁ _ _) (map_add f₂ _ _))
      map_smul' := fun r p => Subtype.ext (Prod.ext (map_smul f₁ _ _) (map_smul f₂ _ _))
      left_inv := fun p =>
        Subtype.ext (Prod.ext (f₁.symm_apply_apply _) (f₂.symm_apply_apply _))
      right_inv := fun q =>
        Subtype.ext (Prod.ext (f₁.apply_symm_apply _) (f₂.apply_symm_apply _)) }
  refine rel_of_linearEquiv e (fun p => ?_) (fun p => ?_)
  · exact congrArg (fun k : s₁.apex ⟶ X.carrier => k.hom p.1.1) hl₁
  · exact congrArg (fun k : s₂.apex ⟶ Z.carrier => k.hom p.1.2) hr₂

theorem tensor_resp {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R}
    {s₁ s₁' : RawModSpan X₁ Y₁} {s₂ s₂' : RawModSpan X₂ Y₂}
    (h₁ : Rel s₁ s₁') (h₂ : Rel s₂ s₂') :
    Rel (tensor s₁ s₂) (tensor s₁' s₂') := by
  obtain ⟨e₁, hl₁, hr₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂⟩ := h₂
  let f₁ := modIsoToLinearEquiv e₁
  let f₂ := modIsoToLinearEquiv e₂
  refine rel_of_linearEquiv (LinearEquiv.prodCongr f₁ f₂) (fun p => ?_) (fun p => ?_)
  · exact Prod.ext
      (congrArg (fun k : s₁.apex ⟶ X₁.carrier => k.hom p.1) hl₁)
      (congrArg (fun k : s₂.apex ⟶ X₂.carrier => k.hom p.2) hl₂)
  · exact Prod.ext
      (congrArg (fun k : s₁.apex ⟶ Y₁.carrier => k.hom p.1) hr₁)
      (congrArg (fun k : s₂.apex ⟶ Y₂.carrier => k.hom p.2) hr₂)

theorem dagger_resp {X Y : LinSpanMod.{u} R} {s₁ s₂ : RawModSpan X Y}
    (h : Rel s₁ s₂) : Rel (dagger s₁) (dagger s₂) := by
  obtain ⟨e, hl, hr⟩ := h
  exact ⟨e, hr, hl⟩

end RawModSpan

/-- Morphisms in `LinSpanMod.{u} R`: isomorphism classes of spans in `ModuleCat.{u} R`. -/
abbrev Hom (X Y : LinSpanMod.{u} R) : Type (u + 1) :=
  Quotient (RawModSpan.setoid X Y)

/-- Quotient projection from `RawModSpan X Y` into `LinSpanMod.Hom X Y`. -/
abbrev ofSpan {X Y : LinSpanMod.{u} R} (s : RawModSpan X Y) : Hom X Y :=
  Quotient.mk (RawModSpan.setoid X Y) s

theorem sound {X Y : LinSpanMod.{u} R} {s₁ s₂ : RawModSpan X Y}
    (h : RawModSpan.Rel s₁ s₂) : ofSpan s₁ = ofSpan s₂ :=
  Quotient.sound h

theorem exact {X Y : LinSpanMod.{u} R} {s₁ s₂ : RawModSpan X Y}
    (h : ofSpan s₁ = ofSpan s₂) : RawModSpan.Rel s₁ s₂ :=
  Quotient.exact h

/-- Composition of quotient spans in `LinSpanMod.{u} R`. -/
def comp {X Y Z : LinSpanMod.{u} R} : Hom X Y → Hom Y Z → Hom X Z :=
  Quotient.lift₂ (fun s₁ s₂ => ofSpan (RawModSpan.comp s₁ s₂))
    fun _ _ _ _ h₁ h₂ => sound (RawModSpan.comp_resp h₁ h₂)

/-- Direct-sum tensor product of quotient spans in `LinSpanMod.{u} R`. -/
def tensor {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R} :
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (of R (X₁ × X₂)) (of R (Y₁ × Y₂)) :=
  Quotient.lift₂ (fun s₁ s₂ => ofSpan (RawModSpan.tensor s₁ s₂))
    fun _ _ _ _ h₁ h₂ => sound (RawModSpan.tensor_resp h₁ h₂)

/-- Dagger (leg-swap) on quotient spans in `LinSpanMod.{u} R`. -/
def dagger {X Y : LinSpanMod.{u} R} : Hom X Y → Hom Y X :=
  Quotient.lift (fun s => ofSpan (RawModSpan.dagger s))
    fun _ _ h => sound (RawModSpan.dagger_resp h)

instance : Category.{u + 1} (LinSpanMod.{u} R) where
  Hom := Hom
  id X := ofSpan (RawModSpan.id X)
  comp := comp
  id_comp {X Y} f := by
    refine Quotient.inductionOn f fun s => sound ?_
    let e : modPullbackSubmodule (𝟙 X.carrier) s.left ≃ₗ[R] s.apex :=
      { toFun := fun p => p.1.2
        invFun := fun z => ⟨(s.left.hom z, z), by simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun p => by
          apply Subtype.ext
          apply Prod.ext
          · exact ((mem_modPullbackSubmodule (𝟙 X.carrier) s.left p.1).mp p.2).symm
          · rfl
        right_inv := fun _ => rfl }
    refine RawModSpan.rel_of_linearEquiv e (fun p => ?_) (fun _ => rfl)
    exact ((mem_modPullbackSubmodule (𝟙 X.carrier) s.left p.1).mp p.2).symm
  comp_id {X Y} f := by
    refine Quotient.inductionOn f fun s => sound ?_
    let e : modPullbackSubmodule s.right (𝟙 Y.carrier) ≃ₗ[R] s.apex :=
      { toFun := fun p => p.1.1
        invFun := fun z => ⟨(z, s.right.hom z), by simp⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun p => by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · exact (mem_modPullbackSubmodule s.right (𝟙 Y.carrier) p.1).mp p.2
        right_inv := fun _ => rfl }
    refine RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun p => ?_)
    exact (mem_modPullbackSubmodule s.right (𝟙 Y.carrier) p.1).mp p.2
  assoc {W X Y Z} f g h := by
    refine Quotient.inductionOn₃ f g h fun s₁ s₂ s₃ => sound ?_
    let e : modPullbackSubmodule (modPullbackSnd s₁.right s₂.left ≫ s₂.right) s₃.left ≃ₗ[R]
        modPullbackSubmodule s₁.right (modPullbackFst s₂.right s₃.left ≫ s₂.left) :=
      { toFun := fun p =>
          ⟨(p.1.1.1.1, ⟨(p.1.1.1.2, p.1.2), by
            rw [mem_modPullbackSubmodule]
            exact (mem_modPullbackSubmodule _ _ p.1).mp p.2⟩), by
            rw [mem_modPullbackSubmodule]
            exact (mem_modPullbackSubmodule _ _ p.1.1.1).mp p.1.1.2⟩
        invFun := fun q =>
          ⟨(⟨(q.1.1, q.1.2.1.1), by
            rw [mem_modPullbackSubmodule]
            exact (mem_modPullbackSubmodule _ _ q.1).mp q.2⟩, q.1.2.1.2), by
            rw [mem_modPullbackSubmodule]
            exact (mem_modPullbackSubmodule _ _ q.1.2.1).mp q.1.2.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun _ => rfl)

/-- Graph morphism `(X, id, f) : X ⟶ Y` in `LinSpanMod.{u} R`. -/
def graph {X Y : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier) : X ⟶ Y :=
  ofSpan (RawModSpan.graph f)

/-- Cograph morphism `(Y, f, id) : X ⟶ Y` in `LinSpanMod.{u} R`. -/
def cograph {X Y : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier) : X ⟶ Y :=
  ofSpan (RawModSpan.cograph f)

theorem ofSpan_comp_graph {X Y Z : LinSpanMod.{u} R} (s : RawModSpan X Y)
    (g : Y.carrier ⟶ Z.carrier) :
    (ofSpan s : X ⟶ Y) ≫ graph g = ofSpan ⟨s.apex, s.left, s.right ≫ g⟩ := by
  refine sound ?_
  let e : modPullbackSubmodule s.right (𝟙 Y.carrier) ≃ₗ[R] s.apex :=
    { toFun := fun p => p.1.1
      invFun := fun z => ⟨(z, s.right.hom z), by simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · exact (mem_modPullbackSubmodule s.right (𝟙 Y.carrier) p.1).mp p.2
      right_inv := fun _ => rfl }
  refine RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun p => ?_)
  change g.hom (s.right.hom p.1.1) = g.hom p.1.2
  exact congrArg g.hom ((mem_modPullbackSubmodule s.right (𝟙 Y.carrier) p.1).mp p.2)

theorem cograph_comp_ofSpan {X Y Z : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier)
    (s : RawModSpan Y Z) :
    cograph f ≫ (ofSpan s : Y ⟶ Z) = ofSpan ⟨s.apex, s.left ≫ f, s.right⟩ := by
  refine sound ?_
  let e : modPullbackSubmodule (𝟙 Y.carrier) s.left ≃ₗ[R] s.apex :=
    { toFun := fun p => p.1.2
      invFun := fun z => ⟨(s.left.hom z, z), by simp⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun p => by
        apply Subtype.ext; apply Prod.ext
        · exact ((mem_modPullbackSubmodule (𝟙 Y.carrier) s.left p.1).mp p.2).symm
        · rfl
      right_inv := fun _ => rfl }
  refine RawModSpan.rel_of_linearEquiv e (fun p => ?_) (fun _ => rfl)
  change f.hom (s.left.hom p.1.2) = f.hom p.1.1
  exact congrArg f.hom ((mem_modPullbackSubmodule (𝟙 Y.carrier) s.left p.1).mp p.2).symm

@[simp]
theorem graph_id (X : LinSpanMod.{u} R) : graph (𝟙 X.carrier) = 𝟙 X :=
  rfl

@[simp]
theorem graph_comp {X Y Z : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier)
    (g : Y.carrier ⟶ Z.carrier) :
    graph (f ≫ g) = graph f ≫ graph g :=
  (ofSpan_comp_graph (RawModSpan.graph f) g).symm

@[simp]
theorem cograph_id (X : LinSpanMod.{u} R) : cograph (𝟙 X.carrier) = 𝟙 X :=
  rfl

@[simp]
theorem cograph_comp {X Y Z : LinSpanMod.{u} R} (f : Z.carrier ⟶ Y.carrier)
    (g : Y.carrier ⟶ X.carrier) :
    cograph (f ≫ g) = cograph g ≫ cograph f :=
  (cograph_comp_ofSpan g (RawModSpan.cograph f)).symm

theorem graph_iso_eq_cograph_inv {X Y : LinSpanMod.{u} R} (e : X.carrier ≅ Y.carrier) :
    graph e.hom = cograph e.inv :=
  sound ⟨e, e.hom_inv_id, Category.comp_id e.hom⟩

theorem graph_iso_comp_ofSpan {X Y Z : LinSpanMod.{u} R} (e : X.carrier ≅ Y.carrier)
    (s : RawModSpan Y Z) :
    graph e.hom ≫ (ofSpan s : Y ⟶ Z) = ofSpan ⟨s.apex, s.left ≫ e.inv, s.right⟩ := by
  rw [graph_iso_eq_cograph_inv, cograph_comp_ofSpan]

/-- Lift an isomorphism of underlying modules to an isomorphism in `LinSpanMod.{u} R`. -/
@[simps]
def graphIso {X Y : LinSpanMod.{u} R} (e : X.carrier ≅ Y.carrier) : X ≅ Y where
  hom := graph e.hom
  inv := graph e.inv
  hom_inv_id := by rw [← graph_comp, e.hom_inv_id, graph_id]
  inv_hom_id := by rw [← graph_comp, e.inv_hom_id, graph_id]

instance : DaggerCategory (LinSpanMod.{u} R) where
  dagger := dagger
  dagger_id _ := rfl
  dagger_comp {X Y Z} f g := by
    refine Quotient.inductionOn₂ f g fun s₁ s₂ => sound ?_
    let e : modPullbackSubmodule s₁.right s₂.left ≃ₗ[R]
        modPullbackSubmodule s₂.left s₁.right :=
      { toFun := fun p => ⟨(p.1.2, p.1.1), by
          rw [mem_modPullbackSubmodule]
          exact ((mem_modPullbackSubmodule _ _ p.1).mp p.2).symm⟩
        invFun := fun q => ⟨(q.1.2, q.1.1), by
          rw [mem_modPullbackSubmodule]
          exact ((mem_modPullbackSubmodule _ _ q.1).mp q.2).symm⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun _ => rfl)
  dagger_dagger {_ _} f := Quotient.inductionOn f fun _ => rfl

@[simp]
theorem dagger_graph {X Y : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier) :
    (graph f)† = cograph f :=
  rfl

@[simp]
theorem dagger_cograph {X Y : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier) :
    (cograph f)† = graph f :=
  rfl

@[simp]
theorem dagger_graphIso {X Y : LinSpanMod.{u} R} (e : X.carrier ≅ Y.carrier) :
    (graphIso e).hom† = (graphIso e).inv :=
  (graph_iso_eq_cograph_inv e.symm).symm

/-! #### Direct-Sum Symmetric Monoidal and Dagger Monoidal Structure on `LinSpanMod.{u} R` -/

/-- Left unitor linear equivalence `(PUnit × X) ≃ₗ[R] X`. -/
def leftUnitorEquiv (X : LinSpanMod.{u} R) : (PUnit.{u + 1} × X) ≃ₗ[R] X where
  toFun p := p.2
  invFun x := (PUnit.unit, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.1; rfl
  right_inv _ := rfl

/-- Right unitor linear equivalence `(X × PUnit) ≃ₗ[R] X`. -/
def rightUnitorEquiv (X : LinSpanMod.{u} R) : (X × PUnit.{u + 1}) ≃ₗ[R] X where
  toFun p := p.1
  invFun x := (x, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.2; rfl
  right_inv _ := rfl

instance : MonoidalCategoryStruct (LinSpanMod.{u} R) where
  tensorObj X Y := of R (X × Y)
  whiskerLeft X _ _ g := tensor (𝟙 X) g
  whiskerRight f Y := tensor f (𝟙 Y)
  tensorHom f g := tensor f g
  tensorUnit := of R PUnit.{u + 1}
  associator X Y Z := graphIso (modLinearEquivToIso (LinearEquiv.prodAssoc R X Y Z))
  leftUnitor X := graphIso (modLinearEquivToIso (leftUnitorEquiv X))
  rightUnitor X := graphIso (modLinearEquivToIso (rightUnitorEquiv X))

theorem tensorHom_ofSpan {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R}
    (s₁ : RawModSpan X₁ Y₁) (s₂ : RawModSpan X₂ Y₂) :
    ((ofSpan s₁ : X₁ ⟶ Y₁) ⊗ₘ (ofSpan s₂ : X₂ ⟶ Y₂) : X₁ ⊗ X₂ ⟶ Y₁ ⊗ Y₂) =
      ofSpan (RawModSpan.tensor s₁ s₂) :=
  rfl

theorem graph_prodMap {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R}
    (f : X₁.carrier ⟶ Y₁.carrier) (g : X₂.carrier ⟶ Y₂.carrier) :
    graph f ⊗ₘ graph g =
      graph (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (ModuleCat.ofHom (LinearMap.prodMap f.hom g.hom)) :=
  rfl

instance : MonoidalCategory (LinSpanMod.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ => by
      refine Quotient.inductionOn₂ f₁ f₂ fun s₁ t₁ =>
        Quotient.inductionOn₂ g₁ g₂ fun s₂ t₂ => sound ?_
      let e : modPullbackSubmodule (RawModSpan.tensor s₁ t₁).right
          (RawModSpan.tensor s₂ t₂).left ≃ₗ[R]
          (modPullbackSubmodule s₁.right s₂.left × modPullbackSubmodule t₁.right t₂.left) :=
        { toFun := fun p =>
            (⟨(p.1.1.1, p.1.2.1), by
                rw [mem_modPullbackSubmodule]
                exact congrArg Prod.fst ((mem_modPullbackSubmodule _ _ p.1).mp p.2)⟩,
             ⟨(p.1.1.2, p.1.2.2), by
                rw [mem_modPullbackSubmodule]
                exact congrArg Prod.snd ((mem_modPullbackSubmodule _ _ p.1).mp p.2)⟩)
          invFun := fun q =>
            ⟨((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), by
              rw [mem_modPullbackSubmodule]
              exact Prod.ext
                ((mem_modPullbackSubmodule _ _ q.1.1).mp q.1.2)
                ((mem_modPullbackSubmodule _ _ q.2.1).mp q.2.2)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun _ => rfl))
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      refine Quotient.inductionOn₃ f₁ f₂ f₃ fun s₁ s₂ s₃ => ?_
      change (ofSpan (RawModSpan.tensor (RawModSpan.tensor s₁ s₂) s₃) :
          (X₁ ⊗ X₂) ⊗ X₃ ⟶ (Y₁ ⊗ Y₂) ⊗ Y₃) ≫
          graph (modLinearEquivToIso (LinearEquiv.prodAssoc R Y₁ Y₂ Y₃)).hom =
        graph (modLinearEquivToIso (LinearEquiv.prodAssoc R X₁ X₂ X₃)).hom ≫
          ofSpan (RawModSpan.tensor s₁ (RawModSpan.tensor s₂ s₃))
      rw [ofSpan_comp_graph, graph_iso_comp_ofSpan]
      exact sound (RawModSpan.rel_of_linearEquiv
        (LinearEquiv.prodAssoc R s₁.apex s₂.apex s₃.apex) (fun _ => rfl) (fun _ => rfl)))
    (leftUnitor_naturality := fun {X Y} f => by
      refine Quotient.inductionOn f fun s => ?_
      change (ofSpan (RawModSpan.tensor (RawModSpan.id (𝟙_ (LinSpanMod.{u} R))) s) :
          𝟙_ (LinSpanMod.{u} R) ⊗ X ⟶ 𝟙_ (LinSpanMod.{u} R) ⊗ Y) ≫
          graph (modLinearEquivToIso (leftUnitorEquiv Y)).hom =
        graph (modLinearEquivToIso (leftUnitorEquiv X)).hom ≫ ofSpan s
      rw [ofSpan_comp_graph, graph_iso_comp_ofSpan]
      exact sound (RawModSpan.rel_of_linearEquiv
        (leftUnitorEquiv ⟨s.apex⟩) (fun p => by cases p.1; rfl) (fun _ => rfl)))
    (rightUnitor_naturality := fun {X Y} f => by
      refine Quotient.inductionOn f fun s => ?_
      change (ofSpan (RawModSpan.tensor s (RawModSpan.id (𝟙_ (LinSpanMod.{u} R)))) :
          X ⊗ 𝟙_ (LinSpanMod.{u} R) ⟶ Y ⊗ 𝟙_ (LinSpanMod.{u} R)) ≫
          graph (modLinearEquivToIso (rightUnitorEquiv Y)).hom =
        graph (modLinearEquivToIso (rightUnitorEquiv X)).hom ≫ ofSpan s
      rw [ofSpan_comp_graph, graph_iso_comp_ofSpan]
      exact sound (RawModSpan.rel_of_linearEquiv
        (rightUnitorEquiv ⟨s.apex⟩) (fun p => by cases p.2; rfl) (fun _ => rfl)))
    (pentagon := fun W X Y Z => by
      change (graph _ ⊗ₘ graph _) ≫ graph _ ≫ (graph _ ⊗ₘ graph _) = graph _ ≫ graph _
      simp only [graph_prodMap, ← graph_comp]
      exact congrArg graph (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))
    (triangle := fun X Y => by
      change graph _ ≫ (graph _ ⊗ₘ graph _) = graph _ ⊗ₘ graph _
      simp only [graph_prodMap, ← graph_comp]
      exact congrArg graph (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl)))

instance : BraidedCategory (LinSpanMod.{u} R) where
  braiding X Y := graphIso (modLinearEquivToIso (LinearEquiv.prodComm R X Y))
  braiding_naturality_right X {Y Z} f := by
    refine Quotient.inductionOn f fun s => ?_
    change (ofSpan (RawModSpan.tensor (RawModSpan.id X) s) : X ⊗ Y ⟶ X ⊗ Z) ≫
        graph (modLinearEquivToIso (LinearEquiv.prodComm R X Z)).hom =
      graph (modLinearEquivToIso (LinearEquiv.prodComm R X Y)).hom ≫
        ofSpan (RawModSpan.tensor s (RawModSpan.id X))
    rw [ofSpan_comp_graph, graph_iso_comp_ofSpan]
    exact sound (RawModSpan.rel_of_linearEquiv
      (LinearEquiv.prodComm R X.carrier s.apex) (fun _ => rfl) (fun _ => rfl))
  braiding_naturality_left {X Y} f Z := by
    refine Quotient.inductionOn f fun s => ?_
    change (ofSpan (RawModSpan.tensor s (RawModSpan.id Z)) : X ⊗ Z ⟶ Y ⊗ Z) ≫
        graph (modLinearEquivToIso (LinearEquiv.prodComm R Y Z)).hom =
      graph (modLinearEquivToIso (LinearEquiv.prodComm R X Z)).hom ≫
        ofSpan (RawModSpan.tensor (RawModSpan.id Z) s)
    rw [ofSpan_comp_graph, graph_iso_comp_ofSpan]
    exact sound (RawModSpan.rel_of_linearEquiv
      (LinearEquiv.prodComm R s.apex Z.carrier) (fun _ => rfl) (fun _ => rfl))
  hexagon_forward X Y Z := by
    change graph _ ≫ graph _ ≫ graph _ = (graph _ ⊗ₘ graph _) ≫ graph _ ≫ (graph _ ⊗ₘ graph _)
    simp only [graph_prodMap, ← graph_comp]
    exact congrArg graph (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
  hexagon_reverse X Y Z := by
    change graph _ ≫ graph _ ≫ graph _ = (graph _ ⊗ₘ graph _) ≫ graph _ ≫ (graph _ ⊗ₘ graph _)
    simp only [graph_prodMap, ← graph_comp]
    exact congrArg graph (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

instance : SymmetricCategory (LinSpanMod.{u} R) where
  symmetry X Y := by
    change graph _ ≫ graph _ = 𝟙 (X ⊗ Y)
    rw [← graph_comp, ← graph_id]
    exact congrArg graph (ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))

instance : DaggerMonoidalCategory (LinSpanMod.{u} R) where
  dagger_tensorHom f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  associator_isUnitary _ _ _ := dagger_graphIso _
  leftUnitor_isUnitary _ := dagger_graphIso _
  rightUnitor_isUnitary _ := dagger_graphIso _

instance : DaggerBraidedCategory (LinSpanMod.{u} R) where
  braiding_isUnitary _ _ := dagger_graphIso _

/-! #### Self-Dual Dagger Compact Closed Structure on `LinSpanMod.{u} R` -/

/-- The canonical diagonal cup `(X, 0, Δ) : 𝟙_ ⟶ X ⊗ X` in `LinSpanMod.{u} R`. -/
def cupRaw (X : LinSpanMod.{u} R) : RawModSpan (𝟙_ (LinSpanMod.{u} R)) (X ⊗ X) where
  apex := X.carrier
  left := ModuleCat.ofHom (0 : X.carrier →ₗ[R] (𝟙_ (LinSpanMod.{u} R)).carrier)
  right := ModuleCat.ofHom
    (LinearMap.prod LinearMap.id LinearMap.id : X.carrier →ₗ[R] (X ⊗ X).carrier)

/-- The canonical diagonal cap `(X, Δ, 0) : X ⊗ X ⟶ 𝟙_` in `LinSpanMod.{u} R`. -/
def capRaw (X : LinSpanMod.{u} R) : RawModSpan (X ⊗ X) (𝟙_ (LinSpanMod.{u} R)) where
  apex := X.carrier
  left := ModuleCat.ofHom
    (LinearMap.prod LinearMap.id LinearMap.id : X.carrier →ₗ[R] (X ⊗ X).carrier)
  right := ModuleCat.ofHom (0 : X.carrier →ₗ[R] (𝟙_ (LinSpanMod.{u} R)).carrier)

instance : SelfDualCompactCategory (LinSpanMod.{u} R) where
  cup X := ofSpan (cupRaw X)
  cap X := ofSpan (capRaw X)
  cup_cap X := by
    change (ofSpan (RawModSpan.tensor (RawModSpan.id X) (cupRaw X)) :
          X ⊗ 𝟙_ (LinSpanMod.{u} R) ⟶ X ⊗ (X ⊗ X)) ≫
        (graph (modLinearEquivToIso (LinearEquiv.prodAssoc R X X X)).inv ≫
          ofSpan (RawModSpan.tensor (capRaw X) (RawModSpan.id X))) =
      graph (modLinearEquivToIso (rightUnitorEquiv X)).hom ≫
        graph (modLinearEquivToIso (leftUnitorEquiv X)).inv
    rw [← Category.assoc, ofSpan_comp_graph, ← graph_comp]
    refine sound ?_
    let sL : RawModSpan (X ⊗ 𝟙_ (LinSpanMod.{u} R)) ((X ⊗ X) ⊗ X) :=
      ⟨ModuleCat.of R (X × X),
       (RawModSpan.tensor (RawModSpan.id X) (cupRaw X)).left,
       (RawModSpan.tensor (RawModSpan.id X) (cupRaw X)).right ≫
         (modLinearEquivToIso (LinearEquiv.prodAssoc R X X X)).inv⟩
    let sR : RawModSpan ((X ⊗ X) ⊗ X) (𝟙_ (LinSpanMod.{u} R) ⊗ X) :=
      RawModSpan.tensor (capRaw X) (RawModSpan.id X)
    let e : modPullbackSubmodule sL.right sR.left ≃ₗ[R] (X × PUnit.{u + 1}) :=
      { toFun := fun p => (p.1.1.1, PUnit.unit)
        invFun := fun q => ⟨((q.1, q.1), (q.1, q.1)), by rw [mem_modPullbackSubmodule]; rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun p => by
          have hp := (mem_modPullbackSubmodule sL.right sR.left p.1).mp p.2
          have h1 : p.1.1.1 = p.1.2.1 := congrArg (fun t => t.1.1) hp
          have h2 : p.1.1.2 = p.1.2.1 := congrArg (fun t => t.1.2) hp
          have h3 : p.1.1.2 = p.1.2.2 := congrArg (fun t : (X × X) × X => t.2) hp
          apply Subtype.ext
          exact Prod.ext (Prod.ext rfl (h2.trans h1.symm).symm)
            (Prod.ext h1 (h3.symm.trans (h2.trans h1.symm)).symm)
        right_inv := fun q => by cases q.2; rfl }
    refine RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun p => ?_)
    have hp := (mem_modPullbackSubmodule sL.right sR.left p.1).mp p.2
    have h1 : p.1.1.1 = p.1.2.1 := congrArg (fun t : (X × X) × X => t.1.1) hp
    have h2 : p.1.1.2 = p.1.2.1 := congrArg (fun t : (X × X) × X => t.1.2) hp
    have h3 : p.1.1.2 = p.1.2.2 := congrArg (fun t : (X × X) × X => t.2) hp
    exact Prod.ext rfl (h1.trans (h2.symm.trans h3))
  cap_cup X := by
    change (ofSpan (RawModSpan.tensor (cupRaw X) (RawModSpan.id X)) :
          𝟙_ (LinSpanMod.{u} R) ⊗ X ⟶ (X ⊗ X) ⊗ X) ≫
        (graph (modLinearEquivToIso (LinearEquiv.prodAssoc R X X X)).hom ≫
          ofSpan (RawModSpan.tensor (RawModSpan.id X) (capRaw X))) =
      graph (modLinearEquivToIso (leftUnitorEquiv X)).hom ≫
        graph (modLinearEquivToIso (rightUnitorEquiv X)).inv
    rw [← Category.assoc, ofSpan_comp_graph, ← graph_comp]
    refine sound ?_
    let sL : RawModSpan (𝟙_ (LinSpanMod.{u} R) ⊗ X) (X ⊗ (X ⊗ X)) :=
      ⟨ModuleCat.of R (X × X),
       (RawModSpan.tensor (cupRaw X) (RawModSpan.id X)).left,
       (RawModSpan.tensor (cupRaw X) (RawModSpan.id X)).right ≫
         (modLinearEquivToIso (LinearEquiv.prodAssoc R X X X)).hom⟩
    let sR : RawModSpan (X ⊗ (X ⊗ X)) (X ⊗ 𝟙_ (LinSpanMod.{u} R)) :=
      RawModSpan.tensor (RawModSpan.id X) (capRaw X)
    let e : modPullbackSubmodule sL.right sR.left ≃ₗ[R] (PUnit.{u + 1} × X) :=
      { toFun := fun p => (PUnit.unit, p.1.1.2)
        invFun := fun q => ⟨((q.2, q.2), (q.2, q.2)), by rw [mem_modPullbackSubmodule]; rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun p => by
          have hp := (mem_modPullbackSubmodule sL.right sR.left p.1).mp p.2
          have h1 : p.1.1.1 = p.1.2.1 := congrArg (fun t : X × (X × X) => t.1) hp
          have h2 : p.1.1.1 = p.1.2.2 := congrArg (fun t : X × (X × X) => t.2.1) hp
          have h3 : p.1.1.2 = p.1.2.2 := congrArg (fun t : X × (X × X) => t.2.2) hp
          apply Subtype.ext
          exact Prod.ext (Prod.ext (h3.trans h2.symm) rfl)
            (Prod.ext (h3.trans (h2.symm.trans h1)) h3)
        right_inv := fun q => by cases q.1; rfl }
    refine RawModSpan.rel_of_linearEquiv e (fun _ => rfl) (fun p => ?_)
    have hp := (mem_modPullbackSubmodule sL.right sR.left p.1).mp p.2
    have h1 : p.1.1.1 = p.1.2.1 := congrArg (fun t : X × (X × X) => t.1) hp
    have h2 : p.1.1.1 = p.1.2.2 := congrArg (fun t : X × (X × X) => t.2.1) hp
    have h3 : p.1.1.2 = p.1.2.2 := congrArg (fun t : X × (X × X) => t.2.2) hp
    exact Prod.ext (h3.trans (h2.symm.trans h1)) rfl
  cup_symm X := by
    change ofSpan (cupRaw X) ≫ graph (modLinearEquivToIso (LinearEquiv.prodComm R X X)).hom =
      ofSpan (cupRaw X)
    rw [ofSpan_comp_graph]
    rfl

instance : SelfDualDaggerCompactCategory (LinSpanMod.{u} R) where
  dagger_cup _ := rfl

/-! #### Canonical Graph and Cograph Functors into `LinSpanMod.{u} R` -/

variable (R)

/-- The canonical graph functor `ModuleCat.{u} R ⥤ LinSpanMod.{u} R` sending `f ↦ (X, id, f)`. -/
def graphFunctor : ModuleCat.{u} R ⥤ LinSpanMod.{u} R where
  obj M := ⟨M⟩
  map f := graph f
  map_id _ := rfl
  map_comp f g := graph_comp (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) f g

instance : (graphFunctor R).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨e, hl, hr⟩ := exact h
    let e' : X ≅ X := e
    have hl' : e'.hom ≫ 𝟙 X = 𝟙 X := hl
    have hr' : e'.hom ≫ g = f := hr
    rw [Category.comp_id] at hl'
    rw [hl', Category.id_comp] at hr'
    exact hr'.symm

/-- The canonical cograph functor `(ModuleCat.{u} R)ᵒᵖ ⥤ LinSpanMod.{u} R` sending
`f ↦ (X, f, id)`. -/
def cographFunctor : (ModuleCat.{u} R)ᵒᵖ ⥤ LinSpanMod.{u} R where
  obj M := ⟨M.unop⟩
  map f := cograph f.unop
  map_id _ := rfl
  map_comp f g := cograph_comp (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) g.unop f.unop

instance : (cographFunctor R).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨e, hl, hr⟩ := exact h
    let e' : Y.unop ≅ Y.unop := e
    have hl' : e'.hom ≫ g.unop = f.unop := hl
    have hr' : e'.hom ≫ 𝟙 Y.unop = 𝟙 Y.unop := hr
    rw [Category.comp_id] at hr'
    rw [hr', Category.id_comp] at hl'
    exact Quiver.Hom.unop_inj hl'.symm

end Basic

end LinSpanMod

/-! ### 2. Non-Strict Finite-Dimensional Linear Spans (`LinSpanFGFree.{u} R`) -/

/-- A wrapper over `FGFreeMod.{u} R` serving as the object type of the finite-dimensional linear
span category `LinSpanFGFree.{u} R`. -/
structure LinSpanFGFree (R : Type u) [CommRing R] where
  /-- The underlying finitely generated free `R`-module. -/
  carrier : FGFreeMod.{u} R

namespace LinSpanFGFree

section RawDef

variable {R : Type u} [CommRing R]

/-- Underlying type of an object of `LinSpanFGFree.{u} R`. -/
@[reducible]
def type (X : LinSpanFGFree.{u} R) : Type u :=
  X.carrier.carrier.carrier

instance : CoeSort (LinSpanFGFree.{u} R) (Type u) :=
  ⟨LinSpanFGFree.type⟩

/-- Lift an unbundled finitely generated free `R`-module into `LinSpanFGFree.{u} R`. -/
abbrev of (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : LinSpanFGFree.{u} R :=
  ⟨FGFreeMod.of R M⟩

/-- Embed an object of `LinSpanFGFree.{u} R` into `LinSpanMod.{u} R`. -/
abbrev toModObj (X : LinSpanFGFree.{u} R) : LinSpanMod.{u} R :=
  ⟨X.carrier.carrier⟩

/-- A concrete span `X ← apex → Y` in `FGFreeMod.{u} R`. -/
structure RawFGFreeSpan (X Y : LinSpanFGFree.{u} R) where
  /-- The finitely generated free apex module. -/
  apex : FGFreeMod.{u} R
  /-- The left leg `apex ⟶ X`. -/
  left : apex ⟶ X.carrier
  /-- The right leg `apex ⟶ Y`. -/
  right : apex ⟶ Y.carrier

namespace RawFGFreeSpan

/-- View a raw span in `FGFreeMod.{u} R` as a raw span in `ModuleCat.{u} R`. -/
def toMod {X Y : LinSpanFGFree.{u} R} (s : RawFGFreeSpan X Y) :
    LinSpanMod.RawModSpan X.toModObj Y.toModObj where
  apex := s.apex.carrier
  left := s.left
  right := s.right

/-- Span isomorphism equivalence relation on `RawFGFreeSpan X Y`. -/
def Rel {X Y : LinSpanFGFree.{u} R} (s₁ s₂ : RawFGFreeSpan X Y) : Prop :=
  ∃ e : s₁.apex ≅ s₂.apex, e.hom ≫ s₂.left = s₁.left ∧ e.hom ≫ s₂.right = s₁.right

/-- Span isomorphism in `FGFreeMod.{u} R` coincides with span isomorphism in `ModuleCat.{u} R`. -/
theorem rel_iff_toMod {X Y : LinSpanFGFree.{u} R} {s₁ s₂ : RawFGFreeSpan X Y} :
    Rel s₁ s₂ ↔ LinSpanMod.RawModSpan.Rel s₁.toMod s₂.toMod := by
  constructor
  · rintro ⟨e, hl, hr⟩
    exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, hl, hr⟩
  · rintro ⟨e, hl, hr⟩
    exact ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩, hl, hr⟩

/-- Setoid of spans in `FGFreeMod.{u} R` modulo span isomorphism. -/
def setoid (X Y : LinSpanFGFree.{u} R) : Setoid (RawFGFreeSpan X Y) where
  r := Rel
  iseqv :=
    ⟨fun s => rel_iff_toMod.mpr (LinSpanMod.RawModSpan.rel_refl s.toMod),
     fun h => rel_iff_toMod.mpr (LinSpanMod.RawModSpan.rel_symm (rel_iff_toMod.mp h)),
     fun h₁ h₂ => rel_iff_toMod.mpr
       (LinSpanMod.RawModSpan.rel_trans (rel_iff_toMod.mp h₁) (rel_iff_toMod.mp h₂))⟩

/-- Identity raw span in `FGFreeMod.{u} R`. -/
def id (X : LinSpanFGFree.{u} R) : RawFGFreeSpan X X where
  apex := X.carrier
  left := 𝟙 X.carrier
  right := 𝟙 X.carrier

/-- Direct-sum tensor product of raw spans in `FGFreeMod.{u} R`. -/
def tensor {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R}
    (s₁ : RawFGFreeSpan X₁ Y₁) (s₂ : RawFGFreeSpan X₂ Y₂) :
    RawFGFreeSpan ⟨X₁.carrier ⊗ X₂.carrier⟩ ⟨Y₁.carrier ⊗ Y₂.carrier⟩ where
  apex := s₁.apex ⊗ s₂.apex
  left := s₁.left ⊗ₘ s₂.left
  right := s₁.right ⊗ₘ s₂.right

/-- Dagger (leg-swap) of a raw span in `FGFreeMod.{u} R`. -/
def dagger {X Y : LinSpanFGFree.{u} R} (s : RawFGFreeSpan X Y) : RawFGFreeSpan Y X where
  apex := s.apex
  left := s.right
  right := s.left

/-- Graph raw span `(X, id, f)` in `FGFreeMod.{u} R`. -/
def graph {X Y : LinSpanFGFree.{u} R} (f : X.carrier ⟶ Y.carrier) : RawFGFreeSpan X Y where
  apex := X.carrier
  left := 𝟙 X.carrier
  right := f

/-- Cograph raw span `(Y, f, id)` in `FGFreeMod.{u} R`. -/
def cograph {X Y : LinSpanFGFree.{u} R} (f : Y.carrier ⟶ X.carrier) : RawFGFreeSpan X Y where
  apex := Y.carrier
  left := f
  right := 𝟙 Y.carrier

end RawFGFreeSpan

/-- Morphisms in `LinSpanFGFree.{u} R`: isomorphism classes of spans in `FGFreeMod.{u} R`. -/
abbrev Hom (X Y : LinSpanFGFree.{u} R) : Type (u + 1) :=
  Quotient (RawFGFreeSpan.setoid X Y)

/-- Quotient projection from `RawFGFreeSpan X Y` into `LinSpanFGFree.Hom X Y`. -/
abbrev ofSpan {X Y : LinSpanFGFree.{u} R} (s : RawFGFreeSpan X Y) : Hom X Y :=
  Quotient.mk (RawFGFreeSpan.setoid X Y) s

theorem sound {X Y : LinSpanFGFree.{u} R} {s₁ s₂ : RawFGFreeSpan X Y}
    (h : RawFGFreeSpan.Rel s₁ s₂) : ofSpan s₁ = ofSpan s₂ :=
  Quotient.sound h

theorem exact {X Y : LinSpanFGFree.{u} R} {s₁ s₂ : RawFGFreeSpan X Y}
    (h : ofSpan s₁ = ofSpan s₂) : RawFGFreeSpan.Rel s₁ s₂ :=
  Quotient.exact h

/-- Faithful map on morphisms sending `LinSpanFGFree.Hom X Y` into `LinSpanMod.Hom`. -/
def toModHom {X Y : LinSpanFGFree.{u} R} : Hom X Y → (X.toModObj ⟶ Y.toModObj) :=
  Quotient.lift (fun s => LinSpanMod.ofSpan s.toMod)
    fun _ _ h => LinSpanMod.sound (RawFGFreeSpan.rel_iff_toMod.mp h)

theorem toModHom_injective {X Y : LinSpanFGFree.{u} R} :
    Function.Injective (@toModHom R _ X Y) := by
  intro f g h
  refine Quotient.inductionOn₂ f g (fun s₁ s₂ h' => ?_) h
  exact sound (RawFGFreeSpan.rel_iff_toMod.mpr (LinSpanMod.exact h'))

end RawDef

section PIDStructure

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Composition of raw spans in `FGFreeMod.{u} R` via `FGFreeMod.pullback`. -/
noncomputable def RawFGFreeSpan.comp {X Y Z : LinSpanFGFree.{u} R}
    (s₁ : RawFGFreeSpan X Y) (s₂ : RawFGFreeSpan Y Z) : RawFGFreeSpan X Z where
  apex := FGFreeMod.pullback s₁.right s₂.left
  left := FGFreeMod.pullbackFst s₁.right s₂.left ≫ s₁.left
  right := FGFreeMod.pullbackSnd s₁.right s₂.left ≫ s₂.right

theorem RawFGFreeSpan.comp_toMod {X Y Z : LinSpanFGFree.{u} R}
    (s₁ : RawFGFreeSpan X Y) (s₂ : RawFGFreeSpan Y Z) :
    (s₁.comp s₂).toMod = LinSpanMod.RawModSpan.comp s₁.toMod s₂.toMod :=
  rfl

/-- Composition of quotient spans in `LinSpanFGFree.{u} R`. -/
noncomputable def comp {X Y Z : LinSpanFGFree.{u} R} : Hom X Y → Hom Y Z → Hom X Z :=
  Quotient.lift₂ (fun s₁ s₂ => ofSpan (RawFGFreeSpan.comp s₁ s₂))
    fun _ _ _ _ h₁ h₂ => sound (RawFGFreeSpan.rel_iff_toMod.mpr
      (LinSpanMod.RawModSpan.comp_resp
        (RawFGFreeSpan.rel_iff_toMod.mp h₁)
        (RawFGFreeSpan.rel_iff_toMod.mp h₂)))

/-- Direct-sum tensor product of quotient spans in `LinSpanFGFree.{u} R`. -/
def tensor {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R} :
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom ⟨X₁.carrier ⊗ X₂.carrier⟩ ⟨Y₁.carrier ⊗ Y₂.carrier⟩ :=
  Quotient.lift₂ (fun s₁ s₂ => ofSpan (RawFGFreeSpan.tensor s₁ s₂))
    fun _ _ _ _ h₁ h₂ => sound (RawFGFreeSpan.rel_iff_toMod.mpr
      (LinSpanMod.RawModSpan.tensor_resp
        (RawFGFreeSpan.rel_iff_toMod.mp h₁)
        (RawFGFreeSpan.rel_iff_toMod.mp h₂)))

/-- Dagger (leg-swap) on quotient spans in `LinSpanFGFree.{u} R`. -/
def dagger {X Y : LinSpanFGFree.{u} R} : Hom X Y → Hom Y X :=
  Quotient.lift (fun s => ofSpan (RawFGFreeSpan.dagger s))
    fun _ _ h => sound (RawFGFreeSpan.rel_iff_toMod.mpr
      (LinSpanMod.RawModSpan.dagger_resp (RawFGFreeSpan.rel_iff_toMod.mp h)))

noncomputable instance : Category.{u + 1} (LinSpanFGFree.{u} R) where
  Hom := Hom
  id X := ofSpan (RawFGFreeSpan.id X)
  comp := comp
  id_comp f := toModHom_injective (by
    refine Quotient.inductionOn f fun s => ?_
    exact Category.id_comp (toModHom (ofSpan s)))
  comp_id f := toModHom_injective (by
    refine Quotient.inductionOn f fun s => ?_
    exact Category.comp_id (toModHom (ofSpan s)))
  assoc f g h := toModHom_injective (by
    refine Quotient.inductionOn₃ f g h fun s₁ s₂ s₃ => ?_
    exact Category.assoc (toModHom (ofSpan s₁)) (toModHom (ofSpan s₂))
      (toModHom (ofSpan s₃)))

@[simp]
theorem toModHom_id (X : LinSpanFGFree.{u} R) :
    toModHom (𝟙 X) = 𝟙 X.toModObj :=
  rfl

@[simp]
theorem toModHom_comp {X Y Z : LinSpanFGFree.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toModHom (f ≫ g) = toModHom f ≫ toModHom g :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

/-- Graph morphism `(X, id, f) : X ⟶ Y` in `LinSpanFGFree.{u} R`. -/
def graph {X Y : LinSpanFGFree.{u} R} (f : X.carrier ⟶ Y.carrier) : X ⟶ Y :=
  ofSpan (RawFGFreeSpan.graph f)

/-- Cograph morphism `(Y, f, id) : X ⟶ Y` in `LinSpanFGFree.{u} R`. -/
def cograph {X Y : LinSpanFGFree.{u} R} (f : Y.carrier ⟶ X.carrier) : X ⟶ Y :=
  ofSpan (RawFGFreeSpan.cograph f)

@[simp]
theorem toModHom_graph {X Y : LinSpanFGFree.{u} R} (f : X.carrier ⟶ Y.carrier) :
    toModHom (graph f) = LinSpanMod.graph f :=
  rfl

@[simp]
theorem toModHom_cograph {X Y : LinSpanFGFree.{u} R} (f : Y.carrier ⟶ X.carrier) :
    toModHom (cograph f) = LinSpanMod.cograph f :=
  rfl

@[simp]
theorem graph_id (X : LinSpanFGFree.{u} R) : graph (𝟙 X.carrier) = 𝟙 X :=
  rfl

@[simp]
theorem graph_comp {X Y Z : LinSpanFGFree.{u} R} (f : X.carrier ⟶ Y.carrier)
    (g : Y.carrier ⟶ Z.carrier) :
    graph (f ≫ g) = graph f ≫ graph g :=
  toModHom_injective (LinSpanMod.graph_comp (X := X.toModObj) (Y := Y.toModObj) (Z := Z.toModObj)
    f g)

@[simp]
theorem cograph_id (X : LinSpanFGFree.{u} R) : cograph (𝟙 X.carrier) = 𝟙 X :=
  rfl

@[simp]
theorem cograph_comp {X Y Z : LinSpanFGFree.{u} R} (f : Z.carrier ⟶ Y.carrier)
    (g : Y.carrier ⟶ X.carrier) :
    cograph (f ≫ g) = cograph g ≫ cograph f :=
  toModHom_injective (LinSpanMod.cograph_comp (X := X.toModObj) (Y := Y.toModObj) (Z := Z.toModObj)
    f g)

theorem ofSpan_comp_graph {X Y Z : LinSpanFGFree.{u} R} (s : RawFGFreeSpan X Y)
    (g : Y.carrier ⟶ Z.carrier) :
    (ofSpan s : X ⟶ Y) ≫ graph g = ofSpan ⟨s.apex, s.left, s.right ≫ g⟩ :=
  toModHom_injective (LinSpanMod.ofSpan_comp_graph (X := X.toModObj) (Y := Y.toModObj)
    (Z := Z.toModObj) s.toMod g)

theorem cograph_comp_ofSpan {X Y Z : LinSpanFGFree.{u} R} (f : Y.carrier ⟶ X.carrier)
    (s : RawFGFreeSpan Y Z) :
    cograph f ≫ (ofSpan s : Y ⟶ Z) = ofSpan ⟨s.apex, s.left ≫ f, s.right⟩ :=
  toModHom_injective (LinSpanMod.cograph_comp_ofSpan (X := X.toModObj) (Y := Y.toModObj)
    (Z := Z.toModObj) f s.toMod)

theorem graph_iso_eq_cograph_inv {X Y : LinSpanFGFree.{u} R} (e : X.carrier ≅ Y.carrier) :
    graph e.hom = cograph e.inv :=
  sound ⟨e, e.hom_inv_id, Category.comp_id e.hom⟩

/-- Lift an isomorphism in `FGFreeMod.{u} R` to an isomorphism in `LinSpanFGFree.{u} R`. -/
@[simps]
def graphIso {X Y : LinSpanFGFree.{u} R} (e : X.carrier ≅ Y.carrier) : X ≅ Y where
  hom := graph e.hom
  inv := graph e.inv
  hom_inv_id := by rw [← graph_comp, e.hom_inv_id, graph_id]
  inv_hom_id := by rw [← graph_comp, e.inv_hom_id, graph_id]

instance : DaggerCategory (LinSpanFGFree.{u} R) where
  dagger := dagger
  dagger_id _ := rfl
  dagger_comp f g := toModHom_injective (by
    refine Quotient.inductionOn₂ f g fun s₁ s₂ => ?_
    exact DaggerCategory.dagger_comp (toModHom (ofSpan s₁)) (toModHom (ofSpan s₂)))
  dagger_dagger f := Quotient.inductionOn f fun _ => rfl

@[simp]
theorem toModHom_dagger {X Y : LinSpanFGFree.{u} R} (f : X ⟶ Y) :
    toModHom (f†) = (toModHom f)† :=
  Quotient.inductionOn f fun _ => rfl

@[simp]
theorem dagger_graph {X Y : LinSpanFGFree.{u} R} (f : X.carrier ⟶ Y.carrier) :
    (graph f)† = cograph f :=
  rfl

@[simp]
theorem dagger_cograph {X Y : LinSpanFGFree.{u} R} (f : Y.carrier ⟶ X.carrier) :
    (cograph f)† = graph f :=
  rfl

@[simp]
theorem dagger_graphIso {X Y : LinSpanFGFree.{u} R} (e : X.carrier ≅ Y.carrier) :
    (graphIso e).hom† = (graphIso e).inv :=
  (graph_iso_eq_cograph_inv e.symm).symm

noncomputable instance : MonoidalCategoryStruct (LinSpanFGFree.{u} R) where
  tensorObj X Y := ⟨X.carrier ⊗ Y.carrier⟩
  whiskerLeft X _ _ g := tensor (𝟙 X) g
  whiskerRight f Y := tensor f (𝟙 Y)
  tensorHom f g := tensor f g
  tensorUnit := ⟨𝟙_ (FGFreeMod.{u} R)⟩
  associator X Y Z := graphIso (α_ X.carrier Y.carrier Z.carrier)
  leftUnitor X := graphIso (λ_ X.carrier)
  rightUnitor X := graphIso (ρ_ X.carrier)

@[simp]
theorem toModHom_tensor {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R}
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    toModHom (f ⊗ₘ g) = toModHom f ⊗ₘ toModHom g :=
  Quotient.inductionOn₂ f g fun _ _ => rfl

@[simp]
theorem toModHom_whiskerLeft (X : LinSpanFGFree.{u} R) {Y Z : LinSpanFGFree.{u} R}
    (f : Y ⟶ Z) :
    toModHom (X ◁ f) = X.toModObj ◁ toModHom f :=
  Quotient.inductionOn f fun _ => rfl

@[simp]
theorem toModHom_whiskerRight {X Y : LinSpanFGFree.{u} R} (f : X ⟶ Y)
    (Z : LinSpanFGFree.{u} R) :
    toModHom (f ▷ Z) = toModHom f ▷ Z.toModObj :=
  Quotient.inductionOn f fun _ => rfl

@[simp]
theorem toModHom_associator_hom (X Y Z : LinSpanFGFree.{u} R) :
    toModHom (α_ X Y Z).hom = (α_ X.toModObj Y.toModObj Z.toModObj).hom :=
  rfl

@[simp]
theorem toModHom_associator_inv (X Y Z : LinSpanFGFree.{u} R) :
    toModHom (α_ X Y Z).inv = (α_ X.toModObj Y.toModObj Z.toModObj).inv :=
  rfl

@[simp]
theorem toModHom_leftUnitor_hom (X : LinSpanFGFree.{u} R) :
    toModHom (λ_ X).hom = (λ_ X.toModObj).hom :=
  rfl

@[simp]
theorem toModHom_leftUnitor_inv (X : LinSpanFGFree.{u} R) :
    toModHom (λ_ X).inv = (λ_ X.toModObj).inv :=
  rfl

@[simp]
theorem toModHom_rightUnitor_hom (X : LinSpanFGFree.{u} R) :
    toModHom (ρ_ X).hom = (ρ_ X.toModObj).hom :=
  rfl

@[simp]
theorem toModHom_rightUnitor_inv (X : LinSpanFGFree.{u} R) :
    toModHom (ρ_ X).inv = (ρ_ X.toModObj).inv :=
  rfl

noncomputable instance : MonoidalCategory (LinSpanFGFree.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => toModHom_injective (by
      simp only [toModHom_comp, toModHom_tensor]
      exact tensorHom_comp_tensorHom _ _ _ _))
    (associator_naturality := fun f₁ f₂ f₃ => toModHom_injective (by
      simp only [toModHom_comp, toModHom_tensor, toModHom_associator_hom]
      exact associator_naturality (toModHom f₁) (toModHom f₂) (toModHom f₃)))
    (leftUnitor_naturality := fun f => toModHom_injective (by
      have h := leftUnitor_naturality (toModHom f)
      rw [← id_tensorHom] at h
      simp only [toModHom_comp, toModHom_tensor, toModHom_id, toModHom_leftUnitor_hom]
      exact h))
    (rightUnitor_naturality := fun f => toModHom_injective (by
      have h := rightUnitor_naturality (toModHom f)
      rw [← tensorHom_id] at h
      simp only [toModHom_comp, toModHom_tensor, toModHom_id, toModHom_rightUnitor_hom]
      exact h))
    (pentagon := fun W X Y Z => toModHom_injective (by
      have h := pentagon W.toModObj X.toModObj Y.toModObj Z.toModObj
      rw [← tensorHom_id, ← id_tensorHom] at h
      simp only [toModHom_comp, toModHom_tensor, toModHom_id, toModHom_associator_hom]
      exact h))
    (triangle := fun X Y => toModHom_injective (by
      have h := triangle X.toModObj Y.toModObj
      rw [← tensorHom_id, ← id_tensorHom] at h
      simp only [toModHom_comp, toModHom_tensor, toModHom_id, toModHom_associator_hom,
        toModHom_leftUnitor_hom, toModHom_rightUnitor_hom]
      exact h))

noncomputable instance : BraidedCategory (LinSpanFGFree.{u} R) where
  braiding X Y := graphIso (β_ X.carrier Y.carrier)
  braiding_naturality_right X {_ _} f := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight]
    exact braiding_naturality_right X.toModObj (toModHom f))
  braiding_naturality_left {_ _} f Z := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight]
    exact braiding_naturality_left (toModHom f) Z.toModObj)
  hexagon_forward X Y Z := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight,
      toModHom_associator_hom]
    exact hexagon_forward X.toModObj Y.toModObj Z.toModObj)
  hexagon_reverse X Y Z := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight,
      toModHom_associator_inv]
    exact hexagon_reverse X.toModObj Y.toModObj Z.toModObj)

@[simp]
theorem toModHom_braiding_hom (X Y : LinSpanFGFree.{u} R) :
    toModHom (β_ X Y).hom = (β_ X.toModObj Y.toModObj).hom :=
  rfl

noncomputable instance : SymmetricCategory (LinSpanFGFree.{u} R) where
  symmetry X Y := toModHom_injective (by
    simp only [toModHom_comp, toModHom_braiding_hom, toModHom_id]
    exact SymmetricCategory.symmetry X.toModObj Y.toModObj)

instance : DaggerMonoidalCategory (LinSpanFGFree.{u} R) where
  dagger_tensorHom f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  associator_isUnitary _ _ _ := dagger_graphIso _
  leftUnitor_isUnitary _ := dagger_graphIso _
  rightUnitor_isUnitary _ := dagger_graphIso _

instance : DaggerBraidedCategory (LinSpanFGFree.{u} R) where
  braiding_isUnitary _ _ := dagger_graphIso _

/-- The canonical diagonal cup `(X, 0, Δ) : 𝟙_ ⟶ X ⊗ X` in `LinSpanFGFree.{u} R`. -/
noncomputable def cupRaw (X : LinSpanFGFree.{u} R) :
    RawFGFreeSpan (𝟙_ (LinSpanFGFree.{u} R)) (X ⊗ X) where
  apex := X.carrier
  left := FGFreeMod.ofHom (0 : X.carrier →ₗ[R] (𝟙_ (LinSpanFGFree.{u} R)).carrier)
  right := FGFreeMod.ofHom
    (LinearMap.prod LinearMap.id LinearMap.id : X.carrier →ₗ[R] (X ⊗ X).carrier)

/-- The canonical diagonal cap `(X, Δ, 0) : X ⊗ X ⟶ 𝟙_` in `LinSpanFGFree.{u} R`. -/
noncomputable def capRaw (X : LinSpanFGFree.{u} R) :
    RawFGFreeSpan (X ⊗ X) (𝟙_ (LinSpanFGFree.{u} R)) where
  apex := X.carrier
  left := FGFreeMod.ofHom
    (LinearMap.prod LinearMap.id LinearMap.id : X.carrier →ₗ[R] (X ⊗ X).carrier)
  right := FGFreeMod.ofHom (0 : X.carrier →ₗ[R] (𝟙_ (LinSpanFGFree.{u} R)).carrier)

noncomputable instance : SelfDualCompactCategory (LinSpanFGFree.{u} R) where
  cup X := ofSpan (cupRaw X)
  cap X := ofSpan (capRaw X)
  cup_cap X := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight,
      toModHom_associator_inv, toModHom_rightUnitor_hom, toModHom_leftUnitor_inv]
    exact SelfDualCompactCategory.cup_cap X.toModObj)
  cap_cup X := toModHom_injective (by
    simp only [toModHom_comp, toModHom_whiskerLeft, toModHom_whiskerRight,
      toModHom_associator_hom, toModHom_leftUnitor_hom, toModHom_rightUnitor_inv]
    exact SelfDualCompactCategory.cap_cup X.toModObj)
  cup_symm X := toModHom_injective (by
    simp only [toModHom_comp, toModHom_braiding_hom]
    exact SelfDualCompactCategory.cup_symm X.toModObj)

instance : SelfDualDaggerCompactCategory (LinSpanFGFree.{u} R) where
  dagger_cup _ := rfl

@[simp]
theorem toModHom_cup (X : LinSpanFGFree.{u} R) :
    toModHom (SelfDualCompactCategory.cup X) = SelfDualCompactCategory.cup X.toModObj :=
  rfl

@[simp]
theorem toModHom_cap (X : LinSpanFGFree.{u} R) :
    toModHom (SelfDualCompactCategory.cap X) = SelfDualCompactCategory.cap X.toModObj :=
  rfl

/-! #### Embedding `LinSpanFGFree.toLinSpanMod` and Graph/Cograph Functors -/

variable (R)

/-- The canonical faithful strong symmetric monoidal dagger embedding
`LinSpanFGFree.{u} R ⥤ LinSpanMod.{u} R` preserving composition, tensor, braiding, dagger,
cups, and caps. -/
noncomputable def toLinSpanMod : LinSpanFGFree.{u} R ⥤ LinSpanMod.{u} R where
  obj X := X.toModObj
  map f := toModHom f
  map_id _ := rfl
  map_comp f g := toModHom_comp f g

instance : (toLinSpanMod R).Faithful where
  map_injective h := toModHom_injective h

instance : IsDaggerFunctor (toLinSpanMod R) where
  map_dagger f := toModHom_dagger f

/-- Strict monoidal core structure for `toLinSpanMod R`. -/
noncomputable def toLinSpanModCoreMonoidal : (toLinSpanMod R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by simp [toLinSpanMod]
  μIso_hom_natural_right X f := by simp [toLinSpanMod]
  associativity X Y Z := by
    simp [toLinSpanMod]
  left_unitality X := by
    simp [toLinSpanMod]
  right_unitality X := by
    simp [toLinSpanMod]

noncomputable instance : (toLinSpanMod R).Monoidal :=
  (toLinSpanModCoreMonoidal R).toMonoidal

noncomputable instance : (toLinSpanMod R).Braided where
  braided X Y := by
    simp [toLinSpanMod, Functor.LaxMonoidal.μ, toLinSpanModCoreMonoidal]

theorem toLinSpanMod_map_cup (X : LinSpanFGFree.{u} R) :
    (toLinSpanMod R).map (SelfDualCompactCategory.cup X) =
      (Functor.Monoidal.εIso (toLinSpanMod R)).inv ≫
        SelfDualCompactCategory.cup ((toLinSpanMod R).obj X) ≫
        (Functor.Monoidal.μIso (toLinSpanMod R) X X).hom := by
  change toModHom (SelfDualCompactCategory.cup X) =
    𝟙 _ ≫ SelfDualCompactCategory.cup X.toModObj ≫ 𝟙 _
  simp

theorem toLinSpanMod_map_cap (X : LinSpanFGFree.{u} R) :
    (toLinSpanMod R).map (SelfDualCompactCategory.cap X) =
      (Functor.Monoidal.μIso (toLinSpanMod R) X X).inv ≫
        SelfDualCompactCategory.cap ((toLinSpanMod R).obj X) ≫
        (Functor.Monoidal.εIso (toLinSpanMod R)).hom := by
  change toModHom (SelfDualCompactCategory.cap X) =
    𝟙 _ ≫ SelfDualCompactCategory.cap X.toModObj ≫ 𝟙 _
  simp

/-- Exact image characterization of `toLinSpanMod R`: a morphism `f : X.toModObj ⟶ Y.toModObj`
in `LinSpanMod.{u} R` lies in the image of `toLinSpanMod R` iff it is represented by a span
whose apex is finitely generated and free. -/
theorem toLinSpanMod_mem_range_iff {X Y : LinSpanFGFree.{u} R}
    (f : (toLinSpanMod R).obj X ⟶ (toLinSpanMod R).obj Y) :
    (∃ g : X ⟶ Y, (toLinSpanMod R).map g = f) ↔
      ∃ (s : LinSpanMod.RawModSpan X.toModObj Y.toModObj),
        Module.Finite R s.apex ∧ Module.Free R s.apex ∧
          (LinSpanMod.ofSpan s : (toLinSpanMod R).obj X ⟶ (toLinSpanMod R).obj Y) = f := by
  constructor
  · rintro ⟨g, rfl⟩
    refine Quotient.inductionOn g fun s => ?_
    exact ⟨s.toMod, s.apex.finite, s.apex.free, rfl⟩
  · rintro ⟨s, hfin, hfree, rfl⟩
    let A : FGFreeMod.{u} R := ⟨s.apex⟩
    exact ⟨ofSpan ⟨A, s.left, s.right⟩, rfl⟩

/-- The canonical graph functor `FGFreeMod.{u} R ⥤ LinSpanFGFree.{u} R`. -/
noncomputable def graphFunctor : FGFreeMod.{u} R ⥤ LinSpanFGFree.{u} R where
  obj M := ⟨M⟩
  map f := graph f
  map_id _ := rfl
  map_comp f g := graph_comp (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) f g

instance : (graphFunctor R).Faithful where
  map_injective h := (LinSpanMod.graphFunctor R).map_injective (congrArg toModHom h)

/-- The canonical cograph functor `(FGFreeMod.{u} R)ᵒᵖ ⥤ LinSpanFGFree.{u} R`. -/
noncomputable def cographFunctor : (FGFreeMod.{u} R)ᵒᵖ ⥤ LinSpanFGFree.{u} R where
  obj M := ⟨M.unop⟩
  map f := cograph f.unop
  map_id _ := rfl
  map_comp f g := cograph_comp (X := ⟨_⟩) (Y := ⟨_⟩) (Z := ⟨_⟩) g.unop f.unop

instance : (cographFunctor R).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨e, hl, hr⟩ := exact h
    let e' : Y.unop ≅ Y.unop := e
    have hl' : e'.hom ≫ g.unop = f.unop := hl
    have hr' : e'.hom ≫ 𝟙 Y.unop = 𝟙 Y.unop := hr
    rw [Category.comp_id] at hr'
    rw [hr', Category.id_comp] at hl'
    exact Quiver.Hom.unop_inj hl'.symm

end PIDStructure

end LinSpanFGFree

/-! ### 3. Strict Dagger Self-Dual PROP `SpanMatPROP R` and Equivalence with `LinSpanFGFree` -/

/-- A concrete matrix span `Fin m ← Fin apex → Fin n` over `R`. -/
structure RawMatSpan (R : Type u) (m n : ℕ) where
  /-- Rank (dimension) of the apex free module `Fin apex → R`. -/
  apex : ℕ
  /-- Left leg `Fin apex → R ⟶ Fin m → R` as an `m × apex` matrix. -/
  left : Matrix (Fin m) (Fin apex) R
  /-- Right leg `Fin apex → R ⟶ Fin n → R` as an `n × apex` matrix. -/
  right : Matrix (Fin n) (Fin apex) R

namespace RawMatSpan

section CommRingDefs

variable {R : Type u} [CommRing R]

/-- View a raw matrix span as a raw span in `FGFreeMod.{u} R`. -/
noncomputable def toRawFGFreeSpan {m n : ℕ} (s : RawMatSpan R m n) :
    LinSpanFGFree.RawFGFreeSpan
      (LinSpanFGFree.of R (Fin m → R)) (LinSpanFGFree.of R (Fin n → R)) where
  apex := FGFreeMod.of R (Fin s.apex → R)
  left := FGFreeMod.ofHom (Matrix.toLin' s.left)
  right := FGFreeMod.ofHom (Matrix.toLin' s.right)

/-- Span isomorphism equivalence relation on `RawMatSpan R m n` via a `LinearEquiv` between
apex free modules. -/
def Rel {m n : ℕ} (s₁ s₂ : RawMatSpan R m n) : Prop :=
  ∃ e : (Fin s₁.apex → R) ≃ₗ[R] (Fin s₂.apex → R),
    (Matrix.toLin' s₂.left).comp e.toLinearMap = Matrix.toLin' s₁.left ∧
    (Matrix.toLin' s₂.right).comp e.toLinearMap = Matrix.toLin' s₁.right

/-- Equivalence of `RawMatSpan.Rel` with `LinSpanFGFree.RawFGFreeSpan.Rel`. -/
theorem rel_iff_toRawFGFreeSpan {m n : ℕ} {s₁ s₂ : RawMatSpan R m n} :
    Rel s₁ s₂ ↔ LinSpanFGFree.RawFGFreeSpan.Rel s₁.toRawFGFreeSpan s₂.toRawFGFreeSpan := by
  constructor
  · rintro ⟨e, hl, hr⟩
    exact ⟨FGFreeMod.linearEquivToIso e, FGFreeMod.hom_ext hl, FGFreeMod.hom_ext hr⟩
  · rintro ⟨e, hl, hr⟩
    exact ⟨FGFreeMod.isoToLinearEquiv e, congrArg ModuleCat.Hom.hom hl,
      congrArg ModuleCat.Hom.hom hr⟩

/-- Setoid of raw matrix spans modulo span isomorphism. -/
def setoid (R : Type u) [CommRing R] (m n : ℕ) : Setoid (RawMatSpan R m n) where
  r := Rel
  iseqv :=
    ⟨fun s => rel_iff_toRawFGFreeSpan.mpr
        ((LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.refl s.toRawFGFreeSpan),
     fun h => rel_iff_toRawFGFreeSpan.mpr
        ((LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.symm (rel_iff_toRawFGFreeSpan.mp h)),
     fun h₁ h₂ => rel_iff_toRawFGFreeSpan.mpr
        ((LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.trans
          (rel_iff_toRawFGFreeSpan.mp h₁) (rel_iff_toRawFGFreeSpan.mp h₂))⟩

/-- Matrix-unit characterization of span isomorphism when both spans have the same apex rank `k`:
`⟨k, L₁, R₁⟩ ≈ ⟨k, L₂, R₂⟩` iff there exists an invertible matrix `U ∈ GL_k(R)` with
`L₁ * U = L₂` and `R₁ * U = R₂`. -/
theorem spanIso_iff_exists_unit_same_apex {m n k : ℕ}
    (L₁ L₂ : Matrix (Fin m) (Fin k) R) (R₁ R₂ : Matrix (Fin n) (Fin k) R) :
    Rel (⟨k, L₁, R₁⟩ : RawMatSpan R m n) ⟨k, L₂, R₂⟩ ↔
      ∃ U : (Matrix (Fin k) (Fin k) R)ˣ, L₁ * U.val = L₂ ∧ R₁ * U.val = R₂ := by
  constructor
  · rintro ⟨e, hl, hr⟩
    let U : (Matrix (Fin k) (Fin k) R)ˣ :=
      { val := LinearMap.toMatrix' e.symm.toLinearMap
        inv := LinearMap.toMatrix' e.toLinearMap
        val_inv := by
          rw [← LinearMap.toMatrix'_comp]
          have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
            LinearMap.ext fun x => e.symm_apply_apply x
          rw [hcomp, LinearMap.toMatrix'_id]
        inv_val := by
          rw [← LinearMap.toMatrix'_comp]
          have hcomp : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
            LinearMap.ext fun x => e.apply_symm_apply x
          rw [hcomp, LinearMap.toMatrix'_id] }
    refine ⟨U, ?_, ?_⟩
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      apply LinearMap.ext; intro v
      have h := congrArg (fun f : (Fin k → R) →ₗ[R] (Fin m → R) => f (e.symm v)) hl
      simpa using h.symm
    · apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_toMatrix']
      apply LinearMap.ext; intro v
      have h := congrArg (fun f : (Fin k → R) →ₗ[R] (Fin n → R) => f (e.symm v)) hr
      simpa using h.symm
  · rintro ⟨U, hL, hR⟩
    let e : (Fin k → R) ≃ₗ[R] (Fin k → R) :=
      { toLinearMap := Matrix.toLin' U.inv
        invFun := Matrix.toLin' U.val
        left_inv := fun v => by
          change Matrix.toLin' U.val (Matrix.toLin' U.inv v) = v
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, U.val_inv, Matrix.toLin'_one]
          rfl
        right_inv := fun v => by
          change Matrix.toLin' U.inv (Matrix.toLin' U.val v) = v
          rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, U.inv_val, Matrix.toLin'_one]
          rfl }
    refine ⟨e, ?_, ?_⟩
    · change (Matrix.toLin' L₂).comp (Matrix.toLin' U.inv) = Matrix.toLin' L₁
      rw [← Matrix.toLin'_mul, ← hL, Matrix.mul_assoc, U.val_inv, Matrix.mul_one]
    · change (Matrix.toLin' R₂).comp (Matrix.toLin' U.inv) = Matrix.toLin' R₁
      rw [← Matrix.toLin'_mul, ← hR, Matrix.mul_assoc, U.val_inv, Matrix.mul_one]

/-- Matrix-unit characterization of span isomorphism over an integral domain `R`: two matrix spans
are isomorphic iff their apex dimensions agree (`h : s₁.apex = s₂.apex`) and there exists an
invertible change-of-basis matrix `U ∈ GL_{s₁.apex}(R)` relating their legs. -/
theorem spanIso_iff_exists_unit [IsDomain R] {m n : ℕ} (s₁ s₂ : RawMatSpan R m n) :
    Rel s₁ s₂ ↔
      ∃ (h : s₁.apex = s₂.apex) (U : (Matrix (Fin s₁.apex) (Fin s₁.apex) R)ˣ),
        s₁.left * U.val = s₂.left.submatrix id (Fin.cast h) ∧
        s₁.right * U.val = s₂.right.submatrix id (Fin.cast h) := by
  cases s₁ with | mk k₁ L₁ R₁ =>
  cases s₂ with | mk k₂ L₂ R₂ =>
  constructor
  · intro hrel
    have ⟨e, _, _⟩ := hrel
    have hk : k₁ = k₂ := by
      let b₁ := Pi.basisFun R (Fin k₁)
      let b₂ := (Pi.basisFun R (Fin k₂)).map e.symm
      have heq := Fintype.card_eq.mpr ⟨b₁.indexEquiv b₂⟩
      simpa using heq
    subst hk
    obtain ⟨U, hL, hR⟩ := (spanIso_iff_exists_unit_same_apex L₁ L₂ R₁ R₂).mp hrel
    exact ⟨rfl, U, hL, hR⟩
  · rintro ⟨hk, U, hL, hR⟩
    dsimp only at hk U hL hR
    subst hk
    exact (spanIso_iff_exists_unit_same_apex L₁ L₂ R₁ R₂).mpr ⟨U, hL, hR⟩

/-- Identity raw matrix span `(n, 1, 1)`. -/
def id (R : Type u) [CommRing R] (n : ℕ) : RawMatSpan R n n where
  apex := n
  left := 1
  right := 1

/-- Direct-sum tensor product of raw matrix spans via `addTensor`. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} (s₁ : RawMatSpan R m₁ n₁) (s₂ : RawMatSpan R m₂ n₂) :
    RawMatSpan R (m₁ + m₂) (n₁ + n₂) where
  apex := s₁.apex + s₂.apex
  left := addTensor s₁.left s₂.left
  right := addTensor s₁.right s₂.right

/-- Braiding raw matrix span `(m + n, 1, addBraid R m n)`. -/
def braid (R : Type u) [CommRing R] (m n : ℕ) : RawMatSpan R (m + n) (n + m) where
  apex := m + n
  left := 1
  right := addBraid R m n

/-- Dagger (leg-swap) of a raw matrix span. -/
def dagger {m n : ℕ} (s : RawMatSpan R m n) : RawMatSpan R n m where
  apex := s.apex
  left := s.right
  right := s.left

/-- Graph raw matrix span `(m, 1, A)` for `A : Matrix (Fin n) (Fin m) R`. -/
def graph {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : RawMatSpan R m n where
  apex := m
  left := 1
  right := A

/-- Cograph raw matrix span `(n, A, 1)` for `A : Matrix (Fin m) (Fin n) R`. -/
def cograph {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : RawMatSpan R m n where
  apex := n
  left := A
  right := 1

theorem tensor_resp {m₁ n₁ m₂ n₂ : ℕ}
    {s₁ s₁' : RawMatSpan R m₁ n₁} {s₂ s₂' : RawMatSpan R m₂ n₂}
    (h₁ : Rel s₁ s₁') (h₂ : Rel s₂ s₂') :
    Rel (tensor s₁ s₂) (tensor s₁' s₂') := by
  obtain ⟨e₁, hl₁, hr₁⟩ := h₁
  obtain ⟨e₂, hl₂, hr₂⟩ := h₂
  let e : (Fin (s₁.apex + s₂.apex) → R) ≃ₗ[R] (Fin (s₁'.apex + s₂'.apex) → R) :=
    (matAddTensorEquiv R s₁.apex s₂.apex).symm.trans
      ((LinearEquiv.prodCongr e₁ e₂).trans (matAddTensorEquiv R s₁'.apex s₂'.apex))
  refine ⟨e, ?_, ?_⟩
  · apply LinearMap.ext; intro w
    have hw : w = Fin.append
        (fun i => w (Fin.castAdd s₂.apex i)) (fun j => w (Fin.natAdd s₁.apex j)) :=
      ((matAddTensorEquiv R s₁.apex s₂.apex).apply_symm_apply w).symm
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    have hew : e (Fin.append (fun i => w (Fin.castAdd s₂.apex i))
        (fun j => w (Fin.natAdd s₁.apex j))) =
        Fin.append (e₁ (fun i => w (Fin.castAdd s₂.apex i)))
          (e₂ (fun j => w (Fin.natAdd s₁.apex j))) := by
      simp [e, matAddTensorEquiv]
    change Matrix.toLin' (addTensor s₁'.left s₂'.left) (e _) =
      Matrix.toLin' (addTensor s₁.left s₂.left) _
    rw [hew, Matrix.toLin'_apply, Matrix.toLin'_apply, addTensor_mulVec_append,
      addTensor_mulVec_append]
    have h1 := congrArg (fun f => f (fun i => w (Fin.castAdd s₂.apex i))) hl₁
    have h2 := congrArg (fun f => f (fun j => w (Fin.natAdd s₁.apex j))) hl₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply] at h1 h2
    rw [h1, h2]
  · apply LinearMap.ext; intro w
    have hw : w = Fin.append
        (fun i => w (Fin.castAdd s₂.apex i)) (fun j => w (Fin.natAdd s₁.apex j)) :=
      ((matAddTensorEquiv R s₁.apex s₂.apex).apply_symm_apply w).symm
    conv_lhs => rw [hw]
    conv_rhs => rw [hw]
    have hew : e (Fin.append (fun i => w (Fin.castAdd s₂.apex i))
        (fun j => w (Fin.natAdd s₁.apex j))) =
        Fin.append (e₁ (fun i => w (Fin.castAdd s₂.apex i)))
          (e₂ (fun j => w (Fin.natAdd s₁.apex j))) := by
      simp [e, matAddTensorEquiv]
    change Matrix.toLin' (addTensor s₁'.right s₂'.right) (e _) =
      Matrix.toLin' (addTensor s₁.right s₂.right) _
    rw [hew, Matrix.toLin'_apply, Matrix.toLin'_apply, addTensor_mulVec_append,
      addTensor_mulVec_append]
    have h1 := congrArg (fun f => f (fun i => w (Fin.castAdd s₂.apex i))) hr₁
    have h2 := congrArg (fun f => f (fun j => w (Fin.natAdd s₁.apex j))) hr₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply] at h1 h2
    rw [h1, h2]

theorem dagger_resp {m n : ℕ} {s₁ s₂ : RawMatSpan R m n} (h : Rel s₁ s₂) :
    Rel (dagger s₁) (dagger s₂) := by
  obtain ⟨e, hl, hr⟩ := h
  exact ⟨e, hr, hl⟩

end CommRingDefs

section PIDComp

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Key pullback characterization: for any raw matrix spans `s₁ : m ⟶ n`, `s₂ : n ⟶ k` and ANY
pullback `(r, C, D)` of `(s₁.right, s₂.left)` in `MatAddPROP R`, the resulting matrix span
`⟨r, s₁.left * C, s₂.right * D⟩` is isomorphic in `LinSpanFGFree.{u} R` to the categorical
composite `s₁.toRawFGFreeSpan.comp s₂.toRawFGFreeSpan`. -/
theorem rel_toRawFGFreeSpan_comp_of_pullback {m n k r : ℕ}
    (s₁ : RawMatSpan R m n) (s₂ : RawMatSpan R n k)
    (C : Matrix (Fin s₁.apex) (Fin r) R) (D : Matrix (Fin s₂.apex) (Fin r) R)
    (hcond : s₁.right * C = s₂.left * D)
    (huniq : ∀ {p : ℕ} (P : Matrix (Fin s₁.apex) (Fin p) R)
      (Q : Matrix (Fin s₂.apex) (Fin p) R),
      s₁.right * P = s₂.left * Q → ∃! H : Matrix (Fin r) (Fin p) R, C * H = P ∧ D * H = Q) :
    LinSpanFGFree.RawFGFreeSpan.Rel
      (⟨r, s₁.left * C, s₂.right * D⟩ : RawMatSpan R m k).toRawFGFreeSpan
      (s₁.toRawFGFreeSpan.comp s₂.toRawFGFreeSpan) := by
  let f : FGFreeMod.of R (Fin s₁.apex → R) ⟶ FGFreeMod.of R (Fin n → R) :=
    FGFreeMod.ofHom (Matrix.toLin' s₁.right)
  let g : FGFreeMod.of R (Fin s₂.apex → R) ⟶ FGFreeMod.of R (Fin n → R) :=
    FGFreeMod.ofHom (Matrix.toLin' s₂.left)
  let Pobj : FGFreeMod.{u} R := FGFreeMod.pullback f g
  let eFin : FGFreeMod.of R (Fin Pobj.finRank → R) ≅ Pobj := FGFreeMod.isoFin Pobj
  let cHom : FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin s₁.apex → R) :=
    FGFreeMod.ofHom (Matrix.toLin' C)
  let dHom : FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin s₂.apex → R) :=
    FGFreeMod.ofHom (Matrix.toLin' D)
  have hcf : cHom ≫ f = dHom ≫ g := by
    apply FGFreeMod.hom_ext
    change (Matrix.toLin' s₁.right).comp (Matrix.toLin' C) =
      (Matrix.toLin' s₂.left).comp (Matrix.toLin' D)
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hcond]
  let u : FGFreeMod.of R (Fin r → R) ⟶ Pobj := FGFreeMod.pullbackLift f g cHom dHom hcf
  let Pmat : Matrix (Fin s₁.apex) (Fin Pobj.finRank) R :=
    LinearMap.toMatrix' (eFin.hom ≫ FGFreeMod.pullbackFst f g).hom
  let Qmat : Matrix (Fin s₂.apex) (Fin Pobj.finRank) R :=
    LinearMap.toMatrix' (eFin.hom ≫ FGFreeMod.pullbackSnd f g).hom
  have hPmat : (FGFreeMod.ofHom (Matrix.toLin' Pmat) :
      FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₁.apex → R)) =
      eFin.hom ≫ FGFreeMod.pullbackFst f g :=
    FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _)
  have hQmat : (FGFreeMod.ofHom (Matrix.toLin' Qmat) :
      FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₂.apex → R)) =
      eFin.hom ≫ FGFreeMod.pullbackSnd f g :=
    FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _)
  have hPQ : s₁.right * Pmat = s₂.left * Qmat := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_mul]
    have h1 : (FGFreeMod.ofHom (Matrix.toLin' Pmat) :
          FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₁.apex → R)) ≫ f =
        (FGFreeMod.ofHom (Matrix.toLin' Qmat) :
          FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₂.apex → R)) ≫ g := by
      rw [hPmat, hQmat, Category.assoc, Category.assoc, FGFreeMod.pullback_condition]
    exact congrArg ModuleCat.Hom.hom h1
  obtain ⟨H, ⟨hCH, hDH⟩, _⟩ := huniq Pmat Qmat hPQ
  let hHom : FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin r → R) :=
    FGFreeMod.ofHom (Matrix.toLin' H)
  let v : Pobj ⟶ FGFreeMod.of R (Fin r → R) := eFin.inv ≫ hHom
  have hvu : v ≫ u = 𝟙 Pobj := by
    apply FGFreeMod.pullback_hom_ext
    · rw [Category.id_comp, Category.assoc, FGFreeMod.pullbackLift_fst]
      have hCH' : hHom ≫ cHom = (FGFreeMod.ofHom (Matrix.toLin' Pmat) :
          FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₁.apex → R)) := by
        apply FGFreeMod.hom_ext
        change (Matrix.toLin' C).comp (Matrix.toLin' H) = Matrix.toLin' Pmat
        rw [← Matrix.toLin'_mul, hCH]
      rw [Category.assoc, hCH', hPmat, Iso.inv_hom_id_assoc]
    · rw [Category.id_comp, Category.assoc, FGFreeMod.pullbackLift_snd]
      have hDH' : hHom ≫ dHom = (FGFreeMod.ofHom (Matrix.toLin' Qmat) :
          FGFreeMod.of R (Fin Pobj.finRank → R) ⟶ FGFreeMod.of R (Fin s₂.apex → R)) := by
        apply FGFreeMod.hom_ext
        change (Matrix.toLin' D).comp (Matrix.toLin' H) = Matrix.toLin' Qmat
        rw [← Matrix.toLin'_mul, hDH]
      rw [Category.assoc, hDH', hQmat, Iso.inv_hom_id_assoc]
  have huv : u ≫ v = 𝟙 (FGFreeMod.of R (Fin r → R)) := by
    let K : Matrix (Fin r) (Fin r) R := LinearMap.toMatrix' (u ≫ v).hom
    have hK : (FGFreeMod.ofHom (Matrix.toLin' K) :
        FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin r → R)) = u ≫ v :=
      FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _)
    have hCK : C * K = C := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul]
      have h1 : (FGFreeMod.ofHom (Matrix.toLin' K) :
          FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin r → R)) ≫ cHom = cHom := by
        rw [hK, ← FGFreeMod.pullbackLift_fst f g cHom dHom hcf, Category.assoc,
          ← Category.assoc v u, hvu, Category.id_comp]
      exact congrArg ModuleCat.Hom.hom h1
    have hDK : D * K = D := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul]
      have h1 : (FGFreeMod.ofHom (Matrix.toLin' K) :
          FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin r → R)) ≫ dHom = dHom := by
        rw [hK, ← FGFreeMod.pullbackLift_snd f g cHom dHom hcf, Category.assoc,
          ← Category.assoc v u, hvu, Category.id_comp]
      exact congrArg ModuleCat.Hom.hom h1
    obtain ⟨_, _, huniqCD⟩ := huniq C D hcond
    have hK1 : K = 1 :=
      (huniqCD K ⟨hCK, hDK⟩).trans (huniqCD 1 ⟨Matrix.mul_one C, Matrix.mul_one D⟩).symm
    rw [← hK, hK1]
    exact FGFreeMod.hom_ext Matrix.toLin'_one
  refine ⟨⟨u, v, huv, hvu⟩, ?_, ?_⟩
  · change u ≫ FGFreeMod.pullbackFst f g ≫
        (FGFreeMod.ofHom (Matrix.toLin' s₁.left) :
          FGFreeMod.of R (Fin s₁.apex → R) ⟶ FGFreeMod.of R (Fin m → R)) =
      (FGFreeMod.ofHom (Matrix.toLin' (s₁.left * C)) :
        FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin m → R))
    rw [← Category.assoc, FGFreeMod.pullbackLift_fst]
    exact FGFreeMod.hom_ext (Matrix.toLin'_mul s₁.left C).symm
  · change u ≫ FGFreeMod.pullbackSnd f g ≫
        (FGFreeMod.ofHom (Matrix.toLin' s₂.right) :
          FGFreeMod.of R (Fin s₂.apex → R) ⟶ FGFreeMod.of R (Fin k → R)) =
      (FGFreeMod.ofHom (Matrix.toLin' (s₂.right * D)) :
        FGFreeMod.of R (Fin r → R) ⟶ FGFreeMod.of R (Fin k → R))
    rw [← Category.assoc, FGFreeMod.pullbackLift_snd]
    exact FGFreeMod.hom_ext (Matrix.toLin'_mul s₂.right D).symm

/-- Composition of raw matrix spans over a PID via `Matrix.pidPullbackData`. -/
noncomputable def comp {m n k : ℕ} (s₁ : RawMatSpan R m n) (s₂ : RawMatSpan R n k) :
    RawMatSpan R m k :=
  let d := Matrix.pidPullbackData s₁.right s₂.left
  ⟨d.r, s₁.left * d.C, s₂.right * d.D⟩

theorem rel_toRawFGFreeSpan_comp {m n k : ℕ} (s₁ : RawMatSpan R m n) (s₂ : RawMatSpan R n k) :
    LinSpanFGFree.RawFGFreeSpan.Rel (s₁.comp s₂).toRawFGFreeSpan
      (s₁.toRawFGFreeSpan.comp s₂.toRawFGFreeSpan) :=
  let d := Matrix.pidPullbackData s₁.right s₂.left
  rel_toRawFGFreeSpan_comp_of_pullback s₁ s₂ d.C d.D d.condition d.existsUnique

theorem comp_resp {m n k : ℕ} {s₁ s₁' : RawMatSpan R m n} {s₂ s₂' : RawMatSpan R n k}
    (h₁ : Rel s₁ s₁') (h₂ : Rel s₂ s₂') :
    Rel (comp s₁ s₂) (comp s₁' s₂') := by
  rw [rel_iff_toRawFGFreeSpan]
  have h1 := rel_toRawFGFreeSpan_comp s₁ s₂
  have h2 := rel_toRawFGFreeSpan_comp s₁' s₂'
  have hmid : LinSpanFGFree.RawFGFreeSpan.Rel
      (s₁.toRawFGFreeSpan.comp s₂.toRawFGFreeSpan)
      (s₁'.toRawFGFreeSpan.comp s₂'.toRawFGFreeSpan) := by
    rw [LinSpanFGFree.RawFGFreeSpan.rel_iff_toMod]
    exact LinSpanMod.RawModSpan.comp_resp
      (LinSpanFGFree.RawFGFreeSpan.rel_iff_toMod.mp (rel_iff_toRawFGFreeSpan.mp h₁))
      (LinSpanFGFree.RawFGFreeSpan.rel_iff_toMod.mp (rel_iff_toRawFGFreeSpan.mp h₂))
  exact (LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.trans h1
    ((LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.trans hmid
      ((LinSpanFGFree.RawFGFreeSpan.setoid _ _).iseqv.symm h2))

end PIDComp

end RawMatSpan

section SpanMatCommRing

variable {R : Type u} [CommRing R]

/-- Morphisms `m ⟶ n` of `SpanMatPROP R`: isomorphism classes of matrix spans. -/
abbrev SpanMatHom (R : Type u) [CommRing R] (m n : ℕ) : Type u :=
  Quotient (RawMatSpan.setoid R m n)

/-- Quotient projection from `RawMatSpan R m n` to `SpanMatHom R m n`. -/
abbrev spanMatOfSpan {m n : ℕ} (s : RawMatSpan R m n) : SpanMatHom R m n :=
  Quotient.mk (RawMatSpan.setoid R m n) s

theorem spanMat_sound {m n : ℕ} {s₁ s₂ : RawMatSpan R m n} (h : RawMatSpan.Rel s₁ s₂) :
    spanMatOfSpan s₁ = spanMatOfSpan s₂ :=
  Quotient.sound h

theorem spanMat_exact {m n : ℕ} {s₁ s₂ : RawMatSpan R m n}
    (h : spanMatOfSpan s₁ = spanMatOfSpan s₂) : RawMatSpan.Rel s₁ s₂ :=
  Quotient.exact h

/-- Identity morphism on `n` wires in `SpanMatPROP R`. -/
def spanMatId (R : Type u) [CommRing R] (n : ℕ) : SpanMatHom R n n :=
  spanMatOfSpan (RawMatSpan.id R n)

/-- Tensor product of morphisms in `SpanMatPROP R`. -/
def spanMatTensor {m₁ n₁ m₂ n₂ : ℕ} :
    SpanMatHom R m₁ n₁ → SpanMatHom R m₂ n₂ → SpanMatHom R (m₁ + m₂) (n₁ + n₂) :=
  Quotient.lift₂ (fun s₁ s₂ => spanMatOfSpan (RawMatSpan.tensor s₁ s₂))
    fun _ _ _ _ h₁ h₂ => spanMat_sound (RawMatSpan.tensor_resp h₁ h₂)

/-- Braiding morphism in `SpanMatPROP R`. -/
def spanMatBraid (R : Type u) [CommRing R] (m n : ℕ) : SpanMatHom R (m + n) (n + m) :=
  spanMatOfSpan (RawMatSpan.braid R m n)

/-- Dagger (leg-swap) in `SpanMatPROP R`. -/
def spanMatDagger {m n : ℕ} : SpanMatHom R m n → SpanMatHom R n m :=
  Quotient.lift (fun s => spanMatOfSpan (RawMatSpan.dagger s))
    fun _ _ h => spanMat_sound (RawMatSpan.dagger_resp h)

theorem homCast_spanMatOfSpan {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (s : RawMatSpan R m₁ n₁) :
    homCast (Hom := SpanMatHom R) hm hn (spanMatOfSpan s) =
      spanMatOfSpan ⟨s.apex,
        homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl hm s.left,
        homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl hn s.right⟩ := by
  subst hm; subst hn; rfl

private theorem homCast_matrix_mulVec {a₁ a₂ b₁ b₂ : ℕ}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (M : Matrix (Fin b₁) (Fin a₁) R)
    (v : Fin a₂ → R) (i : Fin b₂) :
    (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) ha hb M *ᵥ v) i =
      (M *ᵥ fun j => v (Fin.cast ha j)) (Fin.cast hb.symm i) := by
  subst ha; subst hb; rfl

end SpanMatCommRing

section SpanMatPROPConstruction

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Composition of morphisms in `SpanMatPROP R`. -/
noncomputable def spanMatComp {m n k : ℕ} :
    SpanMatHom R m n → SpanMatHom R n k → SpanMatHom R m k :=
  Quotient.lift₂ (fun s₁ s₂ => spanMatOfSpan (RawMatSpan.comp s₁ s₂))
    fun _ _ _ _ h₁ h₂ => spanMat_sound (RawMatSpan.comp_resp h₁ h₂)

/-- Canonical injective map sending `SpanMatHom R m n` to morphisms in `LinSpanFGFree.{u} R`. -/
noncomputable def spanMatToFGFreeHom {m n : ℕ} :
    SpanMatHom R m n →
      (LinSpanFGFree.of R (Fin m → R) ⟶ LinSpanFGFree.of R (Fin n → R)) :=
  Quotient.lift (fun s => LinSpanFGFree.ofSpan s.toRawFGFreeSpan)
    fun _ _ h => LinSpanFGFree.sound (RawMatSpan.rel_iff_toRawFGFreeSpan.mp h)

theorem spanMatToFGFreeHom_injective {m n : ℕ} :
    Function.Injective (@spanMatToFGFreeHom R _ _ _ m n) := by
  intro f g h
  refine Quotient.inductionOn₂ f g (fun s₁ s₂ h' => ?_) h
  exact spanMat_sound (RawMatSpan.rel_iff_toRawFGFreeSpan.mpr (LinSpanFGFree.exact h'))

/-- Canonical isomorphism `((Fin m → R) ⊗ (Fin n → R)) ≅ (Fin (m + n) → R)` in
`LinSpanFGFree.{u} R`. -/
noncomputable def spanMatTensorIso (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (m n : ℕ) :
    (LinSpanFGFree.of R (Fin m → R) ⊗ LinSpanFGFree.of R (Fin n → R)) ≅
      LinSpanFGFree.of R (Fin (m + n) → R) :=
  LinSpanFGFree.graphIso (FGFreeMod.linearEquivToIso (matAddTensorEquiv R m n))

/-- Canonical isomorphism `𝟙_ (LinSpanFGFree.{u} R) ≅ (Fin 0 → R)` in `LinSpanFGFree.{u} R`. -/
noncomputable def spanMatUnitIso (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    𝟙_ (LinSpanFGFree.{u} R) ≅ LinSpanFGFree.of R (Fin 0 → R) :=
  LinSpanFGFree.graphIso (FGFreeMod.linearEquivToIso (matAddUnitEquiv R))

@[simp]
theorem dagger_spanMatTensorIso (m n : ℕ) :
    (spanMatTensorIso R m n).hom† = (spanMatTensorIso R m n).inv :=
  LinSpanFGFree.dagger_graphIso _

@[simp]
theorem dagger_spanMatUnitIso :
    (spanMatUnitIso R).hom† = (spanMatUnitIso R).inv :=
  LinSpanFGFree.dagger_graphIso _

theorem spanMatToFGFreeHom_id (n : ℕ) :
    spanMatToFGFreeHom (spanMatId R n) = 𝟙 (LinSpanFGFree.of R (Fin n → R)) := by
  change (LinSpanFGFree.ofSpan (RawMatSpan.id R n).toRawFGFreeSpan :
      LinSpanFGFree.of R (Fin n → R) ⟶ LinSpanFGFree.of R (Fin n → R)) =
    𝟙 (LinSpanFGFree.of R (Fin n → R))
  refine LinSpanFGFree.sound ⟨Iso.refl _, ?_, ?_⟩ <;>
    exact FGFreeMod.hom_ext (by
      simp [RawMatSpan.toRawFGFreeSpan, RawMatSpan.id, LinSpanFGFree.RawFGFreeSpan.id]; rfl)

theorem spanMatToFGFreeHom_comp {m n k : ℕ} (f : SpanMatHom R m n) (g : SpanMatHom R n k) :
    spanMatToFGFreeHom (spanMatComp f g) = spanMatToFGFreeHom f ≫ spanMatToFGFreeHom g := by
  refine Quotient.inductionOn₂ f g fun s₁ s₂ => ?_
  exact LinSpanFGFree.sound (RawMatSpan.rel_toRawFGFreeSpan_comp s₁ s₂)

theorem spanMatToFGFreeHom_dagger {m n : ℕ} (f : SpanMatHom R m n) :
    spanMatToFGFreeHom (spanMatDagger f) = (spanMatToFGFreeHom f)† :=
  Quotient.inductionOn f fun _ => rfl

theorem spanMatToFGFreeHom_graph {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    spanMatToFGFreeHom (spanMatOfSpan (RawMatSpan.graph A)) =
      LinSpanFGFree.graph (X := LinSpanFGFree.of R (Fin m → R))
        (Y := LinSpanFGFree.of R (Fin n → R)) (FGFreeMod.ofHom (Matrix.toLin' A)) := by
  refine LinSpanFGFree.sound ⟨Iso.refl _, ?_, ?_⟩ <;>
    exact FGFreeMod.hom_ext (by
      simp [RawMatSpan.toRawFGFreeSpan, RawMatSpan.graph, LinSpanFGFree.RawFGFreeSpan.graph]; rfl)

theorem spanMatToFGFreeHom_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (f : SpanMatHom R m₁ n₁) (g : SpanMatHom R m₂ n₂) :
    (spanMatTensorIso R m₁ m₂).hom ≫ spanMatToFGFreeHom (spanMatTensor f g) =
      (spanMatToFGFreeHom f ⊗ₘ spanMatToFGFreeHom g) ≫ (spanMatTensorIso R n₁ n₂).hom := by
  refine Quotient.inductionOn₂ f g fun s₁ s₂ => ?_
  change LinSpanFGFree.graph (FGFreeMod.linearEquivToIso (matAddTensorEquiv R m₁ m₂)).hom ≫
        LinSpanFGFree.ofSpan (RawMatSpan.tensor s₁ s₂).toRawFGFreeSpan =
      LinSpanFGFree.ofSpan (s₁.toRawFGFreeSpan.tensor s₂.toRawFGFreeSpan) ≫
        LinSpanFGFree.graph (FGFreeMod.linearEquivToIso (matAddTensorEquiv R n₁ n₂)).hom
  rw [LinSpanFGFree.graph_iso_eq_cograph_inv, LinSpanFGFree.cograph_comp_ofSpan,
    LinSpanFGFree.ofSpan_comp_graph]
  refine LinSpanFGFree.sound
    ⟨(FGFreeMod.linearEquivToIso (matAddTensorEquiv R s₁.apex s₂.apex)).symm, ?_, ?_⟩
  · apply FGFreeMod.hom_ext_apply
    intro w
    have hw : w = Fin.append (fun i => w (Fin.castAdd s₂.apex i))
        (fun j => w (Fin.natAdd s₁.apex j)) :=
      ((matAddTensorEquiv R s₁.apex s₂.apex).apply_symm_apply w).symm
    conv_rhs => rw [hw]
    change (s₁.left *ᵥ fun i => w (Fin.castAdd s₂.apex i),
        s₂.left *ᵥ fun j => w (Fin.natAdd s₁.apex j)) =
      (matAddTensorEquiv R m₁ m₂).symm
        (addTensor s₁.left s₂.left *ᵥ
          Fin.append (fun i => w (Fin.castAdd s₂.apex i)) (fun j => w (Fin.natAdd s₁.apex j)))
    rw [addTensor_mulVec_append]
    exact ((matAddTensorEquiv R m₁ m₂).symm_apply_apply _).symm
  · apply FGFreeMod.hom_ext_apply
    intro w
    have hw : w = Fin.append (fun i => w (Fin.castAdd s₂.apex i))
        (fun j => w (Fin.natAdd s₁.apex j)) :=
      ((matAddTensorEquiv R s₁.apex s₂.apex).apply_symm_apply w).symm
    conv_rhs => rw [hw]
    change Fin.append (s₁.right *ᵥ fun i => w (Fin.castAdd s₂.apex i))
        (s₂.right *ᵥ fun j => w (Fin.natAdd s₁.apex j)) =
      addTensor s₁.right s₂.right *ᵥ
        Fin.append (fun i => w (Fin.castAdd s₂.apex i)) (fun j => w (Fin.natAdd s₁.apex j))
    rw [addTensor_mulVec_append]

theorem spanMatToFGFreeHom_braid (m n : ℕ) :
    (spanMatTensorIso R m n).hom ≫ spanMatToFGFreeHom (spanMatBraid R m n) =
      (β_ (LinSpanFGFree.of R (Fin m → R)) (LinSpanFGFree.of R (Fin n → R))).hom ≫
        (spanMatTensorIso R n m).hom := by
  rw [spanMatBraid, show RawMatSpan.braid R m n = RawMatSpan.graph (addBraid R m n) from rfl,
    spanMatToFGFreeHom_graph]
  change LinSpanFGFree.graph _ ≫ LinSpanFGFree.graph _ =
    LinSpanFGFree.graph _ ≫ LinSpanFGFree.graph _
  rw [← LinSpanFGFree.graph_comp, ← LinSpanFGFree.graph_comp]
  apply congrArg LinSpanFGFree.graph
  apply FGFreeMod.hom_ext_apply
  rintro ⟨u, v⟩
  change addBraid R m n *ᵥ Fin.append u v = Fin.append v u
  exact addBraid_mulVec_append R u v

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem addTensor_assoc_mulVec {a₁ b₁ a₂ b₂ a₃ b₃ : ℕ}
    (M₁ : Matrix (Fin b₁) (Fin a₁) R) (M₂ : Matrix (Fin b₂) (Fin a₂) R)
    (M₃ : Matrix (Fin b₃) (Fin a₃) R)
    (v : Fin (a₁ + a₂ + a₃) → R) (i : Fin (b₁ + (b₂ + b₃))) :
    (addTensor M₁ (addTensor M₂ M₃) *ᵥ
        fun j => v (Fin.cast (Nat.add_assoc a₁ a₂ a₃).symm j)) i =
      (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_assoc b₁ b₂ b₃)
        (addTensor (addTensor M₁ M₂) M₃) *ᵥ v) i := by
  have hA : homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R)
      (Nat.add_assoc a₁ a₂ a₃) (Nat.add_assoc b₁ b₂ b₃)
      (addTensor (addTensor M₁ M₂) M₃) = addTensor M₁ (addTensor M₂ M₃) :=
    (MatAddPROP R).tensor_assoc M₁ M₂ M₃
  conv_lhs => rw [← hA]
  rw [homCast_matrix_mulVec, homCast_matrix_mulVec]
  rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem addTensor_zero_left_mulVec {a b : ℕ} (M : Matrix (Fin b) (Fin a) R)
    (v : Fin (0 + a) → R) (i : Fin b) :
    (M *ᵥ fun j => v (Fin.cast (Nat.zero_add a).symm j)) i =
      (homCast (Hom := fun x y => Matrix (Fin y) (Fin x) R) rfl (Nat.zero_add b)
        (addTensor (1 : Matrix (Fin 0) (Fin 0) R) M) *ᵥ v) i := by
  have hA : homCast (Hom := fun x y => Matrix (Fin y) (Fin x) R)
      (Nat.zero_add a) (Nat.zero_add b) (addTensor (1 : Matrix (Fin 0) (Fin 0) R) M) = M :=
    (MatAddPROP R).tensor_zero_left M
  conv_lhs => rw [← hA]
  rw [homCast_matrix_mulVec, homCast_matrix_mulVec]
  rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem addTensor_zero_right_mulVec {a b : ℕ} (M : Matrix (Fin b) (Fin a) R)
    (v : Fin (a + 0) → R) (i : Fin b) :
    (M *ᵥ fun j => v (Fin.cast (Nat.add_zero a).symm j)) i =
      (homCast (Hom := fun x y => Matrix (Fin y) (Fin x) R) rfl (Nat.add_zero b)
        (addTensor M (1 : Matrix (Fin 0) (Fin 0) R)) *ᵥ v) i := by
  have hA : homCast (Hom := fun x y => Matrix (Fin y) (Fin x) R)
      (Nat.add_zero a) (Nat.add_zero b) (addTensor M (1 : Matrix (Fin 0) (Fin 0) R)) = M :=
    (MatAddPROP R).tensor_zero_right M
  conv_lhs => rw [← hA]
  rw [homCast_matrix_mulVec, homCast_matrix_mulVec]
  rfl

variable (R)

/-- **Strict dagger PROP `SpanMatPROP R`** over a PID `R`.
Morphisms `m ⟶ n` are isomorphism classes of matrix spans `Fin m ← Fin k → Fin n` modulo
invertible change of basis on the apex, composed via `Matrix.pidPullbackData`, with direct-sum
tensor product `addTensor` and leg-swapping dagger. -/
noncomputable def SpanMatPROP : DaggerPROP.{u} where
  Hom := SpanMatHom R
  id := spanMatId R
  comp := spanMatComp
  tensor := spanMatTensor
  braid := spanMatBraid R
  id_comp f := spanMatToFGFreeHom_injective (by
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_id, Category.id_comp])
  comp_id f := spanMatToFGFreeHom_injective (by
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_id, Category.comp_id])
  assoc f g h := spanMatToFGFreeHom_injective (by
    simp only [spanMatToFGFreeHom_comp, Category.assoc])
  tensor_id m n := by
    change spanMatOfSpan ⟨m + n, addTensor 1 1, addTensor 1 1⟩ = spanMatOfSpan ⟨m + n, 1, 1⟩
    have h1 : addTensor (1 : Matrix (Fin m) (Fin m) R) (1 : Matrix (Fin n) (Fin n) R) = 1 :=
      (MatAddPROP R).tensor_id m n
    rw [h1]
  tensor_comp {m₁ n₁ k₁ m₂ n₂ k₂} f₁ g₁ f₂ g₂ := spanMatToFGFreeHom_injective (by
    apply (cancel_epi (spanMatTensorIso R m₁ m₂).hom).1
    rw [spanMatToFGFreeHom_comp, ← Category.assoc, spanMatToFGFreeHom_tensor, Category.assoc,
      spanMatToFGFreeHom_tensor, ← Category.assoc, tensorHom_comp_tensorHom,
      spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_comp, spanMatToFGFreeHom_comp])
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} f₁ f₂ f₃ := by
    refine Quotient.inductionOn₃ f₁ f₂ f₃ fun s₁ s₂ s₃ => ?_
    change homCast (Hom := SpanMatHom R) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
        (spanMatOfSpan (RawMatSpan.tensor (RawMatSpan.tensor s₁ s₂) s₃)) =
      spanMatOfSpan (RawMatSpan.tensor s₁ (RawMatSpan.tensor s₂ s₃))
    rw [homCast_spanMatOfSpan]
    refine spanMat_sound ?_
    refine ⟨LinearEquiv.funCongrLeft R R
        (finCongr (Nat.add_assoc s₁.apex s₂.apex s₃.apex).symm), ?_, ?_⟩
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_assoc_mulVec s₁.left s₂.left s₃.left v i
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_assoc_mulVec s₁.right s₂.right s₃.right v i
  tensor_zero_left {m n} f := by
    refine Quotient.inductionOn f fun s => ?_
    change homCast (Hom := SpanMatHom R) (Nat.zero_add m) (Nat.zero_add n)
        (spanMatOfSpan (RawMatSpan.tensor (RawMatSpan.id R 0) s)) = spanMatOfSpan s
    rw [homCast_spanMatOfSpan]
    refine spanMat_sound ?_
    refine ⟨LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add s.apex).symm), ?_, ?_⟩
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_zero_left_mulVec s.left v i
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_zero_left_mulVec s.right v i
  tensor_zero_right {m n} f := by
    refine Quotient.inductionOn f fun s => ?_
    change homCast (Hom := SpanMatHom R) (Nat.add_zero m) (Nat.add_zero n)
        (spanMatOfSpan (RawMatSpan.tensor s (RawMatSpan.id R 0))) = spanMatOfSpan s
    rw [homCast_spanMatOfSpan]
    refine spanMat_sound ?_
    refine ⟨LinearEquiv.funCongrLeft R R (finCongr (Nat.add_zero s.apex).symm), ?_, ?_⟩
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_zero_right_mulVec s.left v i
    · apply LinearMap.ext; intro v; funext i
      exact addTensor_zero_right_mulVec s.right v i
  braid_natural {m₁ n₁ m₂ n₂} f g := spanMatToFGFreeHom_injective (by
    apply (cancel_epi (spanMatTensorIso R m₁ m₂).hom).1
    calc
      (spanMatTensorIso R m₁ m₂).hom ≫
          spanMatToFGFreeHom (spanMatComp (spanMatTensor f g) (spanMatBraid R n₁ n₂))
          = ((spanMatTensorIso R m₁ m₂).hom ≫ spanMatToFGFreeHom (spanMatTensor f g)) ≫
            spanMatToFGFreeHom (spanMatBraid R n₁ n₂) := by
              rw [spanMatToFGFreeHom_comp, Category.assoc]
      _ = (spanMatToFGFreeHom f ⊗ₘ spanMatToFGFreeHom g) ≫
            ((spanMatTensorIso R n₁ n₂).hom ≫ spanMatToFGFreeHom (spanMatBraid R n₁ n₂)) := by
              rw [spanMatToFGFreeHom_tensor, Category.assoc]
      _ = ((spanMatToFGFreeHom f ⊗ₘ spanMatToFGFreeHom g) ≫
            (β_ (LinSpanFGFree.of R (Fin n₁ → R)) (LinSpanFGFree.of R (Fin n₂ → R))).hom) ≫
            (spanMatTensorIso R n₂ n₁).hom := by
              rw [spanMatToFGFreeHom_braid, Category.assoc]
      _ = ((β_ (LinSpanFGFree.of R (Fin m₁ → R)) (LinSpanFGFree.of R (Fin m₂ → R))).hom ≫
            (spanMatToFGFreeHom g ⊗ₘ spanMatToFGFreeHom f)) ≫
            (spanMatTensorIso R n₂ n₁).hom := by
              rw [braiding_naturality]
      _ = (β_ (LinSpanFGFree.of R (Fin m₁ → R)) (LinSpanFGFree.of R (Fin m₂ → R))).hom ≫
            (spanMatTensorIso R m₂ m₁).hom ≫
            spanMatToFGFreeHom (spanMatTensor g f) := by
              rw [Category.assoc, ← spanMatToFGFreeHom_tensor]
      _ = (spanMatTensorIso R m₁ m₂).hom ≫
            spanMatToFGFreeHom (spanMatComp (spanMatBraid R m₁ m₂) (spanMatTensor g f)) := by
              rw [← Category.assoc, ← spanMatToFGFreeHom_braid, Category.assoc,
                spanMatToFGFreeHom_comp])
  braid_symm m n := spanMatToFGFreeHom_injective (by
    apply (cancel_epi (spanMatTensorIso R m n).hom).1
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_id, Category.comp_id, ← Category.assoc,
      spanMatToFGFreeHom_braid, Category.assoc, spanMatToFGFreeHom_braid, ← Category.assoc,
      SymmetricCategory.symmetry, Category.id_comp])
  braid_hexagon m n k := by
    have hM := (MatAddPROP R).braid_hexagon m n k
    have hgraph : ∀ {a b c : ℕ} (A : Matrix (Fin b) (Fin a) R) (B : Matrix (Fin c) (Fin b) R),
        spanMatComp (spanMatOfSpan (RawMatSpan.graph A))
          (spanMatOfSpan (RawMatSpan.graph B)) =
          spanMatOfSpan (RawMatSpan.graph (B * A)) := by
      intro a b c A B
      apply spanMatToFGFreeHom_injective
      rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_graph, spanMatToFGFreeHom_graph,
        spanMatToFGFreeHom_graph, ← LinSpanFGFree.graph_comp]
      exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext (Matrix.toLin'_mul B A).symm)
    have hcastG : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (A : Matrix (Fin b₁) (Fin a₁) R),
        homCast (Hom := SpanMatHom R) ha hb (spanMatOfSpan (RawMatSpan.graph A)) =
          spanMatOfSpan (RawMatSpan.graph
            (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) ha hb A)) := by
      rintro a₁ _ b₁ _ rfl rfl A; rfl
    have htensG : ∀ {a₁ b₁ a₂ b₂ : ℕ}
        (A : Matrix (Fin b₁) (Fin a₁) R) (B : Matrix (Fin b₂) (Fin a₂) R),
        spanMatTensor (spanMatOfSpan (RawMatSpan.graph A))
          (spanMatOfSpan (RawMatSpan.graph B)) =
          spanMatOfSpan (RawMatSpan.graph (addTensor A B)) := by
      intro a₁ b₁ a₂ b₂ A B
      change spanMatOfSpan ⟨a₁ + a₂, addTensor 1 1, addTensor A B⟩ =
        spanMatOfSpan ⟨a₁ + a₂, 1, addTensor A B⟩
      have h1 : addTensor (1 : Matrix (Fin a₁) (Fin a₁) R) (1 : Matrix (Fin a₂) (Fin a₂) R) = 1 :=
        (MatAddPROP R).tensor_id a₁ a₂
      rw [h1]
    change homCast (Hom := SpanMatHom R) (Nat.add_assoc m n k).symm (Nat.add_assoc n k m)
        (spanMatOfSpan (RawMatSpan.graph (addBraid R m (n + k)))) =
      spanMatComp
        (spanMatTensor (spanMatOfSpan (RawMatSpan.graph (addBraid R m n)))
          (spanMatOfSpan (RawMatSpan.graph (1 : Matrix (Fin k) (Fin k) R))))
        (homCast (Hom := SpanMatHom R) (Nat.add_assoc n m k).symm rfl
          (spanMatTensor (spanMatOfSpan (RawMatSpan.graph (1 : Matrix (Fin n) (Fin n) R)))
            (spanMatOfSpan (RawMatSpan.graph (addBraid R m k)))))
    rw [hcastG, htensG, htensG, hcastG, hgraph]
    exact congrArg (fun M => spanMatOfSpan (RawMatSpan.graph M)) hM
  dagger := spanMatDagger
  dagger_id _ := rfl
  dagger_comp f g := spanMatToFGFreeHom_injective (by
    rw [spanMatToFGFreeHom_dagger, spanMatToFGFreeHom_comp, spanMatToFGFreeHom_comp,
      spanMatToFGFreeHom_dagger, spanMatToFGFreeHom_dagger, DaggerCategory.dagger_comp])
  dagger_dagger f := Quotient.inductionOn f fun _ => rfl
  dagger_tensor f g := Quotient.inductionOn₂ f g fun _ _ => rfl
  dagger_braid m n := spanMatToFGFreeHom_injective (by
    apply (cancel_epi (spanMatTensorIso R n m).hom).1
    rw [spanMatToFGFreeHom_braid, spanMatToFGFreeHom_dagger]
    have h := congrArg DaggerCategory.dagger (spanMatToFGFreeHom_braid (R := R) m n)
    simp only [DaggerCategory.dagger_comp, dagger_spanMatTensorIso,
      DaggerBraidedCategory.braiding_isUnitary] at h
    have h'' : (spanMatTensorIso R n m).hom ≫
        (spanMatToFGFreeHom (spanMatBraid R m n))† =
        (β_ (LinSpanFGFree.of R (Fin m → R)) (LinSpanFGFree.of R (Fin n → R))).inv ≫
          (spanMatTensorIso R m n).hom := by
      calc
        _ = (spanMatTensorIso R n m).hom ≫
            ((spanMatToFGFreeHom (spanMatBraid R m n))† ≫ (spanMatTensorIso R m n).inv) ≫
            (spanMatTensorIso R m n).hom := by simp
        _ = (spanMatTensorIso R n m).hom ≫
            ((spanMatTensorIso R n m).inv ≫
              (β_ (LinSpanFGFree.of R (Fin m → R)) (LinSpanFGFree.of R (Fin n → R))).inv) ≫
            (spanMatTensorIso R m n).hom := by rw [h]
        _ = _ := by simp
    rw [h'', SymmetricCategory.braiding_swap_eq_inv_braiding])

end SpanMatPROPConstruction

/-! #### `SpanMatPROP` API: Graph, Cograph, Pullbacks, Bone, and Self-Dual Dagger Structure -/

namespace SpanMatPROP

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Quotient constructor from a raw matrix span into `(SpanMatPROP R).Hom m n`. -/
abbrev ofSpan {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] {m n : ℕ}
    (s : RawMatSpan R m n) : (SpanMatPROP R).Hom m n :=
  spanMatOfSpan s

/-- Graph PROP functor `MatAddPROP R ⟶ (SpanMatPROP R).toPROP` sending `A ↦ (m, 1, A)`. -/
noncomputable def graph : PROPFunctor (MatAddPROP R) (SpanMatPROP R).toPROP where
  map A := ofSpan (RawMatSpan.graph A)
  map_id _ := rfl
  map_comp {m n k} A B := spanMatToFGFreeHom_injective (by
    let A' : Matrix (Fin n) (Fin m) R := A
    let B' : Matrix (Fin k) (Fin n) R := B
    change spanMatToFGFreeHom (spanMatOfSpan (RawMatSpan.graph (B' * A'))) =
      spanMatToFGFreeHom (spanMatComp (spanMatOfSpan (RawMatSpan.graph A'))
        (spanMatOfSpan (RawMatSpan.graph B')))
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_graph, spanMatToFGFreeHom_graph,
      spanMatToFGFreeHom_graph, ← LinSpanFGFree.graph_comp]
    exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext (Matrix.toLin'_mul B' A')))
  map_tensor {m₁ n₁ m₂ n₂} A B := by
    let A' : Matrix (Fin n₁) (Fin m₁) R := A
    let B' : Matrix (Fin n₂) (Fin m₂) R := B
    change spanMatOfSpan ⟨m₁ + m₂, 1, addTensor A' B'⟩ =
      spanMatOfSpan ⟨m₁ + m₂, addTensor 1 1, addTensor A' B'⟩
    have h1 : addTensor (1 : Matrix (Fin m₁) (Fin m₁) R) (1 : Matrix (Fin m₂) (Fin m₂) R) = 1 :=
      (MatAddPROP R).tensor_id m₁ m₂
    rw [h1]
  map_braid _ _ := rfl

/-- Cograph PROP functor `(MatAddPROP R).op ⟶ (SpanMatPROP R).toPROP` sending `A ↦ (n, A, 1)`. -/
noncomputable def cograph : PROPFunctor (MatAddPROP R).op (SpanMatPROP R).toPROP where
  map A := ofSpan (RawMatSpan.cograph A)
  map_id _ := rfl
  map_comp {m n k} A B := by
    let A' : (MatAddPROP R).Hom n m := A
    let B' : (MatAddPROP R).Hom k n := B
    change (SpanMatPROP R).dagger ((graph R).map ((MatAddPROP R).comp B' A')) =
      (SpanMatPROP R).comp ((SpanMatPROP R).dagger ((graph R).map A'))
        ((SpanMatPROP R).dagger ((graph R).map B'))
    rw [(graph R).map_comp B' A', (SpanMatPROP R).dagger_comp]
  map_tensor {m₁ n₁ m₂ n₂} A B := by
    let A' : (MatAddPROP R).Hom n₁ m₁ := A
    let B' : (MatAddPROP R).Hom n₂ m₂ := B
    change (SpanMatPROP R).dagger ((graph R).map ((MatAddPROP R).tensor A' B')) =
      (SpanMatPROP R).tensor ((SpanMatPROP R).dagger ((graph R).map A'))
        ((SpanMatPROP R).dagger ((graph R).map B'))
    rw [(graph R).map_tensor A' B', (SpanMatPROP R).dagger_tensor]
  map_braid m n := by
    change (SpanMatPROP R).dagger ((graph R).map ((MatAddPROP R).braid n m)) =
      (SpanMatPROP R).braid m n
    rw [(graph R).map_braid, (SpanMatPROP R).dagger_braid]

@[simp]
theorem dagger_graph {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (SpanMatPROP R).dagger ((graph R).map A) = (cograph R).map A :=
  rfl

@[simp]
theorem dagger_cograph {m n : ℕ} (A : (MatAddPROP R).op.Hom m n) :
    (SpanMatPROP R).dagger ((cograph R).map A) = (graph R).map A :=
  rfl

/-- Every matrix span `⟦(k, A, B)⟧` factors as `cograph A ≫ graph B`. -/
theorem ofSpan_eq_comp {m n k : ℕ}
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R) :
    ofSpan (⟨k, A, B⟩ : RawMatSpan R m n) =
      (SpanMatPROP R).comp ((cograph R).map A) ((graph R).map B) := by
  apply spanMatToFGFreeHom_injective
  change spanMatToFGFreeHom (spanMatOfSpan (⟨k, A, B⟩ : RawMatSpan R m n)) =
    spanMatToFGFreeHom (spanMatComp (spanMatOfSpan (RawMatSpan.cograph A))
      (spanMatOfSpan (RawMatSpan.graph B)))
  rw [spanMatToFGFreeHom_comp]
  have h1 : spanMatToFGFreeHom (spanMatOfSpan (RawMatSpan.cograph A)) =
      LinSpanFGFree.cograph (X := LinSpanFGFree.of R (Fin m → R))
        (Y := LinSpanFGFree.of R (Fin k → R)) (FGFreeMod.ofHom (Matrix.toLin' A)) := by
    change spanMatToFGFreeHom (spanMatDagger (spanMatOfSpan (RawMatSpan.graph A))) = _
    rw [spanMatToFGFreeHom_dagger, spanMatToFGFreeHom_graph, LinSpanFGFree.dagger_graph]
  rw [h1, spanMatToFGFreeHom_graph]
  change LinSpanFGFree.ofSpan (⟨k, A, B⟩ : RawMatSpan R m n).toRawFGFreeSpan =
    LinSpanFGFree.cograph (FGFreeMod.ofHom (Matrix.toLin' A)) ≫
      LinSpanFGFree.ofSpan (LinSpanFGFree.RawFGFreeSpan.graph
        (FGFreeMod.ofHom (X := FGFreeMod.of R (Fin k → R))
          (Y := FGFreeMod.of R (Fin n → R)) (Matrix.toLin' B)))
  rw [LinSpanFGFree.cograph_comp_ofSpan]
  refine LinSpanFGFree.sound ⟨Iso.refl _, ?_, ?_⟩ <;>
    exact FGFreeMod.hom_ext (by
      simp [RawMatSpan.toRawFGFreeSpan, LinSpanFGFree.RawFGFreeSpan.graph]; rfl)

/-- **Pullback square law in `SpanMatPROP R`**: if `(r, C, D)` is ANY pullback of `(A, B)` in
`MatAddPROP R`, then `comp (graph A) (cograph B) = comp (cograph C) (graph D)` in
`SpanMatPROP R`. -/
theorem comp_graph_cograph_of_pullback {m n z r : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R)
    (C : Matrix (Fin m) (Fin r) R) (D : Matrix (Fin n) (Fin r) R)
    (hcond : A * C = B * D)
    (huniq : ∀ {p : ℕ} (P : Matrix (Fin m) (Fin p) R) (Q : Matrix (Fin n) (Fin p) R),
      A * P = B * Q → ∃! H : Matrix (Fin r) (Fin p) R, C * H = P ∧ D * H = Q) :
    (SpanMatPROP R).comp ((graph R).map A) ((cograph R).map B) =
      (SpanMatPROP R).comp ((cograph R).map C) ((graph R).map D) := by
  rw [← ofSpan_eq_comp]
  apply spanMatToFGFreeHom_injective
  change spanMatToFGFreeHom (spanMatComp (spanMatOfSpan (RawMatSpan.graph A))
        (spanMatOfSpan (RawMatSpan.cograph B))) =
      spanMatToFGFreeHom (spanMatOfSpan (⟨r, C, D⟩ : RawMatSpan R m n))
  rw [spanMatToFGFreeHom_comp]
  have hrel := RawMatSpan.rel_toRawFGFreeSpan_comp_of_pullback
    (⟨m, 1, A⟩ : RawMatSpan R m z) (⟨n, B, 1⟩ : RawMatSpan R z n) C D hcond huniq
  simp only [Matrix.one_mul] at hrel
  exact (LinSpanFGFree.sound hrel).symm

/-- The 1-dimensional zero-legged span ("bone" scalar) `⟦(1, 0, 0)⟧ : 0 ⟶ 0` in
`SpanMatPROP R`. -/
def bone : (SpanMatPROP R).Hom 0 0 :=
  ofSpan ⟨1, (0 : Matrix (Fin 0) (Fin 1) R), (0 : Matrix (Fin 0) (Fin 1) R)⟩

/-- The bone scalar factors as `cograph (addCounit R) ≫ graph (addCounit R)`. -/
theorem bone_eq :
    bone R = (SpanMatPROP R).comp ((cograph R).map (addCounit R)) ((graph R).map (addCounit R)) :=
  ofSpan_eq_comp R (addCounit R) (addCounit R)

/-- The generating cup `0 ⟶ 2` in `SpanMatPROP R`: the diagonal span `(1, 0, [1; 1])`. -/
def cupSpan : SpanMatHom R 0 2 :=
  spanMatOfSpan ⟨1, (0 : Matrix (Fin 0) (Fin 1) R), addComul R⟩

/-- The generating cap `2 ⟶ 0` in `SpanMatPROP R`: the diagonal span `(1, [1; 1], 0)`. -/
def capSpan : SpanMatHom R 2 0 :=
  spanMatOfSpan ⟨1, addComul R, (0 : Matrix (Fin 0) (Fin 1) R)⟩

theorem spanMatToFGFreeHom_cupSpan :
    (spanMatUnitIso R).hom ≫ spanMatToFGFreeHom (cupSpan R) =
      SelfDualCompactCategory.cup (LinSpanFGFree.of R (Fin 1 → R)) ≫
        (spanMatTensorIso R 1 1).hom := by
  change LinSpanFGFree.graph (FGFreeMod.linearEquivToIso (matAddUnitEquiv R)).hom ≫
        LinSpanFGFree.ofSpan (⟨1, 0, addComul R⟩ : RawMatSpan R 0 2).toRawFGFreeSpan =
      LinSpanFGFree.ofSpan (LinSpanFGFree.cupRaw (LinSpanFGFree.of R (Fin 1 → R))) ≫
        LinSpanFGFree.graph (FGFreeMod.linearEquivToIso (matAddTensorEquiv R 1 1)).hom
  rw [LinSpanFGFree.graph_iso_eq_cograph_inv, LinSpanFGFree.cograph_comp_ofSpan,
    LinSpanFGFree.ofSpan_comp_graph]
  refine LinSpanFGFree.sound ⟨Iso.refl _, ?_, ?_⟩
  · apply FGFreeMod.hom_ext_apply
    intro _
    rfl
  · apply FGFreeMod.hom_ext_apply
    intro x
    let v : Fin 1 → R := x
    funext i
    change Fin.append v v i = (addComul R *ᵥ v) i
    fin_cases i
    · change Fin.append v v (Fin.castAdd 1 0) = (addComul R *ᵥ v) 0
      rw [Fin.append_left]
      simp [addComul, Matrix.mulVec, dotProduct]
    · change Fin.append v v (Fin.natAdd 1 0) = (addComul R *ᵥ v) 1
      rw [Fin.append_right]
      simp [addComul, Matrix.mulVec, dotProduct]

theorem spanMatToFGFreeHom_capSpan :
    (spanMatTensorIso R 1 1).hom ≫ spanMatToFGFreeHom (capSpan R) =
      SelfDualCompactCategory.cap (LinSpanFGFree.of R (Fin 1 → R)) ≫
        (spanMatUnitIso R).hom := by
  have h := congrArg DaggerCategory.dagger (spanMatToFGFreeHom_cupSpan R)
  simp only [DaggerCategory.dagger_comp, dagger_spanMatUnitIso, dagger_spanMatTensorIso,
    SelfDualDaggerCompactCategory.dagger_cup_eq] at h
  have hcap : (spanMatToFGFreeHom (cupSpan R))† = spanMatToFGFreeHom (capSpan R) := rfl
  rw [hcap] at h
  calc
    (spanMatTensorIso R 1 1).hom ≫ spanMatToFGFreeHom (capSpan R)
        = (spanMatTensorIso R 1 1).hom ≫
          (spanMatToFGFreeHom (capSpan R) ≫ (spanMatUnitIso R).inv) ≫
          (spanMatUnitIso R).hom := by simp
    _ = (spanMatTensorIso R 1 1).hom ≫
          ((spanMatTensorIso R 1 1).inv ≫
            SelfDualCompactCategory.cap (LinSpanFGFree.of R (Fin 1 → R))) ≫
          (spanMatUnitIso R).hom := by rw [h]
    _ = _ := by simp

private theorem spanMat_tensorIso_assoc (a b c : ℕ) :
    ((spanMatTensorIso R a b).hom ▷ LinSpanFGFree.of R (Fin c → R)) ≫
        (spanMatTensorIso R (a + b) c).hom =
      (α_ (LinSpanFGFree.of R (Fin a → R)) (LinSpanFGFree.of R (Fin b → R))
        (LinSpanFGFree.of R (Fin c → R))).hom ≫
        (LinSpanFGFree.of R (Fin a → R) ◁ (spanMatTensorIso R b c).hom) ≫
        (spanMatTensorIso R a (b + c)).hom ≫
        LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.add_assoc a b c)))).hom := by
  change (LinSpanFGFree.graph _ ⊗ₘ LinSpanFGFree.graph _) ≫ LinSpanFGFree.graph _ =
    LinSpanFGFree.graph _ ≫ (LinSpanFGFree.graph _ ⊗ₘ LinSpanFGFree.graph _) ≫
      LinSpanFGFree.graph _ ≫ LinSpanFGFree.graph _
  have hprod : ∀ {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R}
      (f : X₁.carrier ⟶ Y₁.carrier) (g : X₂.carrier ⟶ Y₂.carrier),
      LinSpanFGFree.graph f ⊗ₘ LinSpanFGFree.graph g =
        LinSpanFGFree.graph (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (f ⊗ₘ g) := fun _ _ => rfl
  simp only [hprod, ← LinSpanFGFree.graph_comp]
  apply congrArg LinSpanFGFree.graph
  apply FGFreeMod.hom_ext_apply
  rintro ⟨⟨u, v⟩, w⟩
  funext i
  change Fin.append (Fin.append u v) w i =
    Fin.append u (Fin.append v w) (Fin.cast (Nat.add_assoc a b c) i)
  refine Fin.addCases (fun i₁₂ => ?_) (fun i₃ => ?_) i
  · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i₁₂
    · have hcast : Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.castAdd b i₁)) =
          Fin.castAdd (b + c) i₁ := Fin.ext (by simp)
      rw [hcast]; simp
    · have hcast : Fin.cast (Nat.add_assoc a b c) (Fin.castAdd c (Fin.natAdd a i₂)) =
          Fin.natAdd a (Fin.castAdd c i₂) := Fin.ext (by simp)
      rw [hcast]; simp
  · have hcast : Fin.cast (Nat.add_assoc a b c) (Fin.natAdd (a + b) i₃) =
        Fin.natAdd a (Fin.natAdd b i₃) := Fin.ext (by simp [Nat.add_assoc])
    rw [hcast]; simp

private theorem spanMat_tensorIso_leftUnitor (a : ℕ) :
    ((spanMatUnitIso R).hom ▷ LinSpanFGFree.of R (Fin a → R)) ≫
        (spanMatTensorIso R 0 a).hom =
      (λ_ (LinSpanFGFree.of R (Fin a → R))).hom ≫
        LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add a)))).hom := by
  change (LinSpanFGFree.graph _ ⊗ₘ LinSpanFGFree.graph _) ≫ LinSpanFGFree.graph _ =
    LinSpanFGFree.graph _ ≫ LinSpanFGFree.graph _
  have hprod : ∀ {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R}
      (f : X₁.carrier ⟶ Y₁.carrier) (g : X₂.carrier ⟶ Y₂.carrier),
      LinSpanFGFree.graph f ⊗ₘ LinSpanFGFree.graph g =
        LinSpanFGFree.graph (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (f ⊗ₘ g) := fun _ _ => rfl
  simp only [hprod, ← LinSpanFGFree.graph_comp]
  apply congrArg LinSpanFGFree.graph
  apply FGFreeMod.hom_ext_apply
  rintro ⟨_, v⟩
  funext i
  change Fin.append Fin.elim0 v i = v (Fin.cast (Nat.zero_add a) i)
  have hi : i = Fin.natAdd 0 (Fin.cast (Nat.zero_add a) i) := Fin.ext (by simp)
  conv_lhs => rw [hi]
  simp

private theorem spanMat_tensorIso_rightUnitor (a : ℕ) :
    (LinSpanFGFree.of R (Fin a → R) ◁ (spanMatUnitIso R).hom) ≫
        (spanMatTensorIso R a 0).hom =
      (ρ_ (LinSpanFGFree.of R (Fin a → R))).hom := by
  change (LinSpanFGFree.graph _ ⊗ₘ LinSpanFGFree.graph _) ≫ LinSpanFGFree.graph _ =
    LinSpanFGFree.graph _
  have hprod : ∀ {X₁ Y₁ X₂ Y₂ : LinSpanFGFree.{u} R}
      (f : X₁.carrier ⟶ Y₁.carrier) (g : X₂.carrier ⟶ Y₂.carrier),
      LinSpanFGFree.graph f ⊗ₘ LinSpanFGFree.graph g =
        LinSpanFGFree.graph (X := X₁ ⊗ X₂) (Y := Y₁ ⊗ Y₂) (f ⊗ₘ g) := fun _ _ => rfl
  simp only [hprod, ← LinSpanFGFree.graph_comp]
  apply congrArg LinSpanFGFree.graph
  apply FGFreeMod.hom_ext_apply
  rintro ⟨u, _⟩
  funext i
  change Fin.append u Fin.elim0 i = u i
  have hi : i = Fin.castAdd 0 i := Fin.ext (by simp)
  conv_lhs => rw [hi]
  simp

noncomputable instance : SelfDualPROP (SpanMatPROP R).toPROP where
  cup := cupSpan R
  cap := capSpan R
  cup_cap := spanMatToFGFreeHom_injective (by
    let X := LinSpanFGFree.of R (Fin 1 → R)
    have hL : (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom ≫
        spanMatToFGFreeHom (spanMatTensor (spanMatId R 1) (cupSpan R)) =
        (X ◁ SelfDualCompactCategory.cup X) ≫
          (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom := by
      calc
        (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom ≫
            spanMatToFGFreeHom (spanMatTensor (spanMatId R 1) (cupSpan R))
            = ((𝟙 X ⊗ₘ (spanMatUnitIso R).hom) ≫
                (𝟙 X ⊗ₘ spanMatToFGFreeHom (cupSpan R))) ≫ (spanMatTensorIso R 1 2).hom := by
              rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id, ← id_tensorHom, Category.assoc]
        _ = (𝟙 X ⊗ₘ ((spanMatUnitIso R).hom ≫ spanMatToFGFreeHom (cupSpan R))) ≫
              (spanMatTensorIso R 1 2).hom := by
              rw [tensorHom_comp_tensorHom, Category.id_comp]
        _ = (X ◁ SelfDualCompactCategory.cup X) ≫
              (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom := by
              rw [spanMatToFGFreeHom_cupSpan, ← Category.id_comp (𝟙 X),
                ← tensorHom_comp_tensorHom, Category.assoc, id_tensorHom, id_tensorHom]
    have hR : ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom ≫
        spanMatToFGFreeHom (spanMatTensor (capSpan R) (spanMatId R 1)) =
        (SelfDualCompactCategory.cap X ▷ X) ≫
          ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom := by
      calc
        ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom ≫
            spanMatToFGFreeHom (spanMatTensor (capSpan R) (spanMatId R 1))
            = (((spanMatTensorIso R 1 1).hom ⊗ₘ 𝟙 X) ≫
                (spanMatToFGFreeHom (capSpan R) ⊗ₘ 𝟙 X)) ≫ (spanMatTensorIso R 0 1).hom := by
              rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id, ← tensorHom_id, Category.assoc]
        _ = (((spanMatTensorIso R 1 1).hom ≫ spanMatToFGFreeHom (capSpan R)) ⊗ₘ 𝟙 X) ≫
              (spanMatTensorIso R 0 1).hom := by
              rw [tensorHom_comp_tensorHom, Category.id_comp]
        _ = (SelfDualCompactCategory.cap X ▷ X) ≫
              ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom := by
              rw [spanMatToFGFreeHom_capSpan, ← Category.id_comp (𝟙 X),
                ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id, tensorHom_id]
    have hassoc : (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom =
        (α_ X X X).inv ≫ ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom := by
      have ha := spanMat_tensorIso_assoc R 1 1 1
      have hcast : LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.add_assoc 1 1 1)))).hom =
          𝟙 (LinSpanFGFree.of R (Fin 3 → R)) := by
        rw [← LinSpanFGFree.graph_id]
        exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
      rw [hcast, Category.comp_id] at ha
      calc
        (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom
            = (α_ X X X).inv ≫ (α_ X X X).hom ≫
              (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom := by simp
        _ = (α_ X X X).inv ≫ ((spanMatTensorIso R 1 1).hom ▷ X) ≫
              (spanMatTensorIso R 2 1).hom := by rw [← ha]
    have hlu : ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom = (λ_ X).hom := by
      have h := spanMat_tensorIso_leftUnitor R 1
      have hcast : LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add 1)))).hom = 𝟙 X := by
        rw [← LinSpanFGFree.graph_id]
        exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
      rw [hcast, Category.comp_id] at h
      exact h
    have hru : (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom = (ρ_ X).hom :=
      spanMat_tensorIso_rightUnitor R 1
    apply (cancel_epi (ρ_ X).hom).1
    let f₁ : SpanMatHom R 1 3 := spanMatTensor (spanMatId R 1) (cupSpan R)
    let f₂ : SpanMatHom R 3 1 := spanMatTensor (capSpan R) (spanMatId R 1)
    change (ρ_ X).hom ≫ spanMatToFGFreeHom (spanMatComp f₁ f₂) =
      (ρ_ X).hom ≫ spanMatToFGFreeHom (spanMatId R 1)
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_id, Category.comp_id]
    calc
      (ρ_ X).hom ≫ (spanMatToFGFreeHom f₁ ≫ spanMatToFGFreeHom f₂)
          = ((X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom ≫
              spanMatToFGFreeHom f₁) ≫ spanMatToFGFreeHom f₂ := by
              rw [← hru]; simp only [Category.assoc]
      _ = (X ◁ SelfDualCompactCategory.cup X) ≫ (α_ X X X).inv ≫
            (((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom ≫
              spanMatToFGFreeHom f₂) := by
              rw [hL, Category.assoc, hassoc]; simp only [Category.assoc]
      _ = (X ◁ SelfDualCompactCategory.cup X ≫ (α_ X X X).inv ≫
            SelfDualCompactCategory.cap X ▷ X) ≫ (λ_ X).hom := by
              rw [hR, hlu]; simp only [Category.assoc]
      _ = (ρ_ X).hom := by
              simp only [Category.assoc]
              rw [SelfDualCompactCategory.cup_cap_assoc]; simp)
  cap_cup := spanMatToFGFreeHom_injective (by
    let X := LinSpanFGFree.of R (Fin 1 → R)
    have hL : ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom ≫
        spanMatToFGFreeHom (spanMatTensor (cupSpan R) (spanMatId R 1)) =
        (SelfDualCompactCategory.cup X ▷ X) ≫
          ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom := by
      calc
        ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom ≫
            spanMatToFGFreeHom (spanMatTensor (cupSpan R) (spanMatId R 1))
            = (((spanMatUnitIso R).hom ⊗ₘ 𝟙 X) ≫
                (spanMatToFGFreeHom (cupSpan R) ⊗ₘ 𝟙 X)) ≫ (spanMatTensorIso R 2 1).hom := by
              rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id, ← tensorHom_id, Category.assoc]
        _ = (((spanMatUnitIso R).hom ≫ spanMatToFGFreeHom (cupSpan R)) ⊗ₘ 𝟙 X) ≫
              (spanMatTensorIso R 2 1).hom := by
              rw [tensorHom_comp_tensorHom, Category.id_comp]
        _ = (SelfDualCompactCategory.cup X ▷ X) ≫
              ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom := by
              rw [spanMatToFGFreeHom_cupSpan, ← Category.id_comp (𝟙 X),
                ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id, tensorHom_id]
    have hR : (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom ≫
        spanMatToFGFreeHom (spanMatTensor (spanMatId R 1) (capSpan R)) =
        (X ◁ SelfDualCompactCategory.cap X) ≫
          (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom := by
      calc
        (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom ≫
            spanMatToFGFreeHom (spanMatTensor (spanMatId R 1) (capSpan R))
            = ((𝟙 X ⊗ₘ (spanMatTensorIso R 1 1).hom) ≫
                (𝟙 X ⊗ₘ spanMatToFGFreeHom (capSpan R))) ≫ (spanMatTensorIso R 1 0).hom := by
              rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id, ← id_tensorHom, Category.assoc]
        _ = (𝟙 X ⊗ₘ ((spanMatTensorIso R 1 1).hom ≫ spanMatToFGFreeHom (capSpan R))) ≫
              (spanMatTensorIso R 1 0).hom := by
              rw [tensorHom_comp_tensorHom, Category.id_comp]
        _ = (X ◁ SelfDualCompactCategory.cap X) ≫
              (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom := by
              rw [spanMatToFGFreeHom_capSpan, ← Category.id_comp (𝟙 X),
                ← tensorHom_comp_tensorHom, Category.assoc, id_tensorHom, id_tensorHom]
    have hassoc : ((spanMatTensorIso R 1 1).hom ▷ X) ≫ (spanMatTensorIso R 2 1).hom =
        (α_ X X X).hom ≫ (X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom := by
      have ha := spanMat_tensorIso_assoc R 1 1 1
      have hcast : LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.add_assoc 1 1 1)))).hom =
          𝟙 (LinSpanFGFree.of R (Fin 3 → R)) := by
        rw [← LinSpanFGFree.graph_id]
        exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
      rw [hcast, Category.comp_id] at ha
      exact ha
    have hlu : ((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom = (λ_ X).hom := by
      have h := spanMat_tensorIso_leftUnitor R 1
      have hcast : LinSpanFGFree.graph (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add 1)))).hom = 𝟙 X := by
        rw [← LinSpanFGFree.graph_id]
        exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
      rw [hcast, Category.comp_id] at h
      exact h
    have hru : (X ◁ (spanMatUnitIso R).hom) ≫ (spanMatTensorIso R 1 0).hom = (ρ_ X).hom :=
      spanMat_tensorIso_rightUnitor R 1
    apply (cancel_epi (λ_ X).hom).1
    let f₁ : SpanMatHom R 1 3 := spanMatTensor (cupSpan R) (spanMatId R 1)
    let f₂ : SpanMatHom R 3 1 := spanMatTensor (spanMatId R 1) (capSpan R)
    change (λ_ X).hom ≫ spanMatToFGFreeHom (spanMatComp f₁ f₂) =
      (λ_ X).hom ≫ spanMatToFGFreeHom (spanMatId R 1)
    rw [spanMatToFGFreeHom_comp, spanMatToFGFreeHom_id, Category.comp_id]
    calc
      (λ_ X).hom ≫ (spanMatToFGFreeHom f₁ ≫ spanMatToFGFreeHom f₂)
          = (((spanMatUnitIso R).hom ▷ X) ≫ (spanMatTensorIso R 0 1).hom ≫
              spanMatToFGFreeHom f₁) ≫ spanMatToFGFreeHom f₂ := by
              rw [← hlu]; simp only [Category.assoc]
      _ = (SelfDualCompactCategory.cup X ▷ X) ≫ (α_ X X X).hom ≫
            ((X ◁ (spanMatTensorIso R 1 1).hom) ≫ (spanMatTensorIso R 1 2).hom ≫
              spanMatToFGFreeHom f₂) := by
              rw [hL, Category.assoc, hassoc]; simp only [Category.assoc]
      _ = (SelfDualCompactCategory.cup X ▷ X ≫ (α_ X X X).hom ≫
            X ◁ SelfDualCompactCategory.cap X) ≫ (ρ_ X).hom := by
              rw [hR, hru]; simp only [Category.assoc]
      _ = (λ_ X).hom := by
              simp only [Category.assoc]
              rw [SelfDualCompactCategory.cap_cup_assoc]; simp)
  cup_symm := spanMatToFGFreeHom_injective (by
    apply (cancel_epi (spanMatUnitIso R).hom).1
    change (spanMatUnitIso R).hom ≫
        spanMatToFGFreeHom (spanMatComp (cupSpan R) (spanMatBraid R 1 1)) =
      (spanMatUnitIso R).hom ≫ spanMatToFGFreeHom (cupSpan R)
    rw [spanMatToFGFreeHom_comp, ← Category.assoc, spanMatToFGFreeHom_cupSpan, Category.assoc,
      spanMatToFGFreeHom_braid, ← Category.assoc, SelfDualCompactCategory.cup_symm])

instance : SelfDualDaggerPROP (SpanMatPROP R) where
  dagger_cup := rfl

/-- The scalar loop `cup ≫ cap` in `SpanMatPROP R` equals the bone scalar `⟦(1, 0, 0)⟧`. -/
theorem loop_eq_bone :
    SelfDualPROP.loop (SpanMatPROP R).toPROP = bone R := by
  change spanMatComp (cupSpan R) (capSpan R) = bone R
  have hcond : addComul R * (1 : Matrix (Fin 1) (Fin 1) R) =
      addComul R * (1 : Matrix (Fin 1) (Fin 1) R) := rfl
  have huniq : ∀ {p : ℕ} (P Q : Matrix (Fin 1) (Fin p) R),
      addComul R * P = addComul R * Q →
        ∃! H : Matrix (Fin 1) (Fin p) R,
          (1 : Matrix (Fin 1) (Fin 1) R) * H = P ∧
          (1 : Matrix (Fin 1) (Fin 1) R) * H = Q := by
    intro p P Q hPQ
    have hEq : P = Q := by
      ext i j
      fin_cases i
      have h0 := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 0 j) hPQ
      simpa [addComul, Matrix.mul_apply] using h0
    refine ⟨P, ⟨Matrix.one_mul P, by rw [Matrix.one_mul, hEq]⟩, ?_⟩
    intro H ⟨h1, _⟩
    simpa [Matrix.one_mul] using h1
  apply spanMatToFGFreeHom_injective
  rw [spanMatToFGFreeHom_comp]
  have hrel := RawMatSpan.rel_toRawFGFreeSpan_comp_of_pullback
    (⟨1, (0 : Matrix (Fin 0) (Fin 1) R), addComul R⟩ : RawMatSpan R 0 2)
    (⟨1, addComul R, (0 : Matrix (Fin 0) (Fin 1) R)⟩ : RawMatSpan R 2 0)
    (1 : Matrix (Fin 1) (Fin 1) R) (1 : Matrix (Fin 1) (Fin 1) R) hcond huniq
  simp only [Matrix.zero_mul] at hrel
  exact (LinSpanFGFree.sound hrel).symm

end SpanMatPROP

/-! #### Equivalence `(SpanMatPROP R).toPROP.Obj ≌ LinSpanFGFree.{u} R` -/

section SpanMatEquivalence

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The canonical functor `(SpanMatPROP R).toPROP.Obj ⥤ LinSpanFGFree.{u} R` sending
`⟨n⟩ ↦ (Fin n → R)` and `⟦(k, A, B)⟧ ↦ ⟦(Fin k → R, toLin' A, toLin' B)⟧`. -/
noncomputable def spanMatToLinSpanFGFree :
    (SpanMatPROP R).toPROP.Obj ⥤ LinSpanFGFree.{u} R where
  obj X := LinSpanFGFree.of R (Fin X.val → R)
  map f := spanMatToFGFreeHom f
  map_id X := spanMatToFGFreeHom_id X.val
  map_comp f g := spanMatToFGFreeHom_comp f g

/-- `spanMatToLinSpanFGFree R` is fully faithful. -/
noncomputable def fullyFaithfulSpanMatToLinSpanFGFree :
    (spanMatToLinSpanFGFree R).FullyFaithful where
  preimage {X Y} f :=
    Quotient.lift
      (fun s : LinSpanFGFree.RawFGFreeSpan
          (LinSpanFGFree.of R (Fin X.val → R)) (LinSpanFGFree.of R (Fin Y.val → R)) =>
        let k := s.apex.finRank
        let e := FGFreeMod.isoFin s.apex
        spanMatOfSpan (R := R) (m := X.val) (n := Y.val)
          ⟨k, LinearMap.toMatrix' (e.hom ≫ s.left).hom,
            LinearMap.toMatrix' (e.hom ≫ s.right).hom⟩)
      (fun s₁ s₂ hrel => by
        apply spanMatToFGFreeHom_injective
        have h1 : spanMatToFGFreeHom (spanMatOfSpan
            (⟨s₁.apex.finRank,
              LinearMap.toMatrix' ((FGFreeMod.isoFin s₁.apex).hom ≫ s₁.left).hom,
              LinearMap.toMatrix' ((FGFreeMod.isoFin s₁.apex).hom ≫ s₁.right).hom⟩ :
              RawMatSpan R X.val Y.val)) = LinSpanFGFree.ofSpan s₁ := by
          refine LinSpanFGFree.sound ⟨FGFreeMod.isoFin s₁.apex, ?_, ?_⟩ <;>
            exact FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _).symm
        have h2 : spanMatToFGFreeHom (spanMatOfSpan
            (⟨s₂.apex.finRank,
              LinearMap.toMatrix' ((FGFreeMod.isoFin s₂.apex).hom ≫ s₂.left).hom,
              LinearMap.toMatrix' ((FGFreeMod.isoFin s₂.apex).hom ≫ s₂.right).hom⟩ :
              RawMatSpan R X.val Y.val)) = LinSpanFGFree.ofSpan s₂ := by
          refine LinSpanFGFree.sound ⟨FGFreeMod.isoFin s₂.apex, ?_, ?_⟩ <;>
            exact FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _).symm
        rw [h1, h2]
        exact LinSpanFGFree.sound hrel) f
  map_preimage {X Y} f := by
    refine Quotient.inductionOn f fun s => ?_
    refine LinSpanFGFree.sound ⟨FGFreeMod.isoFin s.apex, ?_, ?_⟩ <;>
      exact FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _).symm
  preimage_map {X Y} f := by
    apply spanMatToFGFreeHom_injective
    refine Quotient.inductionOn f fun s => ?_
    refine LinSpanFGFree.sound ⟨FGFreeMod.isoFin s.toRawFGFreeSpan.apex, ?_, ?_⟩ <;>
      exact FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' _).symm

instance : (spanMatToLinSpanFGFree R).Full :=
  (fullyFaithfulSpanMatToLinSpanFGFree R).full

instance : (spanMatToLinSpanFGFree R).Faithful :=
  (fullyFaithfulSpanMatToLinSpanFGFree R).faithful

instance : (spanMatToLinSpanFGFree R).EssSurj where
  mem_essImage M :=
    ⟨⟨M.carrier.finRank⟩, ⟨LinSpanFGFree.graphIso (FGFreeMod.isoFin M.carrier)⟩⟩

instance : (spanMatToLinSpanFGFree R).IsEquivalence := {}

instance : IsDaggerFunctor (spanMatToLinSpanFGFree R) where
  map_dagger f := spanMatToFGFreeHom_dagger f

/-- Canonical isomorphism `(spanMatToLinSpanFGFree R).obj ⟨M.carrier.finRank⟩ ≅ M`. -/
noncomputable def spanMatIsoFin (M : LinSpanFGFree.{u} R) :
    (spanMatToLinSpanFGFree R).obj ⟨M.carrier.finRank⟩ ≅ M :=
  LinSpanFGFree.graphIso (FGFreeMod.isoFin M.carrier)

theorem dagger_spanMatIsoFin (M : LinSpanFGFree.{u} R) :
    (spanMatIsoFin R M).hom† = (spanMatIsoFin R M).inv :=
  LinSpanFGFree.dagger_graphIso (FGFreeMod.isoFin M.carrier)

/-- Explicit quasi-inverse functor `LinSpanFGFree.{u} R ⥤ (SpanMatPROP R).toPROP.Obj`
using `FGFreeMod.finRank` and `FGFreeMod.isoFin`. -/
noncomputable def linSpanFGFreeToSpanMat :
    LinSpanFGFree.{u} R ⥤ (SpanMatPROP R).toPROP.Obj where
  obj M := ⟨M.carrier.finRank⟩
  map {M₁ M₂} f :=
    (fullyFaithfulSpanMatToLinSpanFGFree R).preimage
      ((spanMatIsoFin R M₁).hom ≫ f ≫ (spanMatIsoFin R M₂).inv)
  map_id M := by
    apply (spanMatToLinSpanFGFree R).map_injective
    rw [(fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage, CategoryTheory.Functor.map_id,
      Category.id_comp, Iso.hom_inv_id]
  map_comp {M₁ M₂ M₃} f g := by
    apply (spanMatToLinSpanFGFree R).map_injective
    rw [Functor.map_comp, (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
      (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
      (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

instance : IsDaggerFunctor (linSpanFGFreeToSpanMat R) where
  map_dagger {M₁ M₂} f := by
    apply (spanMatToLinSpanFGFree R).map_injective
    rw [IsDaggerFunctor.map_dagger (F := spanMatToLinSpanFGFree R)]
    change (spanMatToLinSpanFGFree R).map
        ((fullyFaithfulSpanMatToLinSpanFGFree R).preimage
          ((spanMatIsoFin R M₂).hom ≫ f† ≫ (spanMatIsoFin R M₁).inv)) =
      ((spanMatToLinSpanFGFree R).map
        ((fullyFaithfulSpanMatToLinSpanFGFree R).preimage
          ((spanMatIsoFin R M₁).hom ≫ f ≫ (spanMatIsoFin R M₂).inv)))†
    rw [(fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
      (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage]
    have h1 := dagger_spanMatIsoFin R M₁
    have h2 : (spanMatIsoFin R M₂).inv† = (spanMatIsoFin R M₂).hom := by
      rw [← dagger_spanMatIsoFin, DaggerCategory.dagger_dagger]
    simp only [DaggerCategory.dagger_comp, Category.assoc, h1, h2]

/-- The equivalence of categories `(SpanMatPROP R).toPROP.Obj ≌ LinSpanFGFree.{u} R` with
explicit unitary unit and counit isomorphisms. -/
noncomputable def spanMatEquivLinSpanFGFree :
    (SpanMatPROP R).toPROP.Obj ≌ LinSpanFGFree.{u} R where
  functor := spanMatToLinSpanFGFree R
  inverse := linSpanFGFreeToSpanMat R
  unitIso :=
    NatIso.ofComponents
      (fun X => (fullyFaithfulSpanMatToLinSpanFGFree R).preimageIso
        (spanMatIsoFin R ((spanMatToLinSpanFGFree R).obj X)).symm)
      (fun {X Y} f => by
        apply (spanMatToLinSpanFGFree R).map_injective
        simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map,
          Functor.map_comp, linSpanFGFreeToSpanMat, Functor.FullyFaithful.preimageIso_hom,
          (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage, Iso.symm_hom,
          Iso.inv_hom_id_assoc])
  counitIso :=
    NatIso.ofComponents
      (fun M => spanMatIsoFin R M)
      (fun {M₁ M₂} f => by
        simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map,
          linSpanFGFreeToSpanMat, (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
          Category.assoc, Iso.inv_hom_id, Category.comp_id])
  functor_unitIso_comp X := by
    change (spanMatToLinSpanFGFree R).map
        ((fullyFaithfulSpanMatToLinSpanFGFree R).preimage
          (spanMatIsoFin R ((spanMatToLinSpanFGFree R).obj X)).inv) ≫
        (spanMatIsoFin R ((spanMatToLinSpanFGFree R).obj X)).hom =
      𝟙 ((spanMatToLinSpanFGFree R).obj X)
    rw [(fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage, Iso.inv_hom_id]

/-- The dagger equivalence between `(SpanMatPROP R).toPROP.Obj` and `LinSpanFGFree.{u} R`. -/
noncomputable def spanMatDaggerEquivLinSpanFGFree :
    DaggerEquivalence (SpanMatPROP R).toPROP.Obj (LinSpanFGFree.{u} R) where
  toEquivalence := spanMatEquivLinSpanFGFree R
  functor_isDagger := inferInstanceAs (IsDaggerFunctor (spanMatToLinSpanFGFree R))
  inverse_isDagger := inferInstanceAs (IsDaggerFunctor (linSpanFGFreeToSpanMat R))
  unitIso_isUnitary X := by
    apply (spanMatToLinSpanFGFree R).map_injective
    rw [IsDaggerFunctor.map_dagger (F := spanMatToLinSpanFGFree R)]
    change ((spanMatToLinSpanFGFree R).map
        ((fullyFaithfulSpanMatToLinSpanFGFree R).preimage
          (spanMatIsoFin R ((spanMatToLinSpanFGFree R).obj X)).inv))† =
      (spanMatToLinSpanFGFree R).map
        ((fullyFaithfulSpanMatToLinSpanFGFree R).preimage
          (spanMatIsoFin R ((spanMatToLinSpanFGFree R).obj X)).hom)
    rw [(fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
      (fullyFaithfulSpanMatToLinSpanFGFree R).map_preimage,
      ← dagger_spanMatIsoFin, DaggerCategory.dagger_dagger]
  counitIso_isUnitary Y := dagger_spanMatIsoFin R Y

theorem spanMatToLinSpanFGFree_map_eqToHom {X Y : (SpanMatPROP R).toPROP.Obj} (h : X = Y) :
    (spanMatToLinSpanFGFree R).map (eqToHom h) =
      LinSpanFGFree.graph (X := LinSpanFGFree.of R (Fin X.val → R))
        (Y := LinSpanFGFree.of R (Fin Y.val → R))
        (FGFreeMod.linearEquivToIso
          (LinearEquiv.funCongrLeft R R
            (finCongr
              (congrArg (fun Z : (SpanMatPROP R).toPROP.Obj => Z.val) h).symm))).hom := by
  subst h
  rw [eqToHom_refl, CategoryTheory.Functor.map_id]
  change 𝟙 (LinSpanFGFree.of R (Fin X.val → R)) = _
  rw [← LinSpanFGFree.graph_id]
  exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)

/-- Strong monoidal core structure for `spanMatToLinSpanFGFree R`. -/
noncomputable def spanMatToLinSpanFGFreeCoreMonoidal :
    (spanMatToLinSpanFGFree R).CoreMonoidal where
  εIso := spanMatUnitIso R
  μIso X Y := spanMatTensorIso R X.val Y.val
  μIso_hom_natural_left {X Y} f X' := by
    let f' : SpanMatHom R X.val Y.val := f
    change (spanMatToFGFreeHom f' ⊗ₘ 𝟙 _) ≫ (spanMatTensorIso R Y.val X'.val).hom =
      (spanMatTensorIso R X.val X'.val).hom ≫
        spanMatToFGFreeHom (spanMatTensor f' (spanMatId R X'.val))
    rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id]
  μIso_hom_natural_right {X Y} X' f := by
    let f' : SpanMatHom R X.val Y.val := f
    change (𝟙 _ ⊗ₘ spanMatToFGFreeHom f') ≫ (spanMatTensorIso R X'.val Y.val).hom =
      (spanMatTensorIso R X'.val X.val).hom ≫
        spanMatToFGFreeHom (spanMatTensor (spanMatId R X'.val) f')
    rw [spanMatToFGFreeHom_tensor, spanMatToFGFreeHom_id]
  associativity X Y Z := by
    have hα : (spanMatToLinSpanFGFree R).map (α_ X Y Z).hom =
        LinSpanFGFree.graph (X := LinSpanFGFree.of R (Fin (X.val + Y.val + Z.val) → R))
          (Y := LinSpanFGFree.of R (Fin (X.val + (Y.val + Z.val)) → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R
              (finCongr (Nat.add_assoc X.val Y.val Z.val).symm))).hom :=
      spanMatToLinSpanFGFree_map_eqToHom R (PROP.obj_ext _ (Nat.add_assoc X.val Y.val Z.val))
    rw [hα]
    change ((spanMatTensorIso R X.val Y.val).hom ▷ LinSpanFGFree.of R (Fin Z.val → R)) ≫
        (spanMatTensorIso R (X.val + Y.val) Z.val).hom ≫ _ =
      (α_ (LinSpanFGFree.of R (Fin X.val → R)) (LinSpanFGFree.of R (Fin Y.val → R))
        (LinSpanFGFree.of R (Fin Z.val → R))).hom ≫
        (LinSpanFGFree.of R (Fin X.val → R) ◁ (spanMatTensorIso R Y.val Z.val).hom) ≫
        (spanMatTensorIso R X.val (Y.val + Z.val)).hom
    rw [← Category.assoc, SpanMatPROP.spanMat_tensorIso_assoc R X.val Y.val Z.val, Category.assoc,
      Category.assoc, Category.assoc]
    have hcancel :
        LinSpanFGFree.graph
          (X := LinSpanFGFree.of R (Fin (X.val + (Y.val + Z.val)) → R))
          (Y := LinSpanFGFree.of R (Fin (X.val + Y.val + Z.val) → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R (finCongr (Nat.add_assoc X.val Y.val Z.val)))).hom ≫
        LinSpanFGFree.graph
          (X := LinSpanFGFree.of R (Fin (X.val + Y.val + Z.val) → R))
          (Y := LinSpanFGFree.of R (Fin (X.val + (Y.val + Z.val)) → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R
              (finCongr (Nat.add_assoc X.val Y.val Z.val).symm))).hom =
          𝟙 (LinSpanFGFree.of R (Fin (X.val + (Y.val + Z.val)) → R)) := by
      rw [← LinSpanFGFree.graph_comp, ← LinSpanFGFree.graph_id]
      exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
    rw [hcancel, Category.comp_id]
  left_unitality X := by
    have hlu : (spanMatToLinSpanFGFree R).map (λ_ X).hom =
        LinSpanFGFree.graph (X := LinSpanFGFree.of R (Fin (0 + X.val) → R))
          (Y := LinSpanFGFree.of R (Fin X.val → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add X.val).symm))).hom :=
      spanMatToLinSpanFGFree_map_eqToHom R (PROP.obj_ext _ (Nat.zero_add X.val))
    rw [hlu]
    change (λ_ (LinSpanFGFree.of R (Fin X.val → R))).hom =
      ((spanMatUnitIso R).hom ▷ LinSpanFGFree.of R (Fin X.val → R)) ≫
        (spanMatTensorIso R 0 X.val).hom ≫ _
    rw [← Category.assoc, SpanMatPROP.spanMat_tensorIso_leftUnitor R X.val, Category.assoc]
    have hcancel :
        LinSpanFGFree.graph
          (X := LinSpanFGFree.of R (Fin X.val → R))
          (Y := LinSpanFGFree.of R (Fin (0 + X.val) → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add X.val)))).hom ≫
        LinSpanFGFree.graph
          (X := LinSpanFGFree.of R (Fin (0 + X.val) → R))
          (Y := LinSpanFGFree.of R (Fin X.val → R))
          (FGFreeMod.linearEquivToIso
            (LinearEquiv.funCongrLeft R R (finCongr (Nat.zero_add X.val).symm))).hom =
          𝟙 (LinSpanFGFree.of R (Fin X.val → R)) := by
      rw [← LinSpanFGFree.graph_comp, ← LinSpanFGFree.graph_id]
      exact congrArg LinSpanFGFree.graph (FGFreeMod.hom_ext_apply fun _ => rfl)
    rw [hcancel, Category.comp_id]
  right_unitality X := by
    have hru : (spanMatToLinSpanFGFree R).map (ρ_ X).hom =
        𝟙 (LinSpanFGFree.of R (Fin X.val → R)) :=
      CategoryTheory.Functor.map_id (spanMatToLinSpanFGFree R) X
    rw [hru]
    change (ρ_ (LinSpanFGFree.of R (Fin X.val → R))).hom =
      (LinSpanFGFree.of R (Fin X.val → R) ◁ (spanMatUnitIso R).hom) ≫
        (spanMatTensorIso R X.val 0).hom ≫ 𝟙 (LinSpanFGFree.of R (Fin (X.val + 0) → R))
    rw [Category.comp_id, SpanMatPROP.spanMat_tensorIso_rightUnitor R X.val]

noncomputable instance : (spanMatToLinSpanFGFree R).Monoidal :=
  (spanMatToLinSpanFGFreeCoreMonoidal R).toMonoidal

noncomputable instance : (spanMatToLinSpanFGFree R).Braided where
  braided X Y := spanMatToFGFreeHom_braid X.val Y.val

end SpanMatEquivalence

end CoherenceTheorems
