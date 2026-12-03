/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Semantics.Linear.LinRelMod
public import CoherenceTheorems.Semantics.Linear.LinSpan

/-!
# Span-to-Relation Image Functors and PID Bone Kernel Characterization

This file constructs the three-layer **span-to-relation image functors** and proves the exact
**PID bone decomposition and kernel characterization** bridging `SpanMatPROP R` completeness to
`LinRelPROP R` completeness over an arbitrary PID `R`:

1. **General module image functor `linSpanModToLinRelMod : LinSpanMod.{u} R ⥤ LinRelMod.{u} R`**
   over any commutative ring `R`:
   - Maps `X ↦ ⟨X.carrier⟩` and `⟦(Z, f, g)⟧ ↦ LinearMap.range (f.hom.prod g.hom)`.
   - Proved `Full`, `IsDaggerFunctor`, `Monoidal`, `Braided`, cup/cap-preserving, and compatible
     with `graphFunctor` and `cographFunctor`.
2. **Finite-dimensional PID image functor
   `linSpanFGFreeToLinRelFGFree : LinSpanFGFree.{u} R ⥤ LinRelFGFree.{u} R`** over a PID `R`:
   - Maps `X ↦ ⟨X.carrier⟩` and `⟦(Z, f, g)⟧ ↦ LinearMap.range (f.hom.prod g.hom)`.
   - Proved `Full` (via `LinRelFGFree.homObject` / `Submodule.basisOfPid`), `IsDaggerFunctor`,
     `Monoidal`, `Braided`, cup/cap-preserving, and compatible with `toLinSpanMod` / `toLinRelMod`,
     `graphFunctor`, and `cographFunctor`.
3. **Strict PROP image functor
   `spanMatToLinRel : DaggerPROPFunctor (SpanMatPROP R) (LinRelDaggerPROP R)`** over a PID `R`:
   - Maps `⟦⟨k, A, B⟩⟧ ↦ LinearMap.range (A.mulVecLin.prod B.mulVecLin)`.
   - Proved `spanMatToLinRel_isFull`, `spanMatToLinRel_graph`, `spanMatToLinRel_cograph`,
     `spanMatToLinRel_bone`, and compatible with `linRelPROPToFGFree` / `spanMatToLinSpanFGFree`.
4. **PID Bone Decomposition & Kernel Characterization** (`SpanMatPROP`):
   - `SpanMatPROP.bonePow` and `SpanMatPROP.tensorBonePow`.
   - `SpanMatPROP.exists_jointlyInjective_tensor_bone`: every matrix span factors as a jointly
     injective span tensored with `bonePow R r`.
   - `SpanMatPROP.jointlyInjective_eq_of_image_eq`: jointly injective spans with equal linear
     relation images are equal in `SpanMatPROP R`.
   - `SpanMatPROP.spanMatToLinRel_eq_iff_bone`: two spans in `SpanMatPROP R` have the same image
     in `LinRelPROP R` iff they become equal after tensoring with powers of `SpanMatPROP.bone R`.
   - `SpanMatPROP.white_special_eq_id_tensor_bone`: `cograph (addMul R) ≫ graph (addMul R)`
     equals `id 1 ⊗ bone` in `SpanMatPROP R`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

open SelfDualCompactCategory

/-! ### 1. General Module Image Functor `linSpanModToLinRelMod` -/

section ModImage

variable {R : Type u} [CommRing R]

/-- The linear relation image `{(f z, g z) | z ∈ Z} ≤ X × Y` of a concrete module span. -/
def rawModSpanImage {X Y : LinSpanMod.{u} R} (s : LinSpanMod.RawModSpan X Y) :
    Submodule R (X × Y) :=
  LinearMap.range (s.left.hom.prod s.right.hom)

@[simp]
theorem mem_rawModSpanImage {X Y : LinSpanMod.{u} R} (s : LinSpanMod.RawModSpan X Y)
    {x : X} {y : Y} :
    (x, y) ∈ rawModSpanImage s ↔ ∃ z : s.apex, s.left.hom z = x ∧ s.right.hom z = y := by
  simp [rawModSpanImage, LinearMap.mem_range, Prod.ext_iff]

theorem rawModSpanImage_eq_of_rel {X Y : LinSpanMod.{u} R}
    {s₁ s₂ : LinSpanMod.RawModSpan X Y} (h : LinSpanMod.RawModSpan.Rel s₁ s₂) :
    rawModSpanImage s₁ = rawModSpanImage s₂ := by
  obtain ⟨e, hl, hr⟩ := h
  apply Submodule.ext; rintro ⟨x, y⟩
  simp only [mem_rawModSpanImage]
  constructor
  · rintro ⟨z₁, hx, hy⟩
    refine ⟨e.hom.hom z₁, ?_, ?_⟩
    · have h1 := congrArg (fun k : s₁.apex ⟶ X.carrier => k.hom z₁) hl
      exact h1.trans hx
    · have h2 := congrArg (fun k : s₁.apex ⟶ Y.carrier => k.hom z₁) hr
      exact h2.trans hy
  · rintro ⟨z₂, hx, hy⟩
    refine ⟨e.inv.hom z₂, ?_, ?_⟩
    · have h1 := congrArg (fun k : s₁.apex ⟶ X.carrier => k.hom (e.inv.hom z₂)) hl
      have he : e.hom.hom (e.inv.hom z₂) = z₂ :=
        congrArg (fun k : s₂.apex ⟶ s₂.apex => k.hom z₂) e.inv_hom_id
      rw [← h1]
      change s₂.left.hom (e.hom.hom (e.inv.hom z₂)) = x
      rw [he, hx]
    · have h2 := congrArg (fun k : s₁.apex ⟶ Y.carrier => k.hom (e.inv.hom z₂)) hr
      have he : e.hom.hom (e.inv.hom z₂) = z₂ :=
        congrArg (fun k : s₂.apex ⟶ s₂.apex => k.hom z₂) e.inv_hom_id
      rw [← h2]
      change s₂.right.hom (e.hom.hom (e.inv.hom z₂)) = y
      rw [he, hy]

/-- Lift `rawModSpanImage` to morphisms in `LinSpanMod.{u} R`. -/
def modSpanImage {X Y : LinSpanMod.{u} R} :
    (X ⟶ Y) → (LinRelMod.mk X.carrier ⟶ LinRelMod.mk Y.carrier) :=
  Quotient.lift rawModSpanImage fun _ _ h => rawModSpanImage_eq_of_rel h

@[simp]
theorem modSpanImage_ofSpan {X Y : LinSpanMod.{u} R} (s : LinSpanMod.RawModSpan X Y) :
    LinRelMod.toSubmodule (modSpanImage (LinSpanMod.ofSpan s)) = rawModSpanImage s :=
  rfl

theorem rawModSpanImage_id (X : LinSpanMod.{u} R) :
    rawModSpanImage (LinSpanMod.RawModSpan.id X) = modRelId R X := by
  apply Submodule.ext; rintro ⟨x, y⟩
  simp only [mem_rawModSpanImage, mem_modRelId, LinSpanMod.RawModSpan.id]
  constructor
  · rintro ⟨z, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨_, rfl, rfl⟩

theorem rawModSpanImage_comp {X Y Z : LinSpanMod.{u} R}
    (s₁ : LinSpanMod.RawModSpan X Y) (s₂ : LinSpanMod.RawModSpan Y Z) :
    rawModSpanImage (LinSpanMod.RawModSpan.comp s₁ s₂) =
      modRelComp (rawModSpanImage s₁) (rawModSpanImage s₂) := by
  apply Submodule.ext; rintro ⟨x, z⟩
  simp only [mem_rawModSpanImage, mem_modRelComp, LinSpanMod.RawModSpan.comp]
  constructor
  · rintro ⟨⟨⟨z₁, z₂⟩, hpb⟩, hx, hz⟩
    rw [LinSpanMod.mem_modPullbackSubmodule] at hpb
    exact ⟨s₁.right.hom z₁, ⟨z₁, hx, rfl⟩, ⟨z₂, hpb.symm, hz⟩⟩
  · rintro ⟨y, ⟨z₁, hx, hy₁⟩, ⟨z₂, hy₂, hz⟩⟩
    refine ⟨⟨(z₁, z₂), ?_⟩, hx, hz⟩
    rw [LinSpanMod.mem_modPullbackSubmodule]
    exact hy₁.trans hy₂.symm

theorem rawModSpanImage_dagger {X Y : LinSpanMod.{u} R} (s : LinSpanMod.RawModSpan X Y) :
    rawModSpanImage (LinSpanMod.RawModSpan.dagger s) = modRelConverse (rawModSpanImage s) := by
  apply Submodule.ext; rintro ⟨y, x⟩
  simp only [mem_rawModSpanImage, mem_modRelConverse, LinSpanMod.RawModSpan.dagger, and_comm]

theorem rawModSpanImage_tensor {X₁ Y₁ X₂ Y₂ : LinSpanMod.{u} R}
    (s₁ : LinSpanMod.RawModSpan X₁ Y₁) (s₂ : LinSpanMod.RawModSpan X₂ Y₂) :
    rawModSpanImage (LinSpanMod.RawModSpan.tensor s₁ s₂) =
      modRelTensor (rawModSpanImage s₁) (rawModSpanImage s₂) := by
  apply Submodule.ext; rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  rw [mem_rawModSpanImage, mem_modRelTensor, mem_rawModSpanImage, mem_rawModSpanImage]
  constructor
  · rintro ⟨⟨z₁, z₂⟩, hx, hy⟩
    have hx1 : s₁.left.hom z₁ = x₁ := congrArg Prod.fst hx
    have hx2 : s₂.left.hom z₂ = x₂ := congrArg Prod.snd hx
    have hy1 : s₁.right.hom z₁ = y₁ := congrArg Prod.fst hy
    have hy2 : s₂.right.hom z₂ = y₂ := congrArg Prod.snd hy
    exact ⟨⟨z₁, hx1, hy1⟩, ⟨z₂, hx2, hy2⟩⟩
  · rintro ⟨⟨z₁, hx1, hy1⟩, ⟨z₂, hx2, hy2⟩⟩
    exact ⟨(z₁, z₂), Prod.ext hx1 hx2, Prod.ext hy1 hy2⟩

theorem rawModSpanImage_graph {X Y : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier) :
    rawModSpanImage (LinSpanMod.RawModSpan.graph f) = modRelGraph f.hom := by
  apply Submodule.ext; rintro ⟨x, y⟩
  simp only [mem_rawModSpanImage, mem_modRelGraph, LinSpanMod.RawModSpan.graph]
  constructor
  · rintro ⟨z, hz, hy⟩
    change z = x at hz
    subst hz; exact hy.symm
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

theorem rawModSpanImage_cograph {X Y : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier) :
    rawModSpanImage (LinSpanMod.RawModSpan.cograph f) = modRelCograph f.hom := by
  apply Submodule.ext; rintro ⟨x, y⟩
  simp only [mem_rawModSpanImage, mem_modRelCograph, LinSpanMod.RawModSpan.cograph]
  constructor
  · rintro ⟨z, hx, hz⟩
    change z = y at hz
    subst hz; exact hx.symm
  · rintro rfl
    exact ⟨y, rfl, rfl⟩

theorem rawModSpanImage_cup (X : LinSpanMod.{u} R) :
    rawModSpanImage (LinSpanMod.cupRaw X) = modRelCup R X := by
  apply Submodule.ext; rintro ⟨u, ⟨x₁, x₂⟩⟩
  cases u
  rw [mem_rawModSpanImage, mem_modRelCup]
  constructor
  · rintro ⟨z, _, h⟩
    have h1 : z = x₁ := congrArg Prod.fst h
    have h2 : z = x₂ := congrArg Prod.snd h
    exact h1.symm.trans h2
  · intro h
    subst h
    exact ⟨x₁, rfl, rfl⟩

theorem rawModSpanImage_cap (X : LinSpanMod.{u} R) :
    rawModSpanImage (LinSpanMod.capRaw X) = modRelCap R X := by
  apply Submodule.ext; rintro ⟨⟨x₁, x₂⟩, u⟩
  cases u
  rw [mem_rawModSpanImage, mem_modRelCap]
  constructor
  · rintro ⟨z, h, _⟩
    have h1 : z = x₁ := congrArg Prod.fst h
    have h2 : z = x₂ := congrArg Prod.snd h
    exact h1.symm.trans h2
  · intro h
    subst h
    exact ⟨x₁, rfl, rfl⟩

variable (R)

/-- The canonical image functor `LinSpanMod.{u} R ⥤ LinRelMod.{u} R` over any commutative ring
`R`, sending each span `⟦(Z, f, g)⟧` to its linear relation image `{(f z, g z) | z ∈ Z}`. -/
def linSpanModToLinRelMod : LinSpanMod.{u} R ⥤ LinRelMod.{u} R where
  obj X := ⟨X.carrier⟩
  map f := modSpanImage f
  map_id X := rawModSpanImage_id X
  map_comp f g := Quotient.inductionOn₂ f g fun s₁ s₂ => rawModSpanImage_comp s₁ s₂

@[simp]
theorem linSpanModToLinRelMod_obj (X : LinSpanMod.{u} R) :
    (linSpanModToLinRelMod R).obj X = ⟨X.carrier⟩ :=
  rfl

@[simp]
theorem linSpanModToLinRelMod_map_ofSpan {X Y : LinSpanMod.{u} R}
    (s : LinSpanMod.RawModSpan X Y) :
    LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (LinSpanMod.ofSpan s)) =
      LinearMap.range (s.left.hom.prod s.right.hom) :=
  rfl

@[simp]
theorem linSpanModToLinRelMod_map_graph {X Y : LinSpanMod.{u} R} (f : X.carrier ⟶ Y.carrier) :
    (linSpanModToLinRelMod R).map (LinSpanMod.graph f) = modRelGraph f.hom :=
  rawModSpanImage_graph f

@[simp]
theorem linSpanModToLinRelMod_map_cograph {X Y : LinSpanMod.{u} R} (f : Y.carrier ⟶ X.carrier) :
    (linSpanModToLinRelMod R).map (LinSpanMod.cograph f) = modRelCograph f.hom :=
  rawModSpanImage_cograph f

instance : IsDaggerFunctor (linSpanModToLinRelMod R) where
  map_dagger f := Quotient.inductionOn f fun s => rawModSpanImage_dagger s

/-- Strict monoidal core structure for `linSpanModToLinRelMod R`. -/
def linSpanModToLinRelModCoreMonoidal : (linSpanModToLinRelMod R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by
    refine Quotient.inductionOn f fun s => ?_
    change modRelComp (modRelTensor (rawModSpanImage s) (modRelId R Y)) (modRelId R _) =
      modRelComp (modRelId R _) (rawModSpanImage (LinSpanMod.RawModSpan.tensor s
        (LinSpanMod.RawModSpan.id Y)))
    rw [modRelComp_id_right, modRelComp_id_left, rawModSpanImage_tensor, rawModSpanImage_id]
  μIso_hom_natural_right X f := by
    refine Quotient.inductionOn f fun s => ?_
    change modRelComp (modRelTensor (modRelId R X) (rawModSpanImage s)) (modRelId R _) =
      modRelComp (modRelId R _) (rawModSpanImage (LinSpanMod.RawModSpan.tensor
        (LinSpanMod.RawModSpan.id X) s))
    rw [modRelComp_id_right, modRelComp_id_left, rawModSpanImage_tensor, rawModSpanImage_id]
  associativity X Y Z := by
    have hα : LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (α_ X Y Z).hom) =
        modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap :=
      rawModSpanImage_graph _
    change modRelComp (modRelTensor (modRelId R (X × Y)) (modRelId R Z))
        (modRelComp (modRelId R _)
          (LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (α_ X Y Z).hom))) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)
        (modRelComp (modRelTensor (modRelId R X) (modRelId R (Y × Z))) (modRelId R _))
    rw [hα, modRelTensor_id, modRelTensor_id, modRelComp_id_left, modRelComp_id_left,
      modRelComp_id_right]
    exact modRelComp_id_left _
  left_unitality X := by
    have hlu : LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (λ_ X).hom) =
        modRelGraph (modLeftUnitorEquiv R X).toLinearMap :=
      rawModSpanImage_graph _
    change modRelGraph (modLeftUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R PUnit.{u + 1}) (modRelId R X))
        (modRelComp (modRelId R _)
          (LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (λ_ X).hom)))
    rw [hlu, modRelTensor_id, modRelComp_id_left]
    exact (modRelComp_id_left _).symm
  right_unitality X := by
    have hru : LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (ρ_ X).hom) =
        modRelGraph (modRightUnitorEquiv R X).toLinearMap :=
      rawModSpanImage_graph _
    change modRelGraph (modRightUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R X) (modRelId R PUnit.{u + 1}))
        (modRelComp (modRelId R _)
          (LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (ρ_ X).hom)))
    rw [hru, modRelTensor_id, modRelComp_id_left]
    exact (modRelComp_id_left _).symm

instance : (linSpanModToLinRelMod R).Monoidal :=
  (linSpanModToLinRelModCoreMonoidal R).toMonoidal

instance : (linSpanModToLinRelMod R).Braided where
  braided X Y := by
    have hβ : LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (β_ X Y).hom) =
        modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap :=
      rawModSpanImage_graph _
    change modRelComp (modRelId R (X × Y))
        (LinRelMod.toSubmodule ((linSpanModToLinRelMod R).map (β_ X Y).hom)) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) (modRelId R (Y × X))
    rw [hβ]
    exact (modRelComp_id_left _).trans (modRelComp_id_right _).symm

/-- `linSpanModToLinRelMod R` preserves self-dual cups. -/
theorem linSpanModToLinRelMod_map_cup (X : LinSpanMod.{u} R) :
    (linSpanModToLinRelMod R).map (cup X) = cup ((linSpanModToLinRelMod R).obj X) :=
  rawModSpanImage_cup X

/-- `linSpanModToLinRelMod R` preserves self-dual caps. -/
theorem linSpanModToLinRelMod_map_cap (X : LinSpanMod.{u} R) :
    (linSpanModToLinRelMod R).map (cap X) = cap ((linSpanModToLinRelMod R).obj X) :=
  rawModSpanImage_cap X

/-- `linSpanModToLinRelMod R` is **full**: every submodule `S ≤ X × Y` is the image of its
canonical projection span `(S, fst ∘ subtype, snd ∘ subtype)`. -/
instance : (linSpanModToLinRelMod R).Full where
  map_surjective {X Y} S := by
    let Ssub : Submodule R (X × Y) := LinRelMod.toSubmodule S
    let s : LinSpanMod.RawModSpan X Y :=
      { apex := ModuleCat.of R Ssub
        left := ModuleCat.ofHom ((LinearMap.fst R X Y).comp Ssub.subtype)
        right := ModuleCat.ofHom ((LinearMap.snd R X Y).comp Ssub.subtype) }
    refine ⟨LinSpanMod.ofSpan s, ?_⟩
    change rawModSpanImage s = Ssub
    apply Submodule.ext; rintro ⟨x, y⟩
    rw [mem_rawModSpanImage]
    constructor
    · rintro ⟨⟨⟨x', y'⟩, hmem⟩, hx, hy⟩
      change x' = x at hx
      change y' = y at hy
      subst hx; subst hy
      exact hmem
    · intro hmem
      exact ⟨⟨(x, y), hmem⟩, rfl, rfl⟩

/-- `linSpanModToLinRelMod R` commutes with `graphFunctor`. -/
theorem linSpanModToLinRelMod_comp_graphFunctor :
    LinSpanMod.graphFunctor R ⋙ linSpanModToLinRelMod R = LinRelMod.graphFunctor R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} f => ?_)
  change (linSpanModToLinRelMod R).map (LinSpanMod.graph (X := ⟨X⟩) (Y := ⟨Y⟩) f) =
    modRelComp (modRelId R X) (modRelComp (modRelGraph f.hom) (modRelId R Y))
  rw [modRelComp_id_left, modRelComp_id_right]
  exact rawModSpanImage_graph (X := ⟨X⟩) (Y := ⟨Y⟩) f

/-- `linSpanModToLinRelMod R` commutes with `cographFunctor`. -/
theorem linSpanModToLinRelMod_comp_cographFunctor :
    LinSpanMod.cographFunctor R ⋙ linSpanModToLinRelMod R = LinRelMod.cographFunctor R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} f => ?_)
  change (linSpanModToLinRelMod R).map
      (LinSpanMod.cograph (X := ⟨X.unop⟩) (Y := ⟨Y.unop⟩) f.unop) =
    modRelComp (modRelId R X.unop) (modRelComp (modRelCograph f.unop.hom) (modRelId R Y.unop))
  rw [modRelComp_id_left, modRelComp_id_right]
  exact rawModSpanImage_cograph (X := ⟨X.unop⟩) (Y := ⟨Y.unop⟩) f.unop

end ModImage

/-! ### 2. Finite-Dimensional PID Image Functor `linSpanFGFreeToLinRelFGFree` -/

section FGFreeImage

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The finite-dimensional PID image functor `LinSpanFGFree.{u} R ⥤ LinRelFGFree.{u} R`, sending
each span `⟦(Z, f, g)⟧` in `FGFreeMod.{u} R` to its linear relation image
`LinearMap.range (f.hom.prod g.hom)`. -/
noncomputable def linSpanFGFreeToLinRelFGFree :
    LinSpanFGFree.{u} R ⥤ LinRelFGFree.{u} R where
  obj X := ⟨X.carrier⟩
  map f := (linSpanModToLinRelMod R).map ((LinSpanFGFree.toLinSpanMod R).map f)
  map_id X := rawModSpanImage_id X.toModObj
  map_comp f g := Quotient.inductionOn₂ f g fun s₁ s₂ => rawModSpanImage_comp s₁.toMod s₂.toMod

@[simp]
theorem linSpanFGFreeToLinRelFGFree_obj (X : LinSpanFGFree.{u} R) :
    (linSpanFGFreeToLinRelFGFree R).obj X = ⟨X.carrier⟩ :=
  rfl

@[simp]
theorem linSpanFGFreeToLinRelFGFree_map_ofSpan {X Y : LinSpanFGFree.{u} R}
    (s : LinSpanFGFree.RawFGFreeSpan X Y) :
    LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (LinSpanFGFree.ofSpan s)) =
      LinearMap.range (s.left.hom.prod s.right.hom) :=
  rfl

/-- `linSpanFGFreeToLinRelFGFree R` commutes strictly with `toLinSpanMod` and `toLinRelMod`. -/
theorem linSpanFGFreeToLinRelFGFree_comp_toLinRelMod :
    linSpanFGFreeToLinRelFGFree R ⋙ LinRelFGFree.toLinRelMod R =
      LinSpanFGFree.toLinSpanMod R ⋙ linSpanModToLinRelMod R :=
  rfl

instance : IsDaggerFunctor (linSpanFGFreeToLinRelFGFree R) where
  map_dagger f := Quotient.inductionOn f fun s => rawModSpanImage_dagger s.toMod

/-- Strict monoidal core structure for `linSpanFGFreeToLinRelFGFree R`. -/
noncomputable def linSpanFGFreeToLinRelFGFreeCoreMonoidal :
    (linSpanFGFreeToLinRelFGFree R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by
    refine Quotient.inductionOn f fun s => ?_
    change modRelComp (modRelTensor (rawModSpanImage s.toMod) (modRelId R Y)) (modRelId R _) =
      modRelComp (modRelId R _)
        (rawModSpanImage (LinSpanMod.RawModSpan.tensor s.toMod
          (LinSpanMod.RawModSpan.id Y.toModObj)))
    rw [modRelComp_id_right, modRelComp_id_left, rawModSpanImage_tensor, rawModSpanImage_id]
  μIso_hom_natural_right X f := by
    refine Quotient.inductionOn f fun s => ?_
    change modRelComp (modRelTensor (modRelId R X) (rawModSpanImage s.toMod)) (modRelId R _) =
      modRelComp (modRelId R _)
        (rawModSpanImage (LinSpanMod.RawModSpan.tensor
          (LinSpanMod.RawModSpan.id X.toModObj) s.toMod))
    rw [modRelComp_id_right, modRelComp_id_left, rawModSpanImage_tensor, rawModSpanImage_id]
  associativity X Y Z := by
    have hα : LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (α_ X Y Z).hom) =
        modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap :=
      rawModSpanImage_graph _
    change modRelComp (modRelTensor (modRelId R (X × Y)) (modRelId R Z))
        (modRelComp (modRelId R _)
          (LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (α_ X Y Z).hom))) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)
        (modRelComp (modRelTensor (modRelId R X) (modRelId R (Y × Z))) (modRelId R _))
    rw [hα, modRelTensor_id, modRelTensor_id, modRelComp_id_left, modRelComp_id_left,
      modRelComp_id_right]
    exact modRelComp_id_left _
  left_unitality X := by
    have hlu : LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (λ_ X).hom) =
        modRelGraph (modLeftUnitorEquiv R X).toLinearMap :=
      rawModSpanImage_graph _
    change modRelGraph (modLeftUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R PUnit.{u + 1}) (modRelId R X))
        (modRelComp (modRelId R _)
          (LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (λ_ X).hom)))
    rw [hlu, modRelTensor_id, modRelComp_id_left]
    exact (modRelComp_id_left _).symm
  right_unitality X := by
    have hru : LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (ρ_ X).hom) =
        modRelGraph (modRightUnitorEquiv R X).toLinearMap :=
      rawModSpanImage_graph _
    change modRelGraph (modRightUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R X) (modRelId R PUnit.{u + 1}))
        (modRelComp (modRelId R _)
          (LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (ρ_ X).hom)))
    rw [hru, modRelTensor_id, modRelComp_id_left]
    exact (modRelComp_id_left _).symm

noncomputable instance : (linSpanFGFreeToLinRelFGFree R).Monoidal :=
  (linSpanFGFreeToLinRelFGFreeCoreMonoidal R).toMonoidal

noncomputable instance : (linSpanFGFreeToLinRelFGFree R).Braided where
  braided X Y := by
    have hβ : LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (β_ X Y).hom) =
        modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap :=
      rawModSpanImage_graph _
    change modRelComp (modRelId R (X × Y))
        (LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (β_ X Y).hom)) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) (modRelId R (Y × X))
    rw [hβ]
    exact (modRelComp_id_left _).trans (modRelComp_id_right _).symm

/-- `linSpanFGFreeToLinRelFGFree R` preserves self-dual cups. -/
theorem linSpanFGFreeToLinRelFGFree_map_cup (X : LinSpanFGFree.{u} R) :
    (linSpanFGFreeToLinRelFGFree R).map (cup X) =
      cup ((linSpanFGFreeToLinRelFGFree R).obj X) :=
  rawModSpanImage_cup X.toModObj

/-- `linSpanFGFreeToLinRelFGFree R` preserves self-dual caps. -/
theorem linSpanFGFreeToLinRelFGFree_map_cap (X : LinSpanFGFree.{u} R) :
    (linSpanFGFreeToLinRelFGFree R).map (cap X) =
      cap ((linSpanFGFreeToLinRelFGFree R).obj X) :=
  rawModSpanImage_cap X.toModObj

/-- Over a PID `R`, `linSpanFGFreeToLinRelFGFree R` is **full**: every submodule `S ≤ X × Y` is
finitely generated and free (`LinRelFGFree.homObject S`, via `Submodule.basisOfPid`) and is the
image of its projection span `(homObject S, homFst S, homSnd S)`. -/
instance : (linSpanFGFreeToLinRelFGFree R).Full where
  map_surjective {X Y} S := by
    let s : LinSpanFGFree.RawFGFreeSpan X Y :=
      { apex := LinRelFGFree.homObject S
        left := LinRelFGFree.homFst S
        right := LinRelFGFree.homSnd S }
    refine ⟨LinSpanFGFree.ofSpan s, ?_⟩
    change rawModSpanImage s.toMod = LinRelFGFree.toSubmodule S
    apply Submodule.ext; rintro ⟨x, y⟩
    rw [mem_rawModSpanImage]
    constructor
    · rintro ⟨⟨⟨x', y'⟩, hmem⟩, hx, hy⟩
      change x' = x at hx
      change y' = y at hy
      subst hx; subst hy
      exact hmem
    · intro hmem
      exact ⟨⟨(x, y), hmem⟩, rfl, rfl⟩

/-- `linSpanFGFreeToLinRelFGFree R` commutes with `graphFunctor`. -/
theorem linSpanFGFreeToLinRelFGFree_comp_graphFunctor :
    LinSpanFGFree.graphFunctor R ⋙ linSpanFGFreeToLinRelFGFree R =
      LinRelFGFree.graphFunctor R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} f => ?_)
  change rawModSpanImage
      (LinSpanMod.RawModSpan.graph (X := ⟨X.carrier⟩) (Y := ⟨Y.carrier⟩) f) =
    modRelComp (modRelId R X) (modRelComp (modRelGraph f.hom) (modRelId R Y))
  rw [modRelComp_id_left, modRelComp_id_right]
  exact rawModSpanImage_graph (X := ⟨X.carrier⟩) (Y := ⟨Y.carrier⟩) f

/-- `linSpanFGFreeToLinRelFGFree R` commutes with `cographFunctor`. -/
theorem linSpanFGFreeToLinRelFGFree_comp_cographFunctor :
    LinSpanFGFree.cographFunctor R ⋙ linSpanFGFreeToLinRelFGFree R =
      LinRelFGFree.cographFunctor R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} f => ?_)
  change rawModSpanImage
      (LinSpanMod.RawModSpan.cograph (X := ⟨X.unop.carrier⟩) (Y := ⟨Y.unop.carrier⟩) f.unop) =
    modRelComp (modRelId R X.unop) (modRelComp (modRelCograph f.unop.hom) (modRelId R Y.unop))
  rw [modRelComp_id_left, modRelComp_id_right]
  exact rawModSpanImage_cograph (X := ⟨X.unop.carrier⟩) (Y := ⟨Y.unop.carrier⟩) f.unop

end FGFreeImage

/-! ### 3. Strict PROP Image Functor `spanMatToLinRel` -/

section StrictPROPImage

section RawMatImage

variable {R : Type u} [CommRing R]

/-- The linear relation image `{(A *ᵥ z, B *ᵥ z) | z : Fin k → R}` of a raw matrix span. -/
def rawMatSpanImage {m n : ℕ} (s : RawMatSpan R m n) :
    Submodule R ((Fin m → R) × (Fin n → R)) :=
  LinearMap.range (s.left.mulVecLin.prod s.right.mulVecLin)

@[simp]
theorem mem_rawMatSpanImage {m n : ℕ} (s : RawMatSpan R m n)
    {u : Fin m → R} {w : Fin n → R} :
    (u, w) ∈ rawMatSpanImage s ↔ ∃ z : Fin s.apex → R, s.left *ᵥ z = u ∧ s.right *ᵥ z = w := by
  simp [rawMatSpanImage, LinearMap.mem_range, Prod.ext_iff]

theorem rawMatSpanImage_eq_rawModSpanImage {m n : ℕ} (s : RawMatSpan R m n) :
    rawMatSpanImage s = rawModSpanImage s.toRawFGFreeSpan.toMod := by
  apply Submodule.ext; rintro ⟨u, w⟩
  rw [mem_rawMatSpanImage, mem_rawModSpanImage]
  rfl

theorem rawMatSpanImage_eq_of_rel {m n : ℕ} {s₁ s₂ : RawMatSpan R m n}
    (h : RawMatSpan.Rel s₁ s₂) :
    rawMatSpanImage s₁ = rawMatSpanImage s₂ := by
  rw [rawMatSpanImage_eq_rawModSpanImage, rawMatSpanImage_eq_rawModSpanImage]
  exact rawModSpanImage_eq_of_rel
    (LinSpanFGFree.RawFGFreeSpan.rel_iff_toMod.mp (RawMatSpan.rel_iff_toRawFGFreeSpan.mp h))

/-- Lift `rawMatSpanImage` to `SpanMatHom R m n`. -/
def spanMatImage {m n : ℕ} : SpanMatHom R m n → (LinRelPROP R).Hom m n :=
  Quotient.lift rawMatSpanImage fun _ _ h => rawMatSpanImage_eq_of_rel h

@[simp]
theorem spanMatImage_ofSpan {m n : ℕ} (s : RawMatSpan R m n) :
    spanMatImage (spanMatOfSpan s) = rawMatSpanImage s :=
  rfl

theorem rawMatSpanImage_graph {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    rawMatSpanImage (RawMatSpan.graph A) = graphRel A := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_rawMatSpanImage, mem_graphRel, RawMatSpan.graph, Matrix.one_mulVec]
  constructor
  · rintro ⟨z, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨u, rfl, rfl⟩

theorem rawMatSpanImage_cograph {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    rawMatSpanImage (RawMatSpan.cograph A) = cographRel A := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_rawMatSpanImage, mem_cographRel, RawMatSpan.cograph, Matrix.one_mulVec]
  constructor
  · rintro ⟨z, rfl, rfl⟩; rfl
  · rintro rfl; exact ⟨w, rfl, rfl⟩

theorem rawMatSpanImage_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (s₁ : RawMatSpan R m₁ n₁) (s₂ : RawMatSpan R m₂ n₂) :
    rawMatSpanImage (RawMatSpan.tensor s₁ s₂) =
      linRelTensor (rawMatSpanImage s₁) (rawMatSpanImage s₂) := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_rawMatSpanImage, mem_linRelTensor, RawMatSpan.tensor]
  constructor
  · rintro ⟨z, hu, hw⟩
    let z₁ : Fin s₁.apex → R := fun i => z (Fin.castAdd s₂.apex i)
    let z₂ : Fin s₂.apex → R := fun j => z (Fin.natAdd s₁.apex j)
    have hz : z = Fin.append z₁ z₂ :=
      ((matAddTensorEquiv R s₁.apex s₂.apex).apply_symm_apply z).symm
    rw [hz, addTensor_mulVec_append] at hu hw
    refine ⟨⟨z₁, ?_, ?_⟩, ⟨z₂, ?_, ?_⟩⟩
    · funext i; rw [← hu]; exact (Fin.append_left _ _ i).symm
    · funext i; rw [← hw]; exact (Fin.append_left _ _ i).symm
    · funext j; rw [← hu]; exact (Fin.append_right _ _ j).symm
    · funext j; rw [← hw]; exact (Fin.append_right _ _ j).symm
  · rintro ⟨⟨z₁, hu₁, hw₁⟩, ⟨z₂, hu₂, hw₂⟩⟩
    refine ⟨Fin.append z₁ z₂, ?_, ?_⟩
    · rw [addTensor_mulVec_append]
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · rw [Fin.append_left]; exact congrFun hu₁ i₁
      · rw [Fin.append_right]; exact congrFun hu₂ i₂
    · rw [addTensor_mulVec_append]
      funext j
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · rw [Fin.append_left]; exact congrFun hw₁ j₁
      · rw [Fin.append_right]; exact congrFun hw₂ j₂

end RawMatImage

section StrictFunctor

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

theorem spanMatImage_eq_fgFree {m n : ℕ} (f : SpanMatHom R m n) :
    spanMatImage f =
      LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (spanMatToFGFreeHom f)) :=
  Quotient.inductionOn f fun s => rawMatSpanImage_eq_rawModSpanImage s

/-- The strict **dagger PROP image functor** `SpanMatPROP R ⟶ LinRelDaggerPROP R` over a PID `R`,
sending `⟦⟨k, A, B⟩⟧ ↦ {(A *ᵥ z, B *ᵥ z) | z : Fin k → R}`. -/
noncomputable def spanMatToLinRel :
    DaggerPROPFunctor (SpanMatPROP R) (LinRelDaggerPROP R) where
  map f := spanMatImage f
  map_id n := by
    change rawMatSpanImage (RawMatSpan.graph (1 : Matrix (Fin n) (Fin n) R)) = linRelId R n
    rw [rawMatSpanImage_graph, graphRel_id]
  map_comp {m n k} f g := by
    let f' : SpanMatHom R m n := f
    let g' : SpanMatHom R n k := g
    change spanMatImage (spanMatComp f' g') = linRelComp (spanMatImage f') (spanMatImage g')
    rw [spanMatImage_eq_fgFree R (spanMatComp f' g'),
      spanMatImage_eq_fgFree R f', spanMatImage_eq_fgFree R g', spanMatToFGFreeHom_comp,
      CategoryTheory.Functor.map_comp]
    rfl
  map_tensor f g := Quotient.inductionOn₂ f g fun s₁ s₂ => rawMatSpanImage_tensor s₁ s₂
  map_braid m n := by
    change rawMatSpanImage (RawMatSpan.graph (addBraid R m n)) = linRelBraid R m n
    rw [rawMatSpanImage_graph, graphRel_addBraid]
  map_dagger f := by
    refine Quotient.inductionOn f fun s => ?_
    apply Submodule.ext; rintro ⟨w, u⟩
    change (w, u) ∈ rawMatSpanImage (RawMatSpan.dagger s) ↔
      (w, u) ∈ linRelConverse (rawMatSpanImage s)
    simp only [mem_rawMatSpanImage, mem_linRelConverse, RawMatSpan.dagger, and_comm]

@[simp]
theorem spanMatToLinRel_ofSpan {m n : ℕ} (s : RawMatSpan R m n) :
    (spanMatToLinRel R).map (SpanMatPROP.ofSpan s) =
      LinearMap.range (s.left.mulVecLin.prod s.right.mulVecLin) :=
  rfl

/-- `spanMatToLinRel R` sends matrix graphs in `SpanMatPROP R` to matrix graphs in `LinRelPROP R`.
-/
@[simp]
theorem spanMatToLinRel_graph {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (spanMatToLinRel R).map ((SpanMatPROP.graph R).map A) = (graphFunctor R).map A :=
  rawMatSpanImage_graph A

/-- `spanMatToLinRel R` sends matrix cographs in `SpanMatPROP R` to relational cographs in
`LinRelPROP R`. -/
@[simp]
theorem spanMatToLinRel_cograph {m n : ℕ} (A : (MatAddPROP R).op.Hom m n) :
    (spanMatToLinRel R).map ((SpanMatPROP.cograph R).map A) = cographRel A :=
  rawMatSpanImage_cograph A

/-- `spanMatToLinRel R` kills the bone scalar: `spanMatToLinRel(bone) = id 0`. -/
@[simp]
theorem spanMatToLinRel_bone :
    (spanMatToLinRel R).map (SpanMatPROP.bone R) = (LinRelPROP R).id 0 := by
  apply Submodule.ext; rintro ⟨u, w⟩
  change (u, w) ∈ rawMatSpanImage ⟨1, (0 : Matrix (Fin 0) (Fin 1) R), 0⟩ ↔
    (u, w) ∈ linRelId R 0
  rw [mem_rawMatSpanImage, mem_linRelId]
  constructor
  · intro _; funext i; exact i.elim0
  · intro _
    exact ⟨0, funext fun i => i.elim0, funext fun i => i.elim0⟩

/-- Over a PID `R`, `spanMatToLinRel R` is **full** (`PROPFunctor.IsFull`): every linear relation
`S : (LinRelPROP R).Hom m n` is realized by a finite-rank matrix span via `Submodule.basisOfPid`.
-/
theorem spanMatToLinRel_isFull :
    (spanMatToLinRel R).toPROPFunctor.IsFull := by
  intro m n S
  let Ssub : Submodule R ((Fin m → R) × (Fin n → R)) := S
  let Srel : LinRelFGFree.of R (Fin m → R) ⟶ LinRelFGFree.of R (Fin n → R) := Ssub
  let P : FGFreeMod.{u} R := LinRelFGFree.homObject Srel
  let k : ℕ := P.finRank
  let e : FGFreeMod.of R (Fin k → R) ≅ P := FGFreeMod.isoFin P
  let A : Matrix (Fin m) (Fin k) R :=
    LinearMap.toMatrix' (e.hom ≫ LinRelFGFree.homFst Srel).hom
  let B : Matrix (Fin n) (Fin k) R :=
    LinearMap.toMatrix' (e.hom ≫ LinRelFGFree.homSnd Srel).hom
  refine ⟨SpanMatPROP.ofSpan ⟨k, A, B⟩, ?_⟩
  apply Submodule.ext; rintro ⟨u, w⟩
  change (u, w) ∈ rawMatSpanImage ⟨k, A, B⟩ ↔ (u, w) ∈ Ssub
  rw [mem_rawMatSpanImage]
  have hA : ∀ z : Fin k → R, A *ᵥ z = (e.hom.hom z).1.1 := fun z => by
    rw [← Matrix.toLin'_apply]
    exact congrArg (fun f => f z) (Matrix.toLin'_toMatrix'
      (e.hom ≫ LinRelFGFree.homFst Srel).hom)
  have hB : ∀ z : Fin k → R, B *ᵥ z = (e.hom.hom z).1.2 := fun z => by
    rw [← Matrix.toLin'_apply]
    exact congrArg (fun f => f z) (Matrix.toLin'_toMatrix'
      (e.hom ≫ LinRelFGFree.homSnd Srel).hom)
  constructor
  · rintro ⟨z, rfl, rfl⟩
    rw [hA z, hB z]
    exact (e.hom.hom z).2
  · intro hmem
    let p : P := ⟨(u, w), hmem⟩
    refine ⟨e.inv.hom p, ?_, ?_⟩
    · rw [hA]
      have hp : e.hom.hom (e.inv.hom p) = p :=
        congrArg (fun f : P ⟶ P => f.hom p) e.inv_hom_id
      rw [hp]
    · rw [hB]
      have hp : e.hom.hom (e.inv.hom p) = p :=
        congrArg (fun f : P ⟶ P => f.hom p) e.inv_hom_id
      rw [hp]

/-- Square commutation of `spanMatToLinRel R` with the strict-to-non-strict equivalences
`linRelPROPToFGFree R` and `spanMatToLinSpanFGFree R`. -/
theorem spanMatToLinRel_comp_linRelPROPToFGFree :
    (spanMatToLinRel R).toPROPFunctor.toFunctor ⋙ linRelPROPToFGFree R =
      spanMatToLinSpanFGFree R ⋙ linSpanFGFreeToLinRelFGFree R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} f => ?_)
  let f' : SpanMatHom R X.val Y.val := f
  have h : spanMatImage f' =
      LinRelFGFree.toSubmodule ((linSpanFGFreeToLinRelFGFree R).map (spanMatToFGFreeHom f')) :=
    spanMatImage_eq_fgFree R f'
  change spanMatImage f' =
    modRelComp (modRelId R (Fin X.val → R))
      (modRelComp
        (LinRelFGFree.toSubmodule
          ((linSpanFGFreeToLinRelFGFree R).map (spanMatToFGFreeHom f')))
        (modRelId R (Fin Y.val → R)))
  rw [← h, modRelComp_id_left]
  exact (modRelComp_id_right _).symm

end StrictFunctor

end StrictPROPImage

/-! ### 4. PID Bone Decomposition & Kernel Characterization of `spanMatToLinRel` -/

namespace SpanMatPROP

section BoneKernel

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- The `r`-th tensor power of the bone scalar `SpanMatPROP.bone R` in `(SpanMatPROP R).Hom 0 0`.
-/
noncomputable def bonePow (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    ℕ → (SpanMatPROP R).Hom 0 0
  | 0 => (SpanMatPROP R).id 0
  | r + 1 => (SpanMatPROP R).tensor (bonePow R r) (bone R)

@[simp]
theorem bonePow_zero (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    bonePow R 0 = (SpanMatPROP R).id 0 :=
  rfl

/-- `bonePow R r` is represented by the `r`-dimensional zero-legged matrix span `⟦⟨r, 0, 0⟩⟧`. -/
theorem bonePow_eq_ofSpan (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : ℕ) :
    bonePow R r =
      ofSpan ⟨r, (0 : Matrix (Fin 0) (Fin r) R), (0 : Matrix (Fin 0) (Fin r) R)⟩ := by
  induction r with
  | zero =>
    have h0 : (1 : Matrix (Fin 0) (Fin 0) R) = 0 := Matrix.ext fun i => i.elim0
    change spanMatOfSpan ⟨0, 1, 1⟩ = spanMatOfSpan ⟨0, 0, 0⟩
    rw [h0]
  | succ r ih =>
    change (SpanMatPROP R).tensor (bonePow R r) (bone R) = _
    rw [ih]
    change spanMatOfSpan ⟨r + 1,
        addTensor (0 : Matrix (Fin 0) (Fin r) R) (0 : Matrix (Fin 0) (Fin 1) R),
        addTensor (0 : Matrix (Fin 0) (Fin r) R) (0 : Matrix (Fin 0) (Fin 1) R)⟩ =
      spanMatOfSpan ⟨r + 1, 0, 0⟩
    have h0 : addTensor (0 : Matrix (Fin 0) (Fin r) R) (0 : Matrix (Fin 0) (Fin 1) R) = 0 :=
      Matrix.ext fun i => i.elim0
    rw [h0]

@[simp]
theorem bonePow_one (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] :
    bonePow R 1 = bone R :=
  bonePow_eq_ofSpan R 1

theorem bonePow_add (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r₁ r₂ : ℕ) :
    (SpanMatPROP R).tensor (bonePow R r₁) (bonePow R r₂) = bonePow R (r₁ + r₂) := by
  rw [bonePow_eq_ofSpan, bonePow_eq_ofSpan, bonePow_eq_ofSpan]
  change spanMatOfSpan ⟨r₁ + r₂,
      addTensor (0 : Matrix (Fin 0) (Fin r₁) R) (0 : Matrix (Fin 0) (Fin r₂) R),
      addTensor (0 : Matrix (Fin 0) (Fin r₁) R) (0 : Matrix (Fin 0) (Fin r₂) R)⟩ =
    spanMatOfSpan ⟨r₁ + r₂, 0, 0⟩
  have h0 : addTensor (0 : Matrix (Fin 0) (Fin r₁) R) (0 : Matrix (Fin 0) (Fin r₂) R) = 0 :=
    Matrix.ext fun i => i.elim0
  rw [h0]

@[simp]
theorem spanMatToLinRel_bonePow (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r : ℕ) :
    (spanMatToLinRel R).map (bonePow R r) = (LinRelPROP R).id 0 := by
  induction r with
  | zero => exact (spanMatToLinRel R).map_id 0
  | succ r ih =>
    change (spanMatToLinRel R).map ((SpanMatPROP R).tensor (bonePow R r) (bone R)) = _
    rw [(spanMatToLinRel R).map_tensor, ih, spanMatToLinRel_bone]
    exact (LinRelPROP R).tensor_id 0 0

/-- Tensor a span `s : (SpanMatPROP R).Hom m n` with `bonePow R r` on the right, cast back to
`m ⟶ n`. -/
noncomputable def tensorBonePow {m n : ℕ} (s : (SpanMatPROP R).Hom m n) (r : ℕ) :
    (SpanMatPROP R).Hom m n :=
  homCast (Nat.add_zero m) (Nat.add_zero n) ((SpanMatPROP R).tensor s (bonePow R r))

@[simp]
theorem tensorBonePow_zero {m n : ℕ} (s : (SpanMatPROP R).Hom m n) :
    tensorBonePow s 0 = s :=
  (SpanMatPROP R).tensor_zero_right s

theorem tensorBonePow_add {m n : ℕ} (s : (SpanMatPROP R).Hom m n) (r₁ r₂ : ℕ) :
    tensorBonePow (tensorBonePow s r₁) r₂ = tensorBonePow s (r₁ + r₂) := by
  unfold tensorBonePow
  rw [homCast_tensor_left, homCast_trans]
  have hassoc := (SpanMatPROP R).tensor_assoc s (bonePow R r₁) (bonePow R r₂)
  rw [bonePow_add] at hassoc
  simpa using hassoc

@[simp]
theorem spanMatToLinRel_tensorBonePow {m n : ℕ} (s : (SpanMatPROP R).Hom m n) (r : ℕ) :
    (spanMatToLinRel R).map (tensorBonePow s r) = (spanMatToLinRel R).map s := by
  unfold tensorBonePow
  rw [(spanMatToLinRel R).toPROPFunctor.map_homCast, (spanMatToLinRel R).map_tensor,
    spanMatToLinRel_bonePow]
  exact (LinRelPROP R).tensor_zero_right ((spanMatToLinRel R).map s)

omit [IsDomain R] [IsPrincipalIdealRing R] in
private theorem padZero_mulVec {m k r : ℕ} (A : Matrix (Fin m) (Fin k) R)
    (v : Fin (k + r) → R) :
    homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_zero m)
        (addTensor A (0 : Matrix (Fin 0) (Fin r) R)) *ᵥ v =
      A *ᵥ fun i => v (Fin.castAdd r i) := by
  funext i
  have hv : v = Fin.append (fun j => v (Fin.castAdd r j)) (fun j => v (Fin.natAdd k j)) :=
    ((matAddTensorEquiv R k r).apply_symm_apply v).symm
  conv_lhs => rw [hv]
  have hcast : ∀ (M : Matrix (Fin (m + 0)) (Fin (k + r)) R) (w : Fin (k + r) → R) (j : Fin m),
      (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_zero m) M *ᵥ w) j =
        (M *ᵥ w) (Fin.cast (Nat.add_zero m).symm j) := by
    intro M w j
    rfl
  rw [hcast, addTensor_mulVec_append]
  have hfin : Fin.cast (Nat.add_zero m).symm i = Fin.castAdd 0 i := Fin.ext (by simp)
  rw [hfin, Fin.append_left]

/-- **PID Bone Decomposition**: every matrix span `s : (SpanMatPROP R).Hom m n` over a PID `R`
factors as a jointly injective matrix span `(k, A₀, B₀)` tensored with `bonePow R r`. -/
theorem exists_jointlyInjective_tensor_bone {m n : ℕ} (s : (SpanMatPROP R).Hom m n) :
    ∃ (k r : ℕ) (A₀ : Matrix (Fin m) (Fin k) R) (B₀ : Matrix (Fin n) (Fin k) R),
      Function.Injective (fun z : Fin k → R => (A₀ *ᵥ z, B₀ *ᵥ z)) ∧
      s = tensorBonePow (ofSpan ⟨k, A₀, B₀⟩) r := by
  refine Quotient.inductionOn s fun ⟨apex, A, B⟩ => ?_
  let X : FGFreeMod.{u} R := FGFreeMod.of R (Fin apex → R)
  let Y : FGFreeMod.{u} R := FGFreeMod.of R ((Fin m → R) × (Fin n → R))
  let f : X ⟶ Y := FGFreeMod.ofHom (A.mulVecLin.prod B.mulVecLin)
  let imgObj : FGFreeMod.{u} R := FGFreeMod.range f
  let kerObj : FGFreeMod.{u} R := FGFreeMod.ker f
  let k : ℕ := imgObj.finRank
  let r : ℕ := kerObj.finRank
  let eImg : (Fin k → R) ≃ₗ[R] LinearMap.range f.hom := (FGFreeMod.finBasis imgObj).equivFun.symm
  let eKer : (Fin r → R) ≃ₗ[R] LinearMap.ker f.hom := (FGFreeMod.finBasis kerObj).equivFun.symm
  let A₀ : Matrix (Fin m) (Fin k) R :=
    LinearMap.toMatrix'
      ((LinearMap.fst R (Fin m → R) (Fin n → R)).comp
        ((LinearMap.range f.hom).subtype.comp eImg.toLinearMap))
  let B₀ : Matrix (Fin n) (Fin k) R :=
    LinearMap.toMatrix'
      ((LinearMap.snd R (Fin m → R) (Fin n → R)).comp
        ((LinearMap.range f.hom).subtype.comp eImg.toLinearMap))
  have hA₀ : ∀ w : Fin k → R, A₀ *ᵥ w = (eImg w).1.1 := fun w => by
    rw [← Matrix.toLin'_apply]
    exact congrArg (fun g => g w)
      (Matrix.toLin'_toMatrix'
        ((LinearMap.fst R (Fin m → R) (Fin n → R)).comp
          ((LinearMap.range f.hom).subtype.comp eImg.toLinearMap)))
  have hB₀ : ∀ w : Fin k → R, B₀ *ᵥ w = (eImg w).1.2 := fun w => by
    rw [← Matrix.toLin'_apply]
    exact congrArg (fun g => g w)
      (Matrix.toLin'_toMatrix'
        ((LinearMap.snd R (Fin m → R) (Fin n → R)).comp
          ((LinearMap.range f.hom).subtype.comp eImg.toLinearMap)))
  refine ⟨k, r, A₀, B₀, ?_, ?_⟩
  · intro w₁ w₂ h
    have h1 : (eImg w₁).1 = (eImg w₂).1 :=
      Prod.ext ((hA₀ w₁).symm.trans ((congrArg Prod.fst h).trans (hA₀ w₂)))
        ((hB₀ w₁).symm.trans ((congrArg Prod.snd h).trans (hB₀ w₂)))
    exact eImg.injective (Subtype.ext h1)
  · unfold tensorBonePow
    rw [bonePow_eq_ofSpan]
    change spanMatOfSpan ⟨apex, A, B⟩ =
      homCast (Hom := SpanMatHom R) (Nat.add_zero m) (Nat.add_zero n)
        (spanMatOfSpan ⟨k + r,
          addTensor A₀ (0 : Matrix (Fin 0) (Fin r) R),
          addTensor B₀ (0 : Matrix (Fin 0) (Fin r) R)⟩)
    rw [homCast_spanMatOfSpan]
    refine spanMat_sound ?_
    let eSplit : (Fin apex → R) ≃ₗ[R] LinearMap.ker f.hom × LinearMap.range f.hom :=
      FGFreeMod.imageSplit f
    let e : (Fin apex → R) ≃ₗ[R] (Fin (k + r) → R) :=
      eSplit.trans
        ((LinearEquiv.prodComm R (LinearMap.ker f.hom) (LinearMap.range f.hom)).trans
          ((LinearEquiv.prodCongr eImg.symm eKer.symm).trans (matAddTensorEquiv R k r)))
    refine ⟨e, ?_, ?_⟩
    · apply LinearMap.ext; intro z
      change (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_zero m)
          (addTensor A₀ (0 : Matrix (Fin 0) (Fin r) R)) *ᵥ e z) = A *ᵥ z
      rw [padZero_mulVec]
      have hcast : (fun i => e z (Fin.castAdd r i)) = eImg.symm (eSplit z).2 := by
        funext i
        exact matAddTensorEquiv_apply_castAdd R (eImg.symm (eSplit z).2) (eKer.symm (eSplit z).1) i
      rw [hcast, hA₀, eImg.apply_symm_apply]
      have hf : f.hom z = (eSplit z).2.1 := by
        have hz : z = eSplit.symm (eSplit z) := (eSplit.symm_apply_apply z).symm
        conv_lhs => rw [hz]
        exact FGFreeMod.apply_imageSplit_symm f (eSplit z).1 (eSplit z).2
      exact (congrArg Prod.fst hf).symm
    · apply LinearMap.ext; intro z
      change (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_zero n)
          (addTensor B₀ (0 : Matrix (Fin 0) (Fin r) R)) *ᵥ e z) = B *ᵥ z
      rw [padZero_mulVec]
      have hcast : (fun i => e z (Fin.castAdd r i)) = eImg.symm (eSplit z).2 := by
        funext i
        exact matAddTensorEquiv_apply_castAdd R (eImg.symm (eSplit z).2) (eKer.symm (eSplit z).1) i
      rw [hcast, hB₀, eImg.apply_symm_apply]
      have hf : f.hom z = (eSplit z).2.1 := by
        have hz : z = eSplit.symm (eSplit z) := (eSplit.symm_apply_apply z).symm
        conv_lhs => rw [hz]
        exact FGFreeMod.apply_imageSplit_symm f (eSplit z).1 (eSplit z).2
      exact (congrArg Prod.snd hf).symm

/-- **Uniqueness of jointly injective spans**: two jointly injective matrix spans with the same
linear relation image in `LinRelPROP R` are equal in `SpanMatPROP R`. -/
theorem jointlyInjective_eq_of_image_eq {m n k₁ k₂ : ℕ}
    (A₁ : Matrix (Fin m) (Fin k₁) R) (B₁ : Matrix (Fin n) (Fin k₁) R)
    (A₂ : Matrix (Fin m) (Fin k₂) R) (B₂ : Matrix (Fin n) (Fin k₂) R)
    (h₁ : Function.Injective (fun z : Fin k₁ → R => (A₁ *ᵥ z, B₁ *ᵥ z)))
    (h₂ : Function.Injective (fun z : Fin k₂ → R => (A₂ *ᵥ z, B₂ *ᵥ z)))
    (himg : (spanMatToLinRel R).map (ofSpan ⟨k₁, A₁, B₁⟩) =
      (spanMatToLinRel R).map (ofSpan ⟨k₂, A₂, B₂⟩)) :
    ofSpan ⟨k₁, A₁, B₁⟩ = ofSpan ⟨k₂, A₂, B₂⟩ := by
  let φ₁ : (Fin k₁ → R) →ₗ[R] (Fin m → R) × (Fin n → R) := A₁.mulVecLin.prod B₁.mulVecLin
  let φ₂ : (Fin k₂ → R) →ₗ[R] (Fin m → R) × (Fin n → R) := A₂.mulVecLin.prod B₂.mulVecLin
  have hrng : LinearMap.range φ₁ = LinearMap.range φ₂ := himg
  let e₁ : (Fin k₁ → R) ≃ₗ[R] LinearMap.range φ₁ := LinearEquiv.ofInjective φ₁ h₁
  let e₂ : (Fin k₂ → R) ≃ₗ[R] LinearMap.range φ₂ := LinearEquiv.ofInjective φ₂ h₂
  let e : (Fin k₁ → R) ≃ₗ[R] (Fin k₂ → R) :=
    e₁.trans ((LinearEquiv.ofEq (LinearMap.range φ₁) (LinearMap.range φ₂) hrng).trans e₂.symm)
  have hφ : ∀ z : Fin k₁ → R, φ₂ (e z) = φ₁ z := fun z => by
    have h2 : (e₂ (e z)).1 = φ₂ (e z) := rfl
    have h1 : (e₂ (e z)).1 = (e₁ z).1 := by
      simp [e]
    exact h2.symm.trans h1
  refine spanMat_sound ⟨e, ?_, ?_⟩
  · apply LinearMap.ext; intro z
    exact congrArg Prod.fst (hφ z)
  · apply LinearMap.ext; intro z
    exact congrArg Prod.snd (hφ z)

/-- **Main Kernel Characterization of `spanMatToLinRel`**: two spans `s₁, s₂` in `SpanMatPROP R`
over a PID `R` have the same linear relation image in `LinRelPROP R` if and only if they become
equal in `SpanMatPROP R` after tensoring with powers of the bone scalar `SpanMatPROP.bone R`. -/
theorem spanMatToLinRel_eq_iff_bone {m n : ℕ} (s₁ s₂ : (SpanMatPROP R).Hom m n) :
    (spanMatToLinRel R).map s₁ = (spanMatToLinRel R).map s₂ ↔
      ∃ r₁ r₂ : ℕ, tensorBonePow s₁ r₁ = tensorBonePow s₂ r₂ := by
  constructor
  · intro himg
    obtain ⟨k₁, r₁, A₁, B₁, hinj₁, hs₁⟩ := exists_jointlyInjective_tensor_bone s₁
    obtain ⟨k₂, r₂, A₂, B₂, hinj₂, hs₂⟩ := exists_jointlyInjective_tensor_bone s₂
    have himg₀ : (spanMatToLinRel R).map (ofSpan ⟨k₁, A₁, B₁⟩) =
        (spanMatToLinRel R).map (ofSpan ⟨k₂, A₂, B₂⟩) := by
      rw [← spanMatToLinRel_tensorBonePow (ofSpan ⟨k₁, A₁, B₁⟩) r₁,
        ← spanMatToLinRel_tensorBonePow (ofSpan ⟨k₂, A₂, B₂⟩) r₂, ← hs₁, ← hs₂, himg]
    have h₀ : ofSpan ⟨k₁, A₁, B₁⟩ = ofSpan ⟨k₂, A₂, B₂⟩ :=
      jointlyInjective_eq_of_image_eq A₁ B₁ A₂ B₂ hinj₁ hinj₂ himg₀
    refine ⟨r₂, r₁, ?_⟩
    rw [hs₁, hs₂, tensorBonePow_add, tensorBonePow_add, h₀, Nat.add_comm]
  · rintro ⟨r₁, r₂, h⟩
    have hmap := congrArg (spanMatToLinRel R).map h
    simpa only [spanMatToLinRel_tensorBonePow] using hmap

/-- In `SpanMatPROP R`, the white Frobenius separability composite
`cograph (addMul R) ≫ graph (addMul R)` equals `id 1 ⊗ bone`: quotienting `SpanMatPROP R` by
`bone = id 0` is equivalent to imposing white Frobenius separability `W_δ ≫ W_μ = id 1`. -/
theorem white_special_eq_id_tensor_bone (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] :
    (SpanMatPROP R).comp ((cograph R).map (addMul R)) ((graph R).map (addMul R)) =
      tensorBonePow ((SpanMatPROP R).id 1) 1 := by
  rw [← ofSpan_eq_comp]
  unfold tensorBonePow
  rw [bonePow_eq_ofSpan]
  change spanMatOfSpan ⟨2, addMul R, addMul R⟩ =
    homCast (Hom := SpanMatHom R) (Nat.add_zero 1) (Nat.add_zero 1)
      (spanMatOfSpan ⟨1 + 1,
        addTensor (1 : Matrix (Fin 1) (Fin 1) R) (0 : Matrix (Fin 0) (Fin 1) R),
        addTensor (1 : Matrix (Fin 1) (Fin 1) R) (0 : Matrix (Fin 0) (Fin 1) R)⟩)
  rw [homCast_spanMatOfSpan]
  let e : (Fin 2 → R) ≃ₗ[R] (Fin (1 + 1) → R) :=
    { toFun := fun v => ![v 0 + v 1, v 1]
      invFun := fun w => ![w 0 - w 1, w 1]
      map_add' := fun u v => by
        funext i; fin_cases i <;> simp [add_add_add_comm]
      map_smul' := fun c v => by
        funext i; fin_cases i
        · simp [mul_add]
        · simp
      left_inv := fun v => by
        funext i; fin_cases i <;> simp
      right_inv := fun w => by
        funext i; fin_cases i <;> simp }
  let M : Matrix (Fin 1) (Fin (1 + 1)) R :=
    homCast (Hom := fun a b => Matrix (Fin b) (Fin a) R) rfl (Nat.add_zero 1)
      (addTensor (1 : Matrix (Fin 1) (Fin 1) R) (0 : Matrix (Fin 0) (Fin 1) R))
  have hleg : (Matrix.toLin' M).comp e.toLinearMap = Matrix.toLin' (addMul R) := by
    apply LinearMap.ext; intro v
    change M *ᵥ e v = addMul R *ᵥ v
    dsimp only [M]
    rw [padZero_mulVec, Matrix.one_mulVec]
    funext i; fin_cases i
    simp [e, addMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact spanMat_sound ⟨e, hleg, hleg⟩

end BoneKernel

end SpanMatPROP

end CoherenceTheorems
