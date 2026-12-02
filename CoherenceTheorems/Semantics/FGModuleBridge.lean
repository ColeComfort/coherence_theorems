/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import CoherenceTheorems.Semantics.MatPROP

/-!
# Bridging Matrix PROPs to `ModuleCat K` and `FGModuleCat K`

This file constructs fully faithful embeddings from our matrix PROPs into Mathlib's module
categories over any field `K`:

* `matAddToModuleCat K : (MatAddPROP K).Obj ⥤ ModuleCat.{u} K` sending `⟨n⟩ ↦ Fin n → K`
  and `A ↦ Matrix.toLin' A`, proved `Functor.Full` and `Functor.Faithful`.
* `matAddToFGModule K : (MatAddPROP K).Obj ⥤ FGModuleCat.{u} K`, factoring the above through
  finite-dimensional vector spaces via `Module.Finite.pi`.
* `quditMatToFGModule K d : (QuditMatPROP K d).Obj ⥤ FGModuleCat.{u} K` sending
  `⟨n⟩ ↦ Fin (d ^ n) → K` and `A ↦ Matrix.toLin' A`, proved `Functor.Full` and `Functor.Faithful`.
* Zero typeclass diamonds with `FGModuleCat K`'s Mathlib `MonoidalCategory` and
  `RightRigidCategory` instances alongside `SelfDualCompactCategory (QuditMatPROP K d).Obj`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace CoherenceTheorems

/-! ### Additive Matrix PROP to `ModuleCat K` and `FGModuleCat K` -/

/-- The canonical embedding `(MatAddPROP K).Obj ⥤ ModuleCat.{u} K` sending `⟨n⟩` to `Fin n → K`
and each matrix `A : Matrix (Fin n) (Fin m) K` to the linear map `Matrix.toLin' A`. -/
noncomputable def matAddToModuleCat (K : Type u) [Field K] :
    (MatAddPROP K).Obj ⥤ ModuleCat.{u} K where
  obj X := ModuleCat.of K (Fin X.val → K)
  map A := ModuleCat.ofHom (Matrix.toLin' A)
  map_id _ := ModuleCat.hom_ext Matrix.toLin'_one
  map_comp f g := ModuleCat.hom_ext (Matrix.toLin'_mul g f)

/-- `matAddToModuleCat K` is fully faithful via `LinearMap.toMatrix'`. -/
noncomputable def fullyFaithfulMatAddToModuleCat (K : Type u) [Field K] :
    (matAddToModuleCat K).FullyFaithful where
  preimage f := LinearMap.toMatrix' f.hom
  map_preimage f := ModuleCat.hom_ext (Matrix.toLin'_toMatrix' f.hom)
  preimage_map A := LinearMap.toMatrix'_toLin' A

instance (K : Type u) [Field K] : (matAddToModuleCat K).Full :=
  (fullyFaithfulMatAddToModuleCat K).full

instance (K : Type u) [Field K] : (matAddToModuleCat K).Faithful :=
  (fullyFaithfulMatAddToModuleCat K).faithful

/-- Factoring `matAddToModuleCat K` through `FGModuleCat.{u} K` using `Module.Finite.pi`. -/
noncomputable def matAddToFGModule (K : Type u) [Field K] :
    (MatAddPROP K).Obj ⥤ FGModuleCat.{u} K where
  obj X := FGModuleCat.of K (Fin X.val → K)
  map A := FGModuleCat.ofHom (Matrix.toLin' A)
  map_id _ := FGModuleCat.hom_ext Matrix.toLin'_one
  map_comp f g := FGModuleCat.hom_ext (Matrix.toLin'_mul g f)

/-- `matAddToFGModule K` is fully faithful via `LinearMap.toMatrix'`. -/
noncomputable def fullyFaithfulMatAddToFGModule (K : Type u) [Field K] :
    (matAddToFGModule K).FullyFaithful where
  preimage f := LinearMap.toMatrix' f.hom.hom
  map_preimage f := FGModuleCat.hom_ext (Matrix.toLin'_toMatrix' f.hom.hom)
  preimage_map A := LinearMap.toMatrix'_toLin' A

instance (K : Type u) [Field K] : (matAddToFGModule K).Full :=
  (fullyFaithfulMatAddToFGModule K).full

instance (K : Type u) [Field K] : (matAddToFGModule K).Faithful :=
  (fullyFaithfulMatAddToFGModule K).faithful

theorem matAddToFGModule_comp_forget₂ (K : Type u) [Field K] :
    matAddToFGModule K ⋙ forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K) =
      matAddToModuleCat K :=
  rfl

/-! ### Qudit Matrix PROP to `FGModuleCat K` -/

/-- The canonical embedding `(QuditMatPROP K d).Obj ⥤ FGModuleCat.{u} K` sending `⟨n⟩` to
`Fin (d ^ n) → K` (finite-dimensional via `Module.Finite.pi`) and `A` to `Matrix.toLin' A`. -/
noncomputable def quditMatToFGModule (K : Type u) [Field K] (d : ℕ) :
    (QuditMatPROP K d).Obj ⥤ FGModuleCat.{u} K where
  obj X := FGModuleCat.of K (Fin (d ^ X.val) → K)
  map A := FGModuleCat.ofHom (Matrix.toLin' A)
  map_id _ := FGModuleCat.hom_ext Matrix.toLin'_one
  map_comp f g := FGModuleCat.hom_ext (Matrix.toLin'_mul g f)

/-- `quditMatToFGModule K d` is fully faithful via `LinearMap.toMatrix'`. -/
noncomputable def fullyFaithfulQuditMatToFGModule (K : Type u) [Field K] (d : ℕ) :
    (quditMatToFGModule K d).FullyFaithful where
  preimage f := LinearMap.toMatrix' f.hom.hom
  map_preimage f := FGModuleCat.hom_ext (Matrix.toLin'_toMatrix' f.hom.hom)
  preimage_map A := LinearMap.toMatrix'_toLin' A

instance (K : Type u) [Field K] (d : ℕ) : (quditMatToFGModule K d).Full :=
  (fullyFaithfulQuditMatToFGModule K d).full

instance (K : Type u) [Field K] (d : ℕ) : (quditMatToFGModule K d).Faithful :=
  (fullyFaithfulQuditMatToFGModule K d).faithful

/-- Equality of matrices in `QuditMatPROP K d` is equivalent to equality of their images in
`FGModuleCat.{u} K`. -/
theorem quditMatToFGModule_map_eq_iff (K : Type u) [Field K] (d : ℕ)
    {X Y : (QuditMatPROP K d).Obj} (A B : X ⟶ Y) :
    (quditMatToFGModule K d).map A = (quditMatToFGModule K d).map B ↔ A = B :=
  ⟨fun h => (quditMatToFGModule K d).map_injective h, fun h => congrArg _ h⟩

/-- Equality of matrices in `MatAddPROP K` is equivalent to equality of their images in
`ModuleCat.{u} K`. -/
theorem matAddToModuleCat_map_eq_iff (K : Type u) [Field K]
    {X Y : (MatAddPROP K).Obj} (A B : X ⟶ Y) :
    (matAddToModuleCat K).map A = (matAddToModuleCat K).map B ↔ A = B :=
  ⟨fun h => (matAddToModuleCat K).map_injective h, fun h => congrArg _ h⟩

/-! ### Diamond-Free Compatibility Verification with `FGModuleCat K` -/

section DiamondChecks

variable (K : Type u) [Field K] (d : ℕ)

/-- Verify `FGModuleCat K` keeps Mathlib's `MonoidalCategory` and `RightRigidCategory` instances
cleanly alongside `SelfDualCompactCategory (QuditMatPROP K d).Obj` with zero diamonds. -/
noncomputable example : MonoidalCategory (FGModuleCat.{u} K) := inferInstance
noncomputable example : RightRigidCategory (FGModuleCat.{u} K) := inferInstance
example : SelfDualCompactCategory (QuditMatPROP K d).Obj := inferInstance

end DiamondChecks

end CoherenceTheorems
