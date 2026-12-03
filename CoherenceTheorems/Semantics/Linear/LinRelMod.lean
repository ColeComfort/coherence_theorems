/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.Prod
public import CoherenceTheorems.CategoryTheory.Dagger
public import CoherenceTheorems.CategoryTheory.SelfDual
public import CoherenceTheorems.Semantics.Linear.FreeMod
public import CoherenceTheorems.Semantics.Linear.LinRel

/-!
# Non-Strict Linear Relations (`LinRelMod R` and `LinRelFGFree R`)

This file builds the modular, **non-strict** linear relations semantics directly on top of
Mathlib's `ModuleCat.{u} R` and `FGFreeMod.{u} R`, and establishes the symmetric monoidal dagger
equivalence with the strict PROP `LinRelPROP R` / `LinRelDaggerPROP R`:

1. **General linear relations `LinRelMod.{u} R`** over any commutative ring `R`:
   - Objects wrap `ModuleCat.{u} R` (`structure LinRelMod`), avoiding any typeclass diamond with
     Mathlib's tensor product `⊗ₜ` on `ModuleCat.{u} R`.
   - Morphisms `X ⟶ Y` are submodules `Submodule R (X × Y)` under relational composition,
     direct-sum symmetric monoidal structure (`X × Y`, unit `PUnit`), relational converse dagger,
     and **self-dual dagger compact closed** structure (`cup X := {((), (x, x))}`,
     `cap X := {((x, x), ())}` — valid for every `R`-module `X`, even infinite-dimensional).
   - Faithful graph functor `LinRelMod.graphFunctor R : ModuleCat.{u} R ⥤ LinRelMod.{u} R` and
     faithful contravariant cograph functor
     `LinRelMod.cographFunctor R : (ModuleCat.{u} R)ᵒᵖ ⥤ LinRelMod.{u} R`.
2. **Finite-rank free linear relations `LinRelFGFree.{u} R`** over any commutative ring `R`:
   - Objects wrap `FGFreeMod.{u} R`, inheriting full `MonoidalCategory`, `SymmetricCategory`,
     `DaggerCategory`, `DaggerMonoidalCategory`, `DaggerBraidedCategory`,
     `SelfDualCompactCategory`, and `SelfDualDaggerCompactCategory` structures.
   - Full, faithful, monoidal, braided, dagger, cup/cap-preserving embedding
     `LinRelFGFree.toLinRelMod R : LinRelFGFree.{u} R ⥤ LinRelMod.{u} R`.
   - Faithful monoidal braided graph functor `LinRelFGFree.graphFunctor R` and faithful cograph
     functor `LinRelFGFree.cographFunctor R`.
   - Over a PID (`[IsDomain R] [IsPrincipalIdealRing R]`), every morphism `S : X ⟶ Y` in
     `LinRelFGFree.{u} R` is finitely generated and free (`LinRelFGFree.hom_finite`,
     `LinRelFGFree.hom_free`, and the packaged object `LinRelFGFree.homObject S : FGFreeMod.{u} R`).
3. **Symmetric monoidal dagger equivalence `(LinRelPROP R).Obj ≌ LinRelFGFree.{u} R`** over any
   commutative ring `R`:
   - `linRelPROPToFGFree R : (LinRelPROP R).Obj ⥤ LinRelFGFree.{u} R` sending `⟨n⟩ ↦ (Fin n → R)`
     and `S ↦ S`, proved `Full`, `Faithful`, `EssSurj`, `IsDaggerFunctor`, `Monoidal`, `Braided`,
     and cup/cap-preserving.
   - `linRelPROPDaggerEquivFGFree R : DaggerEquivalence (LinRelDaggerPROP R).toPROP.Obj
     (LinRelFGFree.{u} R)` and `linRelPROPEquivFGFree R : (LinRelPROP R).Obj ≌ LinRelFGFree.{u} R`.
   - Completeness transfer corollary `linRelPROPToFGFree_map_eq_iff`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

open SelfDualCompactCategory

/-! ### 0. Polymorphic Submodule Operations for Linear Relations -/

section ModRelOps

variable {R : Type u} [CommRing R]

/-- Identity linear relation on an `R`-module `X`: the diagonal submodule `{(x, x)}`. -/
def modRelId (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] :
    Submodule R (X × X) where
  carrier := {p | p.2 = p.1}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h₁ h₂
    change y₁ = x₁ at h₁
    change y₂ = x₂ at h₂
    change y₁ + y₂ = x₁ + x₂
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨x, y⟩ h
    change y = x at h
    change c • y = c • x
    rw [h]

@[simp]
theorem mem_modRelId {X : Type u} [AddCommGroup X] [Module R X] {x y : X} :
    (x, y) ∈ modRelId R X ↔ y = x :=
  Iff.rfl

/-- Relational composition of submodules `S₁ ≤ X × Y` and `S₂ ≤ Y × Z`. -/
def modRelComp {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    (S₁ : Submodule R (X × Y)) (S₂ : Submodule R (Y × Z)) :
    Submodule R (X × Z) where
  carrier := {p | ∃ y : Y, (p.1, y) ∈ S₁ ∧ (y, p.2) ∈ S₂}
  zero_mem' := ⟨0, S₁.zero_mem, S₂.zero_mem⟩
  add_mem' := by
    rintro ⟨x₁, z₁⟩ ⟨x₂, z₂⟩ ⟨y₁, h₁, h₁'⟩ ⟨y₂, h₂, h₂'⟩
    exact ⟨y₁ + y₂, S₁.add_mem h₁ h₂, S₂.add_mem h₁' h₂'⟩
  smul_mem' := by
    rintro c ⟨x, z⟩ ⟨y, h₁, h₂⟩
    exact ⟨c • y, S₁.smul_mem c h₁, S₂.smul_mem c h₂⟩

@[simp]
theorem mem_modRelComp {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]
    {S₁ : Submodule R (X × Y)} {S₂ : Submodule R (Y × Z)} {x : X} {z : Z} :
    (x, z) ∈ modRelComp S₁ S₂ ↔ ∃ y : Y, (x, y) ∈ S₁ ∧ (y, z) ∈ S₂ :=
  Iff.rfl

/-- Direct-sum tensor product of linear relations `S₁ ≤ X₁ × Y₁` and `S₂ ≤ X₂ × Y₂`. -/
def modRelTensor {X₁ Y₁ X₂ Y₂ : Type u} [AddCommGroup X₁] [Module R X₁]
    [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₂] [Module R Y₂]
    (S₁ : Submodule R (X₁ × Y₁)) (S₂ : Submodule R (X₂ × Y₂)) :
    Submodule R ((X₁ × X₂) × (Y₁ × Y₂)) where
  carrier := {p | (p.1.1, p.2.1) ∈ S₁ ∧ (p.1.2, p.2.2) ∈ S₂}
  zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
  add_mem' := by
    rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨⟨x₁', x₂'⟩, ⟨y₁', y₂'⟩⟩ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    exact ⟨S₁.add_mem h₁ h₁', S₂.add_mem h₂ h₂'⟩
  smul_mem' := by
    rintro c ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ⟨h₁, h₂⟩
    exact ⟨S₁.smul_mem c h₁, S₂.smul_mem c h₂⟩

@[simp]
theorem mem_modRelTensor {X₁ Y₁ X₂ Y₂ : Type u} [AddCommGroup X₁] [Module R X₁]
    [AddCommGroup Y₁] [Module R Y₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₂] [Module R Y₂]
    {S₁ : Submodule R (X₁ × Y₁)} {S₂ : Submodule R (X₂ × Y₂)}
    {x₁ : X₁} {x₂ : X₂} {y₁ : Y₁} {y₂ : Y₂} :
    ((x₁, x₂), (y₁, y₂)) ∈ modRelTensor S₁ S₂ ↔ (x₁, y₁) ∈ S₁ ∧ (x₂, y₂) ∈ S₂ :=
  Iff.rfl

/-- Relational converse (dagger) of a linear relation `S ≤ X × Y`. -/
def modRelConverse {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (S : Submodule R (X × Y)) : Submodule R (Y × X) where
  carrier := {p | (p.2, p.1) ∈ S}
  zero_mem' := S.zero_mem
  add_mem' := fun h₁ h₂ => S.add_mem h₁ h₂
  smul_mem' := fun c _ h => S.smul_mem c h

@[simp]
theorem mem_modRelConverse {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {S : Submodule R (X × Y)} {y : Y} {x : X} :
    (y, x) ∈ modRelConverse S ↔ (x, y) ∈ S :=
  Iff.rfl

/-- Linear graph `{(x, f x)}` of an `R`-linear map `f : X →ₗ[R] Y`. -/
def modRelGraph {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) : Submodule R (X × Y) where
  carrier := {p | p.2 = f p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h₁ h₂
    change y₁ = f x₁ at h₁
    change y₂ = f x₂ at h₂
    change y₁ + y₂ = f (x₁ + x₂)
    rw [map_add, h₁, h₂]
  smul_mem' := by
    rintro c ⟨x, y⟩ h
    change y = f x at h
    change c • y = f (c • x)
    rw [map_smul, h]

@[simp]
theorem mem_modRelGraph {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    {f : X →ₗ[R] Y} {x : X} {y : Y} :
    (x, y) ∈ modRelGraph f ↔ y = f x :=
  Iff.rfl

/-- Relational cograph `{(f x, x)} = (modRelGraph f)†` of an `R`-linear map `f : X →ₗ[R] Y`. -/
def modRelCograph {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (f : X →ₗ[R] Y) : Submodule R (Y × X) :=
  modRelConverse (modRelGraph f)

@[simp]
theorem mem_modRelCograph {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] {f : X →ₗ[R] Y} {y : Y} {x : X} :
    (y, x) ∈ modRelCograph f ↔ y = f x :=
  Iff.rfl

/-- Diagonal cup `{((), (x, x))} ≤ PUnit × (X × X)` on any `R`-module `X`. -/
def modRelCup (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] :
    Submodule R (PUnit.{u + 1} × (X × X)) where
  carrier := {p | p.2.1 = p.2.2}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨_, x₁, x₂⟩ ⟨_, y₁, y₂⟩ h₁ h₂
    change x₁ = x₂ at h₁
    change y₁ = y₂ at h₂
    change x₁ + y₁ = x₂ + y₂
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨_, x₁, x₂⟩ h
    change x₁ = x₂ at h
    change c • x₁ = c • x₂
    rw [h]

@[simp]
theorem mem_modRelCup {X : Type u} [AddCommGroup X] [Module R X]
    {u : PUnit.{u + 1}} {x₁ x₂ : X} :
    (u, (x₁, x₂)) ∈ modRelCup R X ↔ x₁ = x₂ :=
  Iff.rfl

/-- Diagonal cap `{((x, x), ())} ≤ (X × X) × PUnit` on any `R`-module `X`. -/
def modRelCap (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] :
    Submodule R ((X × X) × PUnit.{u + 1}) where
  carrier := {p | p.1.1 = p.1.2}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨⟨x₁, x₂⟩, _⟩ ⟨⟨y₁, y₂⟩, _⟩ h₁ h₂
    change x₁ = x₂ at h₁
    change y₁ = y₂ at h₂
    change x₁ + y₁ = x₂ + y₂
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨⟨x₁, x₂⟩, _⟩ h
    change x₁ = x₂ at h
    change c • x₁ = c • x₂
    rw [h]

@[simp]
theorem mem_modRelCap {X : Type u} [AddCommGroup X] [Module R X]
    {x₁ x₂ : X} {u : PUnit.{u + 1}} :
    ((x₁, x₂), u) ∈ modRelCap R X ↔ x₁ = x₂ :=
  Iff.rfl

/-- Left unitor linear equivalence `(PUnit × X) ≃ₗ[R] X` for any `R`-module `X`. -/
def modLeftUnitorEquiv (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] :
    (PUnit.{u + 1} × X) ≃ₗ[R] X where
  toFun p := p.2
  invFun x := (PUnit.unit, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.1; rfl
  right_inv _ := rfl

/-- Right unitor linear equivalence `(X × PUnit) ≃ₗ[R] X` for any `R`-module `X`. -/
def modRightUnitorEquiv (R : Type u) [CommRing R] (X : Type u) [AddCommGroup X] [Module R X] :
    (X × PUnit.{u + 1}) ≃ₗ[R] X where
  toFun p := p.1
  invFun x := (x, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.2; rfl
  right_inv _ := rfl

theorem modRelComp_id_left {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submodule R (X × Y)) :
    modRelComp (modRelId R X) S = S := by
  apply Submodule.ext; rintro ⟨x, y⟩; simp

theorem modRelComp_id_right {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submodule R (X × Y)) :
    modRelComp S (modRelId R Y) = S := by
  apply Submodule.ext; rintro ⟨x, y⟩; simp

theorem modRelComp_assoc {W X Y Z : Type u} [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S₁ : Submodule R (W × X)) (S₂ : Submodule R (X × Y)) (S₃ : Submodule R (Y × Z)) :
    modRelComp (modRelComp S₁ S₂) S₃ = modRelComp S₁ (modRelComp S₂ S₃) := by
  apply Submodule.ext; rintro ⟨w, z⟩
  simp only [mem_modRelComp]
  constructor
  · rintro ⟨y, ⟨x, h₁, h₂⟩, h₃⟩; exact ⟨x, h₁, y, h₂, h₃⟩
  · rintro ⟨x, h₁, y, h₂, h₃⟩; exact ⟨y, ⟨x, h₁, h₂⟩, h₃⟩

theorem modRelTensor_id {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] :
    modRelTensor (modRelId R X) (modRelId R Y) = modRelId R (X × Y) := by
  apply Submodule.ext; rintro ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  simp [Prod.ext_iff]

theorem modRelTensor_comp {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Type u}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup Z₁] [Module R Z₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup Z₂] [Module R Z₂]
    (S₁ : Submodule R (X₁ × Y₁)) (T₁ : Submodule R (Y₁ × Z₁))
    (S₂ : Submodule R (X₂ × Y₂)) (T₂ : Submodule R (Y₂ × Z₂)) :
    modRelComp (modRelTensor S₁ S₂) (modRelTensor T₁ T₂) =
      modRelTensor (modRelComp S₁ T₁) (modRelComp S₂ T₂) := by
  apply Submodule.ext; rintro ⟨⟨x₁, x₂⟩, ⟨z₁, z₂⟩⟩
  simp only [mem_modRelComp, mem_modRelTensor]
  constructor
  · rintro ⟨⟨y₁, y₂⟩, ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩
    exact ⟨⟨y₁, h₁, h₁'⟩, ⟨y₂, h₂, h₂'⟩⟩
  · rintro ⟨⟨y₁, h₁, h₁'⟩, ⟨y₂, h₂, h₂'⟩⟩
    exact ⟨(y₁, y₂), ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩

theorem modRelConverse_id {X : Type u} [AddCommGroup X] [Module R X] :
    modRelConverse (modRelId R X) = modRelId R X := by
  apply Submodule.ext; rintro ⟨x, y⟩; simp [eq_comm]

theorem modRelConverse_comp {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S₁ : Submodule R (X × Y)) (S₂ : Submodule R (Y × Z)) :
    modRelConverse (modRelComp S₁ S₂) = modRelComp (modRelConverse S₂) (modRelConverse S₁) := by
  apply Submodule.ext; rintro ⟨z, x⟩; simp [and_comm]

theorem modRelConverse_converse {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submodule R (X × Y)) :
    modRelConverse (modRelConverse S) = S := by
  apply Submodule.ext; rintro ⟨x, y⟩; rfl

theorem modRelConverse_tensor {X₁ Y₁ X₂ Y₂ : Type u}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup X₂] [Module R X₂] [AddCommGroup Y₂] [Module R Y₂]
    (S₁ : Submodule R (X₁ × Y₁)) (S₂ : Submodule R (X₂ × Y₂)) :
    modRelConverse (modRelTensor S₁ S₂) =
      modRelTensor (modRelConverse S₁) (modRelConverse S₂) := by
  apply Submodule.ext; rintro ⟨⟨y₁, y₂⟩, ⟨x₁, x₂⟩⟩; rfl

theorem modRelGraph_id {X : Type u} [AddCommGroup X] [Module R X] :
    modRelGraph (LinearMap.id : X →ₗ[R] X) = modRelId R X := by
  apply Submodule.ext; rintro ⟨x, y⟩; rfl

theorem modRelGraph_comp {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) :
    modRelGraph (g.comp f) = modRelComp (modRelGraph f) (modRelGraph g) := by
  apply Submodule.ext; rintro ⟨x, z⟩
  simp only [mem_modRelGraph, mem_modRelComp, LinearMap.comp_apply]
  constructor
  · intro h; exact ⟨f x, rfl, h⟩
  · rintro ⟨y, rfl, rfl⟩; rfl

theorem modRelGraph_prodMap {X₁ Y₁ X₂ Y₂ : Type u}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup X₂] [Module R X₂] [AddCommGroup Y₂] [Module R Y₂]
    (f : X₁ →ₗ[R] Y₁) (g : X₂ →ₗ[R] Y₂) :
    modRelGraph (LinearMap.prodMap f g) = modRelTensor (modRelGraph f) (modRelGraph g) := by
  apply Submodule.ext; rintro ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩
  simp [Prod.ext_iff]

theorem modRelGraph_injective {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] :
    Function.Injective (modRelGraph (R := R) (X := X) (Y := Y)) := by
  intro f g h
  apply LinearMap.ext; intro x
  have hmem : (x, f x) ∈ modRelGraph g := by rw [← h]; exact rfl
  exact hmem

theorem modRelConverse_graph_equiv {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (e : X ≃ₗ[R] Y) :
    modRelConverse (modRelGraph e.toLinearMap) = modRelGraph e.symm.toLinearMap := by
  apply Submodule.ext; rintro ⟨y, x⟩
  simp only [mem_modRelConverse, mem_modRelGraph, LinearEquiv.coe_coe]
  rw [eq_comm, e.eq_symm_apply]

@[simp]
theorem mem_modRelComp_graph_left {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (f : X →ₗ[R] Y) (S : Submodule R (Y × Z)) {x : X} {z : Z} :
    (x, z) ∈ modRelComp (modRelGraph f) S ↔ (f x, z) ∈ S := by
  simp

@[simp]
theorem mem_modRelComp_graph_equiv_right {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S : Submodule R (X × Y)) (e : Y ≃ₗ[R] Z) {x : X} {z : Z} :
    (x, z) ∈ modRelComp S (modRelGraph e.toLinearMap) ↔ (x, e.symm z) ∈ S := by
  simp only [mem_modRelComp, mem_modRelGraph, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, h, rfl⟩; simpa using h
  · intro h; exact ⟨e.symm z, h, (e.apply_symm_apply z).symm⟩

theorem modRel_cup_cap {X : Type u} [AddCommGroup X] [Module R X] :
    modRelComp (modRelTensor (modRelId R X) (modRelCup R X))
      (modRelComp (modRelGraph (LinearEquiv.prodAssoc R X X X).symm.toLinearMap)
        (modRelTensor (modRelCap R X) (modRelId R X))) =
      modRelComp (modRelGraph (modRightUnitorEquiv R X).toLinearMap)
        (modRelGraph (modLeftUnitorEquiv R X).symm.toLinearMap) := by
  apply Submodule.ext; rintro ⟨⟨x, u⟩, ⟨v, y⟩⟩
  cases u; cases v
  rw [mem_modRelComp, mem_modRelComp_graph_left, mem_modRelGraph]
  change (∃ p : X × (X × X),
      ((x, PUnit.unit), p) ∈ modRelTensor (modRelId R X) (modRelCup R X) ∧
      (p, (PUnit.unit, y)) ∈
        modRelComp (modRelGraph (LinearEquiv.prodAssoc R X X X).symm.toLinearMap)
          (modRelTensor (modRelCap R X) (modRelId R X))) ↔
    (PUnit.unit, y) = (PUnit.unit, x)
  simp only [mem_modRelComp_graph_left, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨⟨a, b, c⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    change a = x at h1
    change b = c at h2
    change a = b at h3
    change y = c at h4
    rw [h4, ← h2, ← h3, h1]
  · rintro rfl
    exact ⟨(y, y, y), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem modRel_cap_cup {X : Type u} [AddCommGroup X] [Module R X] :
    modRelComp (modRelTensor (modRelCup R X) (modRelId R X))
      (modRelComp (modRelGraph (LinearEquiv.prodAssoc R X X X).toLinearMap)
        (modRelTensor (modRelId R X) (modRelCap R X))) =
      modRelComp (modRelGraph (modLeftUnitorEquiv R X).toLinearMap)
        (modRelGraph (modRightUnitorEquiv R X).symm.toLinearMap) := by
  apply Submodule.ext; rintro ⟨⟨u, x⟩, ⟨y, v⟩⟩
  cases u; cases v
  rw [mem_modRelComp, mem_modRelComp_graph_left, mem_modRelGraph]
  change (∃ p : (X × X) × X,
      ((PUnit.unit, x), p) ∈ modRelTensor (modRelCup R X) (modRelId R X) ∧
      (p, (y, PUnit.unit)) ∈
        modRelComp (modRelGraph (LinearEquiv.prodAssoc R X X X).toLinearMap)
          (modRelTensor (modRelId R X) (modRelCap R X))) ↔
    (y, PUnit.unit) = (x, PUnit.unit)
  simp only [mem_modRelComp_graph_left, Prod.mk.injEq, and_true]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    change a = b at h1
    change c = x at h2
    change y = a at h3
    change b = c at h4
    rw [h3, h1, h4, h2]
  · rintro rfl
    exact ⟨((y, y), y), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem modRel_cup_symm {X : Type u} [AddCommGroup X] [Module R X] :
    modRelComp (modRelCup R X) (modRelGraph (LinearEquiv.prodComm R X X).toLinearMap) =
      modRelCup R X := by
  apply Submodule.ext; rintro ⟨u, ⟨x₁, x₂⟩⟩
  rw [mem_modRelComp_graph_equiv_right]
  change x₂ = x₁ ↔ x₁ = x₂
  exact eq_comm

theorem modRelConverse_cup {X : Type u} [AddCommGroup X] [Module R X] :
    modRelConverse (modRelCup R X) = modRelCap R X :=
  rfl

theorem modRel_associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type u}
    [AddCommGroup X₁] [Module R X₁] [AddCommGroup X₂] [Module R X₂]
    [AddCommGroup X₃] [Module R X₃] [AddCommGroup Y₁] [Module R Y₁]
    [AddCommGroup Y₂] [Module R Y₂] [AddCommGroup Y₃] [Module R Y₃]
    (S₁ : Submodule R (X₁ × Y₁)) (S₂ : Submodule R (X₂ × Y₂)) (S₃ : Submodule R (X₃ × Y₃)) :
    modRelComp (modRelTensor (modRelTensor S₁ S₂) S₃)
        (modRelGraph (LinearEquiv.prodAssoc R Y₁ Y₂ Y₃).toLinearMap) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R X₁ X₂ X₃).toLinearMap)
        (modRelTensor S₁ (modRelTensor S₂ S₃)) := by
  apply Submodule.ext; rintro ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨y₁, ⟨y₂, y₃⟩⟩⟩
  rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left]
  change ((x₁, y₁) ∈ S₁ ∧ (x₂, y₂) ∈ S₂) ∧ (x₃, y₃) ∈ S₃ ↔
    (x₁, y₁) ∈ S₁ ∧ (x₂, y₂) ∈ S₂ ∧ (x₃, y₃) ∈ S₃
  exact and_assoc

theorem modRel_leftUnitor_naturality {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submodule R (X × Y)) :
    modRelComp (modRelTensor (modRelId R PUnit.{u + 1}) S)
        (modRelGraph (modLeftUnitorEquiv R Y).toLinearMap) =
      modRelComp (modRelGraph (modLeftUnitorEquiv R X).toLinearMap) S := by
  apply Submodule.ext; rintro ⟨⟨u, x⟩, y⟩
  cases u
  rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left]
  change (PUnit.unit = PUnit.unit ∧ (x, y) ∈ S) ↔ (x, y) ∈ S
  simp

theorem modRel_rightUnitor_naturality {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (S : Submodule R (X × Y)) :
    modRelComp (modRelTensor S (modRelId R PUnit.{u + 1}))
        (modRelGraph (modRightUnitorEquiv R Y).toLinearMap) =
      modRelComp (modRelGraph (modRightUnitorEquiv R X).toLinearMap) S := by
  apply Submodule.ext; rintro ⟨⟨x, u⟩, y⟩
  cases u
  rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left]
  change ((x, y) ∈ S ∧ PUnit.unit = PUnit.unit) ↔ (x, y) ∈ S
  simp

theorem modRel_pentagon {W X Y Z : Type u} [AddCommGroup W] [Module R W]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] :
    modRelComp
        (modRelTensor (modRelGraph (LinearEquiv.prodAssoc R W X Y).toLinearMap) (modRelId R Z))
        (modRelComp (modRelGraph (LinearEquiv.prodAssoc R W (X × Y) Z).toLinearMap)
          (modRelTensor (modRelId R W)
            (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap))) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R (W × X) Y Z).toLinearMap)
        (modRelGraph (LinearEquiv.prodAssoc R W X (Y × Z)).toLinearMap) := by
  rw [← modRelGraph_id (X := Z), ← modRelGraph_id (X := W),
    ← modRelGraph_prodMap, ← modRelGraph_prodMap,
    ← modRelGraph_comp, ← modRelGraph_comp, ← modRelGraph_comp]
  exact congrArg modRelGraph (LinearMap.ext fun _ => rfl)

theorem modRel_triangle {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] :
    modRelComp (modRelGraph (LinearEquiv.prodAssoc R X PUnit.{u + 1} Y).toLinearMap)
        (modRelTensor (modRelId R X) (modRelGraph (modLeftUnitorEquiv R Y).toLinearMap)) =
      modRelTensor (modRelGraph (modRightUnitorEquiv R X).toLinearMap) (modRelId R Y) := by
  rw [← modRelGraph_id (X := X), ← modRelGraph_id (X := Y),
    ← modRelGraph_prodMap, ← modRelGraph_prodMap, ← modRelGraph_comp]
  exact congrArg modRelGraph (LinearMap.ext fun _ => rfl)

theorem modRel_braiding_naturality_right {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S : Submodule R (Y × Z)) :
    modRelComp (modRelTensor (modRelId R X) S)
        (modRelGraph (LinearEquiv.prodComm R X Z).toLinearMap) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap)
        (modRelTensor S (modRelId R X)) := by
  apply Submodule.ext; rintro ⟨⟨x, y⟩, ⟨z, x'⟩⟩
  rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left]
  change (x' = x ∧ (y, z) ∈ S) ↔ ((y, z) ∈ S ∧ x' = x)
  exact and_comm

theorem modRel_braiding_naturality_left {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]
    (S : Submodule R (X × Y)) :
    modRelComp (modRelTensor S (modRelId R Z))
        (modRelGraph (LinearEquiv.prodComm R Y Z).toLinearMap) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Z).toLinearMap)
        (modRelTensor (modRelId R Z) S) := by
  apply Submodule.ext; rintro ⟨⟨x, z⟩, ⟨z', y⟩⟩
  rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left]
  change ((x, y) ∈ S ∧ z' = z) ↔ (z' = z ∧ (x, y) ∈ S)
  exact and_comm

theorem modRel_hexagon_forward {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] :
    modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)
        (modRelComp (modRelGraph (LinearEquiv.prodComm R X (Y × Z)).toLinearMap)
          (modRelGraph (LinearEquiv.prodAssoc R Y Z X).toLinearMap)) =
      modRelComp
        (modRelTensor (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) (modRelId R Z))
        (modRelComp (modRelGraph (LinearEquiv.prodAssoc R Y X Z).toLinearMap)
          (modRelTensor (modRelId R Y)
            (modRelGraph (LinearEquiv.prodComm R X Z).toLinearMap))) := by
  rw [← modRelGraph_id (X := Z), ← modRelGraph_id (X := Y),
    ← modRelGraph_prodMap, ← modRelGraph_prodMap,
    ← modRelGraph_comp, ← modRelGraph_comp, ← modRelGraph_comp, ← modRelGraph_comp]
  exact congrArg modRelGraph (LinearMap.ext fun _ => rfl)

theorem modRel_hexagon_reverse {X Y Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z] :
    modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).symm.toLinearMap)
        (modRelComp (modRelGraph (LinearEquiv.prodComm R (X × Y) Z).toLinearMap)
          (modRelGraph (LinearEquiv.prodAssoc R Z X Y).symm.toLinearMap)) =
      modRelComp
        (modRelTensor (modRelId R X) (modRelGraph (LinearEquiv.prodComm R Y Z).toLinearMap))
        (modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Z Y).symm.toLinearMap)
          (modRelTensor (modRelGraph (LinearEquiv.prodComm R X Z).toLinearMap)
            (modRelId R Y))) := by
  rw [← modRelGraph_id (X := X), ← modRelGraph_id (X := Y),
    ← modRelGraph_prodMap, ← modRelGraph_prodMap,
    ← modRelGraph_comp, ← modRelGraph_comp, ← modRelGraph_comp, ← modRelGraph_comp]
  exact congrArg modRelGraph (LinearMap.ext fun _ => rfl)

theorem modRel_symmetry {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] :
    modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap)
        (modRelGraph (LinearEquiv.prodComm R Y X).toLinearMap) =
      modRelId R (X × Y) := by
  rw [← modRelGraph_comp, ← modRelGraph_id]
  exact congrArg modRelGraph (LinearMap.ext fun _ => rfl)

end ModRelOps

/-! ### 1. Non-Strict Linear Relations on Arbitrary Modules (`LinRelMod.{u} R`) -/

/-- The category of linear relations between arbitrary `R`-modules, packaged as a wrapper over
`ModuleCat.{u} R`. Wrapping `ModuleCat.{u} R` avoids any typeclass diamond with Mathlib's tensor
product `⊗ₜ` on `ModuleCat.{u} R`. -/
structure LinRelMod (R : Type u) [CommRing R] where
  /-- The underlying object in `ModuleCat.{u} R`. -/
  carrier : ModuleCat.{u} R

namespace LinRelMod

section Structure

variable {R : Type u} [CommRing R]

/-- Underlying type of an object of `LinRelMod.{u} R`. -/
@[reducible]
def type (M : LinRelMod.{u} R) : Type u :=
  M.carrier.carrier

instance : CoeSort (LinRelMod.{u} R) (Type u) :=
  ⟨LinRelMod.type⟩

/-- Lift an unbundled `R`-module into `LinRelMod.{u} R`. -/
abbrev of (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] :
    LinRelMod.{u} R :=
  ⟨ModuleCat.of R M⟩

@[simp]
theorem of_carrier (M : Type u) [AddCommGroup M] [Module R M] :
    (of R M).carrier = ModuleCat.of R M :=
  rfl

instance : Category.{u} (LinRelMod.{u} R) where
  Hom X Y := Submodule R (X × Y)
  id X := modRelId R X
  comp S₁ S₂ := modRelComp S₁ S₂
  id_comp S := modRelComp_id_left S
  comp_id S := modRelComp_id_right S
  assoc S₁ S₂ S₃ := modRelComp_assoc S₁ S₂ S₃

/-- View a morphism in `LinRelMod.{u} R` explicitly as a `Submodule R (X × Y)`. -/
def toSubmodule {X Y : LinRelMod.{u} R} (S : X ⟶ Y) : Submodule R (X × Y) :=
  S

/-- Lift a `Submodule R (X × Y)` to a morphism in `LinRelMod.{u} R`. -/
abbrev ofSubmodule {X Y : LinRelMod.{u} R} (S : Submodule R (X × Y)) : X ⟶ Y :=
  S

theorem toSubmodule_ofSubmodule {X Y : LinRelMod.{u} R} (S : Submodule R (X × Y)) :
    toSubmodule (ofSubmodule S) = S :=
  rfl

@[simp]
theorem toSubmodule_id (X : LinRelMod.{u} R) :
    toSubmodule (𝟙 X) = modRelId R X :=
  rfl

@[simp]
theorem toSubmodule_comp {X Y Z : LinRelMod.{u} R} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    toSubmodule (S₁ ≫ S₂) = modRelComp (toSubmodule S₁) (toSubmodule S₂) :=
  rfl

/-- Extensionality for morphisms in `LinRelMod.{u} R`. -/
theorem hom_ext {X Y : LinRelMod.{u} R} {S₁ S₂ : X ⟶ Y}
    (h : ∀ x y, (x, y) ∈ toSubmodule S₁ ↔ (x, y) ∈ toSubmodule S₂) : S₁ = S₂ :=
  Submodule.ext fun ⟨x, y⟩ => h x y

/-- Convert a `LinearEquiv` into an isomorphism in `LinRelMod.{u} R` via its graph. -/
@[simps]
def linearEquivToIso {X Y : LinRelMod.{u} R} (e : X ≃ₗ[R] Y) : X ≅ Y where
  hom := modRelGraph e.toLinearMap
  inv := modRelGraph e.symm.toLinearMap
  hom_inv_id := by
    change modRelComp (modRelGraph e.toLinearMap) (modRelGraph e.symm.toLinearMap) = modRelId R X
    rw [← modRelGraph_comp, LinearEquiv.symm_comp, modRelGraph_id]
  inv_hom_id := by
    change modRelComp (modRelGraph e.symm.toLinearMap) (modRelGraph e.toLinearMap) = modRelId R Y
    rw [← modRelGraph_comp, LinearEquiv.comp_symm, modRelGraph_id]

instance : MonoidalCategoryStruct (LinRelMod.{u} R) where
  tensorObj X Y := of R (X × Y)
  whiskerLeft X _ _ S := modRelTensor (modRelId R X) S
  whiskerRight S Z := modRelTensor S (modRelId R Z)
  tensorHom S₁ S₂ := modRelTensor S₁ S₂
  tensorUnit := of R PUnit.{u + 1}
  associator X Y Z := linearEquivToIso (LinearEquiv.prodAssoc R X Y Z)
  leftUnitor X := linearEquivToIso (modLeftUnitorEquiv R X)
  rightUnitor X := linearEquivToIso (modRightUnitorEquiv R X)

@[simp]
theorem toSubmodule_tensorHom {X₁ Y₁ X₂ Y₂ : LinRelMod.{u} R} (S₁ : X₁ ⟶ Y₁) (S₂ : X₂ ⟶ Y₂) :
    toSubmodule (S₁ ⊗ₘ S₂) = modRelTensor (toSubmodule S₁) (toSubmodule S₂) :=
  rfl

@[simp]
theorem toSubmodule_whiskerLeft (X : LinRelMod.{u} R) {Y Z : LinRelMod.{u} R} (S : Y ⟶ Z) :
    toSubmodule (X ◁ S) = modRelTensor (modRelId R X) (toSubmodule S) :=
  rfl

@[simp]
theorem toSubmodule_whiskerRight {X Y : LinRelMod.{u} R} (S : X ⟶ Y) (Z : LinRelMod.{u} R) :
    toSubmodule (S ▷ Z) = modRelTensor (toSubmodule S) (modRelId R Z) :=
  rfl

@[simp]
theorem toSubmodule_associator_hom (X Y Z : LinRelMod.{u} R) :
    toSubmodule (α_ X Y Z).hom = modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_associator_inv (X Y Z : LinRelMod.{u} R) :
    toSubmodule (α_ X Y Z).inv = modRelGraph (LinearEquiv.prodAssoc R X Y Z).symm.toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_leftUnitor_hom (X : LinRelMod.{u} R) :
    toSubmodule (λ_ X).hom = modRelGraph (modLeftUnitorEquiv R X).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_leftUnitor_inv (X : LinRelMod.{u} R) :
    toSubmodule (λ_ X).inv = modRelGraph (modLeftUnitorEquiv R X).symm.toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_rightUnitor_hom (X : LinRelMod.{u} R) :
    toSubmodule (ρ_ X).hom = modRelGraph (modRightUnitorEquiv R X).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_rightUnitor_inv (X : LinRelMod.{u} R) :
    toSubmodule (ρ_ X).inv = modRelGraph (modRightUnitorEquiv R X).symm.toLinearMap :=
  rfl

instance : MonoidalCategory (LinRelMod.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => modRelTensor_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => modRelTensor_comp _ _ _ _)
    (associator_naturality := fun S₁ S₂ S₃ => modRel_associator_naturality S₁ S₂ S₃)
    (leftUnitor_naturality := fun S => modRel_leftUnitor_naturality S)
    (rightUnitor_naturality := fun S => modRel_rightUnitor_naturality S)
    (pentagon := fun _ _ _ _ => modRel_pentagon)
    (triangle := fun _ _ => modRel_triangle)

instance : BraidedCategory (LinRelMod.{u} R) where
  braiding X Y := linearEquivToIso (LinearEquiv.prodComm R X Y)
  braiding_naturality_right _ {_ _} S := modRel_braiding_naturality_right S
  braiding_naturality_left {_ _} S _ := modRel_braiding_naturality_left S
  hexagon_forward _ _ _ := modRel_hexagon_forward
  hexagon_reverse _ _ _ := modRel_hexagon_reverse

@[simp]
theorem toSubmodule_braiding_hom (X Y : LinRelMod.{u} R) :
    toSubmodule (β_ X Y).hom = modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_braiding_inv (X Y : LinRelMod.{u} R) :
    toSubmodule (β_ X Y).inv = modRelGraph (LinearEquiv.prodComm R X Y).symm.toLinearMap :=
  rfl

instance : SymmetricCategory (LinRelMod.{u} R) where
  symmetry _ _ := modRel_symmetry

instance : DaggerCategory (LinRelMod.{u} R) where
  dagger S := modRelConverse S
  dagger_id _ := modRelConverse_id
  dagger_comp S₁ S₂ := modRelConverse_comp S₁ S₂
  dagger_dagger S := modRelConverse_converse S

@[simp]
theorem toSubmodule_dagger {X Y : LinRelMod.{u} R} (S : X ⟶ Y) :
    toSubmodule (S†) = modRelConverse (toSubmodule S) :=
  rfl

theorem linearEquivToIso_isUnitary {X Y : LinRelMod.{u} R} (e : X ≃ₗ[R] Y) :
    DaggerCategory.Iso.IsUnitary (linearEquivToIso e) :=
  modRelConverse_graph_equiv e

instance : DaggerMonoidalCategory (LinRelMod.{u} R) where
  dagger_tensorHom S₁ S₂ := modRelConverse_tensor S₁ S₂
  associator_isUnitary X Y Z := modRelConverse_graph_equiv (LinearEquiv.prodAssoc R X Y Z)
  leftUnitor_isUnitary X := modRelConverse_graph_equiv (modLeftUnitorEquiv R X)
  rightUnitor_isUnitary X := modRelConverse_graph_equiv (modRightUnitorEquiv R X)

instance : DaggerBraidedCategory (LinRelMod.{u} R) where
  braiding_isUnitary X Y := modRelConverse_graph_equiv (LinearEquiv.prodComm R X Y)

instance : SelfDualCompactCategory (LinRelMod.{u} R) where
  cup X := modRelCup R X
  cap X := modRelCap R X
  cup_cap _ := modRel_cup_cap
  cap_cup _ := modRel_cap_cup
  cup_symm _ := modRel_cup_symm

@[simp]
theorem toSubmodule_cup (X : LinRelMod.{u} R) :
    toSubmodule (cup X) = modRelCup R X :=
  rfl

@[simp]
theorem toSubmodule_cap (X : LinRelMod.{u} R) :
    toSubmodule (cap X) = modRelCap R X :=
  rfl

instance : SelfDualDaggerCompactCategory (LinRelMod.{u} R) where
  dagger_cup _ := modRelConverse_cup

end Structure

/-! #### Graph and Cograph Functors on `ModuleCat.{u} R` -/

section GraphCograph

variable (R : Type u) [CommRing R]

/-- The canonical graph functor `ModuleCat.{u} R ⥤ LinRelMod.{u} R` sending each linear map
`f : X ⟶ Y` to its linear graph `{(x, f x)}`. -/
def graphFunctor : ModuleCat.{u} R ⥤ LinRelMod.{u} R where
  obj M := ⟨M⟩
  map f := modRelGraph f.hom
  map_id _ := modRelGraph_id
  map_comp f g := modRelGraph_comp f.hom g.hom

@[simp]
theorem graphFunctor_obj (M : ModuleCat.{u} R) :
    (graphFunctor R).obj M = ⟨M⟩ :=
  rfl

@[simp]
theorem graphFunctor_map {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    toSubmodule ((graphFunctor R).map f) = modRelGraph f.hom :=
  rfl

instance : (graphFunctor R).Faithful where
  map_injective h := ModuleCat.hom_ext (modRelGraph_injective h)

/-- The canonical contravariant cograph functor `(ModuleCat.{u} R)ᵒᵖ ⥤ LinRelMod.{u} R` sending
`f : X ⟶ Y` to its relational cograph `{(f x, x)} = (graphFunctor R).map f †`. -/
def cographFunctor : (ModuleCat.{u} R)ᵒᵖ ⥤ LinRelMod.{u} R where
  obj M := ⟨M.unop⟩
  map f := modRelCograph f.unop.hom
  map_id _ := by
    change modRelConverse (modRelGraph LinearMap.id) = modRelId R _
    rw [modRelGraph_id, modRelConverse_id]
  map_comp f g := by
    change modRelConverse (modRelGraph (f.unop.hom.comp g.unop.hom)) =
      modRelComp (modRelConverse (modRelGraph f.unop.hom))
        (modRelConverse (modRelGraph g.unop.hom))
    rw [modRelGraph_comp, modRelConverse_comp]

@[simp]
theorem cographFunctor_obj (M : (ModuleCat.{u} R)ᵒᵖ) :
    (cographFunctor R).obj M = ⟨M.unop⟩ :=
  rfl

@[simp]
theorem cographFunctor_map {X Y : (ModuleCat.{u} R)ᵒᵖ} (f : X ⟶ Y) :
    toSubmodule ((cographFunctor R).map f) = modRelCograph f.unop.hom :=
  rfl

theorem cographFunctor_map_eq_dagger {X Y : (ModuleCat.{u} R)ᵒᵖ} (f : X ⟶ Y) :
    (cographFunctor R).map f = ((graphFunctor R).map f.unop)† :=
  rfl

instance : (cographFunctor R).Faithful where
  map_injective {X Y} f g h := by
    apply Quiver.Hom.unop_inj
    apply (graphFunctor R).map_injective
    have h' : ((graphFunctor R).map f.unop)† = ((graphFunctor R).map g.unop)† := h
    exact DaggerCategory.dagger_injective h'

end GraphCograph

end LinRelMod

/-! ### 2. Non-Strict Finite-Dimensional Linear Relations (`LinRelFGFree.{u} R`) -/

/-- The category of linear relations between finitely generated free `R`-modules, packaged as a
wrapper over `FGFreeMod.{u} R`. -/
structure LinRelFGFree (R : Type u) [CommRing R] where
  /-- The underlying finitely generated free `R`-module. -/
  carrier : FGFreeMod.{u} R

namespace LinRelFGFree

section Structure

variable {R : Type u} [CommRing R]

/-- Underlying type of an object of `LinRelFGFree.{u} R`. -/
@[reducible]
def type (M : LinRelFGFree.{u} R) : Type u :=
  M.carrier.carrier.carrier

instance : CoeSort (LinRelFGFree.{u} R) (Type u) :=
  ⟨LinRelFGFree.type⟩

instance (M : LinRelFGFree.{u} R) : Module.Finite R M :=
  M.carrier.finite

instance (M : LinRelFGFree.{u} R) : Module.Free R M :=
  M.carrier.free

/-- Lift an unbundled finitely generated free `R`-module into `LinRelFGFree.{u} R`. -/
abbrev of (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : LinRelFGFree.{u} R :=
  ⟨FGFreeMod.of R M⟩

@[simp]
theorem of_carrier (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    (of R M).carrier = FGFreeMod.of R M :=
  rfl

instance : Category.{u} (LinRelFGFree.{u} R) where
  Hom X Y := Submodule R (X × Y)
  id X := modRelId R X
  comp S₁ S₂ := modRelComp S₁ S₂
  id_comp S := modRelComp_id_left S
  comp_id S := modRelComp_id_right S
  assoc S₁ S₂ S₃ := modRelComp_assoc S₁ S₂ S₃

/-- View a morphism in `LinRelFGFree.{u} R` explicitly as a `Submodule R (X × Y)`. -/
def toSubmodule {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) : Submodule R (X × Y) :=
  S

/-- Lift a `Submodule R (X × Y)` to a morphism in `LinRelFGFree.{u} R`. -/
abbrev ofSubmodule {X Y : LinRelFGFree.{u} R} (S : Submodule R (X × Y)) : X ⟶ Y :=
  S

theorem toSubmodule_ofSubmodule {X Y : LinRelFGFree.{u} R} (S : Submodule R (X × Y)) :
    toSubmodule (ofSubmodule S) = S :=
  rfl

@[simp]
theorem toSubmodule_id (X : LinRelFGFree.{u} R) :
    toSubmodule (𝟙 X) = modRelId R X :=
  rfl

@[simp]
theorem toSubmodule_comp {X Y Z : LinRelFGFree.{u} R} (S₁ : X ⟶ Y) (S₂ : Y ⟶ Z) :
    toSubmodule (S₁ ≫ S₂) = modRelComp (toSubmodule S₁) (toSubmodule S₂) :=
  rfl

/-- Extensionality for morphisms in `LinRelFGFree.{u} R`. -/
theorem hom_ext {X Y : LinRelFGFree.{u} R} {S₁ S₂ : X ⟶ Y}
    (h : ∀ x y, (x, y) ∈ toSubmodule S₁ ↔ (x, y) ∈ toSubmodule S₂) : S₁ = S₂ :=
  Submodule.ext fun ⟨x, y⟩ => h x y

/-- Convert a `LinearEquiv` into an isomorphism in `LinRelFGFree.{u} R` via its graph. -/
@[simps]
def linearEquivToIso {X Y : LinRelFGFree.{u} R} (e : X ≃ₗ[R] Y) : X ≅ Y where
  hom := modRelGraph e.toLinearMap
  inv := modRelGraph e.symm.toLinearMap
  hom_inv_id := by
    change modRelComp (modRelGraph e.toLinearMap) (modRelGraph e.symm.toLinearMap) = modRelId R X
    rw [← modRelGraph_comp, LinearEquiv.symm_comp, modRelGraph_id]
  inv_hom_id := by
    change modRelComp (modRelGraph e.symm.toLinearMap) (modRelGraph e.toLinearMap) = modRelId R Y
    rw [← modRelGraph_comp, LinearEquiv.comp_symm, modRelGraph_id]

instance : MonoidalCategoryStruct (LinRelFGFree.{u} R) where
  tensorObj X Y := ⟨X.carrier ⊗ Y.carrier⟩
  whiskerLeft X _ _ S := modRelTensor (modRelId R X) S
  whiskerRight S Z := modRelTensor S (modRelId R Z)
  tensorHom S₁ S₂ := modRelTensor S₁ S₂
  tensorUnit := ⟨𝟙_ (FGFreeMod.{u} R)⟩
  associator X Y Z := linearEquivToIso (LinearEquiv.prodAssoc R X Y Z)
  leftUnitor X := linearEquivToIso (modLeftUnitorEquiv R X)
  rightUnitor X := linearEquivToIso (modRightUnitorEquiv R X)

@[simp]
theorem toSubmodule_tensorHom {X₁ Y₁ X₂ Y₂ : LinRelFGFree.{u} R} (S₁ : X₁ ⟶ Y₁) (S₂ : X₂ ⟶ Y₂) :
    toSubmodule (S₁ ⊗ₘ S₂) = modRelTensor (toSubmodule S₁) (toSubmodule S₂) :=
  rfl

@[simp]
theorem toSubmodule_whiskerLeft (X : LinRelFGFree.{u} R) {Y Z : LinRelFGFree.{u} R} (S : Y ⟶ Z) :
    toSubmodule (X ◁ S) = modRelTensor (modRelId R X) (toSubmodule S) :=
  rfl

@[simp]
theorem toSubmodule_whiskerRight {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) (Z : LinRelFGFree.{u} R) :
    toSubmodule (S ▷ Z) = modRelTensor (toSubmodule S) (modRelId R Z) :=
  rfl

@[simp]
theorem toSubmodule_associator_hom (X Y Z : LinRelFGFree.{u} R) :
    toSubmodule (α_ X Y Z).hom = modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_associator_inv (X Y Z : LinRelFGFree.{u} R) :
    toSubmodule (α_ X Y Z).inv = modRelGraph (LinearEquiv.prodAssoc R X Y Z).symm.toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_leftUnitor_hom (X : LinRelFGFree.{u} R) :
    toSubmodule (λ_ X).hom = modRelGraph (modLeftUnitorEquiv R X).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_leftUnitor_inv (X : LinRelFGFree.{u} R) :
    toSubmodule (λ_ X).inv = modRelGraph (modLeftUnitorEquiv R X).symm.toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_rightUnitor_hom (X : LinRelFGFree.{u} R) :
    toSubmodule (ρ_ X).hom = modRelGraph (modRightUnitorEquiv R X).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_rightUnitor_inv (X : LinRelFGFree.{u} R) :
    toSubmodule (ρ_ X).inv = modRelGraph (modRightUnitorEquiv R X).symm.toLinearMap :=
  rfl

instance : MonoidalCategory (LinRelFGFree.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => modRelTensor_id)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => modRelTensor_comp _ _ _ _)
    (associator_naturality := fun S₁ S₂ S₃ => modRel_associator_naturality S₁ S₂ S₃)
    (leftUnitor_naturality := fun S => modRel_leftUnitor_naturality S)
    (rightUnitor_naturality := fun S => modRel_rightUnitor_naturality S)
    (pentagon := fun _ _ _ _ => modRel_pentagon)
    (triangle := fun _ _ => modRel_triangle)

instance : BraidedCategory (LinRelFGFree.{u} R) where
  braiding X Y := linearEquivToIso (LinearEquiv.prodComm R X Y)
  braiding_naturality_right _ {_ _} S := modRel_braiding_naturality_right S
  braiding_naturality_left {_ _} S _ := modRel_braiding_naturality_left S
  hexagon_forward _ _ _ := modRel_hexagon_forward
  hexagon_reverse _ _ _ := modRel_hexagon_reverse

@[simp]
theorem toSubmodule_braiding_hom (X Y : LinRelFGFree.{u} R) :
    toSubmodule (β_ X Y).hom = modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_braiding_inv (X Y : LinRelFGFree.{u} R) :
    toSubmodule (β_ X Y).inv = modRelGraph (LinearEquiv.prodComm R X Y).symm.toLinearMap :=
  rfl

instance : SymmetricCategory (LinRelFGFree.{u} R) where
  symmetry _ _ := modRel_symmetry

instance : DaggerCategory (LinRelFGFree.{u} R) where
  dagger S := modRelConverse S
  dagger_id _ := modRelConverse_id
  dagger_comp S₁ S₂ := modRelConverse_comp S₁ S₂
  dagger_dagger S := modRelConverse_converse S

@[simp]
theorem toSubmodule_dagger {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    toSubmodule (S†) = modRelConverse (toSubmodule S) :=
  rfl

theorem linearEquivToIso_isUnitary {X Y : LinRelFGFree.{u} R} (e : X ≃ₗ[R] Y) :
    DaggerCategory.Iso.IsUnitary (linearEquivToIso e) :=
  modRelConverse_graph_equiv e

instance : DaggerMonoidalCategory (LinRelFGFree.{u} R) where
  dagger_tensorHom S₁ S₂ := modRelConverse_tensor S₁ S₂
  associator_isUnitary X Y Z := modRelConverse_graph_equiv (LinearEquiv.prodAssoc R X Y Z)
  leftUnitor_isUnitary X := modRelConverse_graph_equiv (modLeftUnitorEquiv R X)
  rightUnitor_isUnitary X := modRelConverse_graph_equiv (modRightUnitorEquiv R X)

instance : DaggerBraidedCategory (LinRelFGFree.{u} R) where
  braiding_isUnitary X Y := modRelConverse_graph_equiv (LinearEquiv.prodComm R X Y)

instance : SelfDualCompactCategory (LinRelFGFree.{u} R) where
  cup X := modRelCup R X
  cap X := modRelCap R X
  cup_cap _ := modRel_cup_cap
  cap_cup _ := modRel_cap_cup
  cup_symm _ := modRel_cup_symm

@[simp]
theorem toSubmodule_cup (X : LinRelFGFree.{u} R) :
    toSubmodule (cup X) = modRelCup R X :=
  rfl

@[simp]
theorem toSubmodule_cap (X : LinRelFGFree.{u} R) :
    toSubmodule (cap X) = modRelCap R X :=
  rfl

instance : SelfDualDaggerCompactCategory (LinRelFGFree.{u} R) where
  dagger_cup _ := modRelConverse_cup

end Structure

/-! #### Full and Faithful Embedding `LinRelFGFree.toLinRelMod` -/

section Embedding

variable (R : Type u) [CommRing R]

/-- The canonical full and faithful embedding `LinRelFGFree.{u} R ⥤ LinRelMod.{u} R`. -/
def toLinRelMod : LinRelFGFree.{u} R ⥤ LinRelMod.{u} R where
  obj X := ⟨X.carrier.carrier⟩
  map S := S
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `LinRelFGFree.toLinRelMod R` is fully faithful. -/
def fullyFaithfulToLinRelMod : (toLinRelMod R).FullyFaithful where
  preimage S := S
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (toLinRelMod R).Full :=
  (fullyFaithfulToLinRelMod R).full

instance : (toLinRelMod R).Faithful :=
  (fullyFaithfulToLinRelMod R).faithful

instance : IsDaggerFunctor (toLinRelMod R) where
  map_dagger _ := rfl

/-- Strict monoidal core structure for `LinRelFGFree.toLinRelMod R`. -/
def toLinRelModCoreMonoidal : (toLinRelMod R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by
    change modRelComp (modRelTensor (toSubmodule f) (modRelId R Y)) (modRelId R _) =
      modRelComp (modRelId R _) (modRelTensor (toSubmodule f) (modRelId R Y))
    rw [modRelComp_id_right, modRelComp_id_left]
  μIso_hom_natural_right X f := by
    change modRelComp (modRelTensor (modRelId R X) (toSubmodule f)) (modRelId R _) =
      modRelComp (modRelId R _) (modRelTensor (modRelId R X) (toSubmodule f))
    rw [modRelComp_id_right, modRelComp_id_left]
  associativity X Y Z := by
    change modRelComp (modRelTensor (modRelId R (X × Y)) (modRelId R Z))
        (modRelComp (modRelId R _) (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)
        (modRelComp (modRelTensor (modRelId R X) (modRelId R (Y × Z))) (modRelId R _))
    rw [modRelTensor_id, modRelTensor_id, modRelComp_id_left, modRelComp_id_left,
      modRelComp_id_right, modRelComp_id_right]
  left_unitality X := by
    change modRelGraph (modLeftUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R PUnit.{u + 1}) (modRelId R X))
        (modRelComp (modRelId R _) (modRelGraph (modLeftUnitorEquiv R X).toLinearMap))
    rw [modRelTensor_id, modRelComp_id_left, modRelComp_id_left]
  right_unitality X := by
    change modRelGraph (modRightUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R X) (modRelId R PUnit.{u + 1}))
        (modRelComp (modRelId R _) (modRelGraph (modRightUnitorEquiv R X).toLinearMap))
    rw [modRelTensor_id, modRelComp_id_left, modRelComp_id_left]

instance : (toLinRelMod R).Monoidal :=
  (toLinRelModCoreMonoidal R).toMonoidal

instance : (toLinRelMod R).Braided where
  braided X Y := by
    change modRelComp (modRelId R (X × Y))
        (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) (modRelId R (Y × X))
    rw [modRelComp_id_left, modRelComp_id_right]

theorem toLinRelMod_map_cup (X : LinRelFGFree.{u} R) :
    (toLinRelMod R).map (cup X) = cup ((toLinRelMod R).obj X) :=
  rfl

theorem toLinRelMod_map_cap (X : LinRelFGFree.{u} R) :
    (toLinRelMod R).map (cap X) = cap ((toLinRelMod R).obj X) :=
  rfl

end Embedding

/-! #### Graph and Cograph Functors on `FGFreeMod.{u} R` -/

section GraphCograph

variable (R : Type u) [CommRing R]

/-- The canonical graph functor `FGFreeMod.{u} R ⥤ LinRelFGFree.{u} R` sending each morphism
`f : X ⟶ Y` to its linear graph `{(x, f x)}`. -/
def graphFunctor : FGFreeMod.{u} R ⥤ LinRelFGFree.{u} R where
  obj M := ⟨M⟩
  map f := modRelGraph f.hom
  map_id _ := modRelGraph_id
  map_comp f g := modRelGraph_comp f.hom g.hom

@[simp]
theorem graphFunctor_obj (M : FGFreeMod.{u} R) :
    (graphFunctor R).obj M = ⟨M⟩ :=
  rfl

@[simp]
theorem graphFunctor_map {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    toSubmodule ((graphFunctor R).map f) = modRelGraph f.hom :=
  rfl

instance : (graphFunctor R).Faithful where
  map_injective h := FGFreeMod.hom_ext (modRelGraph_injective h)

/-- Strict monoidal core structure for `LinRelFGFree.graphFunctor R`. -/
def graphFunctorCoreMonoidal : (graphFunctor R).CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f Y := by
    change modRelComp (modRelTensor (modRelGraph f.hom) (modRelId R Y)) (modRelId R _) =
      modRelComp (modRelId R _) (modRelGraph (LinearMap.prodMap f.hom LinearMap.id))
    rw [modRelComp_id_right, modRelComp_id_left, modRelGraph_prodMap, modRelGraph_id]
  μIso_hom_natural_right X f := by
    change modRelComp (modRelTensor (modRelId R X) (modRelGraph f.hom)) (modRelId R _) =
      modRelComp (modRelId R _) (modRelGraph (LinearMap.prodMap LinearMap.id f.hom))
    rw [modRelComp_id_right, modRelComp_id_left, modRelGraph_prodMap, modRelGraph_id]
  associativity X Y Z := by
    change modRelComp (modRelTensor (modRelId R (X × Y)) (modRelId R Z))
        (modRelComp (modRelId R _) (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)) =
      modRelComp (modRelGraph (LinearEquiv.prodAssoc R X Y Z).toLinearMap)
        (modRelComp (modRelTensor (modRelId R X) (modRelId R (Y × Z))) (modRelId R _))
    rw [modRelTensor_id, modRelTensor_id, modRelComp_id_left, modRelComp_id_left,
      modRelComp_id_right, modRelComp_id_right]
  left_unitality X := by
    change modRelGraph (modLeftUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R PUnit.{u + 1}) (modRelId R X))
        (modRelComp (modRelId R _) (modRelGraph (FGFreeMod.leftUnitorEquiv X).toLinearMap))
    rw [modRelTensor_id, modRelComp_id_left, modRelComp_id_left]
    rfl
  right_unitality X := by
    change modRelGraph (modRightUnitorEquiv R X).toLinearMap =
      modRelComp (modRelTensor (modRelId R X) (modRelId R PUnit.{u + 1}))
        (modRelComp (modRelId R _) (modRelGraph (FGFreeMod.rightUnitorEquiv X).toLinearMap))
    rw [modRelTensor_id, modRelComp_id_left, modRelComp_id_left]
    rfl

instance : (graphFunctor R).Monoidal :=
  (graphFunctorCoreMonoidal R).toMonoidal

instance : (graphFunctor R).Braided where
  braided X Y := by
    change modRelComp (modRelId R (X × Y))
        (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) =
      modRelComp (modRelGraph (LinearEquiv.prodComm R X Y).toLinearMap) (modRelId R (Y × X))
    rw [modRelComp_id_left, modRelComp_id_right]

/-- Compatibility of `graphFunctor` with `FGFreeMod.forget` and `LinRelFGFree.toLinRelMod`. -/
theorem graphFunctor_comp_toLinRelMod :
    graphFunctor R ⋙ toLinRelMod R = FGFreeMod.forget R ⋙ LinRelMod.graphFunctor R :=
  rfl

/-- The canonical contravariant cograph functor `(FGFreeMod.{u} R)ᵒᵖ ⥤ LinRelFGFree.{u} R`. -/
def cographFunctor : (FGFreeMod.{u} R)ᵒᵖ ⥤ LinRelFGFree.{u} R where
  obj M := ⟨M.unop⟩
  map f := modRelCograph f.unop.hom
  map_id _ := by
    change modRelConverse (modRelGraph LinearMap.id) = modRelId R _
    rw [modRelGraph_id, modRelConverse_id]
  map_comp f g := by
    change modRelConverse (modRelGraph (f.unop.hom.comp g.unop.hom)) =
      modRelComp (modRelConverse (modRelGraph f.unop.hom))
        (modRelConverse (modRelGraph g.unop.hom))
    rw [modRelGraph_comp, modRelConverse_comp]

theorem cographFunctor_map_eq_dagger {X Y : (FGFreeMod.{u} R)ᵒᵖ} (f : X ⟶ Y) :
    (cographFunctor R).map f = ((graphFunctor R).map f.unop)† :=
  rfl

instance : (cographFunctor R).Faithful where
  map_injective {X Y} f g h := by
    apply Quiver.Hom.unop_inj
    apply (graphFunctor R).map_injective
    have h' : ((graphFunctor R).map f.unop)† = ((graphFunctor R).map g.unop)† := h
    exact DaggerCategory.dagger_injective h'

end GraphCograph

/-! #### PID Submodule Finiteness & Freeness Helpers -/

section PIDHelpers

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Over a PID, every morphism `S : X ⟶ Y` in `LinRelFGFree.{u} R` is finitely generated as an
`R`-module. -/
theorem hom_finite {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    Module.Finite R (toSubmodule S) :=
  FGFreeMod.submodule_finite (X.carrier ⊗ Y.carrier) (toSubmodule S)

/-- Over a PID, every morphism `S : X ⟶ Y` in `LinRelFGFree.{u} R` is free as an `R`-module. -/
theorem hom_free {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    Module.Free R (toSubmodule S) :=
  FGFreeMod.submodule_free (X.carrier ⊗ Y.carrier) (toSubmodule S)

/-- Over a PID, package any linear relation `S : X ⟶ Y` in `LinRelFGFree.{u} R` as an object of
`FGFreeMod.{u} R`. -/
noncomputable def homObject {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) : FGFreeMod.{u} R :=
  FGFreeMod.submodule (X.carrier ⊗ Y.carrier) (toSubmodule S)

/-- First projection `homObject S ⟶ X.carrier` of the canonical span presentation of `S`. -/
noncomputable def homFst {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    homObject S ⟶ X.carrier :=
  FGFreeMod.ofHom ((LinearMap.fst R X Y).comp (toSubmodule S).subtype)

/-- Second projection `homObject S ⟶ Y.carrier` of the canonical span presentation of `S`. -/
noncomputable def homSnd {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    homObject S ⟶ Y.carrier :=
  FGFreeMod.ofHom ((LinearMap.snd R X Y).comp (toSubmodule S).subtype)

/-- Every morphism `S : X ⟶ Y` in `LinRelFGFree.{u} R` over a PID factors as the cograph of its
first projection followed by the graph of its second projection:
`S = (graphFunctor.map (homFst S))† ≫ graphFunctor.map (homSnd S)`. -/
theorem hom_eq_span_comp {X Y : LinRelFGFree.{u} R} (S : X ⟶ Y) :
    S = ((graphFunctor R).map (homFst S))† ≫ (graphFunctor R).map (homSnd S) := by
  apply hom_ext; intro x y
  constructor
  · intro h
    exact ⟨⟨(x, y), h⟩, rfl, rfl⟩
  · rintro ⟨⟨⟨x', y'⟩, h⟩, hx, hy⟩
    change x = x' at hx
    change y = y' at hy
    subst hx; subst hy
    exact h

end PIDHelpers

end LinRelFGFree

/-! ### 3. Symmetric Monoidal Dagger Equivalence `(LinRelPROP R).Obj ≌ LinRelFGFree.{u} R` -/

section LinRelPROPEquivalence

variable (R : Type u) [CommRing R]

/-- The canonical functor `(LinRelPROP R).Obj ⥤ LinRelFGFree.{u} R` sending `⟨n⟩` to `Fin n → R`
and each linear relation `S` to itself. -/
def linRelPROPToFGFree : (LinRelPROP R).Obj ⥤ LinRelFGFree.{u} R where
  obj X := LinRelFGFree.of R (Fin X.val → R)
  map S := S
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp]
theorem linRelPROPToFGFree_obj (X : (LinRelPROP R).Obj) :
    (linRelPROPToFGFree R).obj X = LinRelFGFree.of R (Fin X.val → R) :=
  rfl

@[simp]
theorem linRelPROPToFGFree_map_toSubmodule {X Y : (LinRelPROP R).Obj} (S : X ⟶ Y) :
    LinRelFGFree.toSubmodule ((linRelPROPToFGFree R).map S) = linRelToSubmodule S :=
  rfl

/-- `linRelPROPToFGFree R` is fully faithful. -/
def fullyFaithfulLinRelPROPToFGFree : (linRelPROPToFGFree R).FullyFaithful where
  preimage S := S
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (linRelPROPToFGFree R).Full :=
  (fullyFaithfulLinRelPROPToFGFree R).full

instance : (linRelPROPToFGFree R).Faithful :=
  (fullyFaithfulLinRelPROPToFGFree R).faithful

/-- Equality of morphisms in `LinRelPROP R` is equivalent to equality of their images in the
non-strict category `LinRelFGFree.{u} R` (enabling completeness transfer). -/
theorem linRelPROPToFGFree_map_eq_iff {X Y : (LinRelPROP R).Obj} (S₁ S₂ : X ⟶ Y) :
    (linRelPROPToFGFree R).map S₁ = (linRelPROPToFGFree R).map S₂ ↔ S₁ = S₂ :=
  ⟨fun h => (linRelPROPToFGFree R).map_injective h, fun h => congrArg _ h⟩

/-- Unitary isomorphism `(linRelPROPToFGFree R).obj ⟨FGFreeMod.finRank M.carrier⟩ ≅ M` induced
by `FGFreeMod.finBasis M.carrier`. -/
noncomputable def linRelFGFreeIsoFin (M : LinRelFGFree.{u} R) :
    (linRelPROPToFGFree R).obj ⟨FGFreeMod.finRank M.carrier⟩ ≅ M :=
  LinRelFGFree.linearEquivToIso (FGFreeMod.finBasis M.carrier).equivFun.symm

theorem linRelFGFreeIsoFin_isUnitary (M : LinRelFGFree.{u} R) :
    DaggerCategory.Iso.IsUnitary (linRelFGFreeIsoFin R M) :=
  modRelConverse_graph_equiv (FGFreeMod.finBasis M.carrier).equivFun.symm

instance : (linRelPROPToFGFree R).EssSurj where
  mem_essImage M := ⟨⟨FGFreeMod.finRank M.carrier⟩, ⟨linRelFGFreeIsoFin R M⟩⟩

instance : (linRelPROPToFGFree R).IsEquivalence := {}

/-- `linRelPROPToFGFree R` preserves the relational converse dagger. -/
theorem linRelPROPToFGFree_map_dagger {X Y : (LinRelPROP R).Obj} (S : X ⟶ Y) :
    (linRelPROPToFGFree R).map ((LinRelDaggerPROP R).dagger S) =
      ((linRelPROPToFGFree R).map S)† :=
  rfl

/-- Alias of `linRelPROPToFGFree R` typed over `(LinRelDaggerPROP R).toPROP.Obj` so that
`DaggerCategory` typeclass synthesis picks up `DaggerPROP.instDaggerCategoryObj`. -/
def linRelDaggerPROPToFGFree :
    (LinRelDaggerPROP R).toPROP.Obj ⥤ LinRelFGFree.{u} R :=
  linRelPROPToFGFree R

/-- `linRelDaggerPROPToFGFree R` is fully faithful. -/
def fullyFaithfulLinRelDaggerPROPToFGFree : (linRelDaggerPROPToFGFree R).FullyFaithful where
  preimage S := S
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (linRelDaggerPROPToFGFree R).Full :=
  (fullyFaithfulLinRelDaggerPROPToFGFree R).full

instance : (linRelDaggerPROPToFGFree R).Faithful :=
  (fullyFaithfulLinRelDaggerPROPToFGFree R).faithful

instance : IsDaggerFunctor (linRelDaggerPROPToFGFree R) where
  map_dagger _ := rfl

/-- Explicit dagger-preserving quasi-inverse `LinRelFGFree.{u} R ⥤ (LinRelDaggerPROP R).toPROP.Obj`
built by conjugating with the unitary basis isomorphisms `linRelFGFreeIsoFin R`. -/
noncomputable def linRelFGFreeToPROP :
    LinRelFGFree.{u} R ⥤ (LinRelDaggerPROP R).toPROP.Obj where
  obj M := ⟨FGFreeMod.finRank M.carrier⟩
  map {M N} S :=
    (fullyFaithfulLinRelDaggerPROPToFGFree R).preimage
      ((linRelFGFreeIsoFin R M).hom ≫ S ≫ (linRelFGFreeIsoFin R N).inv)
  map_id M := by
    apply (linRelDaggerPROPToFGFree R).map_injective
    change (linRelFGFreeIsoFin R M).hom ≫ 𝟙 M ≫ (linRelFGFreeIsoFin R M).inv =
      𝟙 ((linRelPROPToFGFree R).obj ⟨FGFreeMod.finRank M.carrier⟩)
    rw [Category.id_comp, (linRelFGFreeIsoFin R M).hom_inv_id]
  map_comp {M N K} S₁ S₂ := by
    apply (linRelDaggerPROPToFGFree R).map_injective
    change (linRelFGFreeIsoFin R M).hom ≫ (S₁ ≫ S₂) ≫ (linRelFGFreeIsoFin R K).inv =
      ((linRelFGFreeIsoFin R M).hom ≫ S₁ ≫ (linRelFGFreeIsoFin R N).inv) ≫
        ((linRelFGFreeIsoFin R N).hom ≫ S₂ ≫ (linRelFGFreeIsoFin R K).inv)
    simp only [Category.assoc, (linRelFGFreeIsoFin R N).inv_hom_id_assoc]

instance : IsDaggerFunctor (linRelFGFreeToPROP R) where
  map_dagger {M N} S := by
    apply (linRelDaggerPROPToFGFree R).map_injective
    rw [IsDaggerFunctor.map_dagger (F := linRelDaggerPROPToFGFree R)]
    change (linRelFGFreeIsoFin R N).hom ≫ S† ≫ (linRelFGFreeIsoFin R M).inv =
      ((linRelFGFreeIsoFin R M).hom ≫ S ≫ (linRelFGFreeIsoFin R N).inv)†
    simp only [DaggerCategory.dagger_comp, Category.assoc]
    have hM := linRelFGFreeIsoFin_isUnitary R M
    have hN := linRelFGFreeIsoFin_isUnitary R N
    rw [hM, hN.dagger_inv]

/-- Explicit **dagger equivalence** `(LinRelDaggerPROP R).toPROP.Obj ≌ LinRelFGFree.{u} R` over
any commutative ring `R`, with pointwise unitary unit and counit isomorphisms. -/
noncomputable def linRelPROPDaggerEquivFGFree :
    DaggerEquivalence (LinRelDaggerPROP R).toPROP.Obj (LinRelFGFree.{u} R) where
  functor := linRelDaggerPROPToFGFree R
  inverse := linRelFGFreeToPROP R
  unitIso :=
    NatIso.ofComponents
      (fun X => (fullyFaithfulLinRelDaggerPROPToFGFree R).preimageIso
        (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).symm)
      (fun {X Y} S => by
        apply (linRelDaggerPROPToFGFree R).map_injective
        change (linRelDaggerPROPToFGFree R).map S ≫
            (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj Y)).inv =
          (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).inv ≫
            ((linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).hom ≫
              (linRelDaggerPROPToFGFree R).map S ≫
              (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj Y)).inv)
        rw [(linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).inv_hom_id_assoc])
  counitIso :=
    NatIso.ofComponents
      (fun M => linRelFGFreeIsoFin R M)
      (fun {M N} S => by
        change ((linRelFGFreeIsoFin R M).hom ≫ S ≫ (linRelFGFreeIsoFin R N).inv) ≫
            (linRelFGFreeIsoFin R N).hom =
          (linRelFGFreeIsoFin R M).hom ≫ S
        rw [Category.assoc, Category.assoc, (linRelFGFreeIsoFin R N).inv_hom_id, Category.comp_id])
  functor_unitIso_comp X := by
    change (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).inv ≫
        (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).hom =
      𝟙 ((linRelDaggerPROPToFGFree R).obj X)
    exact (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).inv_hom_id
  unitIso_isUnitary X := by
    apply (linRelDaggerPROPToFGFree R).map_injective
    rw [IsDaggerFunctor.map_dagger (F := linRelDaggerPROPToFGFree R)]
    change ((linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).inv)† =
      (linRelFGFreeIsoFin R ((linRelDaggerPROPToFGFree R).obj X)).hom
    exact (linRelFGFreeIsoFin_isUnitary R ((linRelDaggerPROPToFGFree R).obj X)).dagger_inv
  counitIso_isUnitary M := linRelFGFreeIsoFin_isUnitary R M

/-- The equivalence of categories `(LinRelPROP R).Obj ≌ LinRelFGFree.{u} R` over any commutative
ring `R`. -/
noncomputable def linRelPROPEquivFGFree :
    (LinRelPROP R).Obj ≌ LinRelFGFree.{u} R :=
  (linRelPROPDaggerEquivFGFree R).toEquivalence

/-! #### Monoidal and Braided Functor Structure on `linRelPROPToFGFree R` -/

/-- Core monoidal functor structure on `linRelPROPToFGFree R` via `matAddUnitEquiv` and
`matAddTensorEquiv` from `FreeMod.lean`. -/
def linRelPROPToFGFreeCoreMonoidal : (linRelPROPToFGFree R).CoreMonoidal where
  εIso := LinRelFGFree.linearEquivToIso (matAddUnitEquiv R)
  μIso X Y := LinRelFGFree.linearEquivToIso (matAddTensorEquiv R X.val Y.val)
  μIso_hom_natural_left {X Y} S X' := by
    apply LinRelFGFree.hom_ext
    rintro ⟨u, v⟩ w
    let u' : Fin X.val → R := u
    let v' : Fin X'.val → R := v
    let w' : Fin (Y.val + X'.val) → R := w
    let S' : Submodule R ((Fin X.val → R) × (Fin Y.val → R)) := S
    change ((u', v'), w') ∈
        modRelComp (modRelTensor S' (modRelId R (Fin X'.val → R)))
          (modRelGraph (matAddTensorEquiv R Y.val X'.val).toLinearMap) ↔
      ((u', v'), w') ∈
        modRelComp (modRelGraph (matAddTensorEquiv R X.val X'.val).toLinearMap)
          (linRelTensor S' (linRelId R X'.val))
    rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left, mem_modRelTensor,
      mem_modRelId, mem_linRelTensor, mem_linRelId]
    simp only [LinearEquiv.coe_coe]
    have hL : (fun i => matAddTensorEquiv R X.val X'.val (u', v') (Fin.castAdd X'.val i)) = u' := by
      funext i; exact matAddTensorEquiv_apply_castAdd R u' v' i
    have hR : (fun j => matAddTensorEquiv R X.val X'.val (u', v') (Fin.natAdd X.val j)) = v' := by
      funext j; exact matAddTensorEquiv_apply_natAdd R u' v' j
    rw [hL, hR]
    rfl
  μIso_hom_natural_right {X Y} X' S := by
    apply LinRelFGFree.hom_ext
    rintro ⟨u, v⟩ w
    let u' : Fin X'.val → R := u
    let v' : Fin X.val → R := v
    let w' : Fin (X'.val + Y.val) → R := w
    let S' : Submodule R ((Fin X.val → R) × (Fin Y.val → R)) := S
    change ((u', v'), w') ∈
        modRelComp (modRelTensor (modRelId R (Fin X'.val → R)) S')
          (modRelGraph (matAddTensorEquiv R X'.val Y.val).toLinearMap) ↔
      ((u', v'), w') ∈
        modRelComp (modRelGraph (matAddTensorEquiv R X'.val X.val).toLinearMap)
          (linRelTensor (linRelId R X'.val) S')
    rw [mem_modRelComp_graph_equiv_right, mem_modRelComp_graph_left, mem_modRelTensor,
      mem_modRelId, mem_linRelTensor, mem_linRelId]
    simp only [LinearEquiv.coe_coe]
    have hL : (fun i => matAddTensorEquiv R X'.val X.val (u', v') (Fin.castAdd X.val i)) = u' := by
      funext i; exact matAddTensorEquiv_apply_castAdd R u' v' i
    have hR : (fun j => matAddTensorEquiv R X'.val X.val (u', v') (Fin.natAdd X'.val j)) = v' := by
      funext j; exact matAddTensorEquiv_apply_natAdd R u' v' j
    rw [hL, hR]
    rfl
  associativity X Y Z := by
    cases X with | mk m =>
    cases Y with | mk n =>
    cases Z with | mk k =>
    apply LinRelFGFree.hom_ext
    rintro ⟨⟨u, v⟩, w⟩ z
    let u' : Fin m → R := u
    let v' : Fin n → R := v
    let w' : Fin k → R := w
    let z' : Fin (m + (n + k)) → R := z
    change (((u', v'), w'), z') ∈
        modRelComp
          (modRelTensor (modRelGraph (matAddTensorEquiv R m n).toLinearMap)
            (modRelId R (Fin k → R)))
          (modRelComp (modRelGraph (matAddTensorEquiv R (m + n) k).toLinearMap)
            (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc m n k))))) ↔
      (((u', v'), w'), z') ∈
        modRelComp (modRelGraph (LinearEquiv.prodAssoc R (Fin m → R) (Fin n → R)
            (Fin k → R)).toLinearMap)
          (modRelComp
            (modRelTensor (modRelId R (Fin m → R))
              (modRelGraph (matAddTensorEquiv R n k).toLinearMap))
            (modRelGraph (matAddTensorEquiv R m (n + k)).toLinearMap))
    rw [mem_modRelComp, mem_modRelComp_graph_left, mem_modRelComp_graph_equiv_right]
    change (∃ p : (Fin (m + n) → R) × (Fin k → R),
        (((u', v'), w'), p) ∈
          modRelTensor (modRelGraph (matAddTensorEquiv R m n).toLinearMap)
            (modRelId R (Fin k → R)) ∧
        (p, z') ∈ modRelComp (modRelGraph (matAddTensorEquiv R (m + n) k).toLinearMap)
          (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc m n k))))) ↔
      ((u', (v', w')), (matAddTensorEquiv R m (n + k)).symm z') ∈
        modRelTensor (modRelId R (Fin m → R))
          (modRelGraph (matAddTensorEquiv R n k).toLinearMap)
    simp only [mem_modRelComp_graph_left, LinearEquiv.coe_coe]
    have heq : ∀ i : Fin (m + (n + k)),
        Fin.append (Fin.append u' v') w' (Fin.cast (Nat.add_assoc m n k).symm i) =
          Fin.append u' (Fin.append v' w') i := by
      intro i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂₃ => ?_) i
      · have hc : Fin.cast (Nat.add_assoc m n k).symm (Fin.castAdd (n + k) i₁) =
            Fin.castAdd k (Fin.castAdd n i₁) := by apply Fin.ext; simp
        rw [hc]; simp
      · refine Fin.addCases (fun i₂ => ?_) (fun i₃ => ?_) i₂₃
        · have hc : Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.castAdd k i₂)) =
              Fin.castAdd k (Fin.natAdd m i₂) := by apply Fin.ext; simp
          rw [hc]; simp
        · have hc : Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.natAdd n i₃)) =
              Fin.natAdd (m + n) i₃ := by apply Fin.ext; simp [Nat.add_assoc]
          rw [hc]; simp
    constructor
    · rintro ⟨⟨uv, w''⟩, ⟨h1, h2⟩, hz⟩
      change uv = Fin.append u' v' at h1
      change w'' = w' at h2
      subst h1; subst h2
      rw [mem_linRel_eqToHom] at hz
      have hzf : z' = Fin.append u' (Fin.append v' w') := by
        funext i
        rw [hz i]
        exact heq i
      rw [hzf]
      refine ⟨?_, ?_⟩
      · funext i; simp [matAddTensorEquiv]
      · funext j; simp [matAddTensorEquiv]
    · rintro ⟨h1, h2⟩
      change (fun i => z' (Fin.castAdd (n + k) i)) = u' at h1
      change (fun j => z' (Fin.natAdd m j)) = Fin.append v' w' at h2
      refine ⟨(Fin.append u' v', w'), ⟨rfl, rfl⟩, ?_⟩
      rw [mem_linRel_eqToHom]
      intro i
      change z' i = Fin.append (Fin.append u' v') w' (Fin.cast (Nat.add_assoc m n k).symm i)
      rw [heq i]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂₃ => ?_) i
      · simpa using congrFun h1 i₁
      · simpa using congrFun h2 i₂₃
  left_unitality X := by
    cases X with | mk m =>
    apply LinRelFGFree.hom_ext
    rintro ⟨u, v⟩ w
    cases u
    let v' : Fin m → R := v
    let w' : Fin m → R := w
    change ((PUnit.unit, v'), w') ∈
        modRelGraph (modLeftUnitorEquiv R (Fin m → R)).toLinearMap ↔
      ((PUnit.unit, v'), w') ∈
        modRelComp
          (modRelTensor (modRelGraph (matAddUnitEquiv R).toLinearMap)
            (modRelId R (Fin m → R)))
          (modRelComp (modRelGraph (matAddTensorEquiv R 0 m).toLinearMap)
            (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.zero_add m)))))
    rw [mem_modRelGraph, mem_modRelComp]
    change w' = v' ↔
      ∃ p : (Fin 0 → R) × (Fin m → R),
        ((PUnit.unit, v'), p) ∈
          modRelTensor (modRelGraph (matAddUnitEquiv R).toLinearMap)
            (modRelId R (Fin m → R)) ∧
        (p, w') ∈ modRelComp (modRelGraph (matAddTensorEquiv R 0 m).toLinearMap)
          (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.zero_add m))))
    simp only [mem_modRelComp_graph_left, LinearEquiv.coe_coe]
    have hcast : ∀ i : Fin m, Fin.cast (Nat.zero_add m).symm i = Fin.natAdd 0 i := fun i => by
      apply Fin.ext; simp
    constructor
    · intro hw
      refine ⟨(Fin.elim0, v'), ⟨rfl, rfl⟩, ?_⟩
      rw [mem_linRel_eqToHom]
      intro i
      rw [hw, hcast i]; simp [matAddTensorEquiv]
    · rintro ⟨⟨e, v''⟩, ⟨h1, h2⟩, hw⟩
      change e = Fin.elim0 at h1
      change v'' = v' at h2
      subst h1; subst h2
      rw [mem_linRel_eqToHom] at hw
      funext i
      rw [hw i, hcast i]; simp [matAddTensorEquiv]; rfl
  right_unitality X := by
    cases X with | mk m =>
    apply LinRelFGFree.hom_ext
    rintro ⟨v, u⟩ w
    cases u
    let v' : Fin m → R := v
    let w' : Fin m → R := w
    change ((v', PUnit.unit), w') ∈
        modRelGraph (modRightUnitorEquiv R (Fin m → R)).toLinearMap ↔
      ((v', PUnit.unit), w') ∈
        modRelComp
          (modRelTensor (modRelId R (Fin m → R))
            (modRelGraph (matAddUnitEquiv R).toLinearMap))
          (modRelComp (modRelGraph (matAddTensorEquiv R m 0).toLinearMap)
            (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_zero m)))))
    rw [mem_modRelGraph, mem_modRelComp]
    change w' = v' ↔
      ∃ p : (Fin m → R) × (Fin 0 → R),
        ((v', PUnit.unit), p) ∈
          modRelTensor (modRelId R (Fin m → R))
            (modRelGraph (matAddUnitEquiv R).toLinearMap) ∧
        (p, w') ∈ modRelComp (modRelGraph (matAddTensorEquiv R m 0).toLinearMap)
          (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_zero m))))
    simp only [mem_modRelComp_graph_left, LinearEquiv.coe_coe]
    have hcast : ∀ i : Fin m, Fin.cast (Nat.add_zero m).symm i = Fin.castAdd 0 i := fun i => by
      apply Fin.ext; simp
    constructor
    · intro hw
      refine ⟨(v', Fin.elim0), ⟨rfl, rfl⟩, ?_⟩
      rw [mem_linRel_eqToHom]
      intro i
      rw [hw, hcast i]; simp [matAddTensorEquiv]
    · rintro ⟨⟨v'', e⟩, ⟨h1, h2⟩, hw⟩
      change v'' = v' at h1
      change e = Fin.elim0 at h2
      subst h1; subst h2
      rw [mem_linRel_eqToHom] at hw
      funext i
      rw [hw i, hcast i]; simp [matAddTensorEquiv]; rfl

noncomputable instance : (linRelPROPToFGFree R).Monoidal :=
  (linRelPROPToFGFreeCoreMonoidal R).toMonoidal

theorem linRelPROPToFGFree_εIso_isUnitary :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.εIso (linRelPROPToFGFree R)) :=
  modRelConverse_graph_equiv (matAddUnitEquiv R)

theorem linRelPROPToFGFree_μIso_isUnitary (X Y : (LinRelPROP R).Obj) :
    DaggerCategory.Iso.IsUnitary (Functor.Monoidal.μIso (linRelPROPToFGFree R) X Y) :=
  modRelConverse_graph_equiv (matAddTensorEquiv R X.val Y.val)

noncomputable instance : (linRelPROPToFGFree R).Braided where
  braided X Y := by
    cases X with | mk m =>
    cases Y with | mk n =>
    apply LinRelFGFree.hom_ext
    rintro ⟨u, v⟩ w
    let u' : Fin m → R := u
    let v' : Fin n → R := v
    let w' : Fin (n + m) → R := w
    change ((u', v'), w') ∈
        modRelComp (modRelGraph (matAddTensorEquiv R m n).toLinearMap) (linRelBraid R m n) ↔
      ((u', v'), w') ∈
        modRelComp (modRelGraph (LinearEquiv.prodComm R (Fin m → R) (Fin n → R)).toLinearMap)
          (modRelGraph (matAddTensorEquiv R n m).toLinearMap)
    rw [mem_modRelComp_graph_left, mem_modRelComp_graph_left, mem_linRelBraid, mem_modRelGraph]
    constructor
    · intro h
      funext i
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · have h1 := h (Fin.natAdd m i₁)
        rw [finEquivBraid_apply_natAdd] at h1
        simpa [matAddTensorEquiv] using h1
      · have h2 := h (Fin.castAdd n i₂)
        rw [finEquivBraid_apply_castAdd] at h2
        simpa [matAddTensorEquiv] using h2
    · intro h x
      rw [h]
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) x
      · simp [finEquivBraid_apply_castAdd, matAddTensorEquiv]
      · simp [finEquivBraid_apply_natAdd, matAddTensorEquiv]

/-! #### Cup and Cap Preservation under `linRelPROPToFGFree R` -/

private def permToMatAdd (R : Type u) [CommRing R] : PROPFunctor PermPROP (MatAddPROP R) where
  map e := permMatrix R e
  map_id n := permMatrix_refl R n
  map_comp f g := (permMatrix_mul R f g).symm
  map_tensor f g := (addTensor_permMatrix R f g).symm
  map_braid _ _ := rfl

private theorem permHom_linRelPROP (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    linRelToSubmodule (X := ⟨n⟩) (Y := ⟨n⟩) (PermPROP.permHom (LinRelPROP R) σ) =
      graphRel (permMatrix R σ) := by
  have huniq :
      (permToMatAdd R).comp (graphFunctor R) = PermPROP.elim (LinRelPROP R) :=
    PermPROP.elim_unique (LinRelPROP R) _
  have hmap := congrArg (fun F : PROPFunctor PermPROP (LinRelPROP R) => F.map σ) huniq
  have hmap' : (PermPROP.permHom (LinRelPROP R) σ : (LinRelPROP R).Hom n n) =
      graphRel (permMatrix R σ) := by
    simpa [PROPFunctor.comp, permToMatAdd, graphFunctor, PermPROP.elim,
      PermPROP.elimMap_eq_permHom] using hmap.symm
  exact congrArg (fun S : (LinRelPROP R).Hom n n =>
    (S : Submodule R ((Fin n → R) × (Fin n → R)))) hmap'

private theorem mem_permHom_linRelPROP {n : ℕ} (σ : Equiv.Perm (Fin n))
    (u w : Fin n → R) :
    (u, w) ∈ linRelToSubmodule (X := ⟨n⟩) (Y := ⟨n⟩) (PermPROP.permHom (LinRelPROP R) σ) ↔
      ∀ x : Fin n, w (σ x) = u x := by
  rw [permHom_linRelPROP, mem_graphRel]
  constructor
  · intro h x
    rw [h, permMatrix_mulVec, Equiv.symm_apply_apply]
  · intro h
    funext i
    rw [permMatrix_mulVec]
    simpa using h (σ.symm i)

private theorem mem_cups_linRelPROP (k : ℕ) (u : Fin 0 → R) (w : Fin (k + k) → R) :
    (u, w) ∈ linRelToSubmodule (X := ⟨0⟩) (Y := ⟨k + k⟩) (SelfDualPROP.cups (LinRelPROP R) k) ↔
      ∀ i : Fin k, w ⟨2 * i.val, by omega⟩ = w ⟨2 * i.val + 1, by omega⟩ := by
  induction k with
  | zero =>
    change (u, w) ∈ linRelId R 0 ↔ _
    simp only [mem_linRelId, IsEmpty.forall_iff, iff_true]
    funext i; exact i.elim0
  | succ k ih =>
    change (u, w) ∈ homCast (Hom := fun a b => Submodule R ((Fin a → R) × (Fin b → R)))
        (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
        (linRelTensor
          (linRelToSubmodule (X := ⟨0⟩) (Y := ⟨k + k⟩) (SelfDualPROP.cups (LinRelPROP R) k))
          (linRelCup R 1)) ↔ _
    rw [mem_homCast_linRel, mem_linRelTensor]
    have hu : (fun i : Fin 0 => u (Fin.cast (Nat.add_zero 0) (Fin.castAdd 0 i))) = u :=
      funext fun i => i.elim0
    rw [hu, ih, mem_linRelCup]
    constructor
    · rintro ⟨hk, h1⟩ i
      by_cases hi : i.val < k
      · simpa using hk ⟨i.val, hi⟩
      · have hik : i.val = k := by omega
        have hlast := h1 0
        have hL : Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (Fin.natAdd (k + k) (Fin.castAdd 1 (0 : Fin 1))) = ⟨2 * i.val, by omega⟩ := by
          apply Fin.ext; simp; omega
        have hR : Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (Fin.natAdd (k + k) (Fin.natAdd 1 (0 : Fin 1))) = ⟨2 * i.val + 1, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hL, hR] at hlast
        exact hlast
    · intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · simpa using h i.castSucc
      · fin_cases j
        have hlast := h (Fin.last k)
        have hL : Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (Fin.natAdd (k + k) (Fin.castAdd 1 (0 : Fin 1))) = ⟨2 * k, by omega⟩ := by
          apply Fin.ext; simp; omega
        have hR : Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (Fin.natAdd (k + k) (Fin.natAdd 1 (0 : Fin 1))) = ⟨2 * k + 1, by omega⟩ := by
          apply Fin.ext; simp; omega
        dsimp only
        have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = (0 : Fin 1) := rfl
        rw [h0, hL, hR]
        simpa [Fin.last] using hlast

/-- The `n`-wire cup `SelfDualPROP.cupN (LinRelPROP R) n` agrees with the explicit diagonal cup
`linRelCup R n`. -/
theorem linRelPROP_cupN_eq (n : ℕ) :
    linRelToSubmodule (X := ⟨0⟩) (Y := ⟨n + n⟩) (SelfDualPROP.cupN (LinRelPROP R) n) =
      linRelCup R n := by
  apply Submodule.ext; rintro ⟨u, w⟩
  change (u, w) ∈ linRelComp
      (linRelToSubmodule (X := ⟨0⟩) (Y := ⟨n + n⟩) (SelfDualPROP.cups (LinRelPROP R) n))
      (linRelToSubmodule (X := ⟨n + n⟩) (Y := ⟨n + n⟩)
        (PermPROP.permHom (LinRelPROP R) (SelfDualPROP.interleavePerm n))) ↔
    (u, w) ∈ linRelCup R n
  rw [mem_linRelComp, mem_linRelCup]
  simp_rw [mem_cups_linRelPROP R, mem_permHom_linRelPROP R]
  have h1 : ∀ i : Fin n, SelfDualPROP.interleavePerm n ⟨2 * i.val, by omega⟩ = Fin.castAdd n i :=
    fun i => by
      apply Fin.ext
      change (if (2 * i.val) % 2 = 0 then (2 * i.val) / 2 else n + (2 * i.val) / 2) = i.val
      split_ifs <;> omega
  have h2 : ∀ i : Fin n, SelfDualPROP.interleavePerm n ⟨2 * i.val + 1, by omega⟩ = Fin.natAdd n i :=
    fun i => by
      apply Fin.ext
      change (if (2 * i.val + 1) % 2 = 0 then (2 * i.val + 1) / 2
          else n + (2 * i.val + 1) / 2) = n + i.val
      split_ifs <;> omega
  constructor
  · rintro ⟨v, hv, hperm⟩ i
    rw [← h1 i, ← h2 i, hperm _, hperm _, hv i]
  · intro hw
    refine ⟨fun x => w (SelfDualPROP.interleavePerm n x), fun i => ?_, fun _ => rfl⟩
    dsimp only
    rw [h1 i, h2 i]
    exact hw i

/-- The `n`-wire cap `SelfDualPROP.capN (LinRelPROP R) n` agrees with the explicit diagonal cap
`linRelCap R n`. -/
theorem linRelPROP_capN_eq (n : ℕ) :
    linRelToSubmodule (X := ⟨n + n⟩) (Y := ⟨0⟩) (SelfDualPROP.capN (LinRelPROP R) n) =
      linRelCap R n := by
  change linRelToSubmodule (X := ⟨n + n⟩) (Y := ⟨0⟩)
      (SelfDualPROP.capN (LinRelDaggerPROP R).toPROP n) = linRelCap R n
  have hd := congrArg (linRelToSubmodule (X := ⟨n + n⟩) (Y := ⟨0⟩))
    (SelfDualDaggerPROP.dagger_cupN (LinRelDaggerPROP R) n)
  rw [← hd]
  change linRelConverse
      (linRelToSubmodule (X := ⟨0⟩) (Y := ⟨n + n⟩) (SelfDualPROP.cupN (LinRelPROP R) n)) =
    linRelCap R n
  rw [linRelPROP_cupN_eq]
  rfl

/-- `linRelPROPToFGFree R` preserves the self-dual cup up to its monoidal coherence isomorphisms
`ε` and `μ`. -/
theorem linRelPROPToFGFree_map_cup (X : (LinRelPROP R).Obj) :
    Functor.LaxMonoidal.ε (linRelPROPToFGFree R) ≫
        (linRelPROPToFGFree R).map (cup X) =
      cup ((linRelPROPToFGFree R).obj X) ≫
        Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X := by
  cases X with | mk n =>
  apply LinRelFGFree.hom_ext
  rintro u w
  cases u
  let w' : Fin (n + n) → R := w
  change (PUnit.unit, w') ∈
      modRelComp (modRelGraph (matAddUnitEquiv R).toLinearMap)
        (linRelToSubmodule (X := ⟨0⟩) (Y := ⟨n + n⟩) (SelfDualPROP.cupN (LinRelPROP R) n)) ↔
    (PUnit.unit, w') ∈
      modRelComp (modRelCup R (Fin n → R))
        (modRelGraph (matAddTensorEquiv R n n).toLinearMap)
  rw [linRelPROP_cupN_eq, mem_modRelComp_graph_left, mem_modRelComp_graph_equiv_right,
    mem_linRelCup, mem_modRelCup]
  change (∀ i : Fin n, w' (Fin.castAdd n i) = w' (Fin.natAdd n i)) ↔
    (fun i => w' (Fin.castAdd n i)) = fun i => w' (Fin.natAdd n i)
  exact funext_iff.symm

/-- `linRelPROPToFGFree R` preserves the self-dual cap up to its monoidal coherence isomorphisms
`μ` and `ε`. -/
theorem linRelPROPToFGFree_map_cap (X : (LinRelPROP R).Obj) :
    Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X ≫
        (linRelPROPToFGFree R).map (cap X) =
      cap ((linRelPROPToFGFree R).obj X) ≫
        Functor.LaxMonoidal.ε (linRelPROPToFGFree R) := by
  have hcup := congrArg DaggerCategory.dagger (linRelPROPToFGFree_map_cup R X)
  simp only [DaggerCategory.dagger_comp] at hcup
  have hε : (Functor.LaxMonoidal.ε (linRelPROPToFGFree R))† =
      Functor.OplaxMonoidal.η (linRelPROPToFGFree R) :=
    linRelPROPToFGFree_εIso_isUnitary R
  have hμ : (Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X)† =
      Functor.OplaxMonoidal.δ (linRelPROPToFGFree R) X X :=
    linRelPROPToFGFree_μIso_isUnitary R X X
  have hcap : ((linRelPROPToFGFree R).map (cup X))† = (linRelPROPToFGFree R).map (cap X) := by
    have hd : (LinRelDaggerPROP R).dagger (cup X) = cap X :=
      SelfDualDaggerPROP.dagger_cupN (LinRelDaggerPROP R) X.val
    rw [← hd]
    exact (linRelPROPToFGFree_map_dagger R (cup X)).symm
  rw [hε, hμ, hcap, SelfDualDaggerCompactCategory.dagger_cup_eq] at hcup
  calc
    Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X ≫ (linRelPROPToFGFree R).map (cap X)
      = Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X ≫
          ((linRelPROPToFGFree R).map (cap X) ≫ Functor.OplaxMonoidal.η (linRelPROPToFGFree R)) ≫
          Functor.LaxMonoidal.ε (linRelPROPToFGFree R) := by
        rw [Category.assoc, Functor.Monoidal.η_ε, Category.comp_id]
    _ = Functor.LaxMonoidal.μ (linRelPROPToFGFree R) X X ≫
          (Functor.OplaxMonoidal.δ (linRelPROPToFGFree R) X X ≫
            cap ((linRelPROPToFGFree R).obj X)) ≫
          Functor.LaxMonoidal.ε (linRelPROPToFGFree R) := by
        rw [hcup]
    _ = cap ((linRelPROPToFGFree R).obj X) ≫ Functor.LaxMonoidal.ε (linRelPROPToFGFree R) := by
        rw [← Category.assoc, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]

/-- Compatibility of the strict graph PROP functor `graphFunctor R` with the non-strict graph
functor `LinRelFGFree.graphFunctor R` under `matAddToFGFreeMod R` and `linRelPROPToFGFree R`. -/
theorem graphFunctor_comp_linRelPROPToFGFree :
    (graphFunctor R).toFunctor ⋙ linRelPROPToFGFree R =
      matAddToFGFreeMod R ⋙ LinRelFGFree.graphFunctor R := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun {X Y} A => ?_)
  cases X with | mk m =>
  cases Y with | mk n =>
  let A' : Matrix (Fin n) (Fin m) R := A
  change graphRel A' =
    modRelComp (modRelId R (Fin m → R))
      (modRelComp (modRelGraph (Matrix.toLin' A')) (modRelId R (Fin n → R)))
  rw [modRelComp_id_left, modRelComp_id_right]
  apply Submodule.ext; rintro ⟨u, w⟩
  simp [Matrix.toLin'_apply]

end LinRelPROPEquivalence

/-! ### 4. Diamond-Free Compatibility Verification -/

section DiamondChecks

variable (R : Type u) [CommRing R]

/-- Verify `LinRelMod.{u} R`, `LinRelFGFree.{u} R`, `FGFreeMod.{u} R`, and `(LinRelPROP R).Obj`
coexist cleanly with Mathlib's `ModuleCat.{u} R` with zero typeclass diamonds. -/
example : MonoidalCategory (LinRelMod.{u} R) := inferInstance
example : SymmetricCategory (LinRelMod.{u} R) := inferInstance
example : DaggerMonoidalCategory (LinRelMod.{u} R) := inferInstance
example : DaggerBraidedCategory (LinRelMod.{u} R) := inferInstance
example : SelfDualCompactCategory (LinRelMod.{u} R) := inferInstance
example : SelfDualDaggerCompactCategory (LinRelMod.{u} R) := inferInstance
example : MonoidalCategory (LinRelFGFree.{u} R) := inferInstance
example : SymmetricCategory (LinRelFGFree.{u} R) := inferInstance
example : DaggerMonoidalCategory (LinRelFGFree.{u} R) := inferInstance
example : DaggerBraidedCategory (LinRelFGFree.{u} R) := inferInstance
example : SelfDualCompactCategory (LinRelFGFree.{u} R) := inferInstance
example : SelfDualDaggerCompactCategory (LinRelFGFree.{u} R) := inferInstance
example : SelfDualDaggerCompactCategory (LinRelDaggerPROP R).toPROP.Obj := inferInstance

end DiamondChecks

end CoherenceTheorems
