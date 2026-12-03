/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Finiteness.Prod
public import CoherenceTheorems.Semantics.Matrix.MatAdd

/-!
# Finite-Rank Free Modules (`FGFreeMod R`) and PID Matrix Splitting / Pullbacks

This file builds the modular, **non-strict** category `FGFreeMod.{u} R` of finitely generated free
`R`-modules directly on top of Mathlib's `ModuleCat.{u} R`, together with:

1. **Direct-sum symmetric monoidal structure** on `FGFreeMod.{u} R` over any commutative ring `R`:
   - `X ⊗ Y := FGFreeMod.of R (X × Y)` and `𝟙_ := FGFreeMod.of R PUnit`, with explicit
     `LinearEquiv` associators, unitors, and braiding.
   - Wrapped as a dedicated structure so there is zero typeclass diamond with Mathlib's tensor
     product `⊗ₜ` on `ModuleCat R` or `FGModuleCat R`.
   - Fully faithful forgetful functor `FGFreeMod.forget R : FGFreeMod.{u} R ⥤ ModuleCat.{u} R`.
2. **Symmetric monoidal equivalence with `MatAddPROP R`** over any commutative ring `R`:
   - `matAddToFGFreeMod R : (MatAddPROP R).Obj ⥤ FGFreeMod.{u} R` sending `⟨n⟩ ↦ (Fin n → R)` and
     `A ↦ Matrix.toLin' A`, proved `Full`, `Faithful`, `EssSurj`, `Monoidal`, and `Braided`.
   - `matAddEquivFGFreeMod R : (MatAddPROP R).Obj ≌ FGFreeMod.{u} R`.
3. **Closure properties over a PID** (`[CommRing R] [IsDomain R] [IsPrincipalIdealRing R]`):
   - Closure of `FGFreeMod.{u} R` under submodules (`FGFreeMod.submodule` via
     `Submodule.basisOfPid`), kernels (`FGFreeMod.ker`), ranges/images (`FGFreeMod.range`), and
     pullbacks (`FGFreeMod.pullback`), with explicit `CategoryTheory.IsPullback` in both
     `FGFreeMod.{u} R` and `ModuleCat.{u} R`.
   - Short exact splitting (`FGFreeMod.imageSplit`):
     `X ≃ₗ[R] LinearMap.ker f.hom × LinearMap.range f.hom`.
   - Matrix PID kernel & image splitting (`Matrix.pidKernelSplitData`, `Matrix.pidKernelSplit`).
   - Matrix PID pullbacks (`Matrix.pidPullbackData`, `Matrix.pidPullback`) with `IsPullback` in
     `(MatAddPROP R).Obj`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Limits Matrix

namespace CoherenceTheorems

/-! ### 1. The Category `FGFreeMod.{u} R` -/

/-- A finitely generated free `R`-module, packaged as a wrapper over `ModuleCat.{u} R`.
Wrapping `ModuleCat.{u} R` as a dedicated structure lets us endow `FGFreeMod.{u} R` with the
direct-sum symmetric monoidal structure (`X × Y`, unit `PUnit`) without colliding with Mathlib's
tensor product `⊗ₜ` on `ModuleCat.{u} R`. -/
structure FGFreeMod (R : Type u) [CommRing R] where
  /-- The underlying object in `ModuleCat.{u} R`. -/
  carrier : ModuleCat.{u} R
  /-- Finiteness witness for the underlying `R`-module. -/
  [finite : Module.Finite R carrier]
  /-- Freeness witness for the underlying `R`-module. -/
  [free : Module.Free R carrier]

namespace FGFreeMod

section CategoryStructure

variable {R : Type u} [CommRing R]

/-- Underlying type of an object of `FGFreeMod.{u} R`. -/
@[reducible]
def type (M : FGFreeMod.{u} R) : Type u :=
  M.carrier.carrier

instance : CoeSort (FGFreeMod.{u} R) (Type u) :=
  ⟨FGFreeMod.type⟩

instance (M : FGFreeMod.{u} R) : Module.Finite R M :=
  M.finite

instance (M : FGFreeMod.{u} R) : Module.Free R M :=
  M.free

/-- Lift an unbundled finitely generated free `R`-module into `FGFreeMod.{u} R`. -/
abbrev of (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] : FGFreeMod.{u} R :=
  ⟨ModuleCat.of R M⟩

@[simp]
theorem of_carrier (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Free R M] :
    (of R M).carrier = ModuleCat.of R M :=
  rfl

instance : Category.{u} (FGFreeMod.{u} R) where
  Hom X Y := X.carrier ⟶ Y.carrier
  id X := 𝟙 X.carrier
  comp f g := f ≫ g
  id_comp _ := Category.id_comp _
  comp_id _ := Category.comp_id _
  assoc _ _ _ := Category.assoc _ _ _

/-- Lift an `R`-linear map between objects of `FGFreeMod.{u} R` to a morphism. -/
abbrev ofHom {X Y : FGFreeMod.{u} R} (f : X →ₗ[R] Y) : X ⟶ Y :=
  ModuleCat.ofHom f

@[simp]
theorem ofHom_hom {X Y : FGFreeMod.{u} R} (f : X →ₗ[R] Y) :
    (ofHom f).hom = f :=
  rfl

@[simp]
theorem id_hom (X : FGFreeMod.{u} R) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  rfl

@[simp]
theorem comp_hom {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Extensionality for morphisms in `FGFreeMod.{u} R` via their underlying linear maps. -/
theorem hom_ext {X Y : FGFreeMod.{u} R} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  ModuleCat.hom_ext h

/-- Pointwise extensionality for morphisms in `FGFreeMod.{u} R`. -/
theorem hom_ext_apply {X Y : FGFreeMod.{u} R} {f g : X ⟶ Y} (h : ∀ x, f.hom x = g.hom x) :
    f = g :=
  hom_ext (LinearMap.ext h)

/-- Canonical fully faithful embedding `FGFreeMod.{u} R ⥤ ModuleCat.{u} R`. -/
def toModuleCat (R : Type u) [CommRing R] : FGFreeMod.{u} R ⥤ ModuleCat.{u} R where
  obj M := M.carrier
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Type u) [CommRing R] : (toModuleCat.{u} R).Full where
  map_surjective f := ⟨f, rfl⟩

instance (R : Type u) [CommRing R] : (toModuleCat.{u} R).Faithful where
  map_injective h := h

/-- Canonical fully faithful embedding `FGFreeMod.{u} R ⥤ FGModuleCat.{u} R`. -/
def toFGModuleCat (R : Type u) [CommRing R] : FGFreeMod.{u} R ⥤ FGModuleCat.{u} R where
  obj M := ⟨M.carrier, M.finite⟩
  map f := InducedCategory.homMk f
  map_id _ := rfl
  map_comp _ _ := rfl

instance (R : Type u) [CommRing R] : (toFGModuleCat.{u} R).Full where
  map_surjective f := ⟨f.hom, rfl⟩

instance (R : Type u) [CommRing R] : (toFGModuleCat.{u} R).Faithful where
  map_injective h := congrArg InducedCategory.Hom.hom h

/-- Convert an isomorphism in `FGFreeMod.{u} R` to a `LinearEquiv`. -/
def isoToLinearEquiv {X Y : FGFreeMod.{u} R} (e : X ≅ Y) : X ≃ₗ[R] Y where
  toLinearMap := e.hom.hom
  invFun := e.inv.hom
  left_inv x := congrArg (fun k : X ⟶ X => k.hom x) e.hom_inv_id
  right_inv y := congrArg (fun k : Y ⟶ Y => k.hom y) e.inv_hom_id

/-- Convert a `LinearEquiv` between objects of `FGFreeMod.{u} R` to a categorical isomorphism. -/
@[simps]
def linearEquivToIso {X Y : FGFreeMod.{u} R} (e : X ≃ₗ[R] Y) : X ≅ Y where
  hom := ofHom e.toLinearMap
  inv := ofHom e.symm.toLinearMap
  hom_inv_id := hom_ext_apply fun x => e.symm_apply_apply x
  inv_hom_id := hom_ext_apply fun y => e.apply_symm_apply y

variable (R)

/-- The canonical forgetful functor `FGFreeMod.{u} R ⥤ ModuleCat.{u} R`. -/
def forget : FGFreeMod.{u} R ⥤ ModuleCat.{u} R where
  obj M := M.carrier
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `FGFreeMod.forget R` is fully faithful. -/
def fullyFaithfulForget : (forget R).FullyFaithful where
  preimage f := f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (forget R).Full :=
  (fullyFaithfulForget R).full

instance : (forget R).Faithful :=
  (fullyFaithfulForget R).faithful

variable {R}

/-- A chosen finite rank (cardinality of `Module.Free.ChooseBasisIndex R M`) for any
`M : FGFreeMod.{u} R`. Works over any commutative ring `R`, including the zero ring. -/
noncomputable def finRank (M : FGFreeMod.{u} R) : ℕ :=
  Fintype.card (Module.Free.ChooseBasisIndex R M)

/-- A chosen `Fin (finRank M)`-indexed basis of `M : FGFreeMod.{u} R`. -/
noncomputable def finBasis (M : FGFreeMod.{u} R) :
    Module.Basis (Fin (finRank M)) R M :=
  (Module.Free.chooseBasis R M).reindex (Fintype.equivFin (Module.Free.ChooseBasisIndex R M))

/-- Canonical isomorphism `FGFreeMod.of R (Fin (finRank M) → R) ≅ M` induced by `finBasis M`. -/
noncomputable def isoFin (M : FGFreeMod.{u} R) :
    of R (Fin (finRank M) → R) ≅ M :=
  linearEquivToIso (finBasis M).equivFun.symm

end CategoryStructure

/-! ### 2. Direct-Sum Symmetric Monoidal Structure on `FGFreeMod.{u} R` -/

section DirectSumMonoidal

variable {R : Type u} [CommRing R]

/-- Left unitor `(PUnit × X) ≃ₗ[R] X` for the direct-sum monoidal structure. -/
def leftUnitorEquiv (X : FGFreeMod.{u} R) : (PUnit.{u + 1} × X) ≃ₗ[R] X where
  toFun p := p.2
  invFun x := (PUnit.unit, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.1; rfl
  right_inv _ := rfl

/-- Right unitor `(X × PUnit) ≃ₗ[R] X` for the direct-sum monoidal structure. -/
def rightUnitorEquiv (X : FGFreeMod.{u} R) : (X × PUnit.{u + 1}) ≃ₗ[R] X where
  toFun p := p.1
  invFun x := (x, PUnit.unit)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by cases p.2; rfl
  right_inv _ := rfl

/-- Associator `((X × Y) × Z) ≃ₗ[R] (X × (Y × Z))` for the direct-sum monoidal structure. -/
def associatorEquiv (X Y Z : FGFreeMod.{u} R) : ((X × Y) × Z) ≃ₗ[R] (X × (Y × Z)) :=
  LinearEquiv.prodAssoc R X Y Z

/-- Symmetry braiding `(X × Y) ≃ₗ[R] (Y × X)` for the direct-sum monoidal structure. -/
def braidingEquiv (X Y : FGFreeMod.{u} R) : (X × Y) ≃ₗ[R] (Y × X) :=
  LinearEquiv.prodComm R X Y

instance : MonoidalCategoryStruct (FGFreeMod.{u} R) where
  tensorObj X Y := of R (X × Y)
  whiskerLeft _ _ _ g := ofHom (LinearMap.prodMap LinearMap.id g.hom)
  whiskerRight f _ := ofHom (LinearMap.prodMap f.hom LinearMap.id)
  tensorHom f g := ofHom (LinearMap.prodMap f.hom g.hom)
  tensorUnit := of R PUnit.{u + 1}
  associator X Y Z := linearEquivToIso (associatorEquiv X Y Z)
  leftUnitor X := linearEquivToIso (leftUnitorEquiv X)
  rightUnitor X := linearEquivToIso (rightUnitorEquiv X)

@[simp]
theorem tensorHom_apply {X₁ Y₁ X₂ Y₂ : FGFreeMod.{u} R} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
    (p : X₁ × X₂) :
    (f ⊗ₘ g).hom p = (f.hom p.1, g.hom p.2) :=
  rfl

@[simp]
theorem whiskerLeft_apply (X : FGFreeMod.{u} R) {Y Z : FGFreeMod.{u} R} (g : Y ⟶ Z)
    (p : X × Y) :
    (X ◁ g).hom p = (p.1, g.hom p.2) :=
  rfl

@[simp]
theorem whiskerRight_apply {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (Z : FGFreeMod.{u} R)
    (p : X × Z) :
    (f ▷ Z).hom p = (f.hom p.1, p.2) :=
  rfl

@[simp]
theorem associator_hom_apply (X Y Z : FGFreeMod.{u} R) (p : (X × Y) × Z) :
    (α_ X Y Z).hom.hom p = (p.1.1, (p.1.2, p.2)) :=
  rfl

@[simp]
theorem associator_inv_apply (X Y Z : FGFreeMod.{u} R) (p : X × (Y × Z)) :
    (α_ X Y Z).inv.hom p = ((p.1, p.2.1), p.2.2) :=
  rfl

@[simp]
theorem leftUnitor_hom_apply (X : FGFreeMod.{u} R) (p : PUnit.{u + 1} × X) :
    (λ_ X).hom.hom p = p.2 :=
  rfl

@[simp]
theorem leftUnitor_inv_apply (X : FGFreeMod.{u} R) (x : X) :
    (λ_ X).inv.hom x = (PUnit.unit, x) :=
  rfl

@[simp]
theorem rightUnitor_hom_apply (X : FGFreeMod.{u} R) (p : X × PUnit.{u + 1}) :
    (ρ_ X).hom.hom p = p.1 :=
  rfl

@[simp]
theorem rightUnitor_inv_apply (X : FGFreeMod.{u} R) (x : X) :
    (ρ_ X).inv.hom x = (x, PUnit.unit) :=
  rfl

instance : MonoidalCategory (FGFreeMod.{u} R) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => hom_ext_apply fun _ => rfl)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => hom_ext_apply fun _ => rfl)
    (associator_naturality := fun _ _ _ => hom_ext_apply fun _ => rfl)
    (leftUnitor_naturality := fun _ => hom_ext_apply fun _ => rfl)
    (rightUnitor_naturality := fun _ => hom_ext_apply fun _ => rfl)
    (pentagon := fun _ _ _ _ => hom_ext_apply fun _ => rfl)
    (triangle := fun _ _ => hom_ext_apply fun _ => rfl)

instance : BraidedCategory (FGFreeMod.{u} R) where
  braiding X Y := linearEquivToIso (braidingEquiv X Y)
  braiding_naturality_right _ {_ _} _ := hom_ext_apply fun _ => rfl
  braiding_naturality_left {_ _} _ _ := hom_ext_apply fun _ => rfl
  hexagon_forward _ _ _ := hom_ext_apply fun _ => rfl
  hexagon_reverse _ _ _ := hom_ext_apply fun _ => rfl

@[simp]
theorem braiding_hom_apply (X Y : FGFreeMod.{u} R) (p : X × Y) :
    (β_ X Y).hom.hom p = (p.2, p.1) :=
  rfl

@[simp]
theorem braiding_inv_apply (X Y : FGFreeMod.{u} R) (p : Y × X) :
    (β_ X Y).inv.hom p = (p.2, p.1) :=
  rfl

instance : SymmetricCategory (FGFreeMod.{u} R) where
  symmetry _ _ := hom_ext_apply fun _ => rfl

/-- The pullback submodule `{(x, y) ∈ X × Y | f x = g y}` of a cospan `X -f→ Z ←g- Y`. -/
def pullbackSubmodule {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Submodule R (X × Y) :=
  LinearMap.ker (f.hom.comp (LinearMap.fst R X Y) - g.hom.comp (LinearMap.snd R X Y))

@[simp]
theorem mem_pullbackSubmodule {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) (p : X × Y) :
    p ∈ pullbackSubmodule f g ↔ f.hom p.1 = g.hom p.2 := by
  simp [pullbackSubmodule, LinearMap.mem_ker, sub_eq_zero]

end DirectSumMonoidal

end FGFreeMod

/-! ### 3. Symmetric Monoidal Equivalence `(MatAddPROP R).Obj ≌ FGFreeMod.{u} R` -/

section MatAddEquivalence

variable (R : Type u) [CommRing R]

/-- The canonical functor `(MatAddPROP R).Obj ⥤ FGFreeMod.{u} R` sending `⟨n⟩` to `Fin n → R`
and each matrix `A : Matrix (Fin n) (Fin m) R` to `Matrix.toLin' A`. -/
noncomputable def matAddToFGFreeMod : (MatAddPROP R).Obj ⥤ FGFreeMod.{u} R where
  obj X := FGFreeMod.of R (Fin X.val → R)
  map A := FGFreeMod.ofHom (Matrix.toLin' A)
  map_id _ := FGFreeMod.hom_ext Matrix.toLin'_one
  map_comp f g := FGFreeMod.hom_ext (Matrix.toLin'_mul g f)

/-- `matAddToFGFreeMod R` is fully faithful via `LinearMap.toMatrix'`. -/
noncomputable def fullyFaithfulMatAddToFGFreeMod : (matAddToFGFreeMod R).FullyFaithful where
  preimage f := LinearMap.toMatrix' f.hom
  map_preimage f := FGFreeMod.hom_ext (Matrix.toLin'_toMatrix' f.hom)
  preimage_map A := LinearMap.toMatrix'_toLin' A

instance : (matAddToFGFreeMod R).Full :=
  (fullyFaithfulMatAddToFGFreeMod R).full

instance : (matAddToFGFreeMod R).Faithful :=
  (fullyFaithfulMatAddToFGFreeMod R).faithful

instance : (matAddToFGFreeMod R).EssSurj where
  mem_essImage M := ⟨⟨FGFreeMod.finRank M⟩, ⟨FGFreeMod.isoFin M⟩⟩

instance : (matAddToFGFreeMod R).IsEquivalence := {}

/-- The equivalence of categories `(MatAddPROP R).Obj ≌ FGFreeMod.{u} R` over any commutative
ring `R`. -/
noncomputable def matAddEquivFGFreeMod : (MatAddPROP R).Obj ≌ FGFreeMod.{u} R :=
  (matAddToFGFreeMod R).asEquivalence

/-- Equality of matrices in `MatAddPROP R` is equivalent to equality of their images in
`FGFreeMod.{u} R`. -/
theorem matAddToFGFreeMod_map_eq_iff {X Y : (MatAddPROP R).Obj} (A B : X ⟶ Y) :
    (matAddToFGFreeMod R).map A = (matAddToFGFreeMod R).map B ↔ A = B :=
  ⟨fun h => (matAddToFGFreeMod R).map_injective h, fun h => congrArg _ h⟩

/-- Linear equivalence `PUnit ≃ₗ[R] (Fin 0 → R)` realizing the unit isomorphism of
`matAddToFGFreeMod R`. -/
def matAddUnitEquiv : PUnit.{u + 1} ≃ₗ[R] (Fin 0 → R) where
  toFun _ := Fin.elim0
  invFun _ := PUnit.unit
  map_add' _ _ := funext fun i => i.elim0
  map_smul' _ _ := funext fun i => i.elim0
  left_inv u := by cases u; rfl
  right_inv v := funext fun i => i.elim0

/-- Linear equivalence `((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R)` via `Fin.append`
realizing the tensorator of `matAddToFGFreeMod R`. -/
def matAddTensorEquiv (m n : ℕ) : ((Fin m → R) × (Fin n → R)) ≃ₗ[R] (Fin (m + n) → R) where
  toFun p := Fin.append p.1 p.2
  invFun w := (fun i => w (Fin.castAdd n i), fun j => w (Fin.natAdd m j))
  map_add' p q := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp
  map_smul' r p := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    funext i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;> simp

@[simp]
theorem matAddTensorEquiv_apply_castAdd {m n : ℕ} (u : Fin m → R) (v : Fin n → R) (i : Fin m) :
    matAddTensorEquiv R m n (u, v) (Fin.castAdd n i) = u i := by
  simp [matAddTensorEquiv]

@[simp]
theorem matAddTensorEquiv_apply_natAdd {m n : ℕ} (u : Fin m → R) (v : Fin n → R) (j : Fin n) :
    matAddTensorEquiv R m n (u, v) (Fin.natAdd m j) = v j := by
  simp [matAddTensorEquiv]

/-- Action of `addTensor f g` on a concatenated vector `Fin.append u v`. -/
theorem addTensor_mulVec_append {m₁ n₁ m₂ n₂ : ℕ}
    (f : Matrix (Fin n₁) (Fin m₁) R) (g : Matrix (Fin n₂) (Fin m₂) R)
    (u : Fin m₁ → R) (v : Fin m₂ → R) :
    addTensor f g *ᵥ Fin.append u v = Fin.append (f *ᵥ u) (g *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp [addTensor_apply_castAdd_castAdd, addTensor_apply_castAdd_natAdd]; rfl
  · simp [addTensor_apply_natAdd_castAdd, addTensor_apply_natAdd_natAdd]; rfl

/-- Action of a permutation matrix `permMatrix R e` on a vector `w`. -/
theorem permMatrix_mulVec {m n : ℕ} (e : Fin m ≃ Fin n) (w : Fin m → R) (i : Fin n) :
    (permMatrix R e *ᵥ w) i = w (e.symm i) := by
  simp only [Matrix.mulVec, dotProduct, permMatrix_apply]
  have h : ∀ x : Fin m, (if i = e x then (1 : R) else 0) * w x =
      if x = e.symm i then w x else 0 := by
    intro x
    by_cases hx : x = e.symm i
    · subst hx; simp
    · have hi : i ≠ e x := fun heq => hx (e.symm_apply_eq.mpr heq).symm
      simp [hx, hi]
  simp [h]

/-- Action of `addBraid R m n` on a concatenated vector `Fin.append u v`. -/
theorem addBraid_mulVec_append {m n : ℕ} (u : Fin m → R) (v : Fin n → R) :
    addBraid R m n *ᵥ Fin.append u v = Fin.append v u := by
  funext i
  rw [addBraid, permMatrix_mulVec]
  have hsymm : (finEquivBraid m n).symm = finEquivBraid n m := by
    apply Equiv.ext; intro x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · apply (finEquivBraid m n).injective
      simp [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
    · apply (finEquivBraid m n).injective
      simp [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]
  rw [hsymm]
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
  · simp [finEquivBraid_apply_castAdd]
  · simp [finEquivBraid_apply_natAdd]

/-- Action of `eqToHom` in `(MatAddPROP R).Obj` mapped by `matAddToFGFreeMod R`. -/
theorem matAddToFGFreeMod_map_eqToHom {X Y : (MatAddPROP R).Obj} (h : X = Y)
    (w : Fin X.val → R) (i : Fin Y.val) :
    ((matAddToFGFreeMod R).map (eqToHom h)).hom w i =
      w (Fin.cast (congrArg PROP.Obj.val h.symm) i) := by
  subst h
  simp [eqToHom_refl]
  rfl

/-- Core monoidal functor structure on `matAddToFGFreeMod R`, preserving direct sums and unit. -/
noncomputable def matAddToFGFreeModCoreMonoidal : (matAddToFGFreeMod R).CoreMonoidal where
  εIso := FGFreeMod.linearEquivToIso (matAddUnitEquiv R)
  μIso X Y := FGFreeMod.linearEquivToIso (matAddTensorEquiv R X.val Y.val)
  μIso_hom_natural_left {X Y} f X' := by
    apply FGFreeMod.hom_ext_apply
    rintro ⟨u, v⟩
    let u' : Fin X.val → R := u
    let v' : Fin X'.val → R := v
    let f' : Matrix (Fin Y.val) (Fin X.val) R := f
    change Fin.append (Matrix.toLin' f' u') v' =
      Matrix.toLin' (addTensor f' (1 : Matrix (Fin X'.val) (Fin X'.val) R)) (Fin.append u' v')
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, addTensor_mulVec_append, Matrix.one_mulVec]
  μIso_hom_natural_right {X Y} X' f := by
    apply FGFreeMod.hom_ext_apply
    rintro ⟨u, v⟩
    let u' : Fin X'.val → R := u
    let v' : Fin X.val → R := v
    let f' : Matrix (Fin Y.val) (Fin X.val) R := f
    change Fin.append u' (Matrix.toLin' f' v') =
      Matrix.toLin' (addTensor (1 : Matrix (Fin X'.val) (Fin X'.val) R) f') (Fin.append u' v')
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, addTensor_mulVec_append, Matrix.one_mulVec]
  associativity X Y Z := by
    cases X with | mk m =>
    cases Y with | mk n =>
    cases Z with | mk k =>
    apply FGFreeMod.hom_ext_apply
    rintro ⟨⟨u, v⟩, w⟩
    let u' : Fin m → R := u
    let v' : Fin n → R := v
    let w' : Fin k → R := w
    funext i
    let i' : Fin (m + (n + k)) := i
    change ((matAddToFGFreeMod R).map
        (eqToHom (PROP.obj_ext (MatAddPROP R) (Nat.add_assoc m n k)))).hom
        (Fin.append (Fin.append u' v') w') i' =
      Fin.append u' (Fin.append v' w') i'
    rw [matAddToFGFreeMod_map_eqToHom]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂₃ => ?_) i'
    · have hcast :
          Fin.cast (Nat.add_assoc m n k).symm (Fin.castAdd (n + k) i₁) =
            Fin.castAdd k (Fin.castAdd n i₁) := by
        apply Fin.ext; simp
      rw [hcast]
      simp
    · refine Fin.addCases (fun i₂ => ?_) (fun i₃ => ?_) i₂₃
      · have hcast :
            Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.castAdd k i₂)) =
              Fin.castAdd k (Fin.natAdd m i₂) := by
          apply Fin.ext; simp
        rw [hcast]
        simp
      · have hcast :
            Fin.cast (Nat.add_assoc m n k).symm (Fin.natAdd m (Fin.natAdd n i₃)) =
              Fin.natAdd (m + n) i₃ := by
          apply Fin.ext; simp [Nat.add_assoc]
        rw [hcast]
        simp
  left_unitality X := by
    cases X with | mk m =>
    apply FGFreeMod.hom_ext_apply
    rintro ⟨_, v⟩
    let v' : Fin m → R := v
    funext i
    change v' i = ((matAddToFGFreeMod R).map
        (eqToHom (PROP.obj_ext (MatAddPROP R) (Nat.zero_add m)))).hom
        (Fin.append Fin.elim0 v') i
    rw [matAddToFGFreeMod_map_eqToHom]
    have hcast : Fin.cast (Nat.zero_add m).symm i = Fin.natAdd 0 i := by
      apply Fin.ext; simp
    rw [hcast]
    simp
  right_unitality X := by
    cases X with | mk m =>
    apply FGFreeMod.hom_ext_apply
    rintro ⟨u, _⟩
    let u' : Fin m → R := u
    funext i
    change u' i = ((matAddToFGFreeMod R).map
        (eqToHom (PROP.obj_ext (MatAddPROP R) (Nat.add_zero m)))).hom
        (Fin.append u' Fin.elim0) i
    rw [matAddToFGFreeMod_map_eqToHom]
    have hcast : Fin.cast (Nat.add_zero m).symm i = Fin.castAdd 0 i := by
      apply Fin.ext; simp
    rw [hcast]
    simp

noncomputable instance : (matAddToFGFreeMod R).Monoidal :=
  (matAddToFGFreeModCoreMonoidal R).toMonoidal

noncomputable instance : (matAddToFGFreeMod R).Braided where
  braided X Y := by
    cases X with | mk m =>
    cases Y with | mk n =>
    apply FGFreeMod.hom_ext_apply
    rintro ⟨u, v⟩
    let u' : Fin m → R := u
    let v' : Fin n → R := v
    change Matrix.toLin' (addBraid R m n) (Fin.append u' v') = Fin.append v' u'
    rw [Matrix.toLin'_apply, addBraid_mulVec_append]

end MatAddEquivalence

/-! ### 4. PID Closure: Submodules, Kernels, Ranges, Pullbacks, and Short Exact Splitting -/

namespace FGFreeMod

section PIDClosure

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Every submodule `N` of `X : FGFreeMod.{u} R` over a PID admits a finite `Fin`-indexed basis
via `Submodule.basisOfPid`. -/
noncomputable def submoduleBasis (X : FGFreeMod.{u} R) (N : Submodule R X) :
    Σ n : ℕ, Module.Basis (Fin n) R N :=
  Submodule.basisOfPid (finBasis X) N

/-- Over a PID, any submodule of `X : FGFreeMod.{u} R` is finitely generated. -/
theorem submodule_finite (X : FGFreeMod.{u} R) (N : Submodule R X) : Module.Finite R N :=
  Module.Finite.of_basis (submoduleBasis X N).2

/-- Over a PID, any submodule of `X : FGFreeMod.{u} R` is free. -/
theorem submodule_free (X : FGFreeMod.{u} R) (N : Submodule R X) : Module.Free R N :=
  Module.Free.of_basis (submoduleBasis X N).2

/-- A submodule `N` of `X : FGFreeMod.{u} R` as an object of `FGFreeMod.{u} R`. -/
noncomputable def submodule (X : FGFreeMod.{u} R) (N : Submodule R X) : FGFreeMod.{u} R :=
  letI : Module.Finite R N := submodule_finite X N
  letI : Module.Free R N := submodule_free X N
  of R N

/-- The canonical inclusion morphism `FGFreeMod.submodule X N ⟶ X`. -/
noncomputable def submoduleSubtype (X : FGFreeMod.{u} R) (N : Submodule R X) :
    submodule X N ⟶ X :=
  ofHom N.subtype

@[simp]
theorem submoduleSubtype_apply (X : FGFreeMod.{u} R) (N : Submodule R X) (x : N) :
    (submoduleSubtype X N).hom x = x.1 :=
  rfl

/-! #### Kernels in `FGFreeMod.{u} R` -/

/-- The kernel `LinearMap.ker f.hom` of a morphism `f : X ⟶ Y` as an object of `FGFreeMod.{u} R`. -/
noncomputable def ker {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) : FGFreeMod.{u} R :=
  submodule X (LinearMap.ker f.hom)

/-- The canonical kernel inclusion `FGFreeMod.ker f ⟶ X`. -/
noncomputable def kerι {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) : ker f ⟶ X :=
  submoduleSubtype X (LinearMap.ker f.hom)

@[simp]
theorem kerι_apply {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (x : LinearMap.ker f.hom) :
    (kerι f).hom x = x.1 :=
  rfl

theorem kerι_comp {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    kerι f ≫ f = ofHom 0 := by
  apply hom_ext_apply
  intro x
  exact x.2

/-- Universal lift into `FGFreeMod.ker f` for any morphism `g : W ⟶ X` annihilated by `f`. -/
noncomputable def kerLift {W X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (g : W ⟶ X)
    (hg : ∀ w, f.hom (g.hom w) = 0) : W ⟶ ker f :=
  ofHom (g.hom.codRestrict (LinearMap.ker f.hom) fun w => hg w)

@[simp]
theorem kerLift_comp {W X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (g : W ⟶ X)
    (hg : ∀ w, f.hom (g.hom w) = 0) :
    kerLift f g hg ≫ kerι f = g :=
  hom_ext_apply fun _ => rfl

theorem ker_hom_ext {W X Y : FGFreeMod.{u} R} {f : X ⟶ Y} {h₁ h₂ : W ⟶ ker f}
    (h : h₁ ≫ kerι f = h₂ ≫ kerι f) : h₁ = h₂ := by
  apply hom_ext_apply
  intro w
  apply Subtype.ext
  exact congrArg (fun k : W ⟶ X => k.hom w) h

/-! #### Ranges / Images in `FGFreeMod.{u} R` -/

/-- The range `LinearMap.range f.hom` of a morphism `f : X ⟶ Y` as an object of
`FGFreeMod.{u} R`. -/
noncomputable def range {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) : FGFreeMod.{u} R :=
  submodule Y (LinearMap.range f.hom)

/-- The canonical inclusion `FGFreeMod.range f ⟶ Y`. -/
noncomputable def rangeι {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) : range f ⟶ Y :=
  submoduleSubtype Y (LinearMap.range f.hom)

/-- The canonical surjection `X ⟶ FGFreeMod.range f`. -/
noncomputable def rangeFactor {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) : X ⟶ range f :=
  ofHom f.hom.rangeRestrict

@[simp]
theorem rangeFactor_comp_rangeι {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    rangeFactor f ≫ rangeι f = f :=
  hom_ext_apply fun _ => rfl

theorem rangeFactor_surjective {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    Function.Surjective (rangeFactor f).hom := by
  rintro ⟨y, x, rfl⟩
  exact ⟨x, rfl⟩

theorem rangeι_injective {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    Function.Injective (rangeι f).hom :=
  Subtype.val_injective

/-! #### Short Exact Splitting (`FGFreeMod.imageSplit`) -/

/-- A linear section `LinearMap.range f.hom →ₗ[R] X` of `f : X ⟶ Y`, built by lifting a finite
basis of `LinearMap.range f.hom` (from `Submodule.basisOfPid`) to preimages in `X`. -/
noncomputable def rangeSection {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    LinearMap.range f.hom →ₗ[R] X :=
  let bI := (submoduleBasis Y (LinearMap.range f.hom)).2
  bI.constr R fun i => (bI i).2.choose

/-- `rangeSection f` is a right inverse to `f.hom` on `LinearMap.range f.hom`. -/
@[simp]
theorem apply_rangeSection {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (y : LinearMap.range f.hom) :
    f.hom (rangeSection f y) = y.1 := by
  let bI := (submoduleBasis Y (LinearMap.range f.hom)).2
  have hlin : f.hom.comp (rangeSection f) = (LinearMap.range f.hom).subtype := by
    apply bI.ext
    intro i
    change f.hom (bI.constr R (fun j => (bI j).2.choose) (bI i)) = (bI i).1
    rw [Module.Basis.constr_basis]
    exact (bI i).2.choose_spec
  exact congrArg (fun g => g y) hlin

/-- Short exact splitting over a PID: for any morphism `f : X ⟶ Y` in `FGFreeMod.{u} R`,
`X ≃ₗ[R] LinearMap.ker f.hom × LinearMap.range f.hom`. -/
noncomputable def imageSplit {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    X ≃ₗ[R] LinearMap.ker f.hom × LinearMap.range f.hom :=
  let toKer : X →ₗ[R] LinearMap.ker f.hom :=
    (LinearMap.id - (rangeSection f).comp f.hom.rangeRestrict).codRestrict (LinearMap.ker f.hom)
      fun x => by
        simp [LinearMap.mem_ker]
  { toLinearMap := LinearMap.prod toKer f.hom.rangeRestrict
    invFun := fun p => p.1.1 + rangeSection f p.2
    left_inv := fun x => by
      change (x - rangeSection f ⟨f.hom x, ⟨x, rfl⟩⟩) + rangeSection f ⟨f.hom x, ⟨x, rfl⟩⟩ = x
      exact sub_add_cancel _ _
    right_inv := fun ⟨k, y⟩ => by
      have hfk : f.hom k.1 = 0 := k.2
      have himg : (⟨f.hom (k.1 + rangeSection f y), ⟨k.1 + rangeSection f y, rfl⟩⟩ :
          LinearMap.range f.hom) = y := by
        apply Subtype.ext
        simp [hfk]
      apply Prod.ext
      · apply Subtype.ext
        change (k.1 + rangeSection f y) -
            rangeSection f ⟨f.hom (k.1 + rangeSection f y), ⟨k.1 + rangeSection f y, rfl⟩⟩ = k.1
        rw [himg]
        exact add_sub_cancel_right _ _
      · exact himg }

@[simp]
theorem imageSplit_symm_apply {X Y : FGFreeMod.{u} R} (f : X ⟶ Y)
    (k : LinearMap.ker f.hom) (y : LinearMap.range f.hom) :
    (imageSplit f).symm (k, y) = k.1 + rangeSection f y :=
  rfl

@[simp]
theorem apply_imageSplit_symm {X Y : FGFreeMod.{u} R} (f : X ⟶ Y)
    (k : LinearMap.ker f.hom) (y : LinearMap.range f.hom) :
    f.hom ((imageSplit f).symm (k, y)) = y.1 := by
  rw [imageSplit_symm_apply, map_add, k.2, zero_add, apply_rangeSection]

@[simp]
theorem imageSplit_symm_ker {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) (k : LinearMap.ker f.hom) :
    (imageSplit f).symm (k, 0) = k.1 := by
  simp

/-- Categorical form of `imageSplit`: `X ≅ FGFreeMod.ker f ⊗ FGFreeMod.range f`. -/
noncomputable def imageSplitIso {X Y : FGFreeMod.{u} R} (f : X ⟶ Y) :
    X ≅ ker f ⊗ range f :=
  linearEquivToIso (imageSplit f)

/-! #### Pullbacks in `FGFreeMod.{u} R` (and `ModuleCat.{u} R`) -/

/-- Pullback object `{(x, y) ∈ X × Y | f x = g y}` in `FGFreeMod.{u} R` over a PID. -/
noncomputable def pullback {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) : FGFreeMod.{u} R :=
  submodule (X ⊗ Y) (pullbackSubmodule f g)

/-- First projection `FGFreeMod.pullback f g ⟶ X`. -/
noncomputable def pullbackFst {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ⟶ X :=
  ofHom ((LinearMap.fst R X Y).comp (pullbackSubmodule f g).subtype)

/-- Second projection `FGFreeMod.pullback f g ⟶ Y`. -/
noncomputable def pullbackSnd {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullback f g ⟶ Y :=
  ofHom ((LinearMap.snd R X Y).comp (pullbackSubmodule f g).subtype)

@[simp]
theorem pullbackFst_apply {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : pullbackSubmodule f g) :
    (pullbackFst f g).hom p = p.1.1 :=
  rfl

@[simp]
theorem pullbackSnd_apply {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : pullbackSubmodule f g) :
    (pullbackSnd f g).hom p = p.1.2 :=
  rfl

/-- Commutativity of the pullback square in `FGFreeMod.{u} R`. -/
theorem pullback_condition {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    pullbackFst f g ≫ f = pullbackSnd f g ≫ g := by
  apply hom_ext_apply
  intro p
  exact (mem_pullbackSubmodule f g p.1).mp p.2

/-- Universal lift into `FGFreeMod.pullback f g`. -/
noncomputable def pullbackLift {W X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : W ⟶ X) (q : W ⟶ Y) (h : p ≫ f = q ≫ g) : W ⟶ pullback f g :=
  ofHom ((LinearMap.prod p.hom q.hom).codRestrict (pullbackSubmodule f g) fun w => by
    rw [mem_pullbackSubmodule]
    exact congrArg (fun k : W ⟶ Z => k.hom w) h)

@[simp]
theorem pullbackLift_fst {W X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : W ⟶ X) (q : W ⟶ Y) (h : p ≫ f = q ≫ g) :
    pullbackLift f g p q h ≫ pullbackFst f g = p :=
  hom_ext_apply fun _ => rfl

@[simp]
theorem pullbackLift_snd {W X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : W ⟶ X) (q : W ⟶ Y) (h : p ≫ f = q ≫ g) :
    pullbackLift f g p q h ≫ pullbackSnd f g = q :=
  hom_ext_apply fun _ => rfl

theorem pullback_hom_ext {W X Y Z : FGFreeMod.{u} R} {f : X ⟶ Z} {g : Y ⟶ Z}
    {h₁ h₂ : W ⟶ pullback f g}
    (hfst : h₁ ≫ pullbackFst f g = h₂ ≫ pullbackFst f g)
    (hsnd : h₁ ≫ pullbackSnd f g = h₂ ≫ pullbackSnd f g) : h₁ = h₂ := by
  apply hom_ext_apply
  intro w
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun k : W ⟶ X => k.hom w) hfst
  · exact congrArg (fun k : W ⟶ Y => k.hom w) hsnd

/-- Explicit universal property of `FGFreeMod.pullback f g` in `FGFreeMod.{u} R`. -/
theorem pullback_existsUnique {W X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z)
    (p : W ⟶ X) (q : W ⟶ Y) (h : p ≫ f = q ≫ g) :
    ∃! u : W ⟶ pullback f g, u ≫ pullbackFst f g = p ∧ u ≫ pullbackSnd f g = q :=
  ⟨pullbackLift f g p q h, ⟨pullbackLift_fst f g p q h, pullbackLift_snd f g p q h⟩,
    fun _ hu => pullback_hom_ext (hu.1.trans (pullbackLift_fst f g p q h).symm)
      (hu.2.trans (pullbackLift_snd f g p q h).symm)⟩

/-- `FGFreeMod.pullback f g` satisfies `CategoryTheory.IsPullback` in `FGFreeMod.{u} R`. -/
theorem isPullback {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback (pullbackFst f g) (pullbackSnd f g) f g := by
  refine ⟨⟨pullback_condition f g⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => pullbackLift f g s.fst s.snd s.condition)
    (fun s => pullbackLift_fst f g s.fst s.snd s.condition)
    (fun s => pullbackLift_snd f g s.fst s.snd s.condition)
    (fun s m hfst hsnd => pullback_hom_ext
      (hfst.trans (pullbackLift_fst f g s.fst s.snd s.condition).symm)
      (hsnd.trans (pullbackLift_snd f g s.fst s.snd s.condition).symm))⟩⟩

/-- `FGFreeMod.pullback f g` is also a pullback in `ModuleCat.{u} R` (so `FGFreeMod.forget R`
preserves these pullbacks and matches the pullback in `ModuleCat.{u} R`). -/
theorem isPullback_moduleCat {X Y Z : FGFreeMod.{u} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsPullback ((forget R).map (pullbackFst f g)) ((forget R).map (pullbackSnd f g))
      ((forget R).map f) ((forget R).map g) := by
  refine ⟨⟨pullback_condition f g⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => ModuleCat.ofHom
      ((LinearMap.prod s.fst.hom s.snd.hom).codRestrict (pullbackSubmodule f g) fun w => by
        rw [mem_pullbackSubmodule]
        exact congrArg (fun k : s.pt ⟶ Z.carrier => k.hom w) s.condition))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (fun _ => ModuleCat.hom_ext (LinearMap.ext fun _ => rfl))
    (fun s m hfst hsnd => ModuleCat.hom_ext (LinearMap.ext fun w => by
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg (fun k : s.pt ⟶ X.carrier => k.hom w) hfst
      · exact congrArg (fun k : s.pt ⟶ Y.carrier => k.hom w) hsnd))⟩⟩

end PIDClosure

end FGFreeMod

end CoherenceTheorems

/-! ### 5. Matrix PID Kernel/Image Splitting & Matrix PID Pullbacks -/

namespace Matrix

open CoherenceTheorems

section PIDMatrices

variable {R : Type u} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Bundled data for the PID kernel/image column splitting of a matrix
`A : Matrix (Fin m) (Fin n) R`. -/
structure PIDKernelSplitData {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) where
  /-- Rank of `ker A.mulVec`. -/
  r : ℕ
  /-- Rank of `range A.mulVec`. -/
  s : ℕ
  /-- Rank-nullity identity `r + s = n`. -/
  rank_eq : r + s = n
  /-- Change-of-basis invertible matrix `U ∈ GL_n(R)`. -/
  U : (Matrix (Fin n) (Fin n) R)ˣ
  /-- Injective matrix `B : Matrix (Fin m) (Fin s) R` forming the last `s` columns of `A * U`. -/
  B : Matrix (Fin m) (Fin s) R
  /-- `B.mulVec` is injective. -/
  B_injective : Function.Injective B.mulVec
  /-- The first `r` columns of `A * U.val` vanish. -/
  mul_left_zero :
    ∀ (i : Fin m) (j : Fin r), (A * U.val) i (Fin.cast rank_eq (Fin.castAdd s j)) = 0
  /-- The last `s` columns of `A * U.val` equal `B`. -/
  mul_right_eq :
    ∀ (i : Fin m) (j : Fin s), (A * U.val) i (Fin.cast rank_eq (Fin.natAdd r j)) = B i j
  /-- Explicit basis of `LinearMap.ker A.mulVecLin` given by the first `r` columns of `U.val`. -/
  kerBasis : Module.Basis (Fin r) R (LinearMap.ker A.mulVecLin)
  /-- Each basis vector of `kerBasis` equals the corresponding first-`r` column of `U.val`. -/
  kerBasis_eq_col :
    ∀ (j : Fin r) (i : Fin n),
      (kerBasis j : Fin n → R) i = U.val i (Fin.cast rank_eq (Fin.castAdd s j))

/-- Construct the PID kernel/image splitting of any matrix `A : Matrix (Fin m) (Fin n) R` via
`FGFreeMod.imageSplit` and `Submodule.basisOfPid`. -/
noncomputable def pidKernelSplitData {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    PIDKernelSplitData A := by
  let X : FGFreeMod.{u} R := FGFreeMod.of R (Fin n → R)
  let Y : FGFreeMod.{u} R := FGFreeMod.of R (Fin m → R)
  let f : X ⟶ Y := FGFreeMod.ofHom (Matrix.toLin' A)
  let kerData := FGFreeMod.submoduleBasis X (LinearMap.ker f.hom)
  let r : ℕ := kerData.1
  let bK : Module.Basis (Fin r) R (LinearMap.ker f.hom) := kerData.2
  let rngData := FGFreeMod.submoduleBasis Y (LinearMap.range f.hom)
  let s : ℕ := rngData.1
  let bI : Module.Basis (Fin s) R (LinearMap.range f.hom) := rngData.2
  let e : (Fin n → R) ≃ₗ[R] LinearMap.ker f.hom × LinearMap.range f.hom :=
    FGFreeMod.imageSplit f
  let bProd : Module.Basis (Fin (r + s)) R (LinearMap.ker f.hom × LinearMap.range f.hom) :=
    (bK.prod bI).reindex finSumFinEquiv
  let bX : Module.Basis (Fin (r + s)) R (Fin n → R) := bProd.map e.symm
  have hrank : r + s = n := by
    have heq := Fintype.card_eq.mpr ⟨bX.indexEquiv (Pi.basisFun R (Fin n))⟩
    simpa using heq
  let bN : Module.Basis (Fin n) R (Fin n → R) := bX.reindex (finCongr hrank)
  let Φ : (Fin n → R) ≃ₗ[R] (Fin n → R) :=
    (Pi.basisFun R (Fin n)).equiv bN (Equiv.refl (Fin n))
  let Uval : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' Φ.toLinearMap
  let Uinv : Matrix (Fin n) (Fin n) R := LinearMap.toMatrix' Φ.symm.toLinearMap
  let U : (Matrix (Fin n) (Fin n) R)ˣ :=
    { val := Uval
      inv := Uinv
      val_inv := by
        rw [← LinearMap.toMatrix'_comp]
        have hcomp : Φ.toLinearMap.comp Φ.symm.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => Φ.apply_symm_apply x
        rw [hcomp, LinearMap.toMatrix'_id]
      inv_val := by
        rw [← LinearMap.toMatrix'_comp]
        have hcomp : Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id :=
          LinearMap.ext fun x => Φ.symm_apply_apply x
        rw [hcomp, LinearMap.toMatrix'_id] }
  let B : Matrix (Fin m) (Fin s) R := Matrix.of fun i j => (bI j).1 i
  have hUcol : ∀ (j : Fin n), (fun i => U.val i j) = bN j := by
    intro j
    funext i
    change Uval i j = bN j i
    have h1 : (Uval *ᵥ Pi.single j (1 : R)) i = Uval i j := by simp
    rw [← h1]
    have h2 : Matrix.toLin' Uval (Pi.single j (1 : R)) = Φ (Pi.single j (1 : R)) := by
      simp [Uval]
    have h3 : Φ (Pi.single j (1 : R)) = bN j := by
      have hstd : (Pi.basisFun R (Fin n)) j = Pi.single j (1 : R) := by
        simp [Pi.basisFun_apply]
      rw [← hstd]
      exact (Pi.basisFun R (Fin n)).equiv_apply (b' := bN) (e := Equiv.refl (Fin n)) j
    rw [← Matrix.toLin'_apply, h2, h3]
  have hbN_left : ∀ j : Fin r, bN (Fin.cast hrank (Fin.castAdd s j)) = (bK j).1 := by
    intro j
    have hfin : (finCongr hrank).symm (Fin.cast hrank (Fin.castAdd s j)) = Fin.castAdd s j := by
      apply Fin.ext; simp
    simp only [bN, bX, bProd, Module.Basis.reindex_apply, Module.Basis.map_apply, hfin,
      finSumFinEquiv_symm_apply_castAdd, Module.Basis.prod_apply]
    exact FGFreeMod.imageSplit_symm_ker f (bK j)
  have hbN_right : ∀ j : Fin s,
      bN (Fin.cast hrank (Fin.natAdd r j)) = e.symm (0, bI j) := by
    intro j
    have hfin : (finCongr hrank).symm (Fin.cast hrank (Fin.natAdd r j)) = Fin.natAdd r j := by
      apply Fin.ext; simp
    simp only [bN, bX, bProd, Module.Basis.reindex_apply, Module.Basis.map_apply, hfin,
      finSumFinEquiv_symm_apply_natAdd, Module.Basis.prod_apply]
    rfl
  have hAU_col : ∀ (j : Fin n) (i : Fin m), (A * U.val) i j = (A *ᵥ bN j) i := by
    intro j i
    have h1 : ((A * U.val) *ᵥ Pi.single j (1 : R)) i = (A * U.val) i j := by simp
    rw [← h1, ← Matrix.mulVec_mulVec]
    have h2 : U.val *ᵥ Pi.single j (1 : R) = bN j := by
      funext k
      have hk : (U.val *ᵥ Pi.single j (1 : R)) k = U.val k j := by simp
      rw [hk]
      exact congrFun (hUcol j) k
    rw [h2]
  have hB_mulVec : ∀ v : Fin s → R, B *ᵥ v = (∑ j : Fin s, v j • bI j).1 := by
    intro v
    funext i
    simp only [B, Matrix.mulVec, dotProduct, Matrix.of_apply, Submodule.coe_sum,
      SetLike.val_smul]
    change ∑ j : Fin s, (bI j).1 i * v j = (∑ j : Fin s, v j • ((bI j).1 : Fin m → R)) i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hB_inj : Function.Injective B.mulVec := by
    intro v₁ v₂ hv
    have hv' : (∑ j : Fin s, v₁ j • bI j) = ∑ j : Fin s, v₂ j • bI j :=
      Subtype.ext (by rw [← hB_mulVec v₁, ← hB_mulVec v₂, hv])
    have hlin := bI.linearIndependent
    have h0 : ∑ j : Fin s, (v₁ j - v₂ j) • bI j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, hv', sub_self]
    have hzero := (Fintype.linearIndependent_iff.mp hlin) (fun j => v₁ j - v₂ j) h0
    funext j
    exact sub_eq_zero.mp (hzero j)
  exact
    { r := r
      s := s
      rank_eq := hrank
      U := U
      B := B
      B_injective := hB_inj
      mul_left_zero := fun i j => by
        rw [hAU_col, hbN_left]
        have hk : A *ᵥ (bK j).1 = 0 := by
          rw [← Matrix.toLin'_apply]
          exact (bK j).2
        exact congrFun hk i
      mul_right_eq := fun i j => by
        rw [hAU_col, hbN_right]
        have hf : A *ᵥ e.symm (0, bI j) = (bI j).1 := by
          rw [← Matrix.toLin'_apply]
          exact FGFreeMod.apply_imageSplit_symm f 0 (bI j)
        exact congrFun hf i
      kerBasis := bK
      kerBasis_eq_col := fun j i => by
        have hcol := congrFun (hUcol (Fin.cast hrank (Fin.castAdd s j))) i
        rw [hcol, hbN_left]
        rfl }

/-- **Matrix PID kernel & image splitting**: for any matrix `A : Matrix (Fin m) (Fin n) R` over a
PID `R`, there exist `r s : ℕ` with `h : r + s = n`, an invertible matrix
`U : (Matrix (Fin n) (Fin n) R)ˣ`, and an injective matrix `B : Matrix (Fin m) (Fin s) R`
(`Function.Injective B.mulVec`) such that:
* the first `r` columns of `A * U.val` are zero,
* the last `s` columns of `A * U.val` equal `B`, and
* the first `r` columns of `U.val` form a basis of `LinearMap.ker A.mulVecLin`. -/
theorem pidKernelSplit {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ∃ (r s : ℕ) (h : r + s = n) (U : (Matrix (Fin n) (Fin n) R)ˣ)
      (B : Matrix (Fin m) (Fin s) R),
      Function.Injective B.mulVec ∧
      (∀ (i : Fin m) (j : Fin r), (A * U.val) i (Fin.cast h (Fin.castAdd s j)) = 0) ∧
      (∀ (i : Fin m) (j : Fin s), (A * U.val) i (Fin.cast h (Fin.natAdd r j)) = B i j) ∧
      LinearIndependent R (fun j : Fin r => fun i => U.val i (Fin.cast h (Fin.castAdd s j))) ∧
      Submodule.span R
        (Set.range (fun j : Fin r => fun i => U.val i (Fin.cast h (Fin.castAdd s j)))) =
        LinearMap.ker A.mulVecLin := by
  let d := pidKernelSplitData A
  refine ⟨d.r, d.s, d.rank_eq, d.U, d.B, d.B_injective, d.mul_left_zero, d.mul_right_eq, ?_, ?_⟩
  · have hfun : (fun j : Fin d.r => fun i => d.U.val i (Fin.cast d.rank_eq (Fin.castAdd d.s j))) =
        (LinearMap.ker A.mulVecLin).subtype ∘ d.kerBasis := by
      funext j i
      exact (d.kerBasis_eq_col j i).symm
    rw [hfun]
    exact d.kerBasis.linearIndependent.map' (LinearMap.ker A.mulVecLin).subtype
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  · have hfun : (fun j : Fin d.r => fun i => d.U.val i (Fin.cast d.rank_eq (Fin.castAdd d.s j))) =
        (LinearMap.ker A.mulVecLin).subtype ∘ d.kerBasis := by
      funext j i
      exact (d.kerBasis_eq_col j i).symm
    rw [hfun, Set.range_comp, ← Submodule.map_span, d.kerBasis.span_eq, Submodule.map_top,
      Submodule.range_subtype]

/-- Bundled data for a PID pullback of a cospan of matrices `A : Matrix (Fin z) (Fin m) R` and
`B : Matrix (Fin z) (Fin n) R`. -/
structure PIDPullbackData {z m n : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R) where
  /-- Rank of the pullback module. -/
  r : ℕ
  /-- Left projection matrix `C : Matrix (Fin m) (Fin r) R`. -/
  C : Matrix (Fin m) (Fin r) R
  /-- Right projection matrix `D : Matrix (Fin n) (Fin r) R`. -/
  D : Matrix (Fin n) (Fin r) R
  /-- Commutativity `A * C = B * D`. -/
  condition : A * C = B * D
  /-- Pullback universal property in `MatAddPROP R`. -/
  existsUnique :
    ∀ {k : ℕ} (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin n) (Fin k) R),
      A * P = B * Q → ∃! H : Matrix (Fin r) (Fin k) R, C * H = P ∧ D * H = Q

/-- Construct a PID pullback of `(A, B)` in `MatAddPROP R` by transporting `FGFreeMod.pullback`
back along the fully faithful functor `matAddToFGFreeMod R`. -/
noncomputable def pidPullbackData {z m n : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R) :
    PIDPullbackData A B := by
  let A_hom : (⟨m⟩ : (MatAddPROP R).Obj) ⟶ ⟨z⟩ := A
  let B_hom : (⟨n⟩ : (MatAddPROP R).Obj) ⟶ ⟨z⟩ := B
  let f : (matAddToFGFreeMod R).obj ⟨m⟩ ⟶ (matAddToFGFreeMod R).obj ⟨z⟩ :=
    (matAddToFGFreeMod R).map A_hom
  let g : (matAddToFGFreeMod R).obj ⟨n⟩ ⟶ (matAddToFGFreeMod R).obj ⟨z⟩ :=
    (matAddToFGFreeMod R).map B_hom
  let Pobj : FGFreeMod.{u} R := FGFreeMod.pullback f g
  let e : (matAddToFGFreeMod R).obj ⟨Pobj.finRank⟩ ≅ Pobj := FGFreeMod.isoFin Pobj
  let C_hom : (⟨Pobj.finRank⟩ : (MatAddPROP R).Obj) ⟶ ⟨m⟩ :=
    (fullyFaithfulMatAddToFGFreeMod R).preimage (e.hom ≫ FGFreeMod.pullbackFst f g)
  let D_hom : (⟨Pobj.finRank⟩ : (MatAddPROP R).Obj) ⟶ ⟨n⟩ :=
    (fullyFaithfulMatAddToFGFreeMod R).preimage (e.hom ≫ FGFreeMod.pullbackSnd f g)
  have hC : (matAddToFGFreeMod R).map C_hom = e.hom ≫ FGFreeMod.pullbackFst f g :=
    (fullyFaithfulMatAddToFGFreeMod R).map_preimage _
  have hD : (matAddToFGFreeMod R).map D_hom = e.hom ≫ FGFreeMod.pullbackSnd f g :=
    (fullyFaithfulMatAddToFGFreeMod R).map_preimage _
  have hcond : C_hom ≫ A_hom = D_hom ≫ B_hom := by
    apply (matAddToFGFreeMod_map_eq_iff R (C_hom ≫ A_hom) (D_hom ≫ B_hom)).mp
    rw [Functor.map_comp, Functor.map_comp, hC, hD, Category.assoc, Category.assoc]
    exact congrArg (e.hom ≫ ·) (FGFreeMod.pullback_condition f g)
  refine ⟨Pobj.finRank, C_hom, D_hom, hcond, ?_⟩
  intro k P Q hPQ
  let P_hom : (⟨k⟩ : (MatAddPROP R).Obj) ⟶ ⟨m⟩ := P
  let Q_hom : (⟨k⟩ : (MatAddPROP R).Obj) ⟶ ⟨n⟩ := Q
  have hPQ_cat : P_hom ≫ A_hom = Q_hom ≫ B_hom := hPQ
  have hPQ' : (matAddToFGFreeMod R).map P_hom ≫ f = (matAddToFGFreeMod R).map Q_hom ≫ g := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (matAddToFGFreeMod R).map hPQ_cat
  let u : (matAddToFGFreeMod R).obj ⟨k⟩ ⟶ Pobj :=
    FGFreeMod.pullbackLift f g ((matAddToFGFreeMod R).map P_hom)
      ((matAddToFGFreeMod R).map Q_hom) hPQ'
  let H_hom : (⟨k⟩ : (MatAddPROP R).Obj) ⟶ ⟨Pobj.finRank⟩ :=
    (fullyFaithfulMatAddToFGFreeMod R).preimage (u ≫ e.inv)
  have hH : (matAddToFGFreeMod R).map H_hom = u ≫ e.inv :=
    (fullyFaithfulMatAddToFGFreeMod R).map_preimage _
  refine ⟨H_hom, ⟨?_, ?_⟩, ?_⟩
  · change H_hom ≫ C_hom = P_hom
    apply (matAddToFGFreeMod_map_eq_iff R (H_hom ≫ C_hom) P_hom).mp
    rw [Functor.map_comp, hH, hC, Category.assoc, Iso.inv_hom_id_assoc]
    exact FGFreeMod.pullbackLift_fst f g _ _ hPQ'
  · change H_hom ≫ D_hom = Q_hom
    apply (matAddToFGFreeMod_map_eq_iff R (H_hom ≫ D_hom) Q_hom).mp
    rw [Functor.map_comp, hH, hD, Category.assoc, Iso.inv_hom_id_assoc]
    exact FGFreeMod.pullbackLift_snd f g _ _ hPQ'
  · intro H' ⟨hCH', hDH'⟩
    let H'_hom : (⟨k⟩ : (MatAddPROP R).Obj) ⟶ ⟨Pobj.finRank⟩ := H'
    have hCH'_cat : H'_hom ≫ C_hom = P_hom := hCH'
    have hDH'_cat : H'_hom ≫ D_hom = Q_hom := hDH'
    change H'_hom = H_hom
    apply (matAddToFGFreeMod_map_eq_iff R H'_hom H_hom).mp
    rw [hH]
    have hCH'' : (matAddToFGFreeMod R).map H'_hom ≫ e.hom ≫ FGFreeMod.pullbackFst f g =
        (matAddToFGFreeMod R).map P_hom := by
      rw [← hC, ← Functor.map_comp]
      exact congrArg (matAddToFGFreeMod R).map hCH'_cat
    have hDH'' : (matAddToFGFreeMod R).map H'_hom ≫ e.hom ≫ FGFreeMod.pullbackSnd f g =
        (matAddToFGFreeMod R).map Q_hom := by
      rw [← hD, ← Functor.map_comp]
      exact congrArg (matAddToFGFreeMod R).map hDH'_cat
    have hEq : (matAddToFGFreeMod R).map H'_hom ≫ e.hom = u :=
      FGFreeMod.pullback_hom_ext
        (by rw [Category.assoc, hCH'', FGFreeMod.pullbackLift_fst])
        (by rw [Category.assoc, hDH'', FGFreeMod.pullbackLift_snd])
    calc
      (matAddToFGFreeMod R).map H'_hom
          = (matAddToFGFreeMod R).map H'_hom ≫ e.hom ≫ e.inv := by simp
      _ = u ≫ e.inv := by rw [← Category.assoc, hEq]

/-- Categorical `IsPullback` square in `(MatAddPROP R).Obj` for `pidPullbackData A B`. -/
theorem pidPullbackData_isPullback {z m n : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R) :
    let d := pidPullbackData A B
    @IsPullback (MatAddPROP R).Obj _ ⟨d.r⟩ ⟨m⟩ ⟨n⟩ ⟨z⟩ d.C d.D A B := by
  intro d
  refine ⟨⟨d.condition⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => (d.existsUnique s.fst s.snd s.condition).choose)
    (fun s => (d.existsUnique s.fst s.snd s.condition).choose_spec.1.1)
    (fun s => (d.existsUnique s.fst s.snd s.condition).choose_spec.1.2)
    (fun s H hC hD => (d.existsUnique s.fst s.snd s.condition).choose_spec.2 H ⟨hC, hD⟩)⟩⟩

/-- **Matrix PID pullback**: for any matrices `A : Matrix (Fin z) (Fin m) R` and
`B : Matrix (Fin z) (Fin n) R` over a PID `R`, there exist `r : ℕ`,
`C : Matrix (Fin m) (Fin r) R`, and `D : Matrix (Fin n) (Fin r) R` such that `A * C = B * D`
and `(C, D)` is a pullback of `(A, B)` in `MatAddPROP R`. -/
theorem pidPullback {z m n : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R) :
    ∃ (r : ℕ) (C : Matrix (Fin m) (Fin r) R) (D : Matrix (Fin n) (Fin r) R),
      A * C = B * D ∧
      ∀ {k : ℕ} (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin n) (Fin k) R),
        A * P = B * Q → ∃! H : Matrix (Fin r) (Fin k) R, C * H = P ∧ D * H = Q :=
  let d := pidPullbackData A B
  ⟨d.r, d.C, d.D, d.condition, d.existsUnique⟩

end PIDMatrices

end Matrix
