/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import CoherenceTheorems.CategoryTheory.Dagger

/-!
# Bundled PROPs and Dagger PROPs

A PROP (PROduct and Permutation category) is a strict symmetric monoidal category whose objects
are natural numbers `ℕ` with tensor product given by addition.

## Design choices
* **Bundled `PROP` structure**: Making `PROP` a bundled structure makes PROPs first-class values
  for Lack's *Composing PROPs* (distributive laws `P ; Q`) and PROP functors.
* **No global `Category ℕ` instance**: Every `P : PROP` exposes a thin tagged wrapper `P.Obj`
  carrying full Mathlib `Category`, `MonoidalCategory`, `BraidedCategory`, and
  `SymmetricCategory` instances, preventing collisions between distinct PROPs.
* **Mathlib `eqToIso` discipline**: Associators and unitors on `P.Obj` are `eqToIso`, so
  `pentagon` and `triangle` hold automatically and Mathlib's `monoidal` / `monoidal_coherence`
  tactics work out of the box.
-/

@[expose] public section

universe u u₁ u₂ u₃

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-- Transport a morphism in a `ℕ`-indexed family along domain and codomain equalities. -/
def homCast {Hom : ℕ → ℕ → Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : Hom m₁ n₁) : Hom m₂ n₂ :=
  hm ▸ hn ▸ f

@[simp]
theorem homCast_rfl {Hom : ℕ → ℕ → Type u} {m n : ℕ} (f : Hom m n) :
    homCast rfl rfl f = f :=
  rfl

@[simp]
theorem homCast_trans {Hom : ℕ → ℕ → Type u} {m₁ m₂ m₃ n₁ n₂ n₃ : ℕ}
    (hm₁ : m₁ = m₂) (hm₂ : m₂ = m₃) (hn₁ : n₁ = n₂) (hn₂ : n₂ = n₃) (f : Hom m₁ n₁) :
    homCast hm₂ hn₂ (homCast hm₁ hn₁ f) = homCast (hm₁.trans hm₂) (hn₁.trans hn₂) f := by
  subst hm₁; subst hm₂; subst hn₁; subst hn₂; rfl

theorem homCast_eq_iff {Hom : ℕ → ℕ → Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) {f : Hom m₁ n₁} {g : Hom m₂ n₂} :
    homCast hm hn f = g ↔ f = homCast hm.symm hn.symm g := by
  subst hm; subst hn; rfl

/-- A bundled PROP: a strict symmetric monoidal category whose objects are `ℕ` with tensor
product `m + n` and unit `0`. -/
structure PROP where
  /-- Morphisms from `m` wires to `n` wires. -/
  Hom : ℕ → ℕ → Type u
  /-- Identity on `n` wires. -/
  id : ∀ (n : ℕ), Hom n n
  /-- Sequential composition `f ≫ g`. -/
  comp : ∀ {m n k : ℕ}, Hom m n → Hom n k → Hom m k
  /-- Parallel composition (tensor product) `f ⊗ g`. -/
  tensor : ∀ {m₁ n₁ m₂ n₂ : ℕ}, Hom m₁ n₁ → Hom m₂ n₂ → Hom (m₁ + m₂) (n₁ + n₂)
  /-- Block wire swap `m + n ⟶ n + m`. -/
  braid : ∀ (m n : ℕ), Hom (m + n) (n + m)
  id_comp : ∀ {m n : ℕ} (f : Hom m n), comp (id m) f = f
  comp_id : ∀ {m n : ℕ} (f : Hom m n), comp f (id n) = f
  assoc : ∀ {m n k l : ℕ} (f : Hom m n) (g : Hom n k) (h : Hom k l),
    comp (comp f g) h = comp f (comp g h)
  tensor_id : ∀ (m n : ℕ), tensor (id m) (id n) = id (m + n)
  tensor_comp : ∀ {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (f₁ : Hom m₁ n₁) (g₁ : Hom n₁ k₁) (f₂ : Hom m₂ n₂) (g₂ : Hom n₂ k₂),
    comp (tensor f₁ f₂) (tensor g₁ g₂) = tensor (comp f₁ g₁) (comp f₂ g₂)
  tensor_assoc : ∀ {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : Hom m₁ n₁) (f₂ : Hom m₂ n₂) (f₃ : Hom m₃ n₃),
    homCast (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃) (tensor (tensor f₁ f₂) f₃) =
      tensor f₁ (tensor f₂ f₃)
  tensor_zero_left : ∀ {m n : ℕ} (f : Hom m n),
    homCast (Nat.zero_add m) (Nat.zero_add n) (tensor (id 0) f) = f
  tensor_zero_right : ∀ {m n : ℕ} (f : Hom m n),
    homCast (Nat.add_zero m) (Nat.add_zero n) (tensor f (id 0)) = f
  braid_natural : ∀ {m₁ n₁ m₂ n₂ : ℕ} (f : Hom m₁ n₁) (g : Hom m₂ n₂),
    comp (tensor f g) (braid n₁ n₂) = comp (braid m₁ m₂) (tensor g f)
  braid_symm : ∀ (m n : ℕ), comp (braid m n) (braid n m) = id (m + n)
  braid_hexagon : ∀ (m n k : ℕ),
    homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (braid m (n + k)) =
      comp (tensor (braid m n) (id k))
        (homCast (Nat.add_assoc n m k).symm rfl (tensor (id n) (braid m k)))

namespace PROP

/-- Tagged object wrapper for `P : PROP`, preventing global `Category ℕ` collisions. -/
structure Obj (_P : PROP.{u}) where
  val : ℕ
deriving DecidableEq

variable (P : PROP.{u})

/-- Construct an object of `P.Obj` from `n : ℕ`. -/
abbrev ofNat (n : ℕ) : P.Obj := ⟨n⟩

instance : Category.{u} P.Obj where
  Hom X Y := P.Hom X.val Y.val
  id X := P.id X.val
  comp f g := P.comp f g
  id_comp f := P.id_comp f
  comp_id f := P.comp_id f
  assoc f g h := P.assoc f g h

/-- Express `homCast` in `P` in terms of `CategoryTheory.eqToHom` on `P.Obj`. -/
theorem homCast_eq_eqToHom {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : P.Hom m₁ n₁) :
    (homCast hm hn f : (⟨m₂⟩ : P.Obj) ⟶ ⟨n₂⟩) =
      eqToHom (congrArg Obj.mk hm.symm) ≫ (f : (⟨m₁⟩ : P.Obj) ⟶ ⟨n₁⟩) ≫
        eqToHom (congrArg Obj.mk hn) := by
  subst hm
  subst hn
  simp [CategoryStruct.comp, CategoryStruct.id, P.id_comp, P.comp_id]

/-- Helper equality of objects in `P.Obj` from equality of underlying naturals. -/
theorem obj_ext {X Y : P.Obj} (h : X.val = Y.val) : X = Y := by
  cases X; cases Y; exact congrArg Obj.mk h

instance : MonoidalCategoryStruct P.Obj where
  tensorObj X Y := ⟨X.val + Y.val⟩
  whiskerLeft X _ _ f := P.tensor (P.id X.val) f
  whiskerRight f Y := P.tensor f (P.id Y.val)
  tensorHom f g := P.tensor f g
  tensorUnit := ⟨0⟩
  associator X Y Z := eqToIso (obj_ext P (Nat.add_assoc X.val Y.val Z.val))
  leftUnitor X := eqToIso (obj_ext P (Nat.zero_add X.val))
  rightUnitor X := eqToIso (obj_ext P (Nat.add_zero X.val))

theorem eqToHom_whiskerRight {P : PROP.{u}} {A B : P.Obj} (h : A = B) (C : P.Obj) :
    (eqToHom h ▷ C : A ⊗ C ⟶ B ⊗ C) = eqToHom (congrArg (· ⊗ C) h) := by
  subst h
  exact P.tensor_id A.val C.val

theorem eqToHom_whiskerLeft {P : PROP.{u}} (C : P.Obj) {A B : P.Obj} (h : A = B) :
    (C ◁ eqToHom h : C ⊗ A ⟶ C ⊗ B) = eqToHom (congrArg (C ⊗ ·) h) := by
  subst h
  exact P.tensor_id C.val A.val

instance : MonoidalCategory P.Obj :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun X Y => P.tensor_id X.val Y.val)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => P.tensor_comp f₁ g₁ f₂ g₂)
    (associator_naturality := fun {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ => by
      have h := P.tensor_assoc f₁ f₂ f₃
      rw [homCast_eq_eqToHom] at h
      change (P.tensor (P.tensor f₁ f₂) f₃ : ((X₁ ⊗ X₂) ⊗ X₃) ⟶ ((Y₁ ⊗ Y₂) ⊗ Y₃)) ≫
          eqToHom (obj_ext P (Nat.add_assoc Y₁.val Y₂.val Y₃.val)) =
        eqToHom (obj_ext P (Nat.add_assoc X₁.val X₂.val X₃.val)) ≫
          (P.tensor f₁ (P.tensor f₂ f₃) : (X₁ ⊗ (X₂ ⊗ X₃)) ⟶ (Y₁ ⊗ (Y₂ ⊗ Y₃)))
      have h' : eqToHom (obj_ext P (Nat.add_assoc X₁.val X₂.val X₃.val).symm) ≫
          (P.tensor (P.tensor f₁ f₂) f₃ : ((X₁ ⊗ X₂) ⊗ X₃) ⟶ ((Y₁ ⊗ Y₂) ⊗ Y₃)) ≫
          eqToHom (obj_ext P (Nat.add_assoc Y₁.val Y₂.val Y₃.val)) =
          (P.tensor f₁ (P.tensor f₂ f₃) : (X₁ ⊗ (X₂ ⊗ X₃)) ⟶ (Y₁ ⊗ (Y₂ ⊗ Y₃))) := h
      calc
        _ = eqToHom (obj_ext P (Nat.add_assoc X₁.val X₂.val X₃.val)) ≫
            eqToHom (obj_ext P (Nat.add_assoc X₁.val X₂.val X₃.val).symm) ≫
            (P.tensor (P.tensor f₁ f₂) f₃ : ((X₁ ⊗ X₂) ⊗ X₃) ⟶ ((Y₁ ⊗ Y₂) ⊗ Y₃)) ≫
            eqToHom (obj_ext P (Nat.add_assoc Y₁.val Y₂.val Y₃.val)) := by
              simp
        _ = _ := by rw [h'])
    (leftUnitor_naturality := fun {X Y} f => by
      have h := P.tensor_zero_left f
      rw [homCast_eq_eqToHom] at h
      change (P.tensor (P.id 0) f : (𝟙_ P.Obj ⊗ X) ⟶ (𝟙_ P.Obj ⊗ Y)) ≫
          eqToHom (obj_ext P (Nat.zero_add Y.val)) =
        eqToHom (obj_ext P (Nat.zero_add X.val)) ≫ f
      have h' : eqToHom (obj_ext P (Nat.zero_add X.val).symm) ≫
          (P.tensor (P.id 0) f : (𝟙_ P.Obj ⊗ X) ⟶ (𝟙_ P.Obj ⊗ Y)) ≫
          eqToHom (obj_ext P (Nat.zero_add Y.val)) = f := h
      calc
        _ = eqToHom (obj_ext P (Nat.zero_add X.val)) ≫
            eqToHom (obj_ext P (Nat.zero_add X.val).symm) ≫
            (P.tensor (P.id 0) f : (𝟙_ P.Obj ⊗ X) ⟶ (𝟙_ P.Obj ⊗ Y)) ≫
            eqToHom (obj_ext P (Nat.zero_add Y.val)) := by
              simp
        _ = _ := by rw [h'])
    (rightUnitor_naturality := fun {X Y} f => by
      have h := P.tensor_zero_right f
      rw [homCast_eq_eqToHom] at h
      change (P.tensor f (P.id 0) : (X ⊗ 𝟙_ P.Obj) ⟶ (Y ⊗ 𝟙_ P.Obj)) ≫
          eqToHom (obj_ext P (Nat.add_zero Y.val)) =
        eqToHom (obj_ext P (Nat.add_zero X.val)) ≫ f
      have h' : eqToHom (obj_ext P (Nat.add_zero X.val).symm) ≫
          (P.tensor f (P.id 0) : (X ⊗ 𝟙_ P.Obj) ⟶ (Y ⊗ 𝟙_ P.Obj)) ≫
          eqToHom (obj_ext P (Nat.add_zero Y.val)) = f := h
      calc
        _ = eqToHom (obj_ext P (Nat.add_zero X.val)) ≫
            eqToHom (obj_ext P (Nat.add_zero X.val).symm) ≫
            (P.tensor f (P.id 0) : (X ⊗ 𝟙_ P.Obj) ⟶ (Y ⊗ 𝟙_ P.Obj)) ≫
            eqToHom (obj_ext P (Nat.add_zero Y.val)) := by
              simp
        _ = _ := by rw [h'])
    (pentagon := fun W X Y Z => by
      change eqToHom (obj_ext P (Nat.add_assoc W.val X.val Y.val)) ▷ Z ≫
          eqToHom (obj_ext P (Nat.add_assoc W.val (X.val + Y.val) Z.val)) ≫
          W ◁ eqToHom (obj_ext P (Nat.add_assoc X.val Y.val Z.val)) =
        eqToHom (obj_ext P (Nat.add_assoc (W.val + X.val) Y.val Z.val)) ≫
          eqToHom (obj_ext P (Nat.add_assoc W.val X.val (Y.val + Z.val)))
      rw [eqToHom_whiskerRight, eqToHom_whiskerLeft]
      simp)
    (triangle := fun X Y => by
      cases X; cases Y
      change eqToHom (obj_ext P (Nat.add_assoc _ 0 _)) ≫
          ⟨_⟩ ◁ eqToHom (obj_ext P (Nat.zero_add _)) =
        eqToHom (obj_ext P (Nat.add_zero _)) ▷ ⟨_⟩
      rw [eqToHom_whiskerLeft, eqToHom_whiskerRight]
      simp
      rfl)

/-- The braiding isomorphism on `P.Obj` induced by `P.braid`. -/
def braidIso (X Y : P.Obj) : X ⊗ Y ≅ Y ⊗ X where
  hom := P.braid X.val Y.val
  inv := P.braid Y.val X.val
  hom_inv_id := P.braid_symm X.val Y.val
  inv_hom_id := P.braid_symm Y.val X.val

theorem braidIso_hexagon_forward (X Y Z : P.Obj) :
    (α_ X Y Z).hom ≫ (P.braidIso X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (P.braidIso X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (P.braidIso X Z).hom := by
  cases X with | mk m =>
  cases Y with | mk n =>
  cases Z with | mk k =>
  have h := P.braid_hexagon m n k
  rw [homCast_eq_eqToHom, homCast_eq_eqToHom] at h
  change eqToHom (congrArg Obj.mk (Nat.add_assoc m n k)) ≫
      (P.braid m (n + k) : (⟨m⟩ ⊗ (⟨n⟩ ⊗ ⟨k⟩) : P.Obj) ⟶ ((⟨n⟩ ⊗ ⟨k⟩) ⊗ ⟨m⟩)) ≫
      eqToHom (congrArg Obj.mk (Nat.add_assoc n k m)) =
      (P.braid m n : (⟨m⟩ ⊗ ⟨n⟩ : P.Obj) ⟶ (⟨n⟩ ⊗ ⟨m⟩)) ▷ ⟨k⟩ ≫
        (eqToHom (congrArg Obj.mk (Nat.add_assoc n m k)) ≫
          ((⟨n⟩ : P.Obj) ◁ (P.braid m k : (⟨m⟩ ⊗ ⟨k⟩ : P.Obj) ⟶ (⟨k⟩ ⊗ ⟨m⟩))) ≫
          eqToHom rfl) at h
  simp only [eqToHom_refl, Category.comp_id] at h
  exact h

instance : BraidedCategory P.Obj where
  braiding := P.braidIso
  braiding_naturality_right X {Y Z} f :=
    P.braid_natural (P.id X.val) f
  braiding_naturality_left {X Y} f Z :=
    P.braid_natural f (P.id Z.val)
  hexagon_forward := P.braidIso_hexagon_forward
  hexagon_reverse X Y Z := by
    have hf := P.braidIso_hexagon_forward Z X Y
    have hbraid : ∀ A B : P.Obj,
        (P.braidIso A B).hom ≫ (P.braidIso B A).hom = 𝟙 (A ⊗ B) :=
      fun A B => P.braid_symm A.val B.val
    have hinv : ((α_ Z X Y).hom ≫ (P.braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        ((α_ X Y Z).inv ≫ (P.braidIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) = 𝟙 _ := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      slice_lhs 2 3 => rw [hbraid Z (X ⊗ Y)]
      simp
    have hinv' : ((P.braidIso Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫ X ◁ (P.braidIso Z Y).hom) ≫
        (X ◁ (P.braidIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (P.braidIso X Z).hom ▷ Y) = 𝟙 _ := by
      have h1 : (X ◁ (P.braidIso Z Y).hom) ≫ (X ◁ (P.braidIso Y Z).hom) = 𝟙 _ := by
        rw [← whiskerLeft_comp, hbraid Z Y, whiskerLeft_id]
      have h2 : ((P.braidIso Z X).hom ▷ Y) ≫ ((P.braidIso X Z).hom ▷ Y) = 𝟙 _ := by
        rw [← comp_whiskerRight, hbraid Z X, id_whiskerRight]
      calc
        _ = (P.braidIso Z X).hom ▷ Y ≫ (α_ X Z Y).hom ≫
            ((X ◁ (P.braidIso Z Y).hom) ≫ (X ◁ (P.braidIso Y Z).hom)) ≫
            (α_ X Z Y).inv ≫ (P.braidIso X Z).hom ▷ Y := by simp only [Category.assoc]
        _ = ((P.braidIso Z X).hom ▷ Y) ≫ ((P.braidIso X Z).hom ▷ Y) := by
            rw [h1, Category.id_comp, Iso.hom_inv_id_assoc]
        _ = 𝟙 _ := h2
    have hEq : ((α_ Z X Y).hom ≫ (P.braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        ((α_ X Y Z).inv ≫ (P.braidIso (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv) =
        ((α_ Z X Y).hom ≫ (P.braidIso Z (X ⊗ Y)).hom ≫ (α_ X Y Z).hom) ≫
        (X ◁ (P.braidIso Y Z).hom ≫ (α_ X Z Y).inv ≫ (P.braidIso X Z).hom ▷ Y) := by
      rw [hinv, hf, hinv']
    exact (cancel_epi _).1 hEq

instance : SymmetricCategory P.Obj where
  symmetry X Y := P.braid_symm X.val Y.val

/-- Associators on `P.Obj` are `eqToIso`. -/
@[simp]
theorem associator_eqToIso (X Y Z : P.Obj) :
    α_ X Y Z = eqToIso (obj_ext P (Nat.add_assoc X.val Y.val Z.val)) :=
  rfl

@[simp]
theorem leftUnitor_eqToIso (X : P.Obj) :
    λ_ X = eqToIso (obj_ext P (Nat.zero_add X.val)) :=
  rfl

@[simp]
theorem rightUnitor_eqToIso (X : P.Obj) :
    ρ_ X = eqToIso (obj_ext P (Nat.add_zero X.val)) :=
  rfl

end PROP

/-- A strict identity-on-objects symmetric monoidal functor between PROPs. -/
structure PROPFunctor (P : PROP.{u₁}) (Q : PROP.{u₂}) where
  map : ∀ {m n : ℕ}, P.Hom m n → Q.Hom m n
  map_id : ∀ (n : ℕ), map (P.id n) = Q.id n
  map_comp : ∀ {m n k : ℕ} (f : P.Hom m n) (g : P.Hom n k),
    map (P.comp f g) = Q.comp (map f) (map g)
  map_tensor : ∀ {m₁ n₁ m₂ n₂ : ℕ} (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂),
    map (P.tensor f g) = Q.tensor (map f) (map g)
  map_braid : ∀ (m n : ℕ), map (P.braid m n) = Q.braid m n

namespace PROPFunctor

@[ext]
theorem ext {P : PROP.{u₁}} {Q : PROP.{u₂}} {F G : PROPFunctor P Q}
    (h : ∀ {m n : ℕ} (f : P.Hom m n), F.map f = G.map f) : F = G := by
  cases F; cases G; simp only [mk.injEq]; funext m n f; exact h f

/-- Identity PROP functor. -/
def id (P : PROP.{u}) : PROPFunctor P P where
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_braid _ _ := rfl

/-- Composition of PROP functors. -/
def comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    (F : PROPFunctor P Q) (G : PROPFunctor Q R) : PROPFunctor P R where
  map f := G.map (F.map f)
  map_id n := by rw [F.map_id, G.map_id]
  map_comp f g := by rw [F.map_comp, G.map_comp]
  map_tensor f g := by rw [F.map_tensor, G.map_tensor]
  map_braid m n := by rw [F.map_braid, G.map_braid]

/-- Any `PROPFunctor P Q` preserves `homCast`. -/
theorem map_homCast {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    F.map (homCast hm hn f) = homCast hm hn (F.map f) := by
  subst hm; subst hn; rfl

/-- View a `PROPFunctor P Q` as a Mathlib functor `P.Obj ⥤ Q.Obj`. -/
@[simps]
def toFunctor {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : P.Obj ⥤ Q.Obj where
  obj X := ⟨X.val⟩
  map f := F.map f
  map_id X := F.map_id X.val
  map_comp f g := F.map_comp f g

theorem map_eqToHom {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q)
    {A B : P.Obj} (h : A = B) :
    (F.map (eqToHom h) : F.toFunctor.obj A ⟶ F.toFunctor.obj B) =
      eqToHom (congrArg F.toFunctor.obj h) := by
  subst h
  exact F.map_id A.val

theorem toFunctor_tensorUnit {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    𝟙_ Q.Obj = F.toFunctor.obj (𝟙_ P.Obj) :=
  rfl

theorem toFunctor_tensorObj {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q)
    (X Y : P.Obj) :
    F.toFunctor.obj X ⊗ F.toFunctor.obj Y = F.toFunctor.obj (X ⊗ Y) :=
  rfl

instance toFunctor_monoidal {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    F.toFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := eqToIso F.toFunctor_tensorUnit
      μIso := fun X Y => eqToIso (F.toFunctor_tensorObj X Y)
      μIso_hom_natural_left := fun f Y => by
        change Q.comp (Q.tensor (F.map f) (Q.id Y.val)) (Q.id _) =
          Q.comp (Q.id _) (F.map (P.tensor f (P.id Y.val)))
        rw [Q.comp_id, Q.id_comp, F.map_tensor, F.map_id]
      μIso_hom_natural_right := fun X f => by
        change Q.comp (Q.tensor (Q.id X.val) (F.map f)) (Q.id _) =
          Q.comp (Q.id _) (F.map (P.tensor (P.id X.val) f))
        rw [Q.comp_id, Q.id_comp, F.map_tensor, F.map_id]
      associativity := fun X Y Z => by
        dsimp only [PROP.associator_eqToIso, eqToIso]
        rw [eqToHom_map, PROP.eqToHom_whiskerRight, PROP.eqToHom_whiskerLeft]
        simp
      left_unitality := fun X => by
        dsimp only [PROP.leftUnitor_eqToIso, eqToIso]
        rw [eqToHom_map, PROP.eqToHom_whiskerRight]
        simp
      right_unitality := fun X => by
        dsimp only [PROP.rightUnitor_eqToIso, eqToIso]
        rw [eqToHom_map, PROP.eqToHom_whiskerLeft]
        simp
        rfl }

instance toFunctor_braided {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    F.toFunctor.Braided where
  braided X Y := by
    change Q.comp (Q.id _) (F.map (P.braid X.val Y.val)) =
      Q.comp (Q.braid X.val Y.val) (Q.id _)
    rw [Q.id_comp, Q.comp_id, F.map_braid]

end PROPFunctor

/-- A bundled dagger PROP: a PROP equipped with an involutive dagger compatible with tensor
product and making every braiding unitary (`(braid m n)† = braid n m`). -/
structure DaggerPROP extends PROP.{u} where
  dagger : ∀ {m n : ℕ}, Hom m n → Hom n m
  dagger_id : ∀ (n : ℕ), dagger (id n) = id n
  dagger_comp : ∀ {m n k : ℕ} (f : Hom m n) (g : Hom n k),
    dagger (comp f g) = comp (dagger g) (dagger f)
  dagger_dagger : ∀ {m n : ℕ} (f : Hom m n), dagger (dagger f) = f
  dagger_tensor : ∀ {m₁ n₁ m₂ n₂ : ℕ} (f : Hom m₁ n₁) (g : Hom m₂ n₂),
    dagger (tensor f g) = tensor (dagger f) (dagger g)
  dagger_braid : ∀ (m n : ℕ), dagger (braid m n) = braid n m

namespace DaggerPROP

variable (P : DaggerPROP.{u})

instance : DaggerCategory P.toPROP.Obj where
  dagger f := P.dagger f
  dagger_id X := P.dagger_id X.val
  dagger_comp f g := P.dagger_comp f g
  dagger_dagger f := P.dagger_dagger f

instance : DaggerMonoidalCategory P.toPROP.Obj where
  dagger_tensorHom f g := P.dagger_tensor f g
  associator_isUnitary X Y Z := by
    simp [PROP.associator_eqToIso]
  leftUnitor_isUnitary X := by
    simp [PROP.leftUnitor_eqToIso]
  rightUnitor_isUnitary X := by
    cases X
    simp only [PROP.rightUnitor_eqToIso, eqToIso.hom, eqToIso.inv, DaggerCategory.dagger_eqToHom]

instance : DaggerBraidedCategory P.toPROP.Obj where
  braiding_isUnitary X Y := P.dagger_braid X.val Y.val

end DaggerPROP

/-- A dagger-preserving PROP functor. -/
structure DaggerPROPFunctor (P : DaggerPROP.{u₁}) (Q : DaggerPROP.{u₂})
    extends PROPFunctor P.toPROP Q.toPROP where
  map_dagger : ∀ {m n : ℕ} (f : P.Hom m n), map (P.dagger f) = Q.dagger (map f)

theorem homCast_comp {P : PROP.{u}} {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (hk : k₁ = k₂)
    (f : P.Hom m₁ n₁) (g : P.Hom n₁ k₁) :
    P.comp (homCast hm hn f) (homCast hn hk g) = homCast hm hk (P.comp f g) := by
  subst hm; subst hn; subst hk; rfl

theorem homCast_id {P : PROP.{u}} {m n : ℕ} (h : m = n) :
    homCast h h (P.id m) = P.id n := by
  subst h; rfl

theorem homCast_tensor {P : PROP.{u}} {m₁ m₁' n₁ n₁' m₂ m₂' n₂ n₂' : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂')
    (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor (homCast hm₁ hn₁ f) (homCast hm₂ hn₂ g) =
      homCast (congrArg₂ (· + ·) hm₁ hm₂) (congrArg₂ (· + ·) hn₁ hn₂) (P.tensor f g) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂; rfl

theorem homCast_tensor_left {P : PROP.{u}} {m₁ m₁' n₁ n₁' m₂ n₂ : ℕ}
    (hm₁ : m₁ = m₁') (hn₁ : n₁ = n₁') (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor (homCast hm₁ hn₁ f) g =
      homCast (congrArg (· + m₂) hm₁) (congrArg (· + n₂) hn₁) (P.tensor f g) := by
  subst hm₁; subst hn₁; rfl

theorem homCast_tensor_right {P : PROP.{u}} {m₁ n₁ m₂ m₂' n₂ n₂' : ℕ}
    (hm₂ : m₂ = m₂') (hn₂ : n₂ = n₂') (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    P.tensor f (homCast hm₂ hn₂ g) =
      homCast (congrArg (m₁ + ·) hm₂) (congrArg (n₁ + ·) hn₂) (P.tensor f g) := by
  subst hm₂; subst hn₂; rfl

theorem homCast_dagger {D : DaggerPROP.{u}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : D.Hom m₁ n₁) :
    D.dagger (homCast hm hn f) = homCast hn hm (D.dagger f) := by
  subst hm; subst hn; rfl

namespace PROP

private theorem homCast_op {P : PROP.{u}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom n₁ m₁) :
    homCast (Hom := fun a b => P.Hom b a) hm hn f = homCast (Hom := P.Hom) hn hm f := by
  subst hm; subst hn; rfl

/-- The opposite of a bundled PROP: reverses composition and braiding while preserving tensor. -/
def op (P : PROP.{u}) : PROP.{u} where
  Hom m n := P.Hom n m
  id n := P.id n
  comp f g := P.comp g f
  tensor f g := P.tensor f g
  braid m n := P.braid n m
  id_comp f := P.comp_id f
  comp_id f := P.id_comp f
  assoc f g h := (P.assoc h g f).symm
  tensor_id m n := P.tensor_id m n
  tensor_comp f₁ g₁ f₂ g₂ := P.tensor_comp g₁ f₁ g₂ f₂
  tensor_assoc f₁ f₂ f₃ := by
    rw [homCast_op]; exact P.tensor_assoc f₁ f₂ f₃
  tensor_zero_left f := by
    rw [homCast_op]; exact P.tensor_zero_left f
  tensor_zero_right f := by
    rw [homCast_op]; exact P.tensor_zero_right f
  braid_natural f g := (P.braid_natural g f).symm
  braid_symm m n := P.braid_symm m n
  braid_hexagon m n k := by
    rw [homCast_op, homCast_op]
    let L : P.Hom (m + n + k) (n + (k + m)) :=
      homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (P.braid m (n + k))
    let Li : P.Hom (n + (k + m)) (m + n + k) :=
      homCast (Nat.add_assoc n k m) (Nat.add_assoc m n k).symm (P.braid (n + k) m)
    let R : P.Hom (m + n + k) (n + (k + m)) :=
      P.comp (P.tensor (P.braid m n) (P.id k))
        (homCast (Nat.add_assoc n m k).symm rfl (P.tensor (P.id n) (P.braid m k)))
    let Ri : P.Hom (n + (k + m)) (m + n + k) :=
      P.comp (homCast rfl (Nat.add_assoc n m k).symm (P.tensor (P.id n) (P.braid k m)))
        (P.tensor (P.braid n m) (P.id k))
    have hLR : L = R := P.braid_hexagon m n k
    have hLiL : P.comp Li L = P.id (n + (k + m)) := by
      dsimp only [Li, L]
      rw [homCast_comp, P.braid_symm, homCast_id]
    have hRRi : P.comp R Ri = P.id (m + n + k) := by
      dsimp only [R, Ri]
      rw [P.assoc]
      have hmid : P.comp
          (homCast (Nat.add_assoc n m k).symm rfl (P.tensor (P.id n) (P.braid m k)))
          (P.comp (homCast rfl (Nat.add_assoc n m k).symm (P.tensor (P.id n) (P.braid k m)))
            (P.tensor (P.braid n m) (P.id k))) =
          P.tensor (P.braid n m) (P.id k) := by
        rw [← P.assoc, homCast_comp, P.tensor_comp, P.id_comp, P.braid_symm,
          P.tensor_id, homCast_id, P.id_comp]
      rw [hmid, P.tensor_comp, P.braid_symm, P.id_comp, P.tensor_id]
    change Li = Ri
    calc
      Li = P.comp Li (P.id (m + n + k)) := (P.comp_id Li).symm
      _ = P.comp Li (P.comp R Ri) := by rw [hRRi]
      _ = P.comp (P.comp Li L) Ri := by rw [← hLR, ← P.assoc]
      _ = Ri := by rw [hLiL, P.id_comp]

end PROP

namespace PROPFunctor

/-- Opposite of a PROP functor. -/
def op {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : PROPFunctor P.op Q.op where
  map f := F.map f
  map_id n := F.map_id n
  map_comp f g := F.map_comp g f
  map_tensor f g := F.map_tensor f g
  map_braid m n := F.map_braid n m

end PROPFunctor

namespace DaggerPROP

/-- Opposite of a dagger PROP. -/
def op (D : DaggerPROP.{u}) : DaggerPROP.{u} where
  toPROP := D.toPROP.op
  dagger f := D.dagger f
  dagger_id n := D.dagger_id n
  dagger_comp f g := D.dagger_comp g f
  dagger_dagger f := D.dagger_dagger f
  dagger_tensor f g := D.dagger_tensor f g
  dagger_braid m n := D.dagger_braid n m

end DaggerPROP

namespace DaggerPROPFunctor

instance toFunctor_isDagger {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}}
    (F : DaggerPROPFunctor P Q) : IsDaggerFunctor F.toPROPFunctor.toFunctor where
  map_dagger f := F.map_dagger f

end DaggerPROPFunctor


section PROPFunctorEquiv

universe u₄

namespace PROPFunctor

@[simp]
theorem id_map {P : PROP.{u}} {m n : ℕ} (f : P.Hom m n) :
    (PROPFunctor.id P).map f = f :=
  rfl

@[simp]
theorem comp_map {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    (F : PROPFunctor P Q) (G : PROPFunctor Q R) {m n : ℕ} (f : P.Hom m n) :
    (F.comp G).map f = G.map (F.map f) :=
  rfl

@[simp]
theorem id_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    (PROPFunctor.id P).comp F = F :=
  rfl

@[simp]
theorem comp_id {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    F.comp (PROPFunctor.id Q) = F :=
  rfl

@[simp]
theorem comp_assoc {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}} {S : PROP.{u₄}}
    (F : PROPFunctor P Q) (G : PROPFunctor Q R) (H : PROPFunctor R S) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  rfl

/-! ### Fullness, Faithfulness, and Completeness -/

/-- A `PROPFunctor` is full if it is surjective on every hom-set `P.Hom m n → Q.Hom m n`. -/
def IsFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : Prop :=
  ∀ {m n : ℕ} (g : Q.Hom m n), ∃ f : P.Hom m n, F.map f = g

/-- A `PROPFunctor` is faithful if it is injective on every hom-set `P.Hom m n → Q.Hom m n`. -/
def IsFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : Prop :=
  ∀ {m n : ℕ} {f g : P.Hom m n}, F.map f = F.map g → f = g


theorem isFaithful_id (P : PROP.{u}) : (PROPFunctor.id P).IsFaithful :=
  fun h => h

theorem isFull_id (P : PROP.{u}) : (PROPFunctor.id P).IsFull :=
  fun g => ⟨g, rfl⟩


/-- Bridge between `PROPFunctor.IsFaithful` and Mathlib's `Functor.Faithful F.toFunctor`. -/
theorem isFaithful_iff_toFunctor_faithful {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) :
    F.IsFaithful ↔ F.toFunctor.Faithful := by
  constructor
  · intro h
    exact ⟨fun hfg => h hfg⟩
  · intro h m n f g hfg
    exact h.map_injective (X := ⟨m⟩) (Y := ⟨n⟩) hfg

/-- Bridge between `PROPFunctor.IsFull` and Mathlib's `Functor.Full F.toFunctor`. -/
theorem isFull_iff_toFunctor_full {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) :
    F.IsFull ↔ F.toFunctor.Full := by
  constructor
  · intro h
    exact ⟨fun {X Y} g => h (m := X.val) (n := Y.val) g⟩
  · intro h m n g
    exact h.map_surjective (X := ⟨m⟩) (Y := ⟨n⟩) g

/-! ### Transfer Along Faithful Functors -/

theorem IsFaithful.comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsFaithful) (hG : G.IsFaithful) :
    (F.comp G).IsFaithful :=
  fun h => hF (hG h)

theorem IsFaithful.of_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hFG : (F.comp G).IsFaithful) :
    F.IsFaithful :=
  fun h => hFG (congrArg G.map h)

theorem IsFull.comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsFull) (hG : G.IsFull) :
    (F.comp G).IsFull := by
  intro m n h
  obtain ⟨g, rfl⟩ := hG h
  obtain ⟨f, rfl⟩ := hF g
  exact ⟨f, rfl⟩


end PROPFunctor

/-! ### Isomorphisms of PROPs (`PROPEquiv`) -/

/-- A strict isomorphism between PROPs `P` and `Q`. -/
structure PROPEquiv (P : PROP.{u₁}) (Q : PROP.{u₂}) where
  toFun : PROPFunctor P Q
  invFun : PROPFunctor Q P
  left_inv : toFun.comp invFun = PROPFunctor.id P
  right_inv : invFun.comp toFun = PROPFunctor.id Q

namespace PROPEquiv

/-- Reflexivity of `PROPEquiv`. -/
def refl (P : PROP.{u}) : PROPEquiv P P where
  toFun := PROPFunctor.id P
  invFun := PROPFunctor.id P
  left_inv := rfl
  right_inv := rfl

/-- Symmetry (inverse) of `PROPEquiv`. -/
def symm {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) : PROPEquiv Q P where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitivity (composition) of `PROPEquiv`. -/
def trans {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    (e₁ : PROPEquiv P Q) (e₂ : PROPEquiv Q R) : PROPEquiv P R where
  toFun := e₁.toFun.comp e₂.toFun
  invFun := e₂.invFun.comp e₁.invFun
  left_inv := by
    rw [PROPFunctor.comp_assoc, ← PROPFunctor.comp_assoc e₂.toFun, e₂.left_inv,
      PROPFunctor.id_comp, e₁.left_inv]
  right_inv := by
    rw [PROPFunctor.comp_assoc, ← PROPFunctor.comp_assoc e₁.invFun, e₁.right_inv,
      PROPFunctor.id_comp, e₂.right_inv]

@[simp]
theorem invFun_toFun_map {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q)
    {m n : ℕ} (f : P.Hom m n) :
    e.invFun.map (e.toFun.map f) = f := by
  have h := congrArg (fun F : PROPFunctor P P => F.map f) e.left_inv
  exact h

@[simp]
theorem toFun_invFun_map {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q)
    {m n : ℕ} (g : Q.Hom m n) :
    e.toFun.map (e.invFun.map g) = g := by
  have h := congrArg (fun F : PROPFunctor Q Q => F.map g) e.right_inv
  exact h

theorem toFun_isFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.toFun.IsFaithful := by
  intro m n f g h
  have h' := congrArg e.invFun.map h
  simpa using h'

theorem toFun_isFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.toFun.IsFull :=
  fun g => ⟨e.invFun.map g, e.toFun_invFun_map g⟩

theorem invFun_isFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.invFun.IsFaithful :=
  e.symm.toFun_isFaithful

theorem invFun_isFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.invFun.IsFull :=
  e.symm.toFun_isFull

/-- Construct a `PROPEquiv` from a full and faithful `PROPFunctor` (via choice). -/
noncomputable def ofFullFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) (hFull : F.IsFull) (hFaith : F.IsFaithful) :
    PROPEquiv P Q :=
  let invMap : ∀ {m n : ℕ}, Q.Hom m n → P.Hom m n :=
    fun g => Classical.choose (hFull g)
  have hspec : ∀ {m n : ℕ} (g : Q.Hom m n), F.map (invMap g) = g :=
    fun g => Classical.choose_spec (hFull g)
  { toFun := F
    invFun :=
      { map := invMap
        map_id := fun n => hFaith (by rw [hspec, F.map_id])
        map_comp := fun f g => hFaith (by rw [hspec, F.map_comp, hspec, hspec])
        map_tensor := fun f g => hFaith (by rw [hspec, F.map_tensor, hspec, hspec])
        map_braid := fun m n => hFaith (by rw [hspec, F.map_braid]) }
    left_inv := by
      ext m n f
      exact hFaith (by simp [hspec])
    right_inv := by
      ext m n g
      exact hspec g }


end PROPEquiv

end PROPFunctorEquiv

end CoherenceTheorems
