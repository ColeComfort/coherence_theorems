/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Presented
public import CoherenceTheorems.Algebra.Hopf

/-!
# Syntactic PROP of `R`-Linear Bialgebras ($\mathbf{HA}_R$)

This file defines the purely syntactic PROP `HAPROP R` of `R`-linear commutative bialgebras
(Bonchi–Sobociński–Zanasi $\mathbf{HA}_R$) over any `CommSemiring R` by generators and relations
via `PresentedPROP`, with zero dependence on matrices or semantic models:

* Generators `HAGen R`: white multiplication `mul (2 → 1)`, white unit `unit (0 → 1)`, black
  comultiplication `comul (1 → 2)`, black counit `counit (1 → 0)`, and scalars `scale r (1 → 1)`.
* Relations `HARel R`: the `RingBialgInPROP R` equations (commutative monoid, commutative comonoid,
  bialgebra laws, and scalar semiring homomorphism + bialgebra endomorphism laws).
* Universal property: `HAPROP.ringBialg R`, `HAPROP.hopfAlg R` (over `[CommRing R]`),
  `HAPROP.elim`, `HAPROP.elim_μ`/`η`/`δ`/`ε`/`scale`, `HAPROP.elim_unique`, `HAPROP.hom_ext`,
  and base-change functor `HAPROP.mapRingHom (φ : R →+* S)`.
* Purely syntactic elementary shear `HAPROP.shear r : (HAPROP R).Hom 2 2` with additive group
  composition laws `shear_add`, `shear_zero`, `shear_neg_comp`, and factorization
  `bδ_eq_unit_comp_shear_one`.
-/

@[expose] public section

universe u v w

namespace CoherenceTheorems.Syntax

/-! ### Signature and Relations for $\mathbf{HA}_R$ -/

/-- Generators of the syntactic PROP $\mathbf{HA}_R$ of `R`-linear commutative bialgebras. -/
inductive HAGen (R : Type u) : ℕ → ℕ → Type u
  | mul : HAGen R 2 1
  | unit : HAGen R 0 1
  | comul : HAGen R 1 2
  | counit : HAGen R 1 0
  | scale (r : R) : HAGen R 1 1

/-- PROP signature of $\mathbf{HA}_R$. -/
def HASig (R : Type u) : PROPSignature.{u} where
  Gen := HAGen R

/-- Formal generator term for white multiplication `2 ⟶ 1`. -/
abbrev tMul (R : Type u) : FreePROPTerm (HASig R) 2 1 := .gen HAGen.mul
/-- Formal generator term for white unit `0 ⟶ 1`. -/
abbrev tUnit (R : Type u) : FreePROPTerm (HASig R) 0 1 := .gen HAGen.unit
/-- Formal generator term for black comultiplication `1 ⟶ 2`. -/
abbrev tComul (R : Type u) : FreePROPTerm (HASig R) 1 2 := .gen HAGen.comul
/-- Formal generator term for black counit `1 ⟶ 0`. -/
abbrev tCounit (R : Type u) : FreePROPTerm (HASig R) 1 0 := .gen HAGen.counit
/-- Formal generator term for scalar `r : R` (`1 ⟶ 1`). -/
abbrev tScale {R : Type u} (r : R) : FreePROPTerm (HASig R) 1 1 := .gen (HAGen.scale r)

/-- Equations of an `R`-linear commutative bialgebra (`RingBialgInPROP R`) on `FreePROPTerm`. -/
inductive HARel (R : Type u) [CommSemiring R] : PROPRel (HASig R)
  | mul_assoc :
      HARel R (m := 3) (n := 1)
        (.comp (.tensor (tMul R) (.id 1)) (tMul R))
        (.comp (.tensor (.id 1) (tMul R)) (tMul R))
  | unit_left :
      HARel R (m := 1) (n := 1) (.comp (.tensor (tUnit R) (.id 1)) (tMul R)) (.id 1)
  | unit_right :
      HARel R (m := 1) (n := 1) (.comp (.tensor (.id 1) (tUnit R)) (tMul R)) (.id 1)
  | mul_comm :
      HARel R (m := 2) (n := 1) (.comp (.braid 1 1) (tMul R)) (tMul R)
  | comul_assoc :
      HARel R (m := 1) (n := 3)
        (.comp (tComul R) (.tensor (tComul R) (.id 1)))
        (.comp (tComul R) (.tensor (.id 1) (tComul R)))
  | counit_left :
      HARel R (m := 1) (n := 1) (.comp (tComul R) (.tensor (tCounit R) (.id 1))) (.id 1)
  | counit_right :
      HARel R (m := 1) (n := 1) (.comp (tComul R) (.tensor (.id 1) (tCounit R))) (.id 1)
  | comul_comm :
      HARel R (m := 1) (n := 2) (.comp (tComul R) (.braid 1 1)) (tComul R)
  | bialg :
      HARel R (m := 2) (n := 2)
        (.comp (tMul R) (tComul R))
        (.comp (.tensor (tComul R) (tComul R) : FreePROPTerm (HASig R) 2 4)
          (.comp (.tensor (.id 1)
              (.tensor (.braid 1 1) (.id 1) : FreePROPTerm (HASig R) 3 3) :
              FreePROPTerm (HASig R) 4 4)
            (.tensor (tMul R) (tMul R) : FreePROPTerm (HASig R) 4 2)))
  | mul_counit :
      HARel R (m := 2) (n := 0) (.comp (tMul R) (tCounit R)) (.tensor (tCounit R) (tCounit R))
  | unit_comul :
      HARel R (m := 0) (n := 2) (.comp (tUnit R) (tComul R)) (.tensor (tUnit R) (tUnit R))
  | unit_counit :
      HARel R (m := 0) (n := 0) (.comp (tUnit R) (tCounit R)) (.id 0)
  | scale_zero :
      HARel R (m := 1) (n := 1) (tScale (0 : R)) (.comp (tCounit R) (tUnit R))
  | scale_one :
      HARel R (m := 1) (n := 1) (tScale (1 : R)) (.id 1)
  | scale_add (r s : R) :
      HARel R (m := 1) (n := 1) (tScale (r + s))
        (.comp (tComul R) (.comp (.tensor (tScale r) (tScale s)) (tMul R)))
  | scale_mul (r s : R) :
      HARel R (m := 1) (n := 1) (tScale (r * s)) (.comp (tScale s) (tScale r))
  | scale_μ (r : R) :
      HARel R (m := 2) (n := 1)
        (.comp (.tensor (tScale r) (tScale r)) (tMul R))
        (.comp (tMul R) (tScale r))
  | scale_η (r : R) :
      HARel R (m := 0) (n := 1) (.comp (tUnit R) (tScale r)) (tUnit R)
  | scale_δ (r : R) :
      HARel R (m := 1) (n := 2)
        (.comp (tScale r) (tComul R))
        (.comp (tComul R) (.tensor (tScale r) (tScale r)))
  | scale_ε (r : R) :
      HARel R (m := 1) (n := 0) (.comp (tScale r) (tCounit R)) (tCounit R)

/-- The syntactic PROP $\mathbf{HA}_R$ of `R`-linear commutative bialgebras presented by generators
and relations. -/
def HAPROP (R : Type u) [CommSemiring R] : PROP.{u} :=
  PresentedPROP (HASig R) (HARel R)

namespace HAPROP

section Semiring

variable {R : Type u} [CommSemiring R]

/-! ### Generator Shorthands -/

/-- White multiplication generator `2 ⟶ 1` in `HAPROP R`. -/
def wμ : (HAPROP R).Hom 2 1 :=
  PresentedPROP.ofGen (R := HARel R) HAGen.mul

/-- White unit generator `0 ⟶ 1` in `HAPROP R`. -/
def wη : (HAPROP R).Hom 0 1 :=
  PresentedPROP.ofGen (R := HARel R) HAGen.unit

/-- Black comultiplication generator `1 ⟶ 2` in `HAPROP R`. -/
def bδ : (HAPROP R).Hom 1 2 :=
  PresentedPROP.ofGen (R := HARel R) HAGen.comul

/-- Black counit generator `1 ⟶ 0` in `HAPROP R`. -/
def bε : (HAPROP R).Hom 1 0 :=
  PresentedPROP.ofGen (R := HARel R) HAGen.counit

/-- Scalar multiplication generator `1 ⟶ 1` for `r : R` in `HAPROP R`. -/
def sc (r : R) : (HAPROP R).Hom 1 1 :=
  PresentedPROP.ofGen (R := HARel R) (HAGen.scale r)

/-! ### Defining `RingBialgInPROP` Structure -/

/-- Canonical `R`-linear bialgebra structure on `HAPROP R`. -/
def ringBialg (R : Type u) [CommSemiring R] : RingBialgInPROP R (HAPROP R) where
  μ := wμ
  η := wη
  δ := bδ
  ε := bε
  scale := sc
  mul_assoc := PresentedPROP.sound .mul_assoc
  unit_left := PresentedPROP.sound .unit_left
  unit_right := PresentedPROP.sound .unit_right
  mul_comm := PresentedPROP.sound .mul_comm
  comul_assoc := PresentedPROP.sound .comul_assoc
  counit_left := PresentedPROP.sound .counit_left
  counit_right := PresentedPROP.sound .counit_right
  comul_comm := PresentedPROP.sound .comul_comm
  bialg := PresentedPROP.sound .bialg
  mul_counit := PresentedPROP.sound .mul_counit
  unit_comul := PresentedPROP.sound .unit_comul
  unit_counit := PresentedPROP.sound .unit_counit
  scale_zero := PresentedPROP.sound .scale_zero
  scale_one := PresentedPROP.sound .scale_one
  scale_add r s := PresentedPROP.sound (.scale_add r s)
  scale_mul r s := PresentedPROP.sound (.scale_mul r s)
  scale_μ r := PresentedPROP.sound (.scale_μ r)
  scale_η r := PresentedPROP.sound (.scale_η r)
  scale_δ r := PresentedPROP.sound (.scale_δ r)
  scale_ε r := PresentedPROP.sound (.scale_ε r)

/-! ### Generator Axiom Lemmas -/

theorem wμ_assoc :
    (HAPROP R).comp ((HAPROP R).tensor (wμ (R := R)) ((HAPROP R).id 1)) wμ =
      (HAPROP R).comp ((HAPROP R).tensor ((HAPROP R).id 1) (wμ (R := R))) wμ :=
  (ringBialg R).mul_assoc

theorem wμ_unit_left :
    (HAPROP R).comp ((HAPROP R).tensor (wη (R := R)) ((HAPROP R).id 1)) wμ = (HAPROP R).id 1 :=
  (ringBialg R).unit_left

theorem wμ_unit_right :
    (HAPROP R).comp ((HAPROP R).tensor ((HAPROP R).id 1) (wη (R := R))) wμ = (HAPROP R).id 1 :=
  (ringBialg R).unit_right

theorem wμ_comm :
    (HAPROP R).comp ((HAPROP R).braid 1 1) (wμ (R := R)) = wμ :=
  (ringBialg R).mul_comm

theorem bδ_assoc :
    (HAPROP R).comp (bδ (R := R)) ((HAPROP R).tensor bδ ((HAPROP R).id 1)) =
      (HAPROP R).comp bδ ((HAPROP R).tensor ((HAPROP R).id 1) bδ) :=
  (ringBialg R).comul_assoc

theorem bδ_counit_left :
    (HAPROP R).comp (bδ (R := R)) ((HAPROP R).tensor bε ((HAPROP R).id 1)) = (HAPROP R).id 1 :=
  (ringBialg R).counit_left

theorem bδ_counit_right :
    (HAPROP R).comp (bδ (R := R)) ((HAPROP R).tensor ((HAPROP R).id 1) bε) = (HAPROP R).id 1 :=
  (ringBialg R).counit_right

theorem bδ_comm :
    (HAPROP R).comp (bδ (R := R)) ((HAPROP R).braid 1 1) = bδ :=
  (ringBialg R).comul_comm

theorem bialg :
    (HAPROP R).comp (wμ (R := R)) bδ =
      (HAPROP R).comp ((HAPROP R).tensor bδ bδ : (HAPROP R).Hom 2 4)
        ((HAPROP R).comp
          ((HAPROP R).tensor ((HAPROP R).id 1)
            ((HAPROP R).tensor ((HAPROP R).braid 1 1) ((HAPROP R).id 1) : (HAPROP R).Hom 3 3) :
            (HAPROP R).Hom 4 4)
          ((HAPROP R).tensor wμ wμ : (HAPROP R).Hom 4 2)) :=
  (ringBialg R).bialg

theorem wμ_bε :
    (HAPROP R).comp (wμ (R := R)) bε = (HAPROP R).tensor bε bε :=
  (ringBialg R).mul_counit

theorem wη_bδ :
    (HAPROP R).comp (wη (R := R)) bδ = (HAPROP R).tensor wη wη :=
  (ringBialg R).unit_comul

theorem wη_bε :
    (HAPROP R).comp (wη (R := R)) bε = (HAPROP R).id 0 :=
  (ringBialg R).unit_counit

theorem sc_zero :
    sc (0 : R) = (HAPROP R).comp bε wη :=
  (ringBialg R).scale_zero

@[simp]
theorem sc_one :
    sc (1 : R) = (HAPROP R).id 1 :=
  (ringBialg R).scale_one

theorem sc_add (r s : R) :
    sc (r + s) = (HAPROP R).comp bδ ((HAPROP R).comp ((HAPROP R).tensor (sc r) (sc s)) wμ) :=
  (ringBialg R).scale_add r s

theorem sc_mul (r s : R) :
    sc (r * s) = (HAPROP R).comp (sc s) (sc r) :=
  (ringBialg R).scale_mul r s

theorem sc_wμ (r : R) :
    (HAPROP R).comp ((HAPROP R).tensor (sc r) (sc r)) wμ = (HAPROP R).comp wμ (sc r) :=
  (ringBialg R).scale_μ r

theorem sc_wη (r : R) :
    (HAPROP R).comp wη (sc r) = wη :=
  (ringBialg R).scale_η r

theorem sc_bδ (r : R) :
    (HAPROP R).comp (sc r) bδ = (HAPROP R).comp bδ ((HAPROP R).tensor (sc r) (sc r)) :=
  (ringBialg R).scale_δ r

theorem sc_bε (r : R) :
    (HAPROP R).comp (sc r) bε = bε :=
  (ringBialg R).scale_ε r

/-! ### Universal Property of `HAPROP R` -/

/-- Universal eliminator for `HAPROP R`: any `RingBialgInPROP R Q` determines a unique
`PROPFunctor (HAPROP R) Q`. -/
def elim {Q : PROP.{v}} (B : RingBialgInPROP R Q) : PROPFunctor (HAPROP R) Q :=
  PresentedPROP.lift
    (fun {_ _} g =>
      match g with
      | .mul => B.μ
      | .unit => B.η
      | .comul => B.δ
      | .counit => B.ε
      | .scale r => B.scale r)
    (fun {_ _ _ _} hr => by
      cases hr with
      | mul_assoc => exact B.mul_assoc
      | unit_left => exact B.unit_left
      | unit_right => exact B.unit_right
      | mul_comm => exact B.mul_comm
      | comul_assoc => exact B.comul_assoc
      | counit_left => exact B.counit_left
      | counit_right => exact B.counit_right
      | comul_comm => exact B.comul_comm
      | bialg => exact B.bialg
      | mul_counit => exact B.mul_counit
      | unit_comul => exact B.unit_comul
      | unit_counit => exact B.unit_counit
      | scale_zero => exact B.scale_zero
      | scale_one => exact B.scale_one
      | scale_add r s => exact B.scale_add r s
      | scale_mul r s => exact B.scale_mul r s
      | scale_μ r => exact B.scale_μ r
      | scale_η r => exact B.scale_η r
      | scale_δ r => exact B.scale_δ r
      | scale_ε r => exact B.scale_ε r)

@[simp]
theorem elim_μ {Q : PROP.{v}} (B : RingBialgInPROP R Q) :
    (elim B).map wμ = B.μ :=
  rfl

@[simp]
theorem elim_η {Q : PROP.{v}} (B : RingBialgInPROP R Q) :
    (elim B).map wη = B.η :=
  rfl

@[simp]
theorem elim_δ {Q : PROP.{v}} (B : RingBialgInPROP R Q) :
    (elim B).map bδ = B.δ :=
  rfl

@[simp]
theorem elim_ε {Q : PROP.{v}} (B : RingBialgInPROP R Q) :
    (elim B).map bε = B.ε :=
  rfl

@[simp]
theorem elim_scale {Q : PROP.{v}} (B : RingBialgInPROP R Q) (r : R) :
    (elim B).map (sc r) = B.scale r :=
  rfl

/-- Extensionality for `PROPFunctor`s out of `HAPROP R`: agreeing on the five generator families
implies functor equality. -/
theorem hom_ext {Q : PROP.{v}} {F G : PROPFunctor (HAPROP R) Q}
    (hμ : F.map wμ = G.map wμ) (hη : F.map wη = G.map wη)
    (hδ : F.map bδ = G.map bδ) (hε : F.map bε = G.map bε)
    (hscale : ∀ r : R, F.map (sc r) = G.map (sc r)) :
    F = G := by
  apply PresentedPROP.hom_ext
  intro m n g
  cases g with
  | mul => exact hμ
  | unit => exact hη
  | comul => exact hδ
  | counit => exact hε
  | scale r => exact hscale r

/-- Uniqueness of the universal eliminator `HAPROP.elim B`. -/
theorem elim_unique {Q : PROP.{v}} (B : RingBialgInPROP R Q) (F : PROPFunctor (HAPROP R) Q)
    (hμ : F.map wμ = B.μ) (hη : F.map wη = B.η)
    (hδ : F.map bδ = B.δ) (hε : F.map bε = B.ε)
    (hscale : ∀ r : R, F.map (sc r) = B.scale r) :
    F = elim B :=
  hom_ext hμ hη hδ hε hscale

/-! ### Base Change Along Ring Homomorphisms -/

/-- Pull back an `S`-bialgebra along a semiring homomorphism `φ : R →+* S`. -/
def comapRingBialg {S : Type v} [CommSemiring S] {Q : PROP.{w}}
    (φ : R →+* S) (B : RingBialgInPROP S Q) : RingBialgInPROP R Q where
  toCommBialgInPROP := B.toCommBialgInPROP
  scale r := B.scale (φ r)
  scale_zero := by rw [map_zero, B.scale_zero]
  scale_one := by rw [map_one, B.scale_one]
  scale_add r s := by rw [map_add, B.scale_add]
  scale_mul r s := by rw [map_mul, B.scale_mul]
  scale_μ r := B.scale_μ (φ r)
  scale_η r := B.scale_η (φ r)
  scale_δ r := B.scale_δ (φ r)
  scale_ε r := B.scale_ε (φ r)

/-- Base-change PROP functor `HAPROP R ⟶ HAPROP S` induced by a semiring homomorphism
`φ : R →+* S`. -/
def mapRingHom {S : Type v} [CommSemiring S] (φ : R →+* S) :
    PROPFunctor (HAPROP R) (HAPROP S) :=
  elim (comapRingBialg φ (ringBialg S))

@[simp]
theorem mapRingHom_wμ {S : Type v} [CommSemiring S] (φ : R →+* S) :
    (mapRingHom φ).map wμ = wμ :=
  rfl

@[simp]
theorem mapRingHom_wη {S : Type v} [CommSemiring S] (φ : R →+* S) :
    (mapRingHom φ).map wη = wη :=
  rfl

@[simp]
theorem mapRingHom_bδ {S : Type v} [CommSemiring S] (φ : R →+* S) :
    (mapRingHom φ).map bδ = bδ :=
  rfl

@[simp]
theorem mapRingHom_bε {S : Type v} [CommSemiring S] (φ : R →+* S) :
    (mapRingHom φ).map bε = bε :=
  rfl

@[simp]
theorem mapRingHom_sc {S : Type v} [CommSemiring S] (φ : R →+* S) (r : R) :
    (mapRingHom φ).map (sc r) = sc (φ r) :=
  rfl

/-! ### Purely Syntactic Elementary Shear in `HAPROP R` -/

/-- Purely syntactic `2 ⟶ 2` elementary shear `(bδ ⊗ id 1) ≫ (id 1 ⊗ sc r ⊗ id 1) ≫ (id 1 ⊗ wμ)`
in `HAPROP R` (semantically `(x, y) ↦ (x, r·x + y)`). -/
def shear (r : R) : (HAPROP R).Hom 2 2 :=
  (HAPROP R).comp (m := 2) (n := 3) (k := 2)
    ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
    ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
      ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
        ((HAPROP R).id 1) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
      ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ))

/-- Zero shear is the identity: `shear 0 = id 2`. -/
theorem shear_zero : shear (0 : R) = (HAPROP R).id 2 := by
  unfold shear
  have h1 : ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
      ((HAPROP R).id 1) ((HAPROP R).tensor (sc (0 : R)) ((HAPROP R).id 1))) =
      (HAPROP R).comp (m := 3) (n := 2) (k := 3)
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0) ((HAPROP R).id 1) bε)
          ((HAPROP R).id 1))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1) wη ((HAPROP R).id 1))) := by
    have ha1 := (HAPROP R).tensor_assoc ((HAPROP R).id 1) (bε (R := R)) ((HAPROP R).id 1)
    have ha2 := (HAPROP R).tensor_assoc ((HAPROP R).id 1) (wη (R := R)) ((HAPROP R).id 1)
    simp only [homCast_rfl] at ha1 ha2
    rw [ha1, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).tensor_comp,
      (HAPROP R).id_comp, sc_zero]
  rw [h1, (HAPROP R).assoc, ← (HAPROP R).assoc ((HAPROP R).tensor (m₁ := 1) (n₁ := 2)
      (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1)),
    (HAPROP R).tensor_comp, bδ_counit_right, (HAPROP R).id_comp,
    (HAPROP R).tensor_id, (HAPROP R).id_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp,
    wμ_unit_left, (HAPROP R).tensor_id]

/-- Elementary shears compose additively: `shear r ≫ shear s = shear (r + s)`. -/
theorem shear_add (r s : R) :
    (HAPROP R).comp (shear r) (shear s) = shear (r + s) := by
  unfold shear
  have hswap :
      (HAPROP R).comp (m := 3) (n := 2) (k := 3)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1)) =
      (HAPROP R).comp (m := 3) (n := 4) (k := 3)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2))
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ) := by
    rw [(HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).comp_id,
      (HAPROP R).comp_id, (HAPROP R).id_comp]
  have hpush1 :
      (HAPROP R).comp (m := 3) (n := 3) (k := 4)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((HAPROP R).id 1) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2)) =
      (HAPROP R).comp (m := 3) (n := 4) (k := 4)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2))
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
          ((HAPROP R).id 2) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1))) := by
    rw [(HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).comp_id,
      (HAPROP R).comp_id, (HAPROP R).id_comp]
  have hpush2 :
      (HAPROP R).comp (m := 4) (n := 3) (k := 3)
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((HAPROP R).id 1) ((HAPROP R).tensor (sc s) ((HAPROP R).id 1))) =
      (HAPROP R).comp (m := 4) (n := 4) (k := 3)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) (sc s) ((HAPROP R).id 2)))
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ) := by
    have haL : ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ) =
        (HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ) := by
      have h := (HAPROP R).tensor_assoc ((HAPROP R).id 1) ((HAPROP R).id 1) (wμ (R := R))
      simpa [homCast_rfl, (HAPROP R).tensor_id] using h
    rw [haL, (HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).id_comp,
      (HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).comp_id,
      (HAPROP R).comp_id, (HAPROP R).id_comp]
  have hcoassoc :
      (HAPROP R).comp (m := 2) (n := 3) (k := 4)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2)) =
      (HAPROP R).comp (m := 2) (n := 3) (k := 4)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 3)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))) := by
    have hL : ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2)) =
        (HAPROP R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
          ((HAPROP R).id 1) := by
      have h := (HAPROP R).tensor_assoc (bδ (R := R)) ((HAPROP R).id 1) ((HAPROP R).id 1)
      simpa [homCast_rfl, (HAPROP R).tensor_id] using h.symm
    have hR : ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 3)
        ((HAPROP R).id 1)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))) =
        (HAPROP R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2) ((HAPROP R).id 1) bδ)
          ((HAPROP R).id 1) := by
      have h := (HAPROP R).tensor_assoc ((HAPROP R).id 1) (bδ (R := R)) ((HAPROP R).id 1)
      simpa [homCast_rfl] using h.symm
    rw [hL, hR, (HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, bδ_assoc]
  have hmid :
      (HAPROP R).comp (m := 4) (n := 4) (k := 4)
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
          ((HAPROP R).id 2) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) (sc s) ((HAPROP R).id 2))) =
      (HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
        ((HAPROP R).id 1)
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((HAPROP R).tensor (sc s) (sc r)) ((HAPROP R).id 1)) := by
    have hL : ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        ((HAPROP R).id 2) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1))) =
        (HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((HAPROP R).tensor ((HAPROP R).id 1) (sc r)) ((HAPROP R).id 1)) := by
      have ha1 := (HAPROP R).tensor_assoc ((HAPROP R).id 1) ((HAPROP R).id 1)
        ((HAPROP R).tensor (sc r) ((HAPROP R).id 1))
      have ha2 := (HAPROP R).tensor_assoc ((HAPROP R).id 1) (sc r) ((HAPROP R).id 1)
      simp only [homCast_rfl, (HAPROP R).tensor_id] at ha1 ha2
      rw [ha1, ha2]
    have hR : ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
        ((HAPROP R).id 1)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) (sc s) ((HAPROP R).id 2))) =
        (HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((HAPROP R).tensor (sc s) ((HAPROP R).id 1)) ((HAPROP R).id 1)) := by
      have ha := (HAPROP R).tensor_assoc (sc s) ((HAPROP R).id 1) ((HAPROP R).id 1)
      simp only [homCast_rfl, (HAPROP R).tensor_id] at ha
      rw [← ha]
    rw [hL, hR, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).tensor_comp,
      (HAPROP R).id_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).comp_id]
  have hassoc_mul :
      (HAPROP R).comp (m := 4) (n := 3) (k := 2)
        ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ) =
      (HAPROP R).comp (m := 4) (n := 3) (k := 2)
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1) wμ ((HAPROP R).id 1)))
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ) := by
    have ha : ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ) =
        (HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ) := by
      have h := (HAPROP R).tensor_assoc ((HAPROP R).id 1) ((HAPROP R).id 1) (wμ (R := R))
      simpa [homCast_rfl, (HAPROP R).tensor_id] using h
    rw [ha, (HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp, wμ_assoc]
  calc
    (HAPROP R).comp
        ((HAPROP R).comp (m := 2) (n := 3) (k := 2)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
          ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((HAPROP R).id 1) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ)))
        ((HAPROP R).comp (m := 2) (n := 3) (k := 2)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
          ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((HAPROP R).id 1) ((HAPROP R).tensor (sc s) ((HAPROP R).id 1)))
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ)))
      = (HAPROP R).comp (m := 2) (n := 3) (k := 2)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
          ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((HAPROP R).id 1) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
            ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
              ((HAPROP R).comp (m := 3) (n := 2) (k := 3)
                ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ)
                ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1)))
              ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
                ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((HAPROP R).id 1) ((HAPROP R).tensor (sc s) ((HAPROP R).id 1)))
                ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((HAPROP R).id 1) wμ)))) := by
          simp only [(HAPROP R).assoc]
    _ = (HAPROP R).comp (m := 2) (n := 4) (k := 2)
          ((HAPROP R).comp (m := 2) (n := 3) (k := 4)
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2) bδ ((HAPROP R).id 2)))
          ((HAPROP R).comp (m := 4) (n := 4) (k := 2)
            ((HAPROP R).comp (m := 4) (n := 4) (k := 4)
              ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                ((HAPROP R).id 2) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1)))
              ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((HAPROP R).id 1)
                ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  (sc s) ((HAPROP R).id 2))))
            ((HAPROP R).comp (m := 4) (n := 3) (k := 2)
              ((HAPROP R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 2) wμ)
              ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                ((HAPROP R).id 1) wμ))) := by
          rw [hswap]
          simp only [← (HAPROP R).assoc]
          rw [(HAPROP R).assoc _ ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((HAPROP R).id 1) ((HAPROP R).tensor (sc r) ((HAPROP R).id 1))),
            hpush1]
          simp only [(HAPROP R).assoc]
          congr 3
          rw [← (HAPROP R).assoc _ ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((HAPROP R).id 1) ((HAPROP R).tensor (sc s) ((HAPROP R).id 1))),
            hpush2]
          simp only [(HAPROP R).assoc]
    _ = (HAPROP R).comp (m := 2) (n := 3) (k := 2)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) bδ ((HAPROP R).id 1))
          ((HAPROP R).comp (m := 3) (n := 3) (k := 2)
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((HAPROP R).id 1)
              ((HAPROP R).tensor (sc (s + r)) ((HAPROP R).id 1)))
            ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((HAPROP R).id 1) wμ)) := by
          rw [hcoassoc, hmid, hassoc_mul]
          simp only [(HAPROP R).assoc]
          congr 1
          rw [← (HAPROP R).assoc, ← (HAPROP R).assoc]
          congr 1
          rw [(HAPROP R).tensor_comp, (HAPROP R).tensor_comp, (HAPROP R).id_comp,
            (HAPROP R).id_comp, (HAPROP R).tensor_comp, (HAPROP R).tensor_comp,
            (HAPROP R).id_comp, (HAPROP R).id_comp, (HAPROP R).assoc, ← sc_add s r]
    _ = _ := by rw [add_comm s r]

/-- Factorization of black comultiplication through `shear 1`:
`(id 1 ⊗ wη) ≫ shear 1 = bδ`. -/
theorem bδ_eq_unit_comp_shear_one :
    (HAPROP R).comp
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1) ((HAPROP R).id 1) wη)
        (shear (1 : R)) =
      bδ := by
  unfold shear
  rw [sc_one, (HAPROP R).tensor_id, (HAPROP R).tensor_id, (HAPROP R).id_comp,
    ← (HAPROP R).assoc, (HAPROP R).tensor_comp, (HAPROP R).id_comp, (HAPROP R).comp_id]
  have hsplit : (HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 0) (n₂ := 1) (bδ (R := R)) wη =
      (HAPROP R).comp (m := 1) (n := 2) (k := 3)
        bδ
        ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((HAPROP R).id 1)
          ((HAPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1) ((HAPROP R).id 1) wη)) := by
    have h := (HAPROP R).tensor_assoc ((HAPROP R).id 1) ((HAPROP R).id 1) (wη (R := R))
    simp only [homCast_rfl, (HAPROP R).tensor_id] at h
    rw [← h]
    have hzr : ((HAPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 0) (n₂ := 0)
        (bδ (R := R)) ((HAPROP R).id 0)) = bδ := by
      simpa [homCast_rfl] using (HAPROP R).tensor_zero_right (bδ (R := R))
    conv_rhs => rw [← hzr]
    rw [(HAPROP R).tensor_comp, (HAPROP R).comp_id, (HAPROP R).id_comp]
  rw [hsplit, (HAPROP R).assoc, (HAPROP R).tensor_comp, (HAPROP R).id_comp, wμ_unit_right,
    (HAPROP R).tensor_id, (HAPROP R).comp_id]

end Semiring

section Ring

variable {R : Type u} [CommRing R]

/-- Canonical commutative Hopf algebra structure on `HAPROP R` over a `CommRing R`,
with antipode `sc (-1)`. -/
def hopfAlg (R : Type u) [CommRing R] : HopfAlgInPROP (HAPROP R) :=
  (ringBialg R).toHopfAlg

/-- The antipode `sc (-1)` is an involution: `sc (-1) ≫ sc (-1) = id 1`. -/
theorem sc_neg_one_comp_neg_one :
    (HAPROP R).comp (sc (-1 : R)) (sc (-1 : R)) = (HAPROP R).id 1 := by
  rw [← sc_mul (-1 : R) (-1 : R)]
  simp

/-- Inverse shear law: `shear r ≫ shear (-r) = id 2`. -/
theorem shear_comp_neg (r : R) :
    (HAPROP R).comp (shear r) (shear (-r)) = (HAPROP R).id 2 := by
  rw [shear_add, add_neg_cancel, shear_zero]

end Ring

end HAPROP

end CoherenceTheorems.Syntax
