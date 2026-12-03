/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Hopf_
public import Mathlib.Data.ZMod.Basic
public import CoherenceTheorems.Algebra.Frobenius

/-!
# Ring Bialgebras and Hopf Algebras in PROPs

This file defines:
* `CommBialgInPROP.toOp`: duality for commutative bialgebras in `P.op`.
* `CommBialgInPROP.conv` / `convZero`: convolution commutative monoid on `P.Hom 1 1`.
* `RingBialgInPROP R P`: an `R`-linear bialgebra (Bonchi–Sobociński–Zanasi $\mathbf{HA}_R$)
  inside an arbitrary PROP `P`, with functorial pushforward `.map` and opposite `.toOp`.
* `HopfAlgInPROP P`: a commutative Hopf algebra in `P`, with derived right Hopf law,
  uniqueness and involutivity of the antipode, bialgebra-homomorphism laws (`antipode_μ`,
  `antipode_η`, `antipode_δ`, `antipode_ε`), functorial pushforward `.map`, and opposite `.toOp`.
* Canonical bridges:
  * `CommBialgInPROP.toRingBialgNat : RingBialgInPROP ℕ P`
  * `HopfAlgInPROP.ofChar2` and `CommBialgInPROP.toRingBialgZMod2 : RingBialgInPROP (ZMod 2) P`
  * `HopfAlgInPROP.toRingBialgInt : RingBialgInPROP ℤ P`
  * `RingBialgInPROP.toHopfAlg` (for any `CommRing R`).
-/

@[expose] public section

universe u v w

namespace CoherenceTheorems

/-! ### Duality and Convolution for `CommBialgInPROP` -/

namespace CommBialgInPROP

/-- View a commutative bialgebra in `P` as a commutative bialgebra in `P.op`
(swapping `μ ↔ δ` and `η ↔ ε`). -/
def toOp {P : PROP.{u}} (B : CommBialgInPROP P) : CommBialgInPROP P.op where
  toCommMonInPROP := B.toCommComonInPROP.toOp
  toCommComonInPROP := B.toCommMonInPROP.toOp
  bialg := by
    change P.comp B.μ B.δ =
      P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
        (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3) : P.Hom 4 4))
        (P.tensor B.μ B.μ : P.Hom 4 2)
    rw [P.assoc]
    exact B.bialg
  mul_counit := B.unit_comul
  unit_comul := B.mul_counit
  unit_counit := B.unit_counit

/-- Convolution product `f * g := δ ≫ (f ⊗ g) ≫ μ` on `P.Hom 1 1`. -/
def conv {P : PROP.{u}} (B : CommBialgInPROP P) (f g : P.Hom 1 1) : P.Hom 1 1 :=
  P.comp B.δ (P.comp (P.tensor f g) B.μ)

/-- Convolution identity `ε ≫ η` on `P.Hom 1 1`. -/
def convZero {P : PROP.{u}} (B : CommBialgInPROP P) : P.Hom 1 1 :=
  P.comp B.ε B.η

/-- Convolution on `P.Hom 1 1` is associative. -/
theorem conv_assoc {P : PROP.{u}} (B : CommBialgInPROP P) (f g h : P.Hom 1 1) :
    B.conv (B.conv f g) h = B.conv f (B.conv g h) := by
  unfold conv
  have hassoc : (P.tensor (P.tensor f g) h : P.Hom 3 3) = P.tensor f (P.tensor g h) := by
    simpa only [homCast_rfl] using P.tensor_assoc f g h
  calc
    P.comp B.δ (P.comp (P.tensor (P.comp B.δ (P.comp (P.tensor f g) B.μ)) h) B.μ)
      = P.comp B.δ (P.comp
          (P.comp (P.tensor B.δ (P.id 1) : P.Hom 2 3)
            (P.comp (P.tensor (P.tensor f g) h : P.Hom 3 3)
              (P.tensor B.μ (P.id 1) : P.Hom 3 2))) B.μ) := by
        simp only [P.tensor_comp, P.id_comp, P.comp_id]
    _ = P.comp (P.comp B.δ (P.tensor B.δ (P.id 1) : P.Hom 2 3))
          (P.comp (P.tensor (P.tensor f g) h : P.Hom 3 3)
            (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ)) := by
        simp only [P.assoc]
    _ = P.comp (P.comp B.δ (P.tensor (P.id 1) B.δ : P.Hom 2 3))
          (P.comp (P.tensor f (P.tensor g h) : P.Hom 3 3)
            (P.comp (P.tensor (P.id 1) B.μ : P.Hom 3 2) B.μ)) := by
        rw [B.comul_assoc, hassoc, B.mul_assoc]
    _ = P.comp B.δ (P.comp
          (P.comp (P.tensor (P.id 1) B.δ : P.Hom 2 3)
            (P.comp (P.tensor f (P.tensor g h) : P.Hom 3 3)
              (P.tensor (P.id 1) B.μ : P.Hom 3 2))) B.μ) := by
        simp only [P.assoc]
    _ = P.comp B.δ (P.comp (P.tensor f (P.comp B.δ (P.comp (P.tensor g h) B.μ))) B.μ) := by
        simp only [P.tensor_comp, P.id_comp, P.comp_id]

/-- Convolution on `P.Hom 1 1` is commutative. -/
theorem conv_comm {P : PROP.{u}} (B : CommBialgInPROP P) (f g : P.Hom 1 1) :
    B.conv f g = B.conv g f := by
  unfold conv
  calc
    P.comp B.δ (P.comp (P.tensor f g) B.μ)
      = P.comp (P.comp B.δ (P.braid 1 1)) (P.comp (P.tensor f g) B.μ) := by rw [B.comul_comm]
    _ = P.comp B.δ (P.comp (P.comp (P.braid 1 1) (P.tensor f g)) B.μ) := by
        simp only [P.assoc]
    _ = P.comp B.δ (P.comp (P.comp (P.tensor g f) (P.braid 1 1)) B.μ) := by
        rw [← P.braid_natural g f]
    _ = P.comp B.δ (P.comp (P.tensor g f) (P.comp (P.braid 1 1) B.μ)) := by
        simp only [P.assoc]
    _ = P.comp B.δ (P.comp (P.tensor g f) B.μ) := by rw [B.mul_comm]

/-- Left identity law for convolution on `P.Hom 1 1`. -/
theorem conv_zero_left {P : PROP.{u}} (B : CommBialgInPROP P) (f : P.Hom 1 1) :
    B.conv B.convZero f = f := by
  unfold conv convZero
  have hfac : P.tensor (P.comp B.ε B.η) f =
      P.comp (P.tensor B.ε (P.id 1))
        (P.comp (P.tensor (P.id 0) f) (P.tensor B.η (P.id 1))) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hzl : (P.tensor (P.id 0) f : P.Hom 1 1) = f := by
    simpa only [homCast_rfl] using P.tensor_zero_left f
  rw [hfac, hzl]
  calc
    P.comp B.δ (P.comp (P.comp (P.tensor B.ε (P.id 1)) (P.comp f (P.tensor B.η (P.id 1)))) B.μ)
      = P.comp (P.comp B.δ (P.tensor B.ε (P.id 1)))
          (P.comp f (P.comp (P.tensor B.η (P.id 1)) B.μ)) := by simp only [P.assoc]
    _ = f := by rw [B.counit_left, B.unit_left, P.id_comp, P.comp_id]

/-- Right identity law for convolution on `P.Hom 1 1`. -/
theorem conv_zero_right {P : PROP.{u}} (B : CommBialgInPROP P) (f : P.Hom 1 1) :
    B.conv f B.convZero = f := by
  rw [B.conv_comm, B.conv_zero_left]

/-- Middle wire swap `id 1 ⊗ braid 1 1 ⊗ id 1 : 4 ⟶ 4`. -/
private def midSwap4 (P : PROP.{u}) : P.Hom 4 4 :=
  P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3)

private theorem midSwap4_natural {P : PROP.{u}} (a b c d : P.Hom 1 1) :
    P.comp (P.tensor (P.tensor a b) (P.tensor c d) : P.Hom 4 4) (midSwap4 P) =
      P.comp (midSwap4 P) (P.tensor (P.tensor a c) (P.tensor b d) : P.Hom 4 4) := by
  have h1 : (P.tensor (P.tensor a b) (P.tensor c d) : P.Hom 4 4) =
      P.tensor a (P.tensor (P.tensor b c) d : P.Hom 3 3) := by
    have ha1 := P.tensor_assoc a b (P.tensor c d)
    have ha2 := P.tensor_assoc b c d
    simp only [homCast_rfl] at ha1 ha2
    rw [ha1, ← ha2]
  have h2 : (P.tensor (P.tensor a c) (P.tensor b d) : P.Hom 4 4) =
      P.tensor a (P.tensor (P.tensor c b) d : P.Hom 3 3) := by
    have ha1 := P.tensor_assoc a c (P.tensor b d)
    have ha2 := P.tensor_assoc c b d
    simp only [homCast_rfl] at ha1 ha2
    rw [ha1, ← ha2]
  unfold midSwap4
  rw [h1, h2]
  simp only [P.tensor_comp, P.comp_id, P.id_comp, P.braid_natural]

/-- Helper: `(μ ⊗ μ) ≫ μ` is invariant under the middle swap `id 1 ⊗ braid 1 1 ⊗ id 1`. -/
private theorem midSwap4_comp_mul4 {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (midSwap4 P) (P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ) =
      P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ := by
  have hreassoc : P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ =
      P.comp (P.tensor (P.id 1) (P.tensor B.μ (P.id 1) : P.Hom 3 2) : P.Hom 4 3)
        (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) := by
    have hsplit : (P.tensor B.μ B.μ : P.Hom 4 2) =
        P.comp (P.tensor B.μ (P.id 2) : P.Hom 4 3) (P.tensor (P.id 1) B.μ : P.Hom 3 2) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    have ha1 : (P.tensor (P.tensor B.μ (P.id 1) : P.Hom 3 2) (P.id 1) : P.Hom 4 3) =
        P.tensor B.μ (P.id 2) := by
      have h := P.tensor_assoc B.μ (P.id 1) (P.id 1)
      rw [P.tensor_id] at h
      simpa only [homCast_rfl] using h
    have ha2 : (P.tensor (P.tensor (P.id 1) B.μ : P.Hom 3 2) (P.id 1) : P.Hom 4 3) =
        P.tensor (P.id 1) (P.tensor B.μ (P.id 1) : P.Hom 3 2) := by
      simpa only [homCast_rfl] using P.tensor_assoc (P.id 1) B.μ (P.id 1)
    calc
      P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ
        = P.comp (P.tensor B.μ (P.id 2) : P.Hom 4 3)
            (P.comp (P.tensor (P.id 1) B.μ : P.Hom 3 2) B.μ) := by
          rw [hsplit, P.assoc]
      _ = P.comp (P.tensor B.μ (P.id 2) : P.Hom 4 3)
            (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) := by
          rw [← B.mul_assoc]
      _ = P.comp (P.comp (P.tensor (P.tensor B.μ (P.id 1) : P.Hom 3 2) (P.id 1) : P.Hom 4 3)
            (P.tensor B.μ (P.id 1) : P.Hom 3 2)) B.μ := by
          rw [← P.assoc, ha1]
      _ = P.comp (P.tensor (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) (P.id 1)) B.μ := by
          rw [P.tensor_comp, P.id_comp]
      _ = P.comp (P.tensor (P.comp (P.tensor (P.id 1) B.μ : P.Hom 3 2) B.μ) (P.id 1)) B.μ := by
          rw [B.mul_assoc]
      _ = P.comp (P.comp (P.tensor (P.tensor (P.id 1) B.μ : P.Hom 3 2) (P.id 1) : P.Hom 4 3)
            (P.tensor B.μ (P.id 1) : P.Hom 3 2)) B.μ := by
          rw [P.tensor_comp, P.id_comp]
      _ = P.comp (P.tensor (P.id 1) (P.tensor B.μ (P.id 1) : P.Hom 3 2) : P.Hom 4 3)
            (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) := by
          rw [ha2, P.assoc]
  rw [hreassoc, ← P.assoc]
  congr 1
  unfold midSwap4
  rw [P.tensor_comp, P.id_comp, P.tensor_comp, B.mul_comm, P.id_comp]

/-- Helper: `(η ⊗ η) ≫ μ = η`. -/
private theorem unit_tensor_unit_mul {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (P.tensor B.η B.η) B.μ = B.η := by
  have hfac : P.tensor B.η B.η = P.comp (P.tensor B.η (P.id 0)) (P.tensor (P.id 1) B.η) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hzr : (P.tensor B.η (P.id 0) : P.Hom 0 1) = B.η := by
    simpa only [homCast_rfl] using P.tensor_zero_right B.η
  rw [hfac, hzr, P.assoc, B.unit_right, P.comp_id]

/-- Helper: `δ ≫ (ε ⊗ ε) = ε`. -/
private theorem comul_counit_tensor_counit {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.δ (P.tensor B.ε B.ε) = B.ε :=
  B.toOp.unit_tensor_unit_mul

/-- Left distributivity of composition over convolution for comonoid endomorphisms. -/
theorem comp_conv_left {P : PROP.{u}} (B : CommBialgInPROP P) {f g h : P.Hom 1 1}
    (hδ : P.comp f B.δ = P.comp B.δ (P.tensor f f)) :
    P.comp f (B.conv g h) = B.conv (P.comp f g) (P.comp f h) := by
  unfold conv
  rw [← P.assoc, hδ, P.assoc, ← P.assoc (P.tensor f f), P.tensor_comp]

/-- Right distributivity of composition over convolution for monoid endomorphisms. -/
theorem comp_conv_right {P : PROP.{u}} (B : CommBialgInPROP P) {f g h : P.Hom 1 1}
    (hμ : P.comp (P.tensor h h) B.μ = P.comp B.μ h) :
    P.comp (B.conv f g) h = B.conv (P.comp f h) (P.comp g h) := by
  unfold conv
  rw [P.assoc, P.assoc, ← hμ, ← P.assoc (P.tensor f g), P.tensor_comp]

/-- Convolution of two monoid endomorphisms is a monoid endomorphism. -/
theorem conv_μ {P : PROP.{u}} (B : CommBialgInPROP P) {f g : P.Hom 1 1}
    (hf : P.comp (P.tensor f f) B.μ = P.comp B.μ f)
    (hg : P.comp (P.tensor g g) B.μ = P.comp B.μ g) :
    P.comp (P.tensor (B.conv f g) (B.conv f g)) B.μ = P.comp B.μ (B.conv f g) := by
  unfold conv
  have hsplit : P.tensor (P.comp B.δ (P.comp (P.tensor f g) B.μ))
      (P.comp B.δ (P.comp (P.tensor f g) B.μ)) =
      P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
        (P.comp (P.tensor (P.tensor f g) (P.tensor f g) : P.Hom 4 4)
          (P.tensor B.μ B.μ : P.Hom 4 2)) := by
    simp only [P.tensor_comp]
  calc
    P.comp (P.tensor (P.comp B.δ (P.comp (P.tensor f g) B.μ))
        (P.comp B.δ (P.comp (P.tensor f g) B.μ))) B.μ
      = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (P.tensor (P.tensor f g) (P.tensor f g) : P.Hom 4 4)
            (P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ)) := by
        rw [hsplit]; simp only [P.assoc]
    _ = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (P.tensor (P.tensor f g) (P.tensor f g) : P.Hom 4 4)
            (P.comp (midSwap4 P) (P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ))) := by
        rw [B.midSwap4_comp_mul4]
    _ = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (midSwap4 P)
            (P.comp (P.tensor (P.tensor f f) (P.tensor g g) : P.Hom 4 4)
              (P.comp (P.tensor B.μ B.μ : P.Hom 4 2) B.μ))) := by
        simp only [← P.assoc (P.tensor (P.tensor f g) (P.tensor f g)), midSwap4_natural, P.assoc]
    _ = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (midSwap4 P)
            (P.comp (P.tensor (P.comp (P.tensor f f) B.μ) (P.comp (P.tensor g g) B.μ) :
                P.Hom 4 2) B.μ)) := by
        simp only [← P.assoc (P.tensor (P.tensor f f) (P.tensor g g)), P.tensor_comp]
    _ = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (midSwap4 P)
            (P.comp (P.tensor B.μ B.μ : P.Hom 4 2) (P.comp (P.tensor f g) B.μ))) := by
        rw [hf, hg, ← P.tensor_comp, P.assoc]
    _ = P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
          (P.comp (midSwap4 P) (P.tensor B.μ B.μ : P.Hom 4 2)))
          (P.comp (P.tensor f g) B.μ) := by
        simp only [P.assoc]
    _ = P.comp B.μ (P.comp B.δ (P.comp (P.tensor f g) B.μ)) := by
        unfold midSwap4
        rw [← B.bialg, P.assoc]

/-- Convolution of two unit-preserving endomorphisms preserves `η`. -/
theorem conv_η {P : PROP.{u}} (B : CommBialgInPROP P) {f g : P.Hom 1 1}
    (hf : P.comp B.η f = B.η) (hg : P.comp B.η g = B.η) :
    P.comp B.η (B.conv f g) = B.η := by
  unfold conv
  rw [← P.assoc, B.unit_comul, ← P.assoc, P.tensor_comp, hf, hg, B.unit_tensor_unit_mul]

/-- Convolution of two comonoid endomorphisms is a comonoid endomorphism. -/
theorem conv_δ {P : PROP.{u}} (B : CommBialgInPROP P) {f g : P.Hom 1 1}
    (hf : P.comp f B.δ = P.comp B.δ (P.tensor f f))
    (hg : P.comp g B.δ = P.comp B.δ (P.tensor g g)) :
    P.comp (B.conv f g) B.δ = P.comp B.δ (P.tensor (B.conv f g) (B.conv f g)) := by
  have hop := B.toOp.conv_μ hf.symm hg.symm
  have hconv : B.toOp.conv f g = B.conv f g := by
    change P.comp (P.comp B.δ (P.tensor f g)) B.μ = P.comp B.δ (P.comp (P.tensor f g) B.μ)
    exact P.assoc _ _ _
  change P.comp B.δ (P.tensor (B.toOp.conv f g) (B.toOp.conv f g)) =
    P.comp (B.toOp.conv f g) B.δ at hop
  rw [hconv] at hop
  exact hop.symm

/-- Convolution of two counit-preserving endomorphisms preserves `ε`. -/
theorem conv_ε {P : PROP.{u}} (B : CommBialgInPROP P) {f g : P.Hom 1 1}
    (hf : P.comp f B.ε = B.ε) (hg : P.comp g B.ε = B.ε) :
    P.comp (B.conv f g) B.ε = B.ε := by
  unfold conv
  rw [P.assoc, P.assoc, B.mul_counit, P.tensor_comp, hf, hg, B.comul_counit_tensor_counit]

/-- `convZero = ε ≫ η` preserves multiplication. -/
theorem convZero_μ {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (P.tensor B.convZero B.convZero) B.μ = P.comp B.μ B.convZero := by
  unfold convZero
  rw [← P.tensor_comp, P.assoc, B.unit_tensor_unit_mul, ← B.mul_counit, P.assoc]

/-- `convZero = ε ≫ η` preserves unit. -/
theorem convZero_η {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.η B.convZero = B.η := by
  unfold convZero
  rw [← P.assoc, B.unit_counit, P.id_comp]

/-- `convZero = ε ≫ η` preserves comultiplication. -/
theorem convZero_δ {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.convZero B.δ = P.comp B.δ (P.tensor B.convZero B.convZero) :=
  B.toOp.convZero_μ.symm

/-- `convZero = ε ≫ η` preserves counit. -/
theorem convZero_ε {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.convZero B.ε = B.ε :=
  B.toOp.convZero_η

end CommBialgInPROP

/-! ### `R`-Linear Bialgebras in a PROP (`RingBialgInPROP`) -/

/-- An `R`-bialgebra (commutative bialgebra equipped with scalar endomorphisms `scale r`
forming a semiring homomorphism into the convolution/composition endomorphism semiring)
in an arbitrary PROP `P`. -/
structure RingBialgInPROP (R : Type w) [CommSemiring R] (P : PROP.{u})
    extends CommBialgInPROP P where
  /-- Scalar multiplication endomorphism `1 ⟶ 1` for `r : R`. -/
  scale : R → P.Hom 1 1
  /-- Zero scalar is `ε ≫ η`. -/
  scale_zero : scale 0 = P.comp ε η
  /-- Unit scalar is `id 1`. -/
  scale_one : scale 1 = P.id 1
  /-- Scalar addition is convolution: `scale (r + s) = δ ≫ (scale r ⊗ scale s) ≫ μ`. -/
  scale_add (r s : R) : scale (r + s) = P.comp δ (P.comp (P.tensor (scale r) (scale s)) μ)
  /-- Scalar multiplication is composition: `scale (r * s) = scale s ≫ scale r`. -/
  scale_mul (r s : R) : scale (r * s) = P.comp (scale s) (scale r)
  /-- Scalars are monoid homomorphisms: `(scale r ⊗ scale r) ≫ μ = μ ≫ scale r`. -/
  scale_μ (r : R) : P.comp (P.tensor (scale r) (scale r)) μ = P.comp μ (scale r)
  /-- Scalars preserve the unit: `η ≫ scale r = η`. -/
  scale_η (r : R) : P.comp η (scale r) = η
  /-- Scalars are comonoid homomorphisms: `scale r ≫ δ = δ ≫ (scale r ⊗ scale r)`. -/
  scale_δ (r : R) : P.comp (scale r) δ = P.comp δ (P.tensor (scale r) (scale r))
  /-- Scalars preserve the counit: `scale r ≫ ε = ε`. -/
  scale_ε (r : R) : P.comp (scale r) ε = ε

namespace RingBialgInPROP

/-- Push forward an `R`-bialgebra along any `PROPFunctor`. -/
def map {R : Type w} [CommSemiring R] {P : PROP.{u}} {Q : PROP.{v}}
    (F : PROPFunctor P Q) (B : RingBialgInPROP R P) : RingBialgInPROP R Q where
  toCommBialgInPROP := B.toCommBialgInPROP.map F
  scale r := F.map (B.scale r)
  scale_zero := by
    have h := congrArg F.map B.scale_zero
    simpa only [CommBialgInPROP.map, CommMonInPROP.map, CommComonInPROP.map, F.map_comp] using h
  scale_one := by
    rw [B.scale_one, F.map_id]
  scale_add r s := by
    have h := congrArg F.map (B.scale_add r s)
    simpa only [CommBialgInPROP.map, CommMonInPROP.map, CommComonInPROP.map,
      F.map_comp, F.map_tensor] using h
  scale_mul r s := by
    have h := congrArg F.map (B.scale_mul r s)
    simpa only [F.map_comp] using h
  scale_μ r := by
    have h := congrArg F.map (B.scale_μ r)
    simpa only [CommBialgInPROP.map, CommMonInPROP.map, F.map_comp, F.map_tensor] using h
  scale_η r := by
    have h := congrArg F.map (B.scale_η r)
    simpa only [CommBialgInPROP.map, CommMonInPROP.map, F.map_comp] using h
  scale_δ r := by
    have h := congrArg F.map (B.scale_δ r)
    simpa only [CommBialgInPROP.map, CommComonInPROP.map, F.map_comp, F.map_tensor] using h
  scale_ε r := by
    have h := congrArg F.map (B.scale_ε r)
    simpa only [CommBialgInPROP.map, CommComonInPROP.map, F.map_comp] using h

/-- View an `R`-bialgebra in `P` as an `R`-bialgebra in `P.op`. -/
def toOp {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) : RingBialgInPROP R P.op where
  toCommBialgInPROP := B.toCommBialgInPROP.toOp
  scale := B.scale
  scale_zero := B.scale_zero
  scale_one := B.scale_one
  scale_add r s := by
    change B.scale (r + s) = P.comp (P.comp B.δ (P.tensor (B.scale r) (B.scale s))) B.μ
    rw [P.assoc]
    exact B.scale_add r s
  scale_mul r s := by
    change B.scale (r * s) = P.comp (B.scale r) (B.scale s)
    rw [mul_comm]
    exact B.scale_mul s r
  scale_μ r := (B.scale_δ r).symm
  scale_η r := B.scale_ε r
  scale_δ r := (B.scale_μ r).symm
  scale_ε r := B.scale_η r

end RingBialgInPROP

/-! ### Commutative Hopf Algebras in a PROP (`HopfAlgInPROP`) -/

/-- A commutative Hopf algebra in an arbitrary PROP `P`: a commutative bialgebra equipped with
an antipode `antipode : P.Hom 1 1` satisfying the left Hopf law. -/
structure HopfAlgInPROP (P : PROP.{u}) extends CommBialgInPROP P where
  /-- Antipode `1 ⟶ 1`. -/
  antipode : P.Hom 1 1
  /-- Left Hopf law: `δ ≫ (antipode ⊗ id 1) ≫ μ = ε ≫ η`. -/
  hopf_left : P.comp δ (P.comp (P.tensor antipode (P.id 1)) μ) = P.comp ε η

namespace HopfAlgInPROP

/-- View a commutative Hopf algebra in `P` as a commutative Hopf algebra in `P.op`. -/
def toOp {P : PROP.{u}} (H : HopfAlgInPROP P) : HopfAlgInPROP P.op where
  toCommBialgInPROP := H.toCommBialgInPROP.toOp
  antipode := H.antipode
  hopf_left := by
    change P.comp (P.comp H.δ (P.tensor H.antipode (P.id 1))) H.μ = P.comp H.ε H.η
    rw [P.assoc]
    exact H.hopf_left

/-- Push forward a commutative Hopf algebra along any `PROPFunctor`. -/
def map {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q) (H : HopfAlgInPROP P) :
    HopfAlgInPROP Q where
  toCommBialgInPROP := H.toCommBialgInPROP.map F
  antipode := F.map H.antipode
  hopf_left := by
    have h := congrArg F.map H.hopf_left
    simpa only [CommBialgInPROP.map, CommMonInPROP.map, CommComonInPROP.map,
      F.map_comp, F.map_tensor, F.map_id] using h

/-- Derived right Hopf law: `δ ≫ (id 1 ⊗ antipode) ≫ μ = ε ≫ η`. -/
theorem hopf_right {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp H.δ (P.comp (P.tensor (P.id 1) H.antipode) H.μ) = P.comp H.ε H.η := by
  change H.toCommBialgInPROP.conv (P.id 1) H.antipode = H.toCommBialgInPROP.convZero
  rw [H.toCommBialgInPROP.conv_comm]
  exact H.hopf_left

theorem conv_antipode_id {P : PROP.{u}} (H : HopfAlgInPROP P) :
    H.toCommBialgInPROP.conv H.antipode (P.id 1) = H.toCommBialgInPROP.convZero :=
  H.hopf_left

theorem conv_id_antipode {P : PROP.{u}} (H : HopfAlgInPROP P) :
    H.toCommBialgInPROP.conv (P.id 1) H.antipode = H.toCommBialgInPROP.convZero :=
  H.hopf_right

/-- Uniqueness of the antipode: any left convolution inverse of `id 1` equals `antipode`. -/
theorem antipode_unique {P : PROP.{u}} (H : HopfAlgInPROP P) (f : P.Hom 1 1)
    (hf : P.comp H.δ (P.comp (P.tensor f (P.id 1)) H.μ) = P.comp H.ε H.η) :
    f = H.antipode := by
  let B := H.toCommBialgInPROP
  have hf' : B.conv f (P.id 1) = B.convZero := hf
  calc
    f = B.conv f B.convZero := (B.conv_zero_right f).symm
    _ = B.conv f (B.conv (P.id 1) H.antipode) := by rw [← H.conv_id_antipode]
    _ = B.conv (B.conv f (P.id 1)) H.antipode := (B.conv_assoc f (P.id 1) H.antipode).symm
    _ = B.conv B.convZero H.antipode := by rw [hf']
    _ = H.antipode := B.conv_zero_left H.antipode

/-- The antipode preserves the unit: `η ≫ antipode = η`. -/
theorem antipode_η {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp H.η H.antipode = H.η := by
  have h1 := congrArg (P.comp H.η) H.hopf_left
  have hrhs : P.comp H.η (P.comp H.ε H.η) = H.η := by
    rw [← P.assoc, H.unit_counit, P.id_comp]
  have hfac : P.tensor (P.comp H.η H.antipode) H.η =
      P.comp (P.tensor (P.comp H.η H.antipode) (P.id 0)) (P.tensor (P.id 1) H.η) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hzr : (P.tensor (P.comp H.η H.antipode) (P.id 0) : P.Hom 0 1) = P.comp H.η H.antipode := by
    simpa only [homCast_rfl] using P.tensor_zero_right (P.comp H.η H.antipode)
  have hlhs : P.comp H.η (P.comp H.δ (P.comp (P.tensor H.antipode (P.id 1)) H.μ)) =
      P.comp H.η H.antipode := by
    calc
      P.comp H.η (P.comp H.δ (P.comp (P.tensor H.antipode (P.id 1)) H.μ))
        = P.comp (P.comp H.η H.δ) (P.comp (P.tensor H.antipode (P.id 1)) H.μ) := by
          rw [P.assoc]
      _ = P.comp (P.tensor H.η H.η) (P.comp (P.tensor H.antipode (P.id 1)) H.μ) := by
          rw [H.unit_comul]
      _ = P.comp (P.tensor (P.comp H.η H.antipode) H.η) H.μ := by
          rw [← P.assoc, P.tensor_comp, P.comp_id]
      _ = P.comp (P.comp H.η H.antipode) (P.comp (P.tensor (P.id 1) H.η) H.μ) := by
          rw [hfac, hzr, P.assoc]
      _ = P.comp H.η H.antipode := by rw [H.unit_right, P.comp_id]
  rw [hlhs, hrhs] at h1
  exact h1

/-- The antipode preserves the counit: `antipode ≫ ε = ε`. -/
theorem antipode_ε {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp H.antipode H.ε = H.ε :=
  H.toOp.antipode_η

/-- Binary comultiplication on two wires `2 ⟶ 4` used for `2 ⟶ 1` convolution. -/
private def comul2 {P : PROP.{u}} (B : CommBialgInPROP P) : P.Hom 2 4 :=
  P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (CommBialgInPROP.midSwap4 P)

private theorem comul2_coassoc {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (comul2 B) (P.tensor (comul2 B) (P.id 2) : P.Hom 4 6) =
      P.comp (comul2 B) (P.tensor (P.id 2) (comul2 B) : P.Hom 4 6) := by
  have hmid : CommBialgInPROP.midSwap4 P = midSwap P 1 1 1 1 := rfl
  have hnatL : P.comp (midSwap P 1 1 1 1)
      (P.tensor (P.tensor B.δ B.δ : P.Hom 2 4) (P.id 2) : P.Hom 4 6) =
      P.comp (P.tensor (P.tensor B.δ (P.id 1) : P.Hom 2 3)
        (P.tensor B.δ (P.id 1) : P.Hom 2 3) : P.Hom 4 6) (midSwap P 2 1 2 1) := by
    have h := (midSwap_natural P B.δ (P.id 1) B.δ (P.id 1)).symm
    simpa only [P.tensor_id] using h
  have hnatR : P.comp (midSwap P 1 1 1 1)
      (P.tensor (P.id 2) (P.tensor B.δ B.δ : P.Hom 2 4) : P.Hom 4 6) =
      P.comp (P.tensor (P.tensor (P.id 1) B.δ : P.Hom 2 3)
        (P.tensor (P.id 1) B.δ : P.Hom 2 3) : P.Hom 4 6) (midSwap P 1 2 1 2) := by
    have h := (midSwap_natural P (P.id 1) B.δ (P.id 1) B.δ).symm
    simpa only [P.tensor_id] using h
  have hperm : P.comp (midSwap P 2 1 2 1)
      (P.tensor (midSwap P 1 1 1 1) (P.id 2) : P.Hom 6 6) =
      P.comp (midSwap P 1 2 1 2)
        (P.tensor (P.id 2) (midSwap P 1 1 1 1) : P.Hom 6 6) := by
    have hp : PermPROP.comp (midSwap PermPROP 2 1 2 1)
        (PermPROP.tensor (midSwap PermPROP 1 1 1 1) (PermPROP.id 2) : PermPROP.Hom 6 6) =
        PermPROP.comp (midSwap PermPROP 1 2 1 2)
          (PermPROP.tensor (PermPROP.id 2) (midSwap PermPROP 1 1 1 1) : PermPROP.Hom 6 6) := by
      apply Equiv.ext
      intro x
      fin_cases x <;> decide
    have h := congrArg (PermPROP.elim P).map hp
    simpa only [PROPFunctor.map_comp, PROPFunctor.map_tensor, PROPFunctor.map_id,
      elim_midSwap] using h
  have hL : P.comp (comul2 B) (P.tensor (comul2 B) (P.id 2) : P.Hom 4 6) =
      P.comp (P.tensor (P.comp B.δ (P.tensor B.δ (P.id 1) : P.Hom 2 3))
          (P.comp B.δ (P.tensor B.δ (P.id 1) : P.Hom 2 3)) : P.Hom 2 6)
        (P.comp (midSwap P 2 1 2 1) (P.tensor (midSwap P 1 1 1 1) (P.id 2) : P.Hom 6 6)) := by
    unfold comul2
    rw [hmid]
    calc
      P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1))
          (P.tensor (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1)) (P.id 2) :
            P.Hom 4 6)
        = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
            (P.comp (P.comp (midSwap P 1 1 1 1)
              (P.tensor (P.tensor B.δ B.δ : P.Hom 2 4) (P.id 2) : P.Hom 4 6))
              (P.tensor (midSwap P 1 1 1 1) (P.id 2) : P.Hom 6 6)) := by
          have hf : (P.tensor (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1))
              (P.id 2) : P.Hom 4 6) =
              P.comp (P.tensor (P.tensor B.δ B.δ : P.Hom 2 4) (P.id 2) : P.Hom 4 6)
                (P.tensor (midSwap P 1 1 1 1) (P.id 2) : P.Hom 6 6) := by
            rw [P.tensor_comp, P.id_comp]
          rw [hf]; simp only [P.assoc]
      _ = P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
            (P.tensor (P.tensor B.δ (P.id 1) : P.Hom 2 3)
              (P.tensor B.δ (P.id 1) : P.Hom 2 3) : P.Hom 4 6))
            (P.comp (midSwap P 2 1 2 1)
              (P.tensor (midSwap P 1 1 1 1) (P.id 2) : P.Hom 6 6)) := by
          rw [hnatL]; simp only [P.assoc]
      _ = _ := by rw [P.tensor_comp]
  have hR : P.comp (comul2 B) (P.tensor (P.id 2) (comul2 B) : P.Hom 4 6) =
      P.comp (P.tensor (P.comp B.δ (P.tensor (P.id 1) B.δ : P.Hom 2 3))
          (P.comp B.δ (P.tensor (P.id 1) B.δ : P.Hom 2 3)) : P.Hom 2 6)
        (P.comp (midSwap P 1 2 1 2) (P.tensor (P.id 2) (midSwap P 1 1 1 1) : P.Hom 6 6)) := by
    unfold comul2
    rw [hmid]
    calc
      P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1))
          (P.tensor (P.id 2) (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1)) :
            P.Hom 4 6)
        = P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
            (P.comp (P.comp (midSwap P 1 1 1 1)
              (P.tensor (P.id 2) (P.tensor B.δ B.δ : P.Hom 2 4) : P.Hom 4 6))
              (P.tensor (P.id 2) (midSwap P 1 1 1 1) : P.Hom 6 6)) := by
          have hf : (P.tensor (P.id 2)
              (P.comp (P.tensor B.δ B.δ : P.Hom 2 4) (midSwap P 1 1 1 1)) : P.Hom 4 6) =
              P.comp (P.tensor (P.id 2) (P.tensor B.δ B.δ : P.Hom 2 4) : P.Hom 4 6)
                (P.tensor (P.id 2) (midSwap P 1 1 1 1) : P.Hom 6 6) := by
            rw [P.tensor_comp, P.id_comp]
          rw [hf]; simp only [P.assoc]
      _ = P.comp (P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
            (P.tensor (P.tensor (P.id 1) B.δ : P.Hom 2 3)
              (P.tensor (P.id 1) B.δ : P.Hom 2 3) : P.Hom 4 6))
            (P.comp (midSwap P 1 2 1 2)
              (P.tensor (P.id 2) (midSwap P 1 1 1 1) : P.Hom 6 6)) := by
          rw [hnatR]; simp only [P.assoc]
      _ = _ := by rw [P.tensor_comp]
  rw [hL, hR, B.comul_assoc, hperm]

private theorem comul2_counit_left {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (comul2 B) (P.tensor (P.tensor B.ε B.ε) (P.id 2) : P.Hom 4 2) = P.id 2 := by
  have hmid : CommBialgInPROP.midSwap4 P = midSwap P 1 1 1 1 := rfl
  have hid : midSwap P 0 1 0 1 = P.id 2 := by
    have hp : midSwap PermPROP 0 1 0 1 = PermPROP.id 2 := by
      apply Equiv.ext
      intro x
      fin_cases x <;> decide
    have h := congrArg (PermPROP.elim P).map hp
    simpa only [elim_midSwap, PROPFunctor.map_id] using h
  have hnat : P.comp (midSwap P 1 1 1 1) (P.tensor (P.tensor B.ε B.ε) (P.id 2) : P.Hom 4 2) =
      P.tensor (P.tensor B.ε (P.id 1) : P.Hom 2 1) (P.tensor B.ε (P.id 1) : P.Hom 2 1) := by
    have h := (midSwap_natural P B.ε (P.id 1) B.ε (P.id 1)).symm
    simpa only [P.tensor_id, hid, P.comp_id] using h
  unfold comul2
  rw [hmid, P.assoc, hnat, P.tensor_comp, B.counit_left, P.tensor_id]

private theorem comul2_counit_right {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (comul2 B) (P.tensor (P.id 2) (P.tensor B.ε B.ε) : P.Hom 4 2) = P.id 2 := by
  have hmid : CommBialgInPROP.midSwap4 P = midSwap P 1 1 1 1 := rfl
  have hid : midSwap P 1 0 1 0 = P.id 2 := by
    have hp : midSwap PermPROP 1 0 1 0 = PermPROP.id 2 := by
      apply Equiv.ext
      intro x
      fin_cases x <;> decide
    have h := congrArg (PermPROP.elim P).map hp
    simpa only [elim_midSwap, PROPFunctor.map_id] using h
  have hnat : P.comp (midSwap P 1 1 1 1) (P.tensor (P.id 2) (P.tensor B.ε B.ε) : P.Hom 4 2) =
      P.tensor (P.tensor (P.id 1) B.ε : P.Hom 2 1) (P.tensor (P.id 1) B.ε : P.Hom 2 1) := by
    have h := (midSwap_natural P (P.id 1) B.ε (P.id 1) B.ε).symm
    simpa only [P.tensor_id, hid, P.comp_id] using h
  unfold comul2
  rw [hmid, P.assoc, hnat, P.tensor_comp, B.counit_right, P.tensor_id]

/-- Binary convolution on `P.Hom 2 1`. -/
private def conv2 {P : PROP.{u}} (B : CommBialgInPROP P) (f g : P.Hom 2 1) : P.Hom 2 1 :=
  P.comp (comul2 B) (P.comp (P.tensor f g) B.μ)

private def conv2Zero {P : PROP.{u}} (B : CommBialgInPROP P) : P.Hom 2 1 :=
  P.comp (P.tensor B.ε B.ε) B.η

private theorem conv2_assoc {P : PROP.{u}} (B : CommBialgInPROP P) (f g h : P.Hom 2 1) :
    conv2 B (conv2 B f g) h = conv2 B f (conv2 B g h) := by
  unfold conv2
  have hassoc : (P.tensor (P.tensor f g) h : P.Hom 6 3) = P.tensor f (P.tensor g h) := by
    simpa only [homCast_rfl] using P.tensor_assoc f g h
  have hL : P.tensor (P.comp (comul2 B) (P.comp (P.tensor f g) B.μ)) h =
      P.comp (P.tensor (comul2 B) (P.id 2) : P.Hom 4 6)
        (P.comp (P.tensor (P.tensor f g) h : P.Hom 6 3) (P.tensor B.μ (P.id 1) : P.Hom 3 2)) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hR : P.tensor f (P.comp (comul2 B) (P.comp (P.tensor g h) B.μ)) =
      P.comp (P.tensor (P.id 2) (comul2 B) : P.Hom 4 6)
        (P.comp (P.tensor f (P.tensor g h) : P.Hom 6 3) (P.tensor (P.id 1) B.μ : P.Hom 3 2)) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  calc
    P.comp (comul2 B) (P.comp (P.tensor (P.comp (comul2 B) (P.comp (P.tensor f g) B.μ)) h) B.μ)
      = P.comp (P.comp (comul2 B) (P.tensor (comul2 B) (P.id 2) : P.Hom 4 6))
          (P.comp (P.tensor (P.tensor f g) h : P.Hom 6 3)
            (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ)) := by
        rw [hL]; simp only [P.assoc]
    _ = P.comp (P.comp (comul2 B) (P.tensor (P.id 2) (comul2 B) : P.Hom 4 6))
          (P.comp (P.tensor f (P.tensor g h) : P.Hom 6 3)
            (P.comp (P.tensor (P.id 1) B.μ : P.Hom 3 2) B.μ)) := by
        rw [comul2_coassoc B, hassoc, B.mul_assoc]
    _ = P.comp (comul2 B)
          (P.comp (P.tensor f (P.comp (comul2 B) (P.comp (P.tensor g h) B.μ))) B.μ) := by
        rw [hR]; simp only [P.assoc]

private theorem conv2_zero_left {P : PROP.{u}} (B : CommBialgInPROP P) (f : P.Hom 2 1) :
    conv2 B (conv2Zero B) f = f := by
  unfold conv2 conv2Zero
  have hfac : (P.tensor (P.comp (P.tensor B.ε B.ε) B.η) f : P.Hom 4 2) =
      P.comp (P.tensor (P.tensor B.ε B.ε) (P.id 2) : P.Hom 4 2)
        (P.comp (P.tensor (P.id 0) f : P.Hom 2 1) (P.tensor B.η (P.id 1) : P.Hom 1 2)) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hzl : (P.tensor (P.id 0) f : P.Hom 2 1) = f := by
    simpa only [homCast_rfl] using P.tensor_zero_left f
  rw [hfac, hzl]
  calc
    P.comp (comul2 B) (P.comp (P.comp (P.tensor (P.tensor B.ε B.ε) (P.id 2) : P.Hom 4 2)
        (P.comp f (P.tensor B.η (P.id 1) : P.Hom 1 2))) B.μ)
      = P.comp (P.comp (comul2 B) (P.tensor (P.tensor B.ε B.ε) (P.id 2) : P.Hom 4 2))
          (P.comp f (P.comp (P.tensor B.η (P.id 1) : P.Hom 1 2) B.μ)) := by
        simp only [P.assoc]
    _ = f := by rw [comul2_counit_left B, B.unit_left, P.id_comp, P.comp_id]

private theorem conv2_zero_right {P : PROP.{u}} (B : CommBialgInPROP P) (f : P.Hom 2 1) :
    conv2 B f (conv2Zero B) = f := by
  unfold conv2 conv2Zero
  have hfac : (P.tensor f (P.comp (P.tensor B.ε B.ε) B.η) : P.Hom 4 2) =
      P.comp (P.tensor (P.id 2) (P.tensor B.ε B.ε) : P.Hom 4 2)
        (P.comp (P.tensor f (P.id 0) : P.Hom 2 1) (P.tensor (P.id 1) B.η : P.Hom 1 2)) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hzr : (P.tensor f (P.id 0) : P.Hom 2 1) = f := by
    simpa only [homCast_rfl] using P.tensor_zero_right f
  rw [hfac, hzr]
  calc
    P.comp (comul2 B) (P.comp (P.comp (P.tensor (P.id 2) (P.tensor B.ε B.ε) : P.Hom 4 2)
        (P.comp f (P.tensor (P.id 1) B.η : P.Hom 1 2))) B.μ)
      = P.comp (P.comp (comul2 B) (P.tensor (P.id 2) (P.tensor B.ε B.ε) : P.Hom 4 2))
          (P.comp f (P.comp (P.tensor (P.id 1) B.η : P.Hom 1 2) B.μ)) := by
        simp only [P.assoc]
    _ = f := by rw [comul2_counit_right B, B.unit_right, P.id_comp, P.comp_id]

/-- The antipode is a monoid homomorphism: `(antipode ⊗ antipode) ≫ μ = μ ≫ antipode`. -/
theorem antipode_μ {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp (P.tensor H.antipode H.antipode) H.μ = P.comp H.μ H.antipode := by
  let B := H.toCommBialgInPROP
  have hleft : conv2 B (P.comp H.μ H.antipode) H.μ = conv2Zero B := by
    unfold conv2 conv2Zero comul2
    calc
      P.comp (P.comp (P.tensor H.δ H.δ : P.Hom 2 4) (CommBialgInPROP.midSwap4 P))
          (P.comp (P.tensor (P.comp H.μ H.antipode) H.μ : P.Hom 4 2) H.μ)
        = P.comp (P.comp (P.tensor H.δ H.δ : P.Hom 2 4)
            (P.comp (CommBialgInPROP.midSwap4 P) (P.tensor H.μ H.μ : P.Hom 4 2)))
            (P.comp (P.tensor H.antipode (P.id 1)) H.μ) := by
          have h1 : (P.tensor (P.comp H.μ H.antipode) H.μ : P.Hom 4 2) =
              P.comp (P.tensor H.μ H.μ : P.Hom 4 2) (P.tensor H.antipode (P.id 1)) := by
            rw [P.tensor_comp, P.comp_id]
          rw [h1]
          simp only [P.assoc]
      _ = P.comp H.μ (P.comp H.δ (P.comp (P.tensor H.antipode (P.id 1)) H.μ)) := by
          unfold CommBialgInPROP.midSwap4
          rw [← H.bialg, P.assoc]
      _ = P.comp H.μ (P.comp H.ε H.η) := by rw [H.hopf_left]
      _ = P.comp (P.tensor H.ε H.ε) H.η := by rw [← P.assoc, H.mul_counit]
  have hright : conv2 B H.μ (P.comp (P.tensor H.antipode H.antipode) H.μ) = conv2Zero B := by
    unfold conv2 conv2Zero comul2
    have hfac : (P.tensor H.μ (P.comp (P.tensor H.antipode H.antipode) H.μ) : P.Hom 4 2) =
        P.comp (P.tensor (P.tensor (P.id 1) (P.id 1))
            (P.tensor H.antipode H.antipode) : P.Hom 4 4)
          (P.tensor H.μ H.μ : P.Hom 4 2) := by
      rw [P.tensor_comp, P.tensor_id, P.id_comp]
    have hcomb : P.tensor (P.comp H.δ (P.comp (P.tensor (P.id 1) H.antipode) H.μ))
        (P.comp H.δ (P.comp (P.tensor (P.id 1) H.antipode) H.μ)) =
        P.comp (P.tensor H.δ H.δ : P.Hom 2 4)
          (P.comp (P.tensor (P.tensor (P.id 1) H.antipode)
              (P.tensor (P.id 1) H.antipode) : P.Hom 4 4)
            (P.tensor H.μ H.μ : P.Hom 4 2)) := by
      simp only [P.tensor_comp]
    calc
      P.comp (P.comp (P.tensor H.δ H.δ : P.Hom 2 4) (CommBialgInPROP.midSwap4 P))
          (P.comp (P.tensor H.μ (P.comp (P.tensor H.antipode H.antipode) H.μ) : P.Hom 4 2) H.μ)
        = P.comp (P.tensor H.δ H.δ : P.Hom 2 4)
            (P.comp (P.comp (CommBialgInPROP.midSwap4 P)
                (P.tensor (P.tensor (P.id 1) (P.id 1))
                  (P.tensor H.antipode H.antipode) : P.Hom 4 4))
              (P.comp (P.tensor H.μ H.μ : P.Hom 4 2) H.μ)) := by
          rw [hfac]; simp only [P.assoc]
      _ = P.comp (P.tensor H.δ H.δ : P.Hom 2 4)
            (P.comp (P.tensor (P.tensor (P.id 1) H.antipode)
                (P.tensor (P.id 1) H.antipode) : P.Hom 4 4)
              (P.comp (CommBialgInPROP.midSwap4 P)
                (P.comp (P.tensor H.μ H.μ : P.Hom 4 2) H.μ))) := by
          rw [← CommBialgInPROP.midSwap4_natural]; simp only [P.assoc]
      _ = P.comp (P.tensor (P.comp H.δ (P.comp (P.tensor (P.id 1) H.antipode) H.μ))
            (P.comp H.δ (P.comp (P.tensor (P.id 1) H.antipode) H.μ))) H.μ := by
          rw [B.midSwap4_comp_mul4, hcomb]
          simp only [P.assoc]
          rfl
      _ = P.comp (P.tensor (P.comp H.ε H.η) (P.comp H.ε H.η)) H.μ := by
          rw [H.hopf_right]
      _ = P.comp (P.tensor H.ε H.ε) H.η := by
          rw [← P.tensor_comp, P.assoc, B.unit_tensor_unit_mul]
  symm
  calc
    P.comp H.μ H.antipode
      = conv2 B (P.comp H.μ H.antipode) (conv2Zero B) := (conv2_zero_right B _).symm
    _ = conv2 B (P.comp H.μ H.antipode)
          (conv2 B H.μ (P.comp (P.tensor H.antipode H.antipode) H.μ)) := by rw [← hright]
    _ = conv2 B (conv2 B (P.comp H.μ H.antipode) H.μ)
          (P.comp (P.tensor H.antipode H.antipode) H.μ) := (conv2_assoc B _ _ _).symm
    _ = conv2 B (conv2Zero B) (P.comp (P.tensor H.antipode H.antipode) H.μ) := by rw [hleft]
    _ = P.comp (P.tensor H.antipode H.antipode) H.μ := conv2_zero_left B _

/-- The antipode is a comonoid homomorphism:
`antipode ≫ δ = δ ≫ (antipode ⊗ antipode)`. -/
theorem antipode_δ {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp H.antipode H.δ = P.comp H.δ (P.tensor H.antipode H.antipode) :=
  H.toOp.antipode_μ.symm

/-- In a commutative Hopf algebra, the antipode is an involution: `antipode ≫ antipode = id 1`. -/
theorem antipode_comp_antipode {P : PROP.{u}} (H : HopfAlgInPROP P) :
    P.comp H.antipode H.antipode = P.id 1 := by
  let B := H.toCommBialgInPROP
  have hinv : B.conv (P.comp H.antipode H.antipode) H.antipode = B.convZero := by
    calc
      B.conv (P.comp H.antipode H.antipode) H.antipode
        = B.conv (P.comp H.antipode H.antipode) (P.comp H.antipode (P.id 1)) := by
          rw [P.comp_id]
      _ = P.comp H.antipode (B.conv H.antipode (P.id 1)) :=
          (B.comp_conv_left H.antipode_δ).symm
      _ = P.comp H.antipode B.convZero := by rw [H.conv_antipode_id]
      _ = P.comp H.ε H.η := by
          change P.comp H.antipode (P.comp H.ε H.η) = P.comp H.ε H.η
          rw [← P.assoc, H.antipode_ε]
  calc
    P.comp H.antipode H.antipode
      = B.conv (P.comp H.antipode H.antipode) B.convZero := (B.conv_zero_right _).symm
    _ = B.conv (P.comp H.antipode H.antipode) (B.conv H.antipode (P.id 1)) := by
        rw [← H.conv_antipode_id]
    _ = B.conv (B.conv (P.comp H.antipode H.antipode) H.antipode) (P.id 1) :=
        (B.conv_assoc _ _ _).symm
    _ = B.conv B.convZero (P.id 1) := by rw [hinv]
    _ = P.id 1 := B.conv_zero_left (P.id 1)

end HopfAlgInPROP

/-! ### Canonical Bridges: `ℕ`, `ZMod 2`, and `ℤ` -/

namespace CommBialgInPROP

/-- Iterated convolution `n`-fold scalar `1 ⟶ 1` in any commutative bialgebra. -/
def natScale {P : PROP.{u}} (B : CommBialgInPROP P) : ℕ → P.Hom 1 1
  | 0 => B.convZero
  | n + 1 => B.conv (natScale B n) (P.id 1)

theorem natScale_zero {P : PROP.{u}} (B : CommBialgInPROP P) :
    B.natScale 0 = P.comp B.ε B.η := rfl

theorem natScale_one {P : PROP.{u}} (B : CommBialgInPROP P) :
    B.natScale 1 = P.id 1 :=
  B.conv_zero_left (P.id 1)

theorem natScale_add {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    B.natScale (m + n) = B.conv (B.natScale m) (B.natScale n) := by
  induction n with
  | zero => exact (B.conv_zero_right (B.natScale m)).symm
  | succ n ih =>
    change B.conv (B.natScale (m + n)) (P.id 1) = B.conv (B.natScale m) (B.conv (B.natScale n) _)
    rw [ih, B.conv_assoc]

theorem natScale_μ {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (P.tensor (B.natScale n) (B.natScale n)) B.μ = P.comp B.μ (B.natScale n) := by
  induction n with
  | zero => exact B.convZero_μ
  | succ n ih =>
    exact B.conv_μ ih (by rw [P.tensor_id, P.id_comp, P.comp_id])

theorem natScale_η {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp B.η (B.natScale n) = B.η := by
  induction n with
  | zero => exact B.convZero_η
  | succ n ih => exact B.conv_η ih (P.comp_id B.η)

theorem natScale_δ {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (B.natScale n) B.δ = P.comp B.δ (P.tensor (B.natScale n) (B.natScale n)) := by
  induction n with
  | zero => exact B.convZero_δ
  | succ n ih =>
    exact B.conv_δ ih (by rw [P.tensor_id, P.id_comp, P.comp_id])

theorem natScale_ε {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (B.natScale n) B.ε = B.ε := by
  induction n with
  | zero => exact B.convZero_ε
  | succ n ih => exact B.conv_ε ih (P.id_comp B.ε)

theorem natScale_mul {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    B.natScale (m * n) = P.comp (B.natScale n) (B.natScale m) := by
  induction m with
  | zero =>
    simp only [Nat.zero_mul, natScale_zero]
    rw [← P.assoc, B.natScale_ε n]
  | succ m ih =>
    rw [Nat.add_mul, Nat.one_mul, B.natScale_add, ih]
    change B.conv (P.comp (B.natScale n) (B.natScale m)) (B.natScale n) =
      P.comp (B.natScale n) (B.conv (B.natScale m) (P.id 1))
    rw [B.comp_conv_left (B.natScale_δ n), P.comp_id]

/-- Canonical `ℕ`-bialgebra structure on any commutative bialgebra via iterated convolution. -/
def toRingBialgNat {P : PROP.{u}} (B : CommBialgInPROP P) : RingBialgInPROP ℕ P where
  toCommBialgInPROP := B
  scale := B.natScale
  scale_zero := B.natScale_zero
  scale_one := B.natScale_one
  scale_add := B.natScale_add
  scale_mul := B.natScale_mul
  scale_μ := B.natScale_μ
  scale_η := B.natScale_η
  scale_δ := B.natScale_δ
  scale_ε := B.natScale_ε

private theorem zmod2_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · left; rfl
  · right; rfl

/-- Canonical `ZMod 2`-bialgebra structure on any characteristic-2 commutative bialgebra
(`δ ≫ μ = ε ≫ η`), providing the bridge to ZX/Clifford/CNOT linear algebra over `𝔽₂`. -/
def toRingBialgZMod2 {P : PROP.{u}} (B : CommBialgInPROP P)
    (h : P.comp B.δ B.μ = P.comp B.ε B.η) : RingBialgInPROP (ZMod 2) P where
  toCommBialgInPROP := B
  scale r := if r = 0 then P.comp B.ε B.η else P.id 1
  scale_zero := by simp
  scale_one := by simp
  scale_add r s := by
    rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl
    · simp only [add_zero, ↓reduceIte]
      exact (B.conv_zero_left B.convZero).symm
    · simp only [zero_add, one_ne_zero, ↓reduceIte]
      exact (B.conv_zero_left (P.id 1)).symm
    · simp only [add_zero, one_ne_zero, ↓reduceIte]
      exact (B.conv_zero_right (P.id 1)).symm
    · have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      simp only [h11, ↓reduceIte, one_ne_zero, P.tensor_id, P.id_comp]
      exact h.symm
  scale_mul r s := by
    rcases zmod2_cases r with rfl | rfl <;> rcases zmod2_cases s with rfl | rfl
    · simp only [mul_zero, ↓reduceIte]
      rw [← P.assoc, P.assoc B.ε, B.unit_counit, P.comp_id]
    · simp only [zero_mul, ↓reduceIte, one_ne_zero, P.id_comp]
    · simp only [mul_zero, ↓reduceIte, one_ne_zero, P.comp_id]
    · simp only [mul_one, one_ne_zero, ↓reduceIte, P.id_comp]
  scale_μ r := by
    rcases zmod2_cases r with rfl | rfl
    · simp only [↓reduceIte]
      exact B.convZero_μ
    · simp only [one_ne_zero, ↓reduceIte, P.tensor_id, P.id_comp, P.comp_id]
  scale_η r := by
    rcases zmod2_cases r with rfl | rfl
    · simp only [↓reduceIte]
      exact B.convZero_η
    · simp only [one_ne_zero, ↓reduceIte, P.comp_id]
  scale_δ r := by
    rcases zmod2_cases r with rfl | rfl
    · simp only [↓reduceIte]
      exact B.convZero_δ
    · simp only [one_ne_zero, ↓reduceIte, P.tensor_id, P.id_comp, P.comp_id]
  scale_ε r := by
    rcases zmod2_cases r with rfl | rfl
    · simp only [↓reduceIte]
      exact B.convZero_ε
    · simp only [one_ne_zero, ↓reduceIte, P.id_comp]

end CommBialgInPROP

namespace HopfAlgInPROP

/-- Any characteristic-2 commutative bialgebra (`δ ≫ μ = ε ≫ η`) is canonically a Hopf algebra
with trivial antipode `id 1`. -/
def ofChar2 {P : PROP.{u}} (B : CommBialgInPROP P)
    (h : P.comp B.δ B.μ = P.comp B.ε B.η) : HopfAlgInPROP P where
  toCommBialgInPROP := B
  antipode := P.id 1
  hopf_left := by
    rw [P.tensor_id, P.id_comp]
    exact h

/-- Integer scalar `1 ⟶ 1` in a commutative Hopf algebra: `natScale n` for `n ≥ 0` and
`antipode ≫ natScale (n + 1)` for `-(n + 1)`. -/
def intScale {P : PROP.{u}} (H : HopfAlgInPROP P) : ℤ → P.Hom 1 1
  | Int.ofNat n => H.toCommBialgInPROP.natScale n
  | Int.negSucc n => P.comp H.antipode (H.toCommBialgInPROP.natScale (n + 1))

theorem intScale_μ {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    P.comp (P.tensor (H.intScale z) (H.intScale z)) H.μ = P.comp H.μ (H.intScale z) := by
  cases z with
  | ofNat n => exact H.toCommBialgInPROP.natScale_μ n
  | negSucc n =>
    unfold intScale
    rw [← P.tensor_comp, P.assoc, H.toCommBialgInPROP.natScale_μ (n + 1), ← P.assoc, H.antipode_μ,
      P.assoc]

theorem intScale_η {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    P.comp H.η (H.intScale z) = H.η := by
  cases z with
  | ofNat n => exact H.toCommBialgInPROP.natScale_η n
  | negSucc n =>
    unfold intScale
    rw [← P.assoc, H.antipode_η, H.toCommBialgInPROP.natScale_η (n + 1)]

theorem intScale_δ {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    P.comp (H.intScale z) H.δ = P.comp H.δ (P.tensor (H.intScale z) (H.intScale z)) := by
  cases z with
  | ofNat n => exact H.toCommBialgInPROP.natScale_δ n
  | negSucc n =>
    unfold intScale
    rw [P.assoc, H.toCommBialgInPROP.natScale_δ (n + 1), ← P.assoc, H.antipode_δ, P.assoc,
      P.tensor_comp]

theorem intScale_ε {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    P.comp (H.intScale z) H.ε = H.ε := by
  cases z with
  | ofNat n => exact H.toCommBialgInPROP.natScale_ε n
  | negSucc n =>
    unfold intScale
    rw [P.assoc, H.toCommBialgInPROP.natScale_ε (n + 1), H.antipode_ε]

private theorem intScale_add_one {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    H.intScale (z + 1) = H.toCommBialgInPROP.conv (H.intScale z) (P.id 1) := by
  let B := H.toCommBialgInPROP
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change B.convZero = B.conv (P.comp H.antipode (B.natScale 1)) (P.id 1)
      rw [B.natScale_one, P.comp_id]
      exact H.conv_antipode_id.symm
    | succ k =>
      change P.comp H.antipode (B.natScale (k + 1)) =
        B.conv (P.comp H.antipode (B.conv (B.natScale (k + 1)) (P.id 1))) (P.id 1)
      rw [B.comp_conv_left H.antipode_δ, P.comp_id, B.conv_assoc,
        H.conv_antipode_id, B.conv_zero_right]

private theorem intScale_sub_one {P : PROP.{u}} (H : HopfAlgInPROP P) (z : ℤ) :
    H.intScale (z - 1) = H.toCommBialgInPROP.conv (H.intScale z) H.antipode := by
  let B := H.toCommBialgInPROP
  have h1 : H.intScale z = B.conv (H.intScale (z - 1)) (P.id 1) := by
    have := H.intScale_add_one (z - 1)
    rwa [sub_add_cancel] at this
  calc
    H.intScale (z - 1)
      = B.conv (H.intScale (z - 1)) B.convZero := (B.conv_zero_right _).symm
    _ = B.conv (H.intScale (z - 1)) (B.conv (P.id 1) H.antipode) := by rw [← H.conv_id_antipode]
    _ = B.conv (B.conv (H.intScale (z - 1)) (P.id 1)) H.antipode := (B.conv_assoc _ _ _).symm
    _ = B.conv (H.intScale z) H.antipode := by rw [← h1]

theorem intScale_add {P : PROP.{u}} (H : HopfAlgInPROP P) (a b : ℤ) :
    H.intScale (a + b) = H.toCommBialgInPROP.conv (H.intScale a) (H.intScale b) := by
  let B := H.toCommBialgInPROP
  induction b using Int.induction_on with
  | zero =>
    rw [add_zero]
    exact (B.conv_zero_right (H.intScale a)).symm
  | succ n ih =>
    rw [← add_assoc, H.intScale_add_one, ih, B.conv_assoc, ← H.intScale_add_one]
  | pred n ih =>
    rw [← add_sub_assoc, H.intScale_sub_one, ih, B.conv_assoc, ← H.intScale_sub_one]

theorem intScale_mul {P : PROP.{u}} (H : HopfAlgInPROP P) (a b : ℤ) :
    H.intScale (a * b) = P.comp (H.intScale b) (H.intScale a) := by
  let B := H.toCommBialgInPROP
  have hS : ∀ z : ℤ, P.comp (H.intScale z) H.antipode = H.intScale (-z) := by
    intro z
    have hinv : B.conv (P.comp (H.intScale z) H.antipode) (H.intScale z) = B.convZero := by
      calc
        B.conv (P.comp (H.intScale z) H.antipode) (H.intScale z)
          = B.conv (P.comp (H.intScale z) H.antipode) (P.comp (H.intScale z) (P.id 1)) := by
            rw [P.comp_id]
        _ = P.comp (H.intScale z) (B.conv H.antipode (P.id 1)) :=
            (B.comp_conv_left (H.intScale_δ z)).symm
        _ = P.comp (H.intScale z) B.convZero := by rw [H.conv_antipode_id]
        _ = P.comp H.ε H.η := by
            change P.comp (H.intScale z) (P.comp H.ε H.η) = P.comp H.ε H.η
            rw [← P.assoc, H.intScale_ε z]
    have hinv2 : B.conv (H.intScale z) (H.intScale (-z)) = B.convZero := by
      rw [← H.intScale_add, add_neg_cancel]
      rfl
    calc
      P.comp (H.intScale z) H.antipode
        = B.conv (P.comp (H.intScale z) H.antipode) B.convZero := (B.conv_zero_right _).symm
      _ = B.conv (P.comp (H.intScale z) H.antipode) (B.conv (H.intScale z) (H.intScale (-z))) := by
          rw [← hinv2]
      _ = B.conv (B.conv (P.comp (H.intScale z) H.antipode) (H.intScale z)) (H.intScale (-z)) :=
          (B.conv_assoc _ _ _).symm
      _ = B.conv B.convZero (H.intScale (-z)) := by rw [hinv]
      _ = H.intScale (-z) := B.conv_zero_left _
  induction a using Int.induction_on with
  | zero =>
    rw [zero_mul]
    change P.comp H.ε H.η = P.comp (H.intScale b) (P.comp H.ε H.η)
    rw [← P.assoc, H.intScale_ε b]
  | succ n ih =>
    rw [add_mul, one_mul, H.intScale_add, ih, H.intScale_add_one,
      B.comp_conv_left (H.intScale_δ b), P.comp_id]
  | pred n ih =>
    rw [sub_mul, one_mul, sub_eq_add_neg, H.intScale_add, ih, H.intScale_sub_one,
      B.comp_conv_left (H.intScale_δ b), hS b]

/-- Canonical `ℤ`-bialgebra structure on any commutative Hopf algebra in `P`. -/
def toRingBialgInt {P : PROP.{u}} (H : HopfAlgInPROP P) : RingBialgInPROP ℤ P where
  toCommBialgInPROP := H.toCommBialgInPROP
  scale := H.intScale
  scale_zero := rfl
  scale_one := H.toCommBialgInPROP.natScale_one
  scale_add := H.intScale_add
  scale_mul := H.intScale_mul
  scale_μ := H.intScale_μ
  scale_η := H.intScale_η
  scale_δ := H.intScale_δ
  scale_ε := H.intScale_ε

end HopfAlgInPROP

/-- Any `R`-bialgebra over a `CommRing R` is canonically a Hopf algebra with
antipode `scale (-1)`. -/
def RingBialgInPROP.toHopfAlg {R : Type w} [CommRing R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) : HopfAlgInPROP P where
  toCommBialgInPROP := B.toCommBialgInPROP
  antipode := B.scale (-1)
  hopf_left := by
    rw [← B.scale_one, ← B.scale_add (-1) 1, neg_add_cancel, B.scale_zero]

/-! ### Compatibility with Mathlib's `HopfObj` and `Hopf` -/

section MathlibInterop

open CategoryTheory

/-- View a `HopfAlgInPROP P` as a Mathlib `HopfObj` on `⟨1⟩ : P.Obj`. -/
@[instance_reducible]
def HopfAlgInPROP.toHopfObj {P : PROP.{u}} (H : HopfAlgInPROP P) : HopfObj (⟨1⟩ : P.Obj) where
  toBimonObj := H.toCommBialgInPROP.toBimonObj
  antipode := H.antipode
  antipode_left := H.hopf_left
  antipode_right := H.hopf_right

/-- Package a `HopfAlgInPROP P` as an object of Mathlib's `Hopf P.Obj`. -/
def HopfAlgInPROP.toHopf {P : PROP.{u}} (H : HopfAlgInPROP P) : Hopf P.Obj :=
  @Hopf.mk P.Obj _ _ _ (⟨1⟩ : P.Obj) H.toHopfObj

/-- Recover a `HopfAlgInPROP P` from a commutative/cocommutative Mathlib `HopfObj` on `⟨1⟩`. -/
def HopfAlgInPROP.ofHopfObj {P : PROP.{u}} [HopfObj (⟨1⟩ : P.Obj)]
    [IsCommMonObj (⟨1⟩ : P.Obj)] [IsCommComonObj (⟨1⟩ : P.Obj)] : HopfAlgInPROP P where
  toCommBialgInPROP := CommBialgInPROP.ofBimonObj
  antipode := HopfObj.antipode (X := (⟨1⟩ : P.Obj))
  hopf_left := HopfObj.antipode_left (X := (⟨1⟩ : P.Obj))

end MathlibInterop

end CoherenceTheorems
