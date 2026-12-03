/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import CoherenceTheorems.Syntax.InteractingHopf.Span

/-!
# Syntactic Theories $\mathbf{IH}_R^{\mathrm{Rel}}$ and $\mathbf{IH}_R$

This file constructs the purely syntactic dagger PROPs `IHRel R` ($\mathbf{IH}_R^{\mathrm{Rel}}$)
and `IH R` ($\mathbf{IH}_R$) by successive dagger-PROP quotients of `IHSp R`, with zero dependence
on matrices or semantic models:

1. **`IHRel R := DaggerQuotPROP (IHSp R) (IHRelBone R)`**: adds the single bone equation
   `IHSp.bone R = id 0`, proved equivalent to white Frobenius separability
   `c wμ ≫ g wμ = id 1` (`IHSp.white_special_iff_bone`, `IHRel.white_special`) over any
   `CommRing R`, with universal properties `IHRel.liftOfIHSp`, `IHRel.lift`, `IHRel.lift_unique`.
2. **Field property (`IHRel.b1_of_field`)**: over any `[Field K]`, axiom `(B1)`
   (`c [l] ≫ g [l] = id 1` for `l ≠ 0`) follows directly from `(W1)` and `sc l⁻¹ ≫ sc l = id 1`,
   giving the purely syntactic field equivalence
   `IHRel.equivIH_of_field : PROPEquiv (IHRel K).toPROP (IH K).toPROP`.
3. **`IH R := DaggerQuotPROP (IHRel R) (IHB1 R)`**: adds axiom `(B1)` inverting all non-zero
   scalars of `R`, with universal properties `IH.liftOfIHRel`, `IH.lift`, `IH.lift_unique`.
4. **Purely syntactic localization equivalence (`IH.equivIHRelFrac`)**: over any integral domain
   `R`, equips `(IH R).toPROP` with a `FractionRing R`-bialgebra (`IH.fracRingBialg R`), defines
   `IH.gFrac := HAPROP.elim (IH.fracRingBialg R)`, and constructs mutually inverse dagger PROP
   functors `IH.toIHRelFrac` and `IH.ofIHRelFrac` yielding
   `IH.equivIHRelFrac : PROPEquiv (IH R).toPROP (IHRel (FractionRing R)).toPROP`.
-/

@[expose] public section

universe u v

namespace CoherenceTheorems.Syntax

/-! ### 1. Linear Relations Syntax `IHRel R` (`bone = id 0`) -/

/-- The bone equation `IHSp.bone R = id 0` quotienting `IHSp R` to `IHRel R`. -/
inductive IHRelBone (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHSp R).Hom m n → (IHSp R).Hom m n → Prop
  | bone : IHRelBone R (IHSp.bone R) ((IHSp R).id 0)

/-- The syntactic dagger PROP $\mathbf{IH}_R^{\mathrm{Rel}}$ obtained from `IHSp R` by adding
the single bone equation `IHSp.bone R = id 0`. -/
def IHRel (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHSp R) (IHRelBone R)

namespace IHSp

variable {R : Type u} [CommRing R]

/-- Equivalence of the bone equation and white Frobenius separability over any `CommRing R`:
for any dagger PROP functor `F : IHSp R ⟶ Q`, `F` validates `c wμ ≫ g wμ = id 1` if and only if
`F` kills the bone scalar `IHSp.bone R = id 0`. -/
theorem white_special_iff_bone {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q) :
    F.map ((IHSp R).comp ((c R).map HAPROP.wμ) ((g R).map HAPROP.wμ)) = Q.id 1 ↔
      F.map (bone R) = Q.id 0 := by
  let b : Q.Hom 0 0 := F.map (bone R)
  have hws : F.map ((IHSp R).comp ((c R).map HAPROP.wμ) ((g R).map HAPROP.wμ)) =
      Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b := by
    rw [white_special_eq_id_tensor_bone, F.map_tensor, F.map_id]
  constructor
  · intro h
    rw [hws] at h
    have h0 : Q.comp (F.map ((g R).map HAPROP.wη))
        (Q.comp (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b)
          (F.map ((c R).map HAPROP.wη))) =
        Q.comp (F.map ((g R).map HAPROP.wη)) (Q.comp (Q.id 1) (F.map ((c R).map HAPROP.wη))) := by
      rw [h]
    have hRHS : Q.comp (F.map ((g R).map HAPROP.wη))
        (Q.comp (Q.id 1) (F.map ((c R).map HAPROP.wη))) = Q.id 0 := by
      rw [Q.id_comp, ← F.map_comp, IHSp.w2, F.map_id]
    have hLHS : Q.comp (F.map ((g R).map HAPROP.wη))
        (Q.comp (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b)
          (F.map ((c R).map HAPROP.wη))) = b := by
      have hg : F.map ((g R).map HAPROP.wη) =
          Q.tensor (m₁ := 0) (n₁ := 1) (m₂ := 0) (n₂ := 0)
            (F.map ((g R).map HAPROP.wη)) (Q.id 0) :=
        (Q.tensor_zero_right _).symm
      have hc : F.map ((c R).map HAPROP.wη) =
          Q.tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
            (F.map ((c R).map HAPROP.wη)) (Q.id 0) :=
        (Q.tensor_zero_right _).symm
      conv_lhs => rw [hg, hc]
      rw [Q.tensor_comp, Q.tensor_comp, Q.id_comp, Q.comp_id, Q.id_comp,
        ← F.map_comp, IHSp.w2, F.map_id]
      exact Q.tensor_zero_left b
    exact hLHS.symm.trans (h0.trans hRHS)
  · intro hb
    rw [hws]
    dsimp only [b]
    rw [hb]
    exact Q.tensor_zero_right (Q.id 1)

end IHSp

namespace IHRel

section Basic

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHSp R ⟶ IHRel R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHSp R) (IHRel R) :=
  DaggerQuotPROP.proj (IHSp R) (IHRelBone R)

/-- Graph embedding `HAPROP R ⟶ (IHRel R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (HAPROP R) (IHRel R).toPROP :=
  (IHSp.g R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(HAPROP R).op ⟶ (IHRel R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (HAPROP R).op (IHRel R).toPROP :=
  (IHSp.c R).comp (proj R).toPROPFunctor

@[simp]
theorem proj_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (proj R).map ((IHSp.g R).map f) = (g R).map f :=
  rfl

@[simp]
theorem proj_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (proj R).map ((IHSp.c R).map f) = (c R).map f :=
  rfl

@[simp]
theorem dagger_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (IHRel R).dagger ((g R).map f) = (c R).map f :=
  rfl

@[simp]
theorem dagger_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (IHRel R).dagger ((c R).map f) = (g R).map f :=
  rfl

/-! #### Axioms in `IHRel R` -/

theorem bone_eq_id :
    (IHRel R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bε) = (IHRel R).id 0 :=
  DaggerQuotPROP.sound .bone

theorem w1 (l : R) (hl : l ≠ 0) :
    (IHRel R).comp ((g R).map (HAPROP.sc l)) ((c R).map (HAPROP.sc l)) = (IHRel R).id 1 :=
  congrArg (proj R).map (IHSp.w1 l hl)

theorem w2 :
    (IHRel R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wη) = (IHRel R).id 0 :=
  congrArg (proj R).map (IHSp.w2 (R := R))

theorem w3 :
    (IHRel R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wμ) =
      (IHRel R).comp (m := 2) (n := 3) (k := 2)
        ((IHRel R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.wμ) ((IHRel R).id 1))
        ((IHRel R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHRel R).id 1) ((g R).map HAPROP.wμ)) :=
  congrArg (proj R).map (IHSp.w3 (R := R))

theorem w4 :
    (IHRel R).comp (m := 2) (n := 3) (k := 2)
        ((IHRel R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bδ) ((IHRel R).id 1))
        ((IHRel R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHRel R).id 1) ((c R).map HAPROP.bδ)) =
      (IHRel R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bδ) :=
  congrArg (proj R).map (IHSp.w4 (R := R))

theorem w5 :
    (IHRel R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wμ) =
      (IHRel R).comp ((c R).map HAPROP.bε)
        ((IHRel R).comp ((g R).map HAPROP.bδ)
          ((IHRel R).tensor ((IHRel R).id 1) ((g R).map (HAPROP.sc (-1))))) :=
  congrArg (proj R).map (IHSp.w5 (R := R))

theorem w7 (k : R) :
    (IHRel R).comp ((g R).map HAPROP.bδ)
        ((IHRel R).tensor ((c R).map (HAPROP.sc k)) ((IHRel R).id 1)) =
      (IHRel R).comp ((c R).map (HAPROP.sc k))
        ((IHRel R).comp ((g R).map HAPROP.bδ)
          ((IHRel R).tensor ((IHRel R).id 1) ((g R).map (HAPROP.sc k)))) :=
  congrArg (proj R).map (IHSp.w7 k)

theorem w8 (k : R) :
    (IHRel R).comp
        ((IHRel R).tensor ((g R).map (HAPROP.sc k)) ((IHRel R).id 1))
        ((c R).map HAPROP.bδ) =
      (IHRel R).comp
        ((IHRel R).tensor ((IHRel R).id 1) ((c R).map (HAPROP.sc k)))
        ((IHRel R).comp ((c R).map HAPROP.bδ) ((g R).map (HAPROP.sc k))) :=
  congrArg (proj R).map (IHSp.w8 k)

/-- White Frobenius separability `c wμ ≫ g wμ = id 1` in `IHRel R` over any `CommRing R`. -/
theorem white_special :
    (IHRel R).comp ((c R).map HAPROP.wμ) ((g R).map HAPROP.wμ) = (IHRel R).id 1 :=
  (IHSp.white_special_iff_bone (proj R)).mpr (bone_eq_id (R := R))

/-! #### Universal Properties of `IHRel R` -/

/-- Lift a dagger PROP functor `F : IHSp R ⟶ Q` killing `IHSp.bone R` to `IHRel R ⟶ Q`. -/
def liftOfIHSp {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q)
    (hbone : F.map (IHSp.bone R) = Q.id 0) :
    DaggerPROPFunctor (IHRel R) Q :=
  DaggerQuotPROP.lift F (fun hr => by
    cases hr
    rw [F.map_id]
    exact hbone)

@[simp]
theorem liftOfIHSp_proj {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q) (hbone)
    {m n : ℕ} (f : (IHSp R).Hom m n) :
    (liftOfIHSp F hbone).map ((proj R).map f) = F.map f :=
  rfl

theorem liftOfIHSp_unique {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q) (hbone)
    (H : DaggerPROPFunctor (IHRel R) Q) (hH : (proj R).comp H = F) :
    H = liftOfIHSp F hbone :=
  DaggerQuotPROP.lift_unique F _ H hH

/-- Dagger universal property of `IHRel R`: any `F : HAPROP R ⟶ Q.toPROP` validating
`(W1)–(W5), (W7)` and the bone equation extends uniquely to a
`DaggerPROPFunctor (IHRel R) Q`. -/
def lift {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (HAPROP.sc l)) (Q.dagger (F.map (HAPROP.sc l))) = Q.id 1)
    (hw2 : Q.comp (F.map HAPROP.wη) (Q.dagger (F.map HAPROP.wη)) = Q.id 0)
    (hw3 : Q.comp (F.map HAPROP.wμ) (Q.dagger (F.map HAPROP.wμ)) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (Q.dagger (F.map HAPROP.wμ)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (F.map HAPROP.wμ)))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (F.map HAPROP.bδ) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (Q.dagger (F.map HAPROP.bδ))) =
      Q.comp (Q.dagger (F.map HAPROP.bδ)) (F.map HAPROP.bδ))
    (hw5 : Q.comp (F.map HAPROP.wη) (Q.dagger (F.map HAPROP.wμ)) =
      Q.comp (Q.dagger (F.map HAPROP.bε))
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc (-1))))))
    (hw7 : ∀ k : R,
      Q.comp (F.map HAPROP.bδ)
        (Q.tensor (Q.dagger (F.map (HAPROP.sc k))) (Q.id 1)) =
      Q.comp (Q.dagger (F.map (HAPROP.sc k)))
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc k)))))
    (hbone : Q.comp (Q.dagger (F.map HAPROP.bε)) (F.map HAPROP.bε) = Q.id 0) :
    DaggerPROPFunctor (IHRel R) Q :=
  liftOfIHSp (IHSp.lift F hw1 hw2 hw3 hw4 hw5 hw7) (by
    change Q.comp (Q.dagger (F.map HAPROP.bε)) (F.map HAPROP.bε) = Q.id 0
    exact hbone)

@[simp]
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone) {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map ((g R).map f) = F.map f :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone) {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map ((c R).map f) = Q.dagger (F.map f) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone) (H : DaggerPROPFunctor (IHRel R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone :=
  DaggerQuotPROP.hom_ext
    (IHSp.lift_unique F hw1 hw2 hw3 hw4 hw5 hw7 ((proj R).comp H) hF)

end Basic

/-! #### Field Property in `IHRel K`: Axiom `(B1)` Automatically Holds -/

section FieldB1

variable {K : Type u} [Field K]

/-- Over a field `K`, the cograph of a non-zero scalar equals the graph of its inverse in
`IHRel K` (direct syntactic proof from `(W1)` and `sc l⁻¹ ≫ sc l = id 1`). -/
theorem c_sc_eq_g_inv (l : K) (hl : l ≠ 0) :
    (c K).map (HAPROP.sc l) = (g K).map (HAPROP.sc l⁻¹) := by
  have hinv : (IHRel K).comp ((g K).map (HAPROP.sc l⁻¹)) ((g K).map (HAPROP.sc l)) =
      (IHRel K).id 1 := by
    rw [← (g K).map_comp, ← HAPROP.sc_mul l l⁻¹, mul_inv_cancel₀ hl, HAPROP.sc_one, (g K).map_id]
  calc
    (c K).map (HAPROP.sc l)
      = (IHRel K).comp ((IHRel K).id 1) ((c K).map (HAPROP.sc l)) := ((IHRel K).id_comp _).symm
    _ = (IHRel K).comp ((IHRel K).comp ((g K).map (HAPROP.sc l⁻¹)) ((g K).map (HAPROP.sc l)))
          ((c K).map (HAPROP.sc l)) := by rw [hinv]
    _ = (IHRel K).comp ((g K).map (HAPROP.sc l⁻¹))
          ((IHRel K).comp ((g K).map (HAPROP.sc l)) ((c K).map (HAPROP.sc l))) :=
        (IHRel K).assoc _ _ _
    _ = (g K).map (HAPROP.sc l⁻¹) := by rw [w1 l hl, (IHRel K).comp_id]

/-- Over a field `K`, axiom `(B1)` (`c [l] ≫ g [l] = id 1` for `l ≠ 0`) already holds in
`IHRel K` (direct syntactic proof from `(W1)` and `sc l⁻¹ ≫ sc l = id 1`). -/
theorem b1_of_field (l : K) (hl : l ≠ 0) :
    (IHRel K).comp ((c K).map (HAPROP.sc l)) ((g K).map (HAPROP.sc l)) = (IHRel K).id 1 := by
  rw [c_sc_eq_g_inv l hl, ← (g K).map_comp, ← HAPROP.sc_mul l l⁻¹, mul_inv_cancel₀ hl,
    HAPROP.sc_one, (g K).map_id]

end FieldB1

end IHRel

/-! ### 2. Full Interacting Hopf Algebras `IH R` (`(B1)`) & Localization Equivalence -/

/-- Axiom `(B1)`: every non-zero scalar `l ∈ R` satisfies `c [l] ≫ g [l] = id 1`. -/
inductive IHB1 (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHRel R).Hom m n → (IHRel R).Hom m n → Prop
  | b1 (l : R) (hl : l ≠ 0) :
      IHB1 R
        ((IHRel R).comp ((IHRel.c R).map (HAPROP.sc l)) ((IHRel.g R).map (HAPROP.sc l)))
        ((IHRel R).id 1)

/-- The full syntactic dagger PROP $\mathbf{IH}_R$ of Interacting Hopf Algebras over `R`,
obtained from `IHRel R` by adding `(B1)` (inverting all non-zero scalars of `R`). -/
def IH (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHRel R) (IHB1 R)

namespace IH

section Basic

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHRel R ⟶ IH R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHRel R) (IH R) :=
  DaggerQuotPROP.proj (IHRel R) (IHB1 R)

/-- Canonical quotient projection `IHSp R ⟶ IH R`. -/
def ofIHSp (R : Type u) [CommRing R] : DaggerPROPFunctor (IHSp R) (IH R) :=
  (IHRel.proj R).comp (proj R)

/-- Graph embedding `HAPROP R ⟶ (IH R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (HAPROP R) (IH R).toPROP :=
  (IHRel.g R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(HAPROP R).op ⟶ (IH R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (HAPROP R).op (IH R).toPROP :=
  (IHRel.c R).comp (proj R).toPROPFunctor

@[simp]
theorem proj_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (proj R).map ((IHRel.g R).map f) = (g R).map f :=
  rfl

@[simp]
theorem proj_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (proj R).map ((IHRel.c R).map f) = (c R).map f :=
  rfl

@[simp]
theorem dagger_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (IH R).dagger ((g R).map f) = (c R).map f :=
  rfl

@[simp]
theorem dagger_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (IH R).dagger ((c R).map f) = (g R).map f :=
  rfl

/-! #### Axioms in `IH R` -/

theorem b1 (l : R) (hl : l ≠ 0) :
    (IH R).comp ((c R).map (HAPROP.sc l)) ((g R).map (HAPROP.sc l)) = (IH R).id 1 :=
  DaggerQuotPROP.sound (.b1 l hl)

theorem bone_eq_id :
    (IH R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bε) = (IH R).id 0 :=
  congrArg (proj R).map (IHRel.bone_eq_id (R := R))

theorem w1 (l : R) (hl : l ≠ 0) :
    (IH R).comp ((g R).map (HAPROP.sc l)) ((c R).map (HAPROP.sc l)) = (IH R).id 1 :=
  congrArg (proj R).map (IHRel.w1 l hl)

theorem w2 :
    (IH R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wη) = (IH R).id 0 :=
  congrArg (proj R).map (IHRel.w2 (R := R))

theorem w3 :
    (IH R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wμ) =
      (IH R).comp (m := 2) (n := 3) (k := 2)
        ((IH R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.wμ) ((IH R).id 1))
        ((IH R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IH R).id 1) ((g R).map HAPROP.wμ)) :=
  congrArg (proj R).map (IHRel.w3 (R := R))

theorem w4 :
    (IH R).comp (m := 2) (n := 3) (k := 2)
        ((IH R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bδ) ((IH R).id 1))
        ((IH R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IH R).id 1) ((c R).map HAPROP.bδ)) =
      (IH R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bδ) :=
  congrArg (proj R).map (IHRel.w4 (R := R))

theorem w5 :
    (IH R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wμ) =
      (IH R).comp ((c R).map HAPROP.bε)
        ((IH R).comp ((g R).map HAPROP.bδ)
          ((IH R).tensor ((IH R).id 1) ((g R).map (HAPROP.sc (-1))))) :=
  congrArg (proj R).map (IHRel.w5 (R := R))

theorem w7 (k : R) :
    (IH R).comp ((g R).map HAPROP.bδ)
        ((IH R).tensor ((c R).map (HAPROP.sc k)) ((IH R).id 1)) =
      (IH R).comp ((c R).map (HAPROP.sc k))
        ((IH R).comp ((g R).map HAPROP.bδ)
          ((IH R).tensor ((IH R).id 1) ((g R).map (HAPROP.sc k)))) :=
  congrArg (proj R).map (IHRel.w7 k)

theorem w8 (k : R) :
    (IH R).comp
        ((IH R).tensor ((g R).map (HAPROP.sc k)) ((IH R).id 1))
        ((c R).map HAPROP.bδ) =
      (IH R).comp
        ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc k)))
        ((IH R).comp ((c R).map HAPROP.bδ) ((g R).map (HAPROP.sc k))) :=
  congrArg (proj R).map (IHRel.w8 k)

/-- White Frobenius separability `c wμ ≫ g wμ = id 1` in `IH R`. -/
theorem white_special :
    (IH R).comp ((c R).map HAPROP.wμ) ((g R).map HAPROP.wμ) = (IH R).id 1 :=
  congrArg (proj R).map (IHRel.white_special (R := R))

/-! #### Universal Properties of `IH R` -/

/-- Lift a dagger PROP functor `F : IHRel R ⟶ Q` respecting `(B1)` to `IH R ⟶ Q`. -/
def liftOfIHRel {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHRel R) Q)
    (hb1 : ∀ l : R, l ≠ 0 →
      F.map ((IHRel R).comp ((IHRel.c R).map (HAPROP.sc l)) ((IHRel.g R).map (HAPROP.sc l))) =
        Q.id 1) :
    DaggerPROPFunctor (IH R) Q :=
  DaggerQuotPROP.lift F (fun hr => by
    cases hr with
    | b1 l hl =>
      rw [F.map_id]
      exact hb1 l hl)

@[simp]
theorem liftOfIHRel_proj {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHRel R) Q) (hb1)
    {m n : ℕ} (f : (IHRel R).Hom m n) :
    (liftOfIHRel F hb1).map ((proj R).map f) = F.map f :=
  rfl

theorem liftOfIHRel_unique {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHRel R) Q) (hb1)
    (H : DaggerPROPFunctor (IH R) Q) (hH : (proj R).comp H = F) :
    H = liftOfIHRel F hb1 :=
  DaggerQuotPROP.lift_unique F _ H hH

/-- Dagger universal property of `IH R`: any `F : HAPROP R ⟶ Q.toPROP` validating
`(W1)–(W5), (W7)`, the bone equation, and `(B1)` extends uniquely to a
`DaggerPROPFunctor (IH R) Q`. -/
def lift {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (HAPROP.sc l)) (Q.dagger (F.map (HAPROP.sc l))) = Q.id 1)
    (hw2 : Q.comp (F.map HAPROP.wη) (Q.dagger (F.map HAPROP.wη)) = Q.id 0)
    (hw3 : Q.comp (F.map HAPROP.wμ) (Q.dagger (F.map HAPROP.wμ)) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (Q.dagger (F.map HAPROP.wμ)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (F.map HAPROP.wμ)))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (F.map HAPROP.bδ) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (Q.dagger (F.map HAPROP.bδ))) =
      Q.comp (Q.dagger (F.map HAPROP.bδ)) (F.map HAPROP.bδ))
    (hw5 : Q.comp (F.map HAPROP.wη) (Q.dagger (F.map HAPROP.wμ)) =
      Q.comp (Q.dagger (F.map HAPROP.bε))
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc (-1))))))
    (hw7 : ∀ k : R,
      Q.comp (F.map HAPROP.bδ)
        (Q.tensor (Q.dagger (F.map (HAPROP.sc k))) (Q.id 1)) =
      Q.comp (Q.dagger (F.map (HAPROP.sc k)))
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc k)))))
    (hbone : Q.comp (Q.dagger (F.map HAPROP.bε)) (F.map HAPROP.bε) = Q.id 0)
    (hb1 : ∀ l : R, l ≠ 0 →
      Q.comp (Q.dagger (F.map (HAPROP.sc l))) (F.map (HAPROP.sc l)) = Q.id 1) :
    DaggerPROPFunctor (IH R) Q :=
  liftOfIHRel (IHRel.lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone) (fun l hl => by
    rw [(IHRel.lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map_comp]
    exact hb1 l hl)

@[simp]
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1).map ((g R).map f) = F.map f :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1).map ((c R).map f) = Q.dagger (F.map f) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) (H : DaggerPROPFunctor (IH R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1 :=
  DaggerQuotPROP.hom_ext
    (IHRel.lift_unique F hw1 hw2 hw3 hw4 hw5 hw7 hbone ((proj R).comp H) hF)

/-! #### Scalar Cograph Bialgebra Laws in `IH R` -/

private theorem gScale_mul (a b : R) :
    (g R).map (HAPROP.sc (a * b)) =
      (IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc a)) := by
  rw [HAPROP.sc_mul, (g R).map_comp]

private theorem cScale_mul (a b : R) :
    (c R).map (HAPROP.sc (a * b)) =
      (IH R).comp ((c R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc b)) := by
  have h := congrArg (IH R).dagger (gScale_mul a b)
  rw [(IH R).dagger_comp, dagger_g, dagger_g, dagger_g] at h
  exact h

private theorem gScale_one : (g R).map (HAPROP.sc (1 : R)) = (IH R).id 1 := by
  rw [HAPROP.sc_one, (g R).map_id]

private theorem cScale_one : (c R).map (HAPROP.sc (1 : R)) = (IH R).id 1 := by
  rw [HAPROP.sc_one]
  exact (c R).map_id 1

/-- Every scalar graph commutes with every non-zero scalar cograph in `IH R`. -/
theorem gScale_cScale_comm (a b : R) (hb : b ≠ 0) :
    (IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc b)) =
      (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc a)) := by
  calc
    (IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc b))
      = (IH R).comp ((IH R).id 1)
          ((IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc b))) :=
        ((IH R).id_comp _).symm
    _ = (IH R).comp ((IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b)))
          ((IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc b))) := by
        rw [b1 b hb]
    _ = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc a)))
            ((c R).map (HAPROP.sc b))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a)) ((g R).map (HAPROP.sc b)))
            ((c R).map (HAPROP.sc b))) := by
        rw [← gScale_mul a b, mul_comm a b, gScale_mul b a]
    _ = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((g R).map (HAPROP.sc a))
            ((IH R).comp ((g R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc a)) := by
        rw [w1 b hb, (IH R).comp_id]

/-- Non-zero scalar cographs commute with white multiplication `g wμ` in `IH R`. -/
theorem cScale_μ (b : R) (hb : b ≠ 0) :
    (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
        ((g R).map HAPROP.wμ) =
      (IH R).comp ((g R).map HAPROP.wμ) ((c R).map (HAPROP.sc b)) := by
  have hμ := ((HAPROP.ringBialg R).map (g R)).scale_μ b
  change (IH R).comp ((IH R).tensor ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b)))
      ((g R).map HAPROP.wμ) = (IH R).comp ((g R).map HAPROP.wμ) ((g R).map (HAPROP.sc b)) at hμ
  calc
    (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
        ((g R).map HAPROP.wμ)
      = (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
          ((IH R).comp ((g R).map HAPROP.wμ)
            ((IH R).comp ((g R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))) := by
        rw [w1 b hb, (IH R).comp_id]
    _ = (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
          ((IH R).comp ((IH R).comp ((g R).map HAPROP.wμ) ((g R).map (HAPROP.sc b)))
            ((c R).map (HAPROP.sc b))) := by rw [(IH R).assoc]
    _ = (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
          ((IH R).comp
            ((IH R).comp ((IH R).tensor ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b)))
              ((g R).map HAPROP.wμ))
            ((c R).map (HAPROP.sc b))) := by rw [← hμ]
    _ = (IH R).comp
          ((IH R).comp
            ((IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
              ((IH R).tensor ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b))))
            ((g R).map HAPROP.wμ))
          ((c R).map (HAPROP.sc b)) := by simp only [(IH R).assoc]
    _ = (IH R).comp ((g R).map HAPROP.wμ) ((c R).map (HAPROP.sc b)) := by
        rw [(IH R).tensor_comp, b1 b hb, (IH R).tensor_id, (IH R).id_comp]

/-- Non-zero scalar cographs preserve the white unit `g wη` in `IH R`. -/
theorem cScale_η (b : R) (hb : b ≠ 0) :
    (IH R).comp ((g R).map HAPROP.wη) ((c R).map (HAPROP.sc b)) = (g R).map HAPROP.wη := by
  have hη := ((HAPROP.ringBialg R).map (g R)).scale_η b
  change (IH R).comp ((g R).map HAPROP.wη) ((g R).map (HAPROP.sc b)) = (g R).map HAPROP.wη at hη
  calc
    (IH R).comp ((g R).map HAPROP.wη) ((c R).map (HAPROP.sc b))
      = (IH R).comp ((IH R).comp ((g R).map HAPROP.wη) ((g R).map (HAPROP.sc b)))
          ((c R).map (HAPROP.sc b)) := by rw [hη]
    _ = (IH R).comp ((g R).map HAPROP.wη)
          ((IH R).comp ((g R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b))) :=
        (IH R).assoc _ _ _
    _ = (g R).map HAPROP.wη := by rw [w1 b hb, (IH R).comp_id]

/-- Non-zero scalar cographs commute with black comultiplication `g bδ` in `IH R`. -/
theorem cScale_δ (b : R) (hb : b ≠ 0) :
    (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map HAPROP.bδ) =
      (IH R).comp ((g R).map HAPROP.bδ)
        ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b))) := by
  have hδ := ((HAPROP.ringBialg R).map (g R)).scale_δ b
  change (IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map HAPROP.bδ) =
    (IH R).comp ((g R).map HAPROP.bδ)
      ((IH R).tensor ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b))) at hδ
  calc
    (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map HAPROP.bδ)
      = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).tensor ((IH R).comp ((g R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))
              ((IH R).comp ((g R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b))))) := by
        rw [w1 b hb, (IH R).tensor_id, (IH R).comp_id]
    _ = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp
            ((IH R).comp ((g R).map HAPROP.bδ)
              ((IH R).tensor ((g R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b))))
            ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))) := by
        rw [← (IH R).tensor_comp, (IH R).assoc]
    _ = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map HAPROP.bδ))
            ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))) := by
        rw [← hδ]
    _ = (IH R).comp ((IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b)))
          ((IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b)))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp ((g R).map HAPROP.bδ)
          ((IH R).tensor ((c R).map (HAPROP.sc b)) ((c R).map (HAPROP.sc b))) := by
        rw [b1 b hb, (IH R).id_comp]

/-- Non-zero scalar cographs preserve the black counit `g bε` in `IH R`. -/
theorem cScale_ε (b : R) (hb : b ≠ 0) :
    (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map HAPROP.bε) = (g R).map HAPROP.bε := by
  have hε := ((HAPROP.ringBialg R).map (g R)).scale_ε b
  change (IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map HAPROP.bε) = (g R).map HAPROP.bε at hε
  calc
    (IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map HAPROP.bε)
      = (IH R).comp ((c R).map (HAPROP.sc b))
          ((IH R).comp ((g R).map (HAPROP.sc b)) ((g R).map HAPROP.bε)) := by rw [hε]
    _ = (IH R).comp ((IH R).comp ((c R).map (HAPROP.sc b)) ((g R).map (HAPROP.sc b)))
          ((g R).map HAPROP.bε) := ((IH R).assoc _ _ _).symm
    _ = (g R).map HAPROP.bε := by rw [b1 b hb, (IH R).id_comp]

private theorem gScale_cScale_eq_of_mul_eq {a₁ b₁ a₂ b₂ : R} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h : a₁ * b₂ = a₂ * b₁) :
    (IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc b₁)) =
      (IH R).comp ((g R).map (HAPROP.sc a₂)) ((c R).map (HAPROP.sc b₂)) := by
  calc
    (IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc b₁))
      = (IH R).comp ((g R).map (HAPROP.sc a₁))
          ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc b₂)) ((c R).map (HAPROP.sc b₂)))
            ((c R).map (HAPROP.sc b₁))) := by
        rw [w1 b₂ hb₂, (IH R).id_comp]
    _ = (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a₁)) ((g R).map (HAPROP.sc b₂)))
          ((IH R).comp ((c R).map (HAPROP.sc b₂)) ((c R).map (HAPROP.sc b₁))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp ((g R).map (HAPROP.sc (b₂ * a₁))) ((c R).map (HAPROP.sc (b₂ * b₁))) := by
        rw [← gScale_mul b₂ a₁, ← cScale_mul b₂ b₁]
    _ = (IH R).comp ((g R).map (HAPROP.sc (b₁ * a₂))) ((c R).map (HAPROP.sc (b₁ * b₂))) := by
        rw [mul_comm b₂ a₁, h, mul_comm a₂ b₁, mul_comm b₂ b₁]
    _ = (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a₂)) ((g R).map (HAPROP.sc b₁)))
          ((IH R).comp ((c R).map (HAPROP.sc b₁)) ((c R).map (HAPROP.sc b₂))) := by
        rw [gScale_mul b₁ a₂, cScale_mul b₁ b₂]
    _ = (IH R).comp ((g R).map (HAPROP.sc a₂))
          ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc b₁)) ((c R).map (HAPROP.sc b₁)))
            ((c R).map (HAPROP.sc b₂))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp ((g R).map (HAPROP.sc a₂)) ((c R).map (HAPROP.sc b₂)) := by
        rw [w1 b₁ hb₁, (IH R).id_comp]

end Basic

/-! #### Fraction-Ring Bialgebra Structure on `IH R` and Localization Equivalence -/

section FractionRingBialg

variable (R : Type u) [CommRing R] [IsDomain R]

/-- Fraction scalar endomorphism `a / b ↦ g [a] ≫ c [b]` in `IH R`, defined on
`FractionRing R = Localization (nonZeroDivisors R)` via `Localization.liftOn`. -/
noncomputable def scaleFrac (q : FractionRing R) : (IH R).Hom 1 1 :=
  Localization.liftOn q
    (fun (a : R) (b : nonZeroDivisors R) =>
      (IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc (b : R))))
    (fun {a₁ a₂ b₁ b₂} h => by
      have hb₁ : (b₁ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₁.2
      have hb₂ : (b₂ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
      obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
      have hc0 : (c : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp c.2
      have heq : a₁ * (b₂ : R) = a₂ * (b₁ : R) := by
        have h' : (c : R) * ((b₂ : R) * a₁) = (c : R) * ((b₁ : R) * a₂) := by
          simpa [mul_assoc] using hc
        have h'' := mul_left_cancel₀ hc0 h'
        simpa [mul_comm] using h''
      exact gScale_cScale_eq_of_mul_eq hb₁ hb₂ heq)

@[simp]
theorem scaleFrac_mk (a : R) (b : nonZeroDivisors R) :
    scaleFrac R (Localization.mk a b) =
      (IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc (b : R))) :=
  rfl

@[simp]
theorem scaleFrac_algebraMap (a : R) :
    scaleFrac R (algebraMap R (FractionRing R) a) = (g R).map (HAPROP.sc a) := by
  change scaleFrac R (Localization.mk a 1) = (g R).map (HAPROP.sc a)
  rw [scaleFrac_mk]
  change (IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc (1 : R))) =
    (g R).map (HAPROP.sc a)
  rw [cScale_one, (IH R).comp_id]

theorem dagger_scaleFrac_mk (a : R) (b : nonZeroDivisors R) :
    (IH R).dagger (scaleFrac R (Localization.mk a b)) =
      (IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc a)) := by
  rw [scaleFrac_mk]
  dagger_simp [dagger_g, dagger_c]

/-- Canonical `FractionRing R`-bialgebra structure on `(IH R).toPROP` with fraction scalars
`scaleFrac R`. -/
noncomputable def fracRingBialg : RingBialgInPROP (FractionRing R) (IH R).toPROP where
  toCommBialgInPROP := (HAPROP.ringBialg R).toCommBialgInPROP.map (g R)
  scale := scaleFrac R
  scale_zero := by
    have h0 : (0 : FractionRing R) = algebraMap R (FractionRing R) 0 := (map_zero _).symm
    rw [h0, scaleFrac_algebraMap]
    exact ((HAPROP.ringBialg R).map (g R)).scale_zero
  scale_one := by
    have h1 : (1 : FractionRing R) = algebraMap R (FractionRing R) 1 := (map_one _).symm
    rw [h1, scaleFrac_algebraMap]
    exact gScale_one
  scale_add q₁ q₂ := by
    refine Localization.induction_on₂ q₁ q₂ fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
    have hb₁ : (b₁ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₁.2
    have hb₂ : (b₂ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
    have hb₁₂ : ((b₁ * b₂ : nonZeroDivisors R) : R) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp (b₁ * b₂).2
    rw [Localization.add_mk, scaleFrac_mk, scaleFrac_mk, scaleFrac_mk]
    dsimp only
    rw [add_comm ((b₁ : R) * a₂) ((b₂ : R) * a₁)]
    have hadd := ((HAPROP.ringBialg R).map (g R)).scale_add ((b₂ : R) * a₁) ((b₁ : R) * a₂)
    change (g R).map (HAPROP.sc ((b₂ : R) * a₁ + (b₁ : R) * a₂)) =
      (IH R).comp ((g R).map HAPROP.bδ)
        ((IH R).comp
          ((IH R).tensor ((g R).map (HAPROP.sc ((b₂ : R) * a₁)))
            ((g R).map (HAPROP.sc ((b₁ : R) * a₂))))
          ((g R).map HAPROP.wμ)) at hadd
    have hL1 : (IH R).comp ((g R).map (HAPROP.sc ((b₂ : R) * a₁)))
          ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R))) =
        (IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc (b₁ : R))) := by
      change (IH R).comp ((g R).map (HAPROP.sc ((b₂ : R) * a₁)))
          ((c R).map (HAPROP.sc ((b₁ : R) * (b₂ : R)))) = _
      rw [mul_comm (b₁ : R) (b₂ : R), gScale_mul (b₂ : R) a₁, cScale_mul (b₂ : R) (b₁ : R),
        (IH R).assoc, ← (IH R).assoc ((g R).map (HAPROP.sc (b₂ : R))), w1 (b₂ : R) hb₂,
        (IH R).id_comp]
    have hL2 : (IH R).comp ((g R).map (HAPROP.sc ((b₁ : R) * a₂)))
          ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R))) =
        (IH R).comp ((g R).map (HAPROP.sc a₂)) ((c R).map (HAPROP.sc (b₂ : R))) := by
      change (IH R).comp ((g R).map (HAPROP.sc ((b₁ : R) * a₂)))
          ((c R).map (HAPROP.sc ((b₁ : R) * (b₂ : R)))) = _
      rw [gScale_mul (b₁ : R) a₂, cScale_mul (b₁ : R) (b₂ : R),
        (IH R).assoc, ← (IH R).assoc ((g R).map (HAPROP.sc (b₁ : R))), w1 (b₁ : R) hb₁,
        (IH R).id_comp]
    calc
      (IH R).comp ((g R).map (HAPROP.sc ((b₂ : R) * a₁ + (b₁ : R) * a₂)))
          ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R)))
        = (IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).comp
              ((IH R).tensor ((g R).map (HAPROP.sc ((b₂ : R) * a₁)))
                ((g R).map (HAPROP.sc ((b₁ : R) * a₂))))
              ((IH R).comp ((g R).map HAPROP.wμ)
                ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R))))) := by
          rw [hadd]; simp only [(IH R).assoc]
      _ = (IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).comp
              ((IH R).comp
                ((IH R).tensor ((g R).map (HAPROP.sc ((b₂ : R) * a₁)))
                  ((g R).map (HAPROP.sc ((b₁ : R) * a₂))))
                ((IH R).tensor ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R)))
                  ((c R).map (HAPROP.sc ((b₁ * b₂ : nonZeroDivisors R) : R)))))
              ((g R).map HAPROP.wμ)) := by
          rw [← cScale_μ ((b₁ * b₂ : nonZeroDivisors R) : R) hb₁₂]; simp only [(IH R).assoc]
      _ = (IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).comp
              ((IH R).tensor
                ((IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc (b₁ : R))))
                ((IH R).comp ((g R).map (HAPROP.sc a₂)) ((c R).map (HAPROP.sc (b₂ : R)))))
              ((g R).map HAPROP.wμ)) := by
          rw [(IH R).tensor_comp, hL1, hL2]
  scale_mul q₁ q₂ := by
    refine Localization.induction_on₂ q₁ q₂ fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
    have hb₂ : (b₂ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
    rw [Localization.mk_mul, scaleFrac_mk, scaleFrac_mk, scaleFrac_mk]
    change (IH R).comp ((g R).map (HAPROP.sc (a₁ * a₂)))
        ((c R).map (HAPROP.sc ((b₁ : R) * (b₂ : R)))) = _
    rw [gScale_mul a₁ a₂, mul_comm (b₁ : R) (b₂ : R), cScale_mul (b₂ : R) (b₁ : R)]
    calc
      (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a₂)) ((g R).map (HAPROP.sc a₁)))
          ((IH R).comp ((c R).map (HAPROP.sc (b₂ : R))) ((c R).map (HAPROP.sc (b₁ : R))))
        = (IH R).comp ((g R).map (HAPROP.sc a₂))
            ((IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc (b₂ : R))))
              ((c R).map (HAPROP.sc (b₁ : R)))) := by simp only [(IH R).assoc]
      _ = (IH R).comp ((g R).map (HAPROP.sc a₂))
            ((IH R).comp ((IH R).comp ((c R).map (HAPROP.sc (b₂ : R))) ((g R).map (HAPROP.sc a₁)))
              ((c R).map (HAPROP.sc (b₁ : R)))) := by rw [gScale_cScale_comm a₁ (b₂ : R) hb₂]
      _ = (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a₂)) ((c R).map (HAPROP.sc (b₂ : R))))
            ((IH R).comp ((g R).map (HAPROP.sc a₁)) ((c R).map (HAPROP.sc (b₁ : R)))) := by
          simp only [(IH R).assoc]
  scale_μ q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hμa := ((HAPROP.ringBialg R).map (g R)).scale_μ a
    change (IH R).comp ((IH R).tensor ((g R).map (HAPROP.sc a)) ((g R).map (HAPROP.sc a)))
        ((g R).map HAPROP.wμ) = (IH R).comp ((g R).map HAPROP.wμ) ((g R).map (HAPROP.sc a)) at hμa
    change (IH R).comp ((IH R).tensor (scaleFrac R (Localization.mk a b))
        (scaleFrac R (Localization.mk a b))) ((g R).map HAPROP.wμ) =
      (IH R).comp ((g R).map HAPROP.wμ) (scaleFrac R (Localization.mk a b))
    rw [scaleFrac_mk, ← (IH R).tensor_comp, (IH R).assoc, cScale_μ (b : R) hb,
      ← (IH R).assoc, hμa, (IH R).assoc]
  scale_η q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hηa := ((HAPROP.ringBialg R).map (g R)).scale_η a
    change (IH R).comp ((g R).map HAPROP.wη) ((g R).map (HAPROP.sc a)) = (g R).map HAPROP.wη at hηa
    change (IH R).comp ((g R).map HAPROP.wη) (scaleFrac R (Localization.mk a b)) =
      (g R).map HAPROP.wη
    rw [scaleFrac_mk, ← (IH R).assoc, hηa, cScale_η (b : R) hb]
  scale_δ q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hδa := ((HAPROP.ringBialg R).map (g R)).scale_δ a
    change (IH R).comp ((g R).map (HAPROP.sc a)) ((g R).map HAPROP.bδ) =
      (IH R).comp ((g R).map HAPROP.bδ)
        ((IH R).tensor ((g R).map (HAPROP.sc a)) ((g R).map (HAPROP.sc a))) at hδa
    change (IH R).comp (scaleFrac R (Localization.mk a b)) ((g R).map HAPROP.bδ) =
      (IH R).comp ((g R).map HAPROP.bδ)
        ((IH R).tensor (scaleFrac R (Localization.mk a b)) (scaleFrac R (Localization.mk a b)))
    rw [scaleFrac_mk, (IH R).assoc, cScale_δ (b : R) hb, ← (IH R).assoc, hδa, (IH R).assoc,
      (IH R).tensor_comp]
  scale_ε q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hεa := ((HAPROP.ringBialg R).map (g R)).scale_ε a
    change (IH R).comp ((g R).map (HAPROP.sc a)) ((g R).map HAPROP.bε) = (g R).map HAPROP.bε at hεa
    change (IH R).comp (scaleFrac R (Localization.mk a b)) ((g R).map HAPROP.bε) =
      (g R).map HAPROP.bε
    rw [scaleFrac_mk, (IH R).assoc, cScale_ε (b : R) hb, hεa]

/-- Canonical PROP functor `HAPROP (FractionRing R) ⟶ (IH R).toPROP` obtained via
`HAPROP.elim` from `IH.fracRingBialg R`. -/
noncomputable def gFrac : PROPFunctor (HAPROP (FractionRing R)) (IH R).toPROP :=
  HAPROP.elim (fracRingBialg R)

@[simp]
theorem gFrac_wμ : (gFrac R).map HAPROP.wμ = (g R).map HAPROP.wμ :=
  rfl

@[simp]
theorem gFrac_wη : (gFrac R).map HAPROP.wη = (g R).map HAPROP.wη :=
  rfl

@[simp]
theorem gFrac_bδ : (gFrac R).map HAPROP.bδ = (g R).map HAPROP.bδ :=
  rfl

@[simp]
theorem gFrac_bε : (gFrac R).map HAPROP.bε = (g R).map HAPROP.bε :=
  rfl

@[simp]
theorem gFrac_sc (q : FractionRing R) : (gFrac R).map (HAPROP.sc q) = scaleFrac R q :=
  rfl

/-- Canonical dagger PROP functor `IHRel (FractionRing R) ⟶ IH R` lifting `gFrac R`. -/
noncomputable def ofIHRelFrac : DaggerPROPFunctor (IHRel (FractionRing R)) (IH R) :=
  IHRel.lift (gFrac R)
    (fun q hq => by
      rw [gFrac_sc]
      revert hq
      refine Localization.induction_on q fun ⟨a, b⟩ hab => ?_
      have ha : a ≠ 0 := by
        intro ha0
        apply hab
        rw [ha0]
        exact Localization.mk_zero b
      have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      rw [dagger_scaleFrac_mk, scaleFrac_mk]
      calc
        (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc (b : R))))
            ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc a)))
          = (IH R).comp ((g R).map (HAPROP.sc a))
              ((IH R).comp
                ((IH R).comp ((c R).map (HAPROP.sc (b : R))) ((g R).map (HAPROP.sc (b : R))))
                ((c R).map (HAPROP.sc a))) := by simp only [(IH R).assoc]
        _ = (IH R).id 1 := by rw [b1 (b : R) hb, (IH R).id_comp, w1 a ha])
    (by
      rw [gFrac_wη, dagger_g]
      exact w2 (R := R))
    (by
      rw [gFrac_wμ, dagger_g]
      exact w3 (R := R))
    (by
      rw [gFrac_bδ, dagger_g]
      exact w4 (R := R))
    (by
      have hm1 : (-1 : FractionRing R) = algebraMap R (FractionRing R) (-1) := by simp
      rw [gFrac_wη, gFrac_wμ, gFrac_bε, gFrac_bδ, gFrac_sc,
        hm1, scaleFrac_algebraMap, dagger_g, dagger_g]
      exact w5 (R := R))
    (fun q => by
      rw [gFrac_bδ, gFrac_sc]
      refine Localization.induction_on q fun ⟨a, b⟩ => ?_
      have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hδb := ((HAPROP.ringBialg R).map (g R)).scale_δ (b : R)
      change (IH R).comp ((g R).map (HAPROP.sc (b : R))) ((g R).map HAPROP.bδ) =
        (IH R).comp ((g R).map HAPROP.bδ)
          ((IH R).tensor ((g R).map (HAPROP.sc (b : R))) ((g R).map (HAPROP.sc (b : R)))) at hδb
      have hslide_b : (IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).tensor ((g R).map (HAPROP.sc (b : R))) ((IH R).id 1)) =
          (IH R).comp ((g R).map (HAPROP.sc (b : R)))
            ((IH R).comp ((g R).map HAPROP.bδ)
              ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R))))) := by
        calc
          (IH R).comp ((g R).map HAPROP.bδ)
              ((IH R).tensor ((g R).map (HAPROP.sc (b : R))) ((IH R).id 1))
            = (IH R).comp ((g R).map HAPROP.bδ)
                ((IH R).tensor ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((IH R).id 1))
                  ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc (b : R))))) :=
              by rw [(IH R).comp_id, w1 (b : R) hb]
          _ = (IH R).comp
                ((IH R).comp ((g R).map HAPROP.bδ)
                  ((IH R).tensor ((g R).map (HAPROP.sc (b : R))) ((g R).map (HAPROP.sc (b : R)))))
                ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R)))) := by
              rw [← (IH R).tensor_comp, (IH R).assoc]
          _ = (IH R).comp ((g R).map (HAPROP.sc (b : R)))
                ((IH R).comp ((g R).map HAPROP.bδ)
                  ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R))))) := by
              rw [← hδb, (IH R).assoc]
      rw [dagger_scaleFrac_mk, scaleFrac_mk]
      calc
        (IH R).comp ((g R).map HAPROP.bδ)
            ((IH R).tensor ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc a)))
              ((IH R).id 1))
          = (IH R).comp
              ((IH R).comp ((g R).map HAPROP.bδ)
                ((IH R).tensor ((g R).map (HAPROP.sc (b : R))) ((IH R).id 1)))
              ((IH R).tensor ((c R).map (HAPROP.sc a)) ((IH R).id 1)) := by
            have hid : (IH R).id 1 = (IH R).comp ((IH R).id 1) ((IH R).id 1) :=
              ((IH R).id_comp _).symm
            conv_lhs => rw [hid]
            rw [← (IH R).tensor_comp, (IH R).assoc]
        _ = (IH R).comp ((g R).map (HAPROP.sc (b : R)))
              ((IH R).comp ((g R).map HAPROP.bδ)
                ((IH R).comp ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R))))
                  ((IH R).tensor ((c R).map (HAPROP.sc a)) ((IH R).id 1)))) := by
            rw [hslide_b]; simp only [(IH R).assoc]
        _ = (IH R).comp ((g R).map (HAPROP.sc (b : R)))
              ((IH R).comp
                ((IH R).comp ((g R).map HAPROP.bδ)
                  ((IH R).tensor ((c R).map (HAPROP.sc a)) ((IH R).id 1)))
                ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R))))) := by
            have hswap :
                (IH R).comp ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R))))
                  ((IH R).tensor ((c R).map (HAPROP.sc a)) ((IH R).id 1)) =
                (IH R).comp ((IH R).tensor ((c R).map (HAPROP.sc a)) ((IH R).id 1))
                  ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R)))) := by
              rw [(IH R).tensor_comp, (IH R).tensor_comp, (IH R).id_comp, (IH R).comp_id,
                (IH R).comp_id, (IH R).id_comp]
            rw [hswap]; simp only [(IH R).assoc]
        _ = (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc a)))
              ((IH R).comp ((g R).map HAPROP.bδ)
                ((IH R).comp ((IH R).tensor ((IH R).id 1) ((g R).map (HAPROP.sc a)))
                  ((IH R).tensor ((IH R).id 1) ((c R).map (HAPROP.sc (b : R)))))) := by
            rw [w7 a]; simp only [(IH R).assoc]
        _ = (IH R).comp ((IH R).comp ((g R).map (HAPROP.sc (b : R))) ((c R).map (HAPROP.sc a)))
              ((IH R).comp ((g R).map HAPROP.bδ)
                ((IH R).tensor ((IH R).id 1)
                  ((IH R).comp ((g R).map (HAPROP.sc a)) ((c R).map (HAPROP.sc (b : R)))))) := by
            rw [(IH R).tensor_comp, (IH R).id_comp])
    (by
      rw [gFrac_bε, dagger_g]
      exact bone_eq_id (R := R))

@[simp]
theorem ofIHRelFrac_g {m n : ℕ} (f : (HAPROP (FractionRing R)).Hom m n) :
    (ofIHRelFrac R).map ((IHRel.g (FractionRing R)).map f) = (gFrac R).map f :=
  rfl

@[simp]
theorem ofIHRelFrac_c {m n : ℕ} (f : (HAPROP (FractionRing R)).Hom n m) :
    (ofIHRelFrac R).map ((IHRel.c (FractionRing R)).map f) = (IH R).dagger ((gFrac R).map f) :=
  rfl

/-- Canonical forward dagger PROP functor `IH R ⟶ IHRel (FractionRing R)` lifting
`HAPROP.mapRingHom (algebraMap R (FractionRing R))`. -/
noncomputable def toIHRelFrac : DaggerPROPFunctor (IH R) (IHRel (FractionRing R)) :=
  let φ := algebraMap R (FractionRing R)
  let F : PROPFunctor (HAPROP R) (IHRel (FractionRing R)).toPROP :=
    (HAPROP.mapRingHom φ).comp (IHRel.g (FractionRing R))
  IH.lift F
    (fun l hl => by
      have hl' : φ l ≠ 0 := by
        intro h0
        apply hl
        exact IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero φ).symm)
      exact IHRel.w1 (φ l) hl')
    (IHRel.w2 (R := FractionRing R))
    (IHRel.w3 (R := FractionRing R))
    (IHRel.w4 (R := FractionRing R))
    (by
      change (IHRel (FractionRing R)).comp
          ((IHRel.g (FractionRing R)).map HAPROP.wη)
          ((IHRel.c (FractionRing R)).map HAPROP.wμ) =
        (IHRel (FractionRing R)).comp
          ((IHRel.c (FractionRing R)).map HAPROP.bε)
          ((IHRel (FractionRing R)).comp
            ((IHRel.g (FractionRing R)).map HAPROP.bδ)
            ((IHRel (FractionRing R)).tensor ((IHRel (FractionRing R)).id 1)
              ((IHRel.g (FractionRing R)).map (HAPROP.sc (φ (-1))))))
      rw [map_neg, map_one]
      exact IHRel.w5 (R := FractionRing R))
    (fun k => IHRel.w7 (φ k))
    (IHRel.bone_eq_id (R := FractionRing R))
    (fun l hl => by
      have hl' : φ l ≠ 0 := by
        intro h0
        apply hl
        exact IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero φ).symm)
      exact IHRel.b1_of_field (φ l) hl')

@[simp]
theorem toIHRelFrac_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (toIHRelFrac R).map ((g R).map f) =
      (IHRel.g (FractionRing R)).map ((HAPROP.mapRingHom (algebraMap R (FractionRing R))).map f) :=
  rfl

@[simp]
theorem toIHRelFrac_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (toIHRelFrac R).map ((c R).map f) =
      (IHRel.c (FractionRing R)).map ((HAPROP.mapRingHom (algebraMap R (FractionRing R))).map f) :=
  rfl

/-- Left inverse: `ofIHRelFrac ∘ toIHRelFrac = id` on `IH R`. -/
@[simp]
theorem ofIHRelFrac_comp_toIHRelFrac {m n : ℕ} (f : (IH R).Hom m n) :
    (ofIHRelFrac R).map ((toIHRelFrac R).map f) = f := by
  have hEq : (toIHRelFrac R).comp (ofIHRelFrac R) = DaggerPROPFunctor.id (IH R) := by
    have hg : (g R).comp ((toIHRelFrac R).comp (ofIHRelFrac R)).toPROPFunctor = g R := by
      apply HAPROP.hom_ext
      · rfl
      · rfl
      · rfl
      · rfl
      · intro r
        change (ofIHRelFrac R).map ((toIHRelFrac R).map ((g R).map (HAPROP.sc r))) =
          (g R).map (HAPROP.sc r)
        rw [toIHRelFrac_g, HAPROP.mapRingHom_sc, ofIHRelFrac_g, gFrac_sc, scaleFrac_algebraMap]
    have h1 := IH.lift_unique (g R)
      (IH.w1 (R := R)) (IH.w2 (R := R)) (IH.w3 (R := R)) (IH.w4 (R := R))
      (IH.w5 (R := R)) (IH.w7 (R := R)) (IH.bone_eq_id (R := R)) (IH.b1 (R := R))
      ((toIHRelFrac R).comp (ofIHRelFrac R)) hg
    have h2 := IH.lift_unique (g R)
      (IH.w1 (R := R)) (IH.w2 (R := R)) (IH.w3 (R := R)) (IH.w4 (R := R))
      (IH.w5 (R := R)) (IH.w7 (R := R)) (IH.bone_eq_id (R := R)) (IH.b1 (R := R))
      (DaggerPROPFunctor.id (IH R)) rfl
    exact h1.trans h2.symm
  exact congrArg (fun F : DaggerPROPFunctor (IH R) (IH R) => F.map f) hEq

/-- Right inverse: `toIHRelFrac ∘ ofIHRelFrac = id` on `IHRel (FractionRing R)`. -/
@[simp]
theorem toIHRelFrac_comp_ofIHRelFrac {m n : ℕ} (f : (IHRel (FractionRing R)).Hom m n) :
    (toIHRelFrac R).map ((ofIHRelFrac R).map f) = f := by
  let K := FractionRing R
  have hEq : (ofIHRelFrac R).comp (toIHRelFrac R) = DaggerPROPFunctor.id (IHRel K) := by
    have hg : (IHRel.g K).comp ((ofIHRelFrac R).comp (toIHRelFrac R)).toPROPFunctor =
        IHRel.g K := by
      apply HAPROP.hom_ext
      · rfl
      · rfl
      · rfl
      · rfl
      · intro q
        change (toIHRelFrac R).map ((ofIHRelFrac R).map ((IHRel.g K).map (HAPROP.sc q))) =
          (IHRel.g K).map (HAPROP.sc q)
        rw [ofIHRelFrac_g, gFrac_sc]
        refine Localization.induction_on q fun ⟨a, b⟩ => ?_
        have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
        have hbK : algebraMap R K (b : R) ≠ 0 := by
          intro h0
          exact hb (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
        rw [scaleFrac_mk, (toIHRelFrac R).map_comp, toIHRelFrac_g, toIHRelFrac_c,
          HAPROP.mapRingHom_sc, HAPROP.mapRingHom_sc,
          IHRel.c_sc_eq_g_inv _ hbK, ← (IHRel.g K).map_comp, ← HAPROP.sc_mul]
        have hmul : (algebraMap R K (b : R))⁻¹ * algebraMap R K a = Localization.mk a b := by
          change (algebraMap R (FractionRing R) (b : R))⁻¹ * algebraMap R (FractionRing R) a =
            Localization.mk a b
          rw [FractionRing.mk_eq_div, div_eq_inv_mul]
        rw [hmul]
    have h1 := IHRel.lift_unique (IHRel.g K)
      (IHRel.w1 (R := K)) (IHRel.w2 (R := K)) (IHRel.w3 (R := K)) (IHRel.w4 (R := K))
      (IHRel.w5 (R := K)) (IHRel.w7 (R := K)) (IHRel.bone_eq_id (R := K))
      ((ofIHRelFrac R).comp (toIHRelFrac R)) hg
    have h2 := IHRel.lift_unique (IHRel.g K)
      (IHRel.w1 (R := K)) (IHRel.w2 (R := K)) (IHRel.w3 (R := K)) (IHRel.w4 (R := K))
      (IHRel.w5 (R := K)) (IHRel.w7 (R := K)) (IHRel.bone_eq_id (R := K))
      (DaggerPROPFunctor.id (IHRel K)) rfl
    exact h1.trans h2.symm
  exact congrArg (fun F : DaggerPROPFunctor (IHRel K) (IHRel K) => F.map f) hEq

/-- Purely syntactic localization equivalence `IH R ≅ IHRel (FractionRing R)` over any integral
domain `R`. -/
noncomputable def equivIHRelFrac : PROPEquiv (IH R).toPROP (IHRel (FractionRing R)).toPROP where
  toFun := (toIHRelFrac R).toPROPFunctor
  invFun := (ofIHRelFrac R).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => ofIHRelFrac_comp_toIHRelFrac R f
  right_inv := PROPFunctor.ext fun f => toIHRelFrac_comp_ofIHRelFrac R f

end FractionRingBialg

end IH

/-! ### 3. Purely Syntactic Field Equivalence (`IHRel K ≅ IH K`) -/

section FieldEquiv

variable (K : Type u) [Field K]

/-- Over a field `K`, `(B1)` already holds in `IHRel K`, giving the inverse dagger PROP functor
`IH K ⟶ IHRel K` to `IH.proj K`. -/
def IH.toIHRel_of_field : DaggerPROPFunctor (IH K) (IHRel K) :=
  IH.liftOfIHRel (DaggerPROPFunctor.id (IHRel K)) (fun l hl => IHRel.b1_of_field l hl)

@[simp]
theorem IH.toIHRel_of_field_proj {m n : ℕ} (f : (IHRel K).Hom m n) :
    (IH.toIHRel_of_field K).map ((IH.proj K).map f) = f :=
  rfl

@[simp]
theorem IH.proj_comp_toIHRel_of_field {m n : ℕ} (f : (IH K).Hom m n) :
    (IH.proj K).map ((IH.toIHRel_of_field K).map f) = f := by
  have hEq : (IH.toIHRel_of_field K).comp (IH.proj K) = DaggerPROPFunctor.id (IH K) := by
    apply DaggerQuotPROP.hom_ext
    rfl
  exact congrArg (fun F : DaggerPROPFunctor (IH K) (IH K) => F.map f) hEq

/-- Purely syntactic field equivalence `IHRel K ≅ IH K` over any field `K`. -/
def IHRel.equivIH_of_field : PROPEquiv (IHRel K).toPROP (IH K).toPROP where
  toFun := (IH.proj K).toPROPFunctor
  invFun := (IH.toIHRel_of_field K).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => IH.toIHRel_of_field_proj K f
  right_inv := PROPFunctor.ext fun f => IH.proj_comp_toIHRel_of_field K f

end FieldEquiv

end CoherenceTheorems.Syntax
