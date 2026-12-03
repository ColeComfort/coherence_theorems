/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import CoherenceTheorems.Syntax.InteractingHopf.Rel
public import CoherenceTheorems.Completeness.InteractingHopf.Span
public import CoherenceTheorems.Semantics.Linear.SpanToRel

/-!
# Completeness of Interacting Hopf Algebras for Linear Relations (BSZ Theorem 6.1)

This file proves completeness and fullness directly on the purely syntactic theories
`Syntax.IHRel R` ($\mathbf{IH}_R^{\mathrm{Rel}}$) and `Syntax.IH R` ($\mathbf{IH}_R$)
(Bonchi–Sobociński–Zanasi, *Interacting Hopf Algebras*, JPAA 2017, Theorem 6.1) by combining
BSZ Theorem 5.5 (`Completeness.InteractingHopf.Span`), the PID bone-kernel characterization
(`Semantics.Linear.SpanToRel`), and the purely syntactic localization and field equivalences
(`Syntax.IH.equivIHRelFrac`, `Syntax.IHRel.equivIH_of_field`):

1. **Linear Relations over a PID `R` (`Syntax.IHRel R ≅ LinRelDaggerPROP R ≃ LinRelFGFree R`)**:
   - `Syntax.IHRel.toLinRel R : DaggerPROPFunctor (Syntax.IHRel R) (LinRelDaggerPROP R)`
   - `Syntax.IHRel.equivLinRel R : PROPEquiv (Syntax.IHRel R).toPROP (LinRelPROP R)`
   - `Syntax.IHRel.toLinRel_isComplete`, `Syntax.IHRel.toLinRel_isFull`,
     `Syntax.IHRel.toLinRel_bijective`.
   - Non-strict transfer: `Syntax.IHRel.toLinRelFGFree R`,
     `Syntax.IHRel.daggerEquivLinRelFGFree R`, `Syntax.IHRel.toLinRelFGFree_map_eq_iff`.
2. **Full Interacting Hopf Algebras over an Integral Domain `R` (BSZ Theorem 6.1)**:
   - `Syntax.IH.toLinRelFrac R :`
     `DaggerPROPFunctor (Syntax.IH R) (LinRelDaggerPROP (FractionRing R))`
   - `Syntax.IH.equivLinRelFrac R := (Syntax.IH.equivIHRelFrac R).trans
     (Syntax.IHRel.equivLinRel (FractionRing R))`
   - `Syntax.IH.toLinRelFrac_isComplete`, `Syntax.IH.toLinRelFrac_isFull`,
     `Syntax.IH.toLinRelFrac_bijective`.
   - Non-strict transfer: `Syntax.IH.toLinRelFGFreeFrac R`,
     `Syntax.IH.daggerEquivLinRelFGFreeFrac R`, `Syntax.IH.toLinRelFGFreeFrac_map_eq_iff`.
3. **Field Specialization (`[Field K]`)**:
   - `Syntax.IH.equivLinRel_of_field K := (Syntax.IHRel.equivIH_of_field K).symm.trans
     (Syntax.IHRel.equivLinRel K)`
   - `Syntax.IH.toLinRel_of_field_isComplete`, `Syntax.IH.toLinRel_of_field_isFull`,
     `Syntax.IH.toLinRel_of_field_bijective`, `Syntax.IH.daggerEquivLinRelFGFree_of_field K`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix
open CoherenceTheorems.InteractingHopf

namespace CoherenceTheorems

/-! ### 1. Completeness & Fullness of `Syntax.IHRel R` over a PID `R` -/

namespace Syntax.IHRel

section PIDCompleteness

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Soundness functor `Syntax.IHRel.toLinRel R`**: canonical dagger PROP functor interpreting
the purely syntactic theory `Syntax.IHRel R` into `LinRelDaggerPROP R` over any PID `R`. -/
noncomputable def toLinRel : DaggerPROPFunctor (Syntax.IHRel R) (LinRelDaggerPROP R) :=
  Syntax.IHRel.liftOfIHSp ((Syntax.IHSp.toSpanMat R).comp (spanMatToLinRel R)) (by
    change (spanMatToLinRel R).map ((Syntax.IHSp.toSpanMat R).map (Syntax.IHSp.bone R)) =
      (LinRelPROP R).id 0
    rw [Syntax.IHSp.toSpanMat_bone, spanMatToLinRel_bone])

@[simp]
theorem toLinRel_proj {m n : ℕ} (f : (Syntax.IHSp R).Hom m n) :
    (toLinRel R).map ((Syntax.IHRel.proj R).map f) =
      (spanMatToLinRel R).map ((Syntax.IHSp.toSpanMat R).map f) :=
  rfl

@[simp]
theorem toLinRel_g {m n : ℕ} (f : (Syntax.HAPROP R).Hom m n) :
    (toLinRel R).map ((Syntax.IHRel.g R).map f) =
      (graphFunctor R).map ((Syntax.HAPROP.toMatAdd R).map f) := by
  change (spanMatToLinRel R).map ((Syntax.IHSp.toSpanMat R).map ((Syntax.IHSp.g R).map f)) = _
  rw [Syntax.IHSp.toSpanMat_g]
  exact spanMatToLinRel_graph R ((Syntax.HAPROP.toMatAdd R).map f)

@[simp]
theorem toLinRel_c {m n : ℕ} (f : (Syntax.HAPROP R).Hom n m) :
    (toLinRel R).map ((Syntax.IHRel.c R).map f) =
      cographRel ((Syntax.HAPROP.toMatAdd R).map f) := by
  change (spanMatToLinRel R).map ((Syntax.IHSp.toSpanMat R).map ((Syntax.IHSp.c R).map f)) = _
  rw [Syntax.IHSp.toSpanMat_c]
  exact spanMatToLinRel_cograph R ((Syntax.HAPROP.toMatAdd R).map f)

private theorem proj_toSyntaxIHSp_bonePow (r : ℕ) :
    (Syntax.IHRel.proj R).map ((SpanMatPROP.toSyntaxIHSp R).map (SpanMatPROP.bonePow R r)) =
      (Syntax.IHRel R).id 0 := by
  induction r with
  | zero =>
    rw [SpanMatPROP.bonePow_zero, (SpanMatPROP.toSyntaxIHSp R).map_id,
      (Syntax.IHRel.proj R).map_id]
  | succ r ih =>
    change (Syntax.IHRel.proj R).map
        ((SpanMatPROP.toSyntaxIHSp R).map
          ((SpanMatPROP R).tensor (SpanMatPROP.bonePow R r) (SpanMatPROP.bone R))) =
      (Syntax.IHRel R).id 0
    rw [(SpanMatPROP.toSyntaxIHSp R).map_tensor, (Syntax.IHRel.proj R).map_tensor, ih]
    have hbone : (Syntax.IHRel.proj R).map
        ((SpanMatPROP.toSyntaxIHSp R).map (SpanMatPROP.bone R)) = (Syntax.IHRel R).id 0 := by
      rw [← Syntax.IHSp.toSpanMat_bone, Syntax.IHSp.toSyntaxIHSp_comp_toSpanMat]
      exact Syntax.IHRel.bone_eq_id (R := R)
    rw [hbone]
    exact (Syntax.IHRel R).tensor_id 0 0

private theorem proj_toSyntaxIHSp_tensorBonePow {m n : ℕ}
    (s : (SpanMatPROP R).Hom m n) (r : ℕ) :
    (Syntax.IHRel.proj R).map ((SpanMatPROP.toSyntaxIHSp R).map (SpanMatPROP.tensorBonePow s r)) =
      (Syntax.IHRel.proj R).map ((SpanMatPROP.toSyntaxIHSp R).map s) := by
  unfold SpanMatPROP.tensorBonePow
  rw [(SpanMatPROP.toSyntaxIHSp R).map_homCast, (Syntax.IHRel.proj R).map_homCast,
    (SpanMatPROP.toSyntaxIHSp R).map_tensor, (Syntax.IHRel.proj R).map_tensor,
    proj_toSyntaxIHSp_bonePow R r]
  exact (Syntax.IHRel R).tensor_zero_right _

/-- **Fullness (Universality) of `Syntax.IHRel.toLinRel R`**: every linear relation in
`LinRelPROP R` over a PID `R` is denoted by a diagram in `Syntax.IHRel R`. -/
theorem toLinRel_isFull : (toLinRel R).toPROPFunctor.IsFull := by
  intro m n S
  obtain ⟨s, hs⟩ := spanMatToLinRel_isFull R S
  refine ⟨(Syntax.IHRel.proj R).map ((SpanMatPROP.toSyntaxIHSp R).map s), ?_⟩
  rw [toLinRel_proj, Syntax.IHSp.toSpanMat_comp_toSyntaxIHSp, hs]

/-- **Completeness of `Syntax.IHRel.toLinRel R`**: over any PID `R`, semantically equal diagrams
in `LinRelPROP R` are provably equal in `Syntax.IHRel R`. -/
theorem toLinRel_isComplete : (toLinRel R).toPROPFunctor.IsComplete := by
  intro m n q₁ q₂ hq
  refine DaggerQuotPROP.inductionOn
    (motive := fun q₁ => ∀ q₂, (toLinRel R).map q₁ = (toLinRel R).map q₂ → q₁ = q₂)
    (fun f₁ q₂ => DaggerQuotPROP.inductionOn
      (motive := fun q₂ =>
        (toLinRel R).map ((Syntax.IHRel.proj R).map f₁) = (toLinRel R).map q₂ →
          (Syntax.IHRel.proj R).map f₁ = q₂)
      (fun f₂ h => ?_) q₂) q₁ q₂ hq
  change (toLinRel R).map ((Syntax.IHRel.proj R).map f₁) =
    (toLinRel R).map ((Syntax.IHRel.proj R).map f₂) at h
  rw [toLinRel_proj, toLinRel_proj] at h
  obtain ⟨r₁, r₂, hr⟩ :=
    (SpanMatPROP.spanMatToLinRel_eq_iff_bone ((Syntax.IHSp.toSpanMat R).map f₁)
      ((Syntax.IHSp.toSpanMat R).map f₂)).mp h
  have hmap := congrArg (fun s => (Syntax.IHRel.proj R).map ((SpanMatPROP.toSyntaxIHSp R).map s)) hr
  rw [proj_toSyntaxIHSp_tensorBonePow, proj_toSyntaxIHSp_tensorBonePow,
    Syntax.IHSp.toSyntaxIHSp_comp_toSpanMat, Syntax.IHSp.toSyntaxIHSp_comp_toSpanMat] at hmap
  exact hmap

/-- Hom-set bijection between `Syntax.IHRel R` and `LinRelDaggerPROP R` over any PID `R`. -/
theorem toLinRel_bijective {m n : ℕ} :
    Function.Bijective ((toLinRel R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toLinRel_isComplete R _ _ h, fun S => toLinRel_isFull R S⟩

/-- **Strict PROP Isomorphism**: `Syntax.IHRel R ≅ LinRelPROP R` over any PID `R`. -/
noncomputable def equivLinRel : PROPEquiv (Syntax.IHRel R).toPROP (LinRelPROP R) :=
  PROPEquiv.ofFullFaithful (toLinRel R).toPROPFunctor
    (toLinRel_isFull R) (PROPFunctor.IsComplete.isFaithful (toLinRel_isComplete R))

/-- Canonical dagger PROP inverse `LinRelDaggerPROP R ⟶ Syntax.IHRel R` to `toLinRel R`. -/
noncomputable def fromLinRel : DaggerPROPFunctor (LinRelDaggerPROP R) (Syntax.IHRel R) where
  toPROPFunctor := (equivLinRel R).invFun
  map_dagger {m n} S := by
    let S' : (LinRelPROP R).Hom m n := S
    let Sd : (LinRelPROP R).Hom n m := (LinRelDaggerPROP R).dagger S
    apply toLinRel_isComplete R
    have h1 : (toLinRel R).map ((equivLinRel R).invFun.map Sd) = Sd :=
      (equivLinRel R).toFun_invFun_map Sd
    have h2 : (toLinRel R).map ((Syntax.IHRel R).dagger ((equivLinRel R).invFun.map S')) = Sd := by
      rw [(toLinRel R).map_dagger]
      exact congrArg (LinRelDaggerPROP R).dagger ((equivLinRel R).toFun_invFun_map S')
    exact h1.trans h2.symm

@[simp]
theorem fromLinRel_comp_toLinRel {m n : ℕ} (f : (Syntax.IHRel R).Hom m n) :
    (fromLinRel R).map ((toLinRel R).map f) = f :=
  (equivLinRel R).invFun_toFun_map f

@[simp]
theorem toLinRel_comp_fromLinRel {m n : ℕ} (S : (LinRelDaggerPROP R).Hom m n) :
    (toLinRel R).map ((fromLinRel R).map S) = S :=
  (equivLinRel R).toFun_invFun_map S

/-! #### Non-Strict Finite-Dimensional Transfer (`LinRelFGFree.{u} R`) -/

/-- Strict dagger equivalence
`(Syntax.IHRel R).toPROP.Obj ≌ (LinRelDaggerPROP R).toPROP.Obj`. -/
noncomputable def daggerEquivLinRel :
    DaggerEquivalence (Syntax.IHRel R).toPROP.Obj (LinRelDaggerPROP R).toPROP.Obj :=
  daggerEquivOfInverse (toLinRel R) (fromLinRel R)
    (fun f => fromLinRel_comp_toLinRel R f) (fun S => toLinRel_comp_fromLinRel R S)

/-- Semantic interpretation functor `(Syntax.IHRel R).toPROP.Obj ⥤ LinRelFGFree.{u} R` into the
non-strict category of finite-dimensional linear relations over a PID `R`. -/
noncomputable def toLinRelFGFree : (Syntax.IHRel R).toPROP.Obj ⥤ LinRelFGFree.{u} R :=
  (toLinRel R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree R

/-- **Non-strict Dagger Equivalence**: `(Syntax.IHRel R).toPROP.Obj ≌ LinRelFGFree.{u} R` as
dagger categories over any PID `R`. -/
noncomputable def daggerEquivLinRelFGFree :
    DaggerEquivalence (Syntax.IHRel R).toPROP.Obj (LinRelFGFree.{u} R) :=
  daggerEquivTrans (daggerEquivLinRel R) (linRelPROPDaggerEquivFGFree R)

/-- `Syntax.IHRel.toLinRelFGFree R` is an equivalence of categories. -/
noncomputable instance toLinRelFGFree_isEquivalence : (toLinRelFGFree R).IsEquivalence :=
  (daggerEquivLinRelFGFree R).toEquivalence.isEquivalence_functor

noncomputable instance : (toLinRelFGFree R).Full :=
  inferInstance

noncomputable instance : (toLinRelFGFree R).Faithful :=
  inferInstance

instance : IsDaggerFunctor (toLinRelFGFree R) :=
  IsDaggerFunctor.comp (toLinRel R).toPROPFunctor.toFunctor (linRelDaggerPROPToFGFree R)

noncomputable instance : (toLinRelFGFree R).Monoidal := by
  letI : (linRelDaggerPROPToFGFree R).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree R).Monoidal)
  exact inferInstanceAs
    (((toLinRel R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree R).Monoidal)

noncomputable instance : (toLinRelFGFree R).Braided := by
  letI : (linRelDaggerPROPToFGFree R).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree R).Monoidal)
  letI : (linRelDaggerPROPToFGFree R).Braided :=
    inferInstanceAs ((linRelPROPToFGFree R).Braided)
  exact inferInstanceAs
    (((toLinRel R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree R).Braided)

/-- **Non-strict Completeness Corollary for `Syntax.IHRel R`**: two diagrams in `Syntax.IHRel R`
are provably equal iff their interpretations in `LinRelFGFree.{u} R` are equal. -/
theorem toLinRelFGFree_map_eq_iff {X Y : (Syntax.IHRel R).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinRelFGFree R).map f = (toLinRelFGFree R).map g ↔ f = g :=
  ⟨fun h => (toLinRelFGFree R).map_injective h, fun h => congrArg (toLinRelFGFree R).map h⟩

end PIDCompleteness

end Syntax.IHRel

/-! ### 2. BSZ Theorem 6.1: Completeness of `Syntax.IH R` for `LinRelPROP (FractionRing R)` -/

namespace Syntax.IH

section FractionRingCompleteness

variable (R : Type u) [CommRing R] [IsDomain R]

/-- **BSZ Theorem 6.1 semantic functor `Syntax.IH.toLinRelFrac R`**: interprets the purely
syntactic theory `Syntax.IH R` into `LinRelDaggerPROP (FractionRing R)` (`SV_k`). -/
noncomputable def toLinRelFrac :
    DaggerPROPFunctor (Syntax.IH R) (LinRelDaggerPROP (FractionRing R)) :=
  (Syntax.IH.toIHRelFrac R).comp (Syntax.IHRel.toLinRel (FractionRing R))

@[simp]
theorem toLinRelFrac_g {m n : ℕ} (f : (Syntax.HAPROP R).Hom m n) :
    (toLinRelFrac R).map ((Syntax.IH.g R).map f) =
      (graphFunctor (FractionRing R)).map
        ((Syntax.HAPROP.toMatAdd (FractionRing R)).map
          ((Syntax.HAPROP.mapRingHom (algebraMap R (FractionRing R))).map f)) := by
  change (Syntax.IHRel.toLinRel (FractionRing R)).map
      ((Syntax.IH.toIHRelFrac R).map ((Syntax.IH.g R).map f)) = _
  rw [Syntax.IH.toIHRelFrac_g, Syntax.IHRel.toLinRel_g]

@[simp]
theorem toLinRelFrac_c {m n : ℕ} (f : (Syntax.HAPROP R).Hom n m) :
    (toLinRelFrac R).map ((Syntax.IH.c R).map f) =
      cographRel
        ((Syntax.HAPROP.toMatAdd (FractionRing R)).map
          ((Syntax.HAPROP.mapRingHom (algebraMap R (FractionRing R))).map f)) := by
  change (Syntax.IHRel.toLinRel (FractionRing R)).map
      ((Syntax.IH.toIHRelFrac R).map ((Syntax.IH.c R).map f)) = _
  rw [Syntax.IH.toIHRelFrac_c, Syntax.IHRel.toLinRel_c]

/-- Canonical dagger PROP inverse `LinRelDaggerPROP (FractionRing R) ⟶ Syntax.IH R` to
`Syntax.IH.toLinRelFrac R`. -/
noncomputable def fromLinRelFrac :
    DaggerPROPFunctor (LinRelDaggerPROP (FractionRing R)) (Syntax.IH R) :=
  (Syntax.IHRel.fromLinRel (FractionRing R)).comp (Syntax.IH.ofIHRelFrac R)

@[simp]
theorem fromLinRelFrac_comp_toLinRelFrac {m n : ℕ} (f : (Syntax.IH R).Hom m n) :
    (fromLinRelFrac R).map ((toLinRelFrac R).map f) = f := by
  change (Syntax.IH.ofIHRelFrac R).map
      ((Syntax.IHRel.fromLinRel (FractionRing R)).map
        ((Syntax.IHRel.toLinRel (FractionRing R)).map ((Syntax.IH.toIHRelFrac R).map f))) = f
  rw [Syntax.IHRel.fromLinRel_comp_toLinRel, Syntax.IH.ofIHRelFrac_comp_toIHRelFrac]

@[simp]
theorem toLinRelFrac_comp_fromLinRelFrac {m n : ℕ}
    (S : (LinRelDaggerPROP (FractionRing R)).Hom m n) :
    (toLinRelFrac R).map ((fromLinRelFrac R).map S) = S := by
  change (Syntax.IHRel.toLinRel (FractionRing R)).map
      ((Syntax.IH.toIHRelFrac R).map
        ((Syntax.IH.ofIHRelFrac R).map ((Syntax.IHRel.fromLinRel (FractionRing R)).map S))) = S
  rw [Syntax.IH.toIHRelFrac_comp_ofIHRelFrac, Syntax.IHRel.toLinRel_comp_fromLinRel]

/-- **BSZ Theorem 6.1 (Strict PROP Isomorphism)**:
`Syntax.IH R ≅ LinRelPROP (FractionRing R)` (`SV_k`) over any integral domain (in particular, any
PID) `R`, obtained directly by composing `Syntax.IH.equivIHRelFrac R` with
`Syntax.IHRel.equivLinRel (FractionRing R)`. -/
noncomputable def equivLinRelFrac :
    PROPEquiv (Syntax.IH R).toPROP (LinRelPROP (FractionRing R)) :=
  (Syntax.IH.equivIHRelFrac R).trans (Syntax.IHRel.equivLinRel (FractionRing R))

/-- **Completeness of $\mathbf{IH}_R$ for `LinRelPROP (FractionRing R)` (BSZ Theorem 6.1)**:
semantically equal diagrams over `FractionRing R` are provably equal in `Syntax.IH R`. -/
theorem toLinRelFrac_isComplete : (toLinRelFrac R).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (equivLinRelFrac R).toFun_isFaithful

/-- **Fullness (Universality) of $\mathbf{IH}_R$ for `LinRelPROP (FractionRing R)`**:
every linear relation over `FractionRing R` is denoted by a diagram in `Syntax.IH R`. -/
theorem toLinRelFrac_isFull : (toLinRelFrac R).toPROPFunctor.IsFull :=
  (equivLinRelFrac R).toFun_isFull

/-- Hom-set bijection between `Syntax.IH R` and `LinRelDaggerPROP (FractionRing R)`
(BSZ Theorem 6.1). -/
theorem toLinRelFrac_bijective {m n : ℕ} :
    Function.Bijective ((toLinRelFrac R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toLinRelFrac_isComplete R _ _ h, fun S => toLinRelFrac_isFull R S⟩

/-! #### Non-Strict Finite-Dimensional Transfer over `FractionRing R` -/

/-- Strict dagger equivalence
`(Syntax.IH R).toPROP.Obj ≌ (LinRelDaggerPROP (FractionRing R)).toPROP.Obj`. -/
noncomputable def daggerEquivLinRelFrac :
    DaggerEquivalence (Syntax.IH R).toPROP.Obj (LinRelDaggerPROP (FractionRing R)).toPROP.Obj :=
  daggerEquivOfInverse (toLinRelFrac R) (fromLinRelFrac R)
    (fun f => fromLinRelFrac_comp_toLinRelFrac R f)
    (fun S => toLinRelFrac_comp_fromLinRelFrac R S)

/-- Semantic interpretation functor
`(Syntax.IH R).toPROP.Obj ⥤ LinRelFGFree.{u} (FractionRing R)` into the non-strict category of
finite-dimensional linear relations over `FractionRing R`. -/
noncomputable def toLinRelFGFreeFrac :
    (Syntax.IH R).toPROP.Obj ⥤ LinRelFGFree.{u} (FractionRing R) :=
  (toLinRelFrac R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree (FractionRing R)

/-- **Non-strict Dagger Equivalence (BSZ Theorem 6.1)**:
`(Syntax.IH R).toPROP.Obj ≌ LinRelFGFree.{u} (FractionRing R)` as dagger categories. -/
noncomputable def daggerEquivLinRelFGFreeFrac :
    DaggerEquivalence (Syntax.IH R).toPROP.Obj (LinRelFGFree.{u} (FractionRing R)) :=
  daggerEquivTrans (daggerEquivLinRelFrac R) (linRelPROPDaggerEquivFGFree (FractionRing R))

/-- `Syntax.IH.toLinRelFGFreeFrac R` is an equivalence of categories. -/
noncomputable instance toLinRelFGFreeFrac_isEquivalence :
    (toLinRelFGFreeFrac R).IsEquivalence :=
  (daggerEquivLinRelFGFreeFrac R).toEquivalence.isEquivalence_functor

noncomputable instance : (toLinRelFGFreeFrac R).Full :=
  inferInstance

noncomputable instance : (toLinRelFGFreeFrac R).Faithful :=
  inferInstance

instance : IsDaggerFunctor (toLinRelFGFreeFrac R) :=
  IsDaggerFunctor.comp (toLinRelFrac R).toPROPFunctor.toFunctor
    (linRelDaggerPROPToFGFree (FractionRing R))

noncomputable instance : (toLinRelFGFreeFrac R).Monoidal := by
  letI : (linRelDaggerPROPToFGFree (FractionRing R)).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree (FractionRing R)).Monoidal)
  exact inferInstanceAs
    (((toLinRelFrac R).toPROPFunctor.toFunctor ⋙
      linRelDaggerPROPToFGFree (FractionRing R)).Monoidal)

noncomputable instance : (toLinRelFGFreeFrac R).Braided := by
  letI : (linRelDaggerPROPToFGFree (FractionRing R)).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree (FractionRing R)).Monoidal)
  letI : (linRelDaggerPROPToFGFree (FractionRing R)).Braided :=
    inferInstanceAs ((linRelPROPToFGFree (FractionRing R)).Braided)
  exact inferInstanceAs
    (((toLinRelFrac R).toPROPFunctor.toFunctor ⋙
      linRelDaggerPROPToFGFree (FractionRing R)).Braided)

/-- **Non-strict Completeness Corollary (BSZ Theorem 6.1)**: two diagrams in `Syntax.IH R` are
provably equal iff their interpretations in `LinRelFGFree.{u} (FractionRing R)` are equal. -/
theorem toLinRelFGFreeFrac_map_eq_iff {X Y : (Syntax.IH R).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinRelFGFreeFrac R).map f = (toLinRelFGFreeFrac R).map g ↔ f = g :=
  ⟨fun h => (toLinRelFGFreeFrac R).map_injective h,
   fun h => congrArg (toLinRelFGFreeFrac R).map h⟩

end FractionRingCompleteness

/-! ### 3. Field Specialization (`[Field K]`) -/

section FieldSpecialization

variable (K : Type u) [Field K]

/-- Over a field `K`, direct semantic interpretation `Syntax.IH K ⟶ LinRelDaggerPROP K`
(without passing through `FractionRing K`). -/
noncomputable def toLinRel_of_field : DaggerPROPFunctor (Syntax.IH K) (LinRelDaggerPROP K) :=
  (Syntax.IH.toIHRel_of_field K).comp (Syntax.IHRel.toLinRel K)

@[simp]
theorem toLinRel_of_field_g {m n : ℕ} (f : (Syntax.HAPROP K).Hom m n) :
    (toLinRel_of_field K).map ((Syntax.IH.g K).map f) =
      (graphFunctor K).map ((Syntax.HAPROP.toMatAdd K).map f) :=
  Syntax.IHRel.toLinRel_g K f

@[simp]
theorem toLinRel_of_field_c {m n : ℕ} (f : (Syntax.HAPROP K).Hom n m) :
    (toLinRel_of_field K).map ((Syntax.IH.c K).map f) =
      cographRel ((Syntax.HAPROP.toMatAdd K).map f) :=
  Syntax.IHRel.toLinRel_c K f

/-- Direct dagger PROP inverse `LinRelDaggerPROP K ⟶ Syntax.IH K` over a field `K`. -/
noncomputable def fromLinRel_of_field : DaggerPROPFunctor (LinRelDaggerPROP K) (Syntax.IH K) :=
  (Syntax.IHRel.fromLinRel K).comp (Syntax.IH.proj K)

@[simp]
theorem fromLinRel_of_field_comp_toLinRel {m n : ℕ} (f : (Syntax.IH K).Hom m n) :
    (fromLinRel_of_field K).map ((toLinRel_of_field K).map f) = f := by
  change (Syntax.IH.proj K).map
      ((Syntax.IHRel.fromLinRel K).map
        ((Syntax.IHRel.toLinRel K).map ((Syntax.IH.toIHRel_of_field K).map f))) = f
  rw [Syntax.IHRel.fromLinRel_comp_toLinRel, Syntax.IH.proj_comp_toIHRel_of_field]

@[simp]
theorem toLinRel_of_field_comp_fromLinRel {m n : ℕ} (S : (LinRelDaggerPROP K).Hom m n) :
    (toLinRel_of_field K).map ((fromLinRel_of_field K).map S) = S := by
  change (Syntax.IHRel.toLinRel K).map
      ((Syntax.IH.toIHRel_of_field K).map
        ((Syntax.IH.proj K).map ((Syntax.IHRel.fromLinRel K).map S))) = S
  rw [Syntax.IH.toIHRel_of_field_proj, Syntax.IHRel.toLinRel_comp_fromLinRel]

/-- **Field Completeness Isomorphism**: over any field `K`, `Syntax.IH K ≅ LinRelPROP K`,
obtained directly as `(Syntax.IHRel.equivIH_of_field K).symm.trans (Syntax.IHRel.equivLinRel K)`.
-/
noncomputable def equivLinRel_of_field : PROPEquiv (Syntax.IH K).toPROP (LinRelPROP K) :=
  (Syntax.IHRel.equivIH_of_field K).symm.trans (Syntax.IHRel.equivLinRel K)

/-- **Completeness of `Syntax.IH K` for `LinRelPROP K`** over any field `K`. -/
theorem toLinRel_of_field_isComplete : (toLinRel_of_field K).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (equivLinRel_of_field K).toFun_isFaithful

/-- **Fullness of `Syntax.IH K` for `LinRelPROP K`** over any field `K`. -/
theorem toLinRel_of_field_isFull : (toLinRel_of_field K).toPROPFunctor.IsFull :=
  (equivLinRel_of_field K).toFun_isFull

/-- Hom-set bijection between `Syntax.IH K` and `LinRelDaggerPROP K` over any field `K`. -/
theorem toLinRel_of_field_bijective {m n : ℕ} :
    Function.Bijective ((toLinRel_of_field K).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toLinRel_of_field_isComplete K _ _ h,
   fun S => toLinRel_of_field_isFull K S⟩

/-- Strict dagger equivalence
`(Syntax.IH K).toPROP.Obj ≌ (LinRelDaggerPROP K).toPROP.Obj` over any field `K`. -/
noncomputable def daggerEquivLinRel_of_field :
    DaggerEquivalence (Syntax.IH K).toPROP.Obj (LinRelDaggerPROP K).toPROP.Obj :=
  daggerEquivOfInverse (toLinRel_of_field K) (fromLinRel_of_field K)
    (fun f => fromLinRel_of_field_comp_toLinRel K f)
    (fun S => toLinRel_of_field_comp_fromLinRel K S)

/-- Non-strict semantic functor `(Syntax.IH K).toPROP.Obj ⥤ LinRelFGFree.{u} K` over any field
`K`. -/
noncomputable def toLinRelFGFree_of_field : (Syntax.IH K).toPROP.Obj ⥤ LinRelFGFree.{u} K :=
  (toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K

/-- **Non-strict Field Dagger Equivalence**: `(Syntax.IH K).toPROP.Obj ≌ LinRelFGFree.{u} K`
over any field `K`. -/
noncomputable def daggerEquivLinRelFGFree_of_field :
    DaggerEquivalence (Syntax.IH K).toPROP.Obj (LinRelFGFree.{u} K) :=
  daggerEquivTrans (daggerEquivLinRel_of_field K) (linRelPROPDaggerEquivFGFree K)

noncomputable instance toLinRelFGFree_of_field_isEquivalence :
    (toLinRelFGFree_of_field K).IsEquivalence :=
  (daggerEquivLinRelFGFree_of_field K).toEquivalence.isEquivalence_functor

noncomputable instance : (toLinRelFGFree_of_field K).Full :=
  inferInstance

noncomputable instance : (toLinRelFGFree_of_field K).Faithful :=
  inferInstance

instance : IsDaggerFunctor (toLinRelFGFree_of_field K) :=
  IsDaggerFunctor.comp (toLinRel_of_field K).toPROPFunctor.toFunctor
    (linRelDaggerPROPToFGFree K)

noncomputable instance : (toLinRelFGFree_of_field K).Monoidal := by
  letI : (linRelDaggerPROPToFGFree K).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree K).Monoidal)
  exact inferInstanceAs
    (((toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K).Monoidal)

noncomputable instance : (toLinRelFGFree_of_field K).Braided := by
  letI : (linRelDaggerPROPToFGFree K).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree K).Monoidal)
  letI : (linRelDaggerPROPToFGFree K).Braided :=
    inferInstanceAs ((linRelPROPToFGFree K).Braided)
  exact inferInstanceAs
    (((toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K).Braided)

/-- **Non-strict Field Completeness Corollary**: two diagrams in `Syntax.IH K` are provably equal
iff their interpretations in `LinRelFGFree.{u} K` are equal. -/
theorem toLinRelFGFree_of_field_map_eq_iff {X Y : (Syntax.IH K).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinRelFGFree_of_field K).map f = (toLinRelFGFree_of_field K).map g ↔ f = g :=
  ⟨fun h => (toLinRelFGFree_of_field K).map_injective h,
   fun h => congrArg (toLinRelFGFree_of_field K).map h⟩

end FieldSpecialization

end Syntax.IH

end CoherenceTheorems
