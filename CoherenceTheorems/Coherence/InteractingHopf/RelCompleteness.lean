/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import CoherenceTheorems.Coherence.InteractingHopf.SpanCompleteness
public import CoherenceTheorems.Semantics.Linear.SpanToRel

/-!
# Completeness of Interacting Hopf Algebras for Linear Relations (BSZ Theorem 6.1)

This file proves completeness and fullness of the syntactic theories of **Interacting Hopf
Algebras** (Bonchi–Sobociński–Zanasi, *Interacting Hopf Algebras*, JPAA 2017; Zanasi's PhD
thesis) for linear relations in all three settings:

1. **Linear Relations over a PID `R` (`IHRel R ≅ LinRelDaggerPROP R ≃ LinRelFGFree R`)**:
   - `IHRel R := DaggerQuotPROP (IHSp R) (IHRelBone R)` adds the single bone equation
     `cMat (addCounit R) ≫ gMat (addCounit R) = id 0`, proved equivalent to white Frobenius
     separability `cMat (addMul R) ≫ gMat (addMul R) = id 1` (`IHSp.white_special_iff_bone`,
     `IHRel.white_special`).
   - `IHRel.toLinRel R : DaggerPROPFunctor (IHRel R) (LinRelDaggerPROP R)` is proved sound,
     full (`IHRel.toLinRel_isFull`), and complete (`IHRel.toLinRel_isComplete`), yielding the
     PROP isomorphism `IHRel.equivLinRel R : PROPEquiv (IHRel R).toPROP (LinRelPROP R)` and
     the non-strict finite-dimensional dagger equivalence
     `IHRel.daggerEquivLinRelFGFree R : DaggerEquivalence (IHRel R).toPROP.Obj (LinRelFGFree R)`.
2. **Full Interacting Hopf Algebras over an Integral Domain / PID `R`
   (`IH R ≅ LinRelDaggerPROP (FractionRing R) ≃ LinRelFGFree (FractionRing R)`, BSZ Theorem 6.1)**:
   - `IH R := DaggerQuotPROP (IHRel R) (IHB1 R)` adds axiom `(B1)`:
     `∀ l : R, l ≠ 0 → cMat (addScale R l) ≫ gMat (addScale R l) = id 1`.
   - Equips `IH R` with a `RingBialgInPROP (FractionRing R) (IH R).toPROP`
     (`IH.fracRingBialg R`), invokes `MatAddPROP.elim` to construct
     `IH.ofIHRelFrac R : DaggerPROPFunctor (IHRel (FractionRing R)) (IH R)`, and proves
     `IH.equivIHRelFrac R : PROPEquiv (IH R).toPROP (IHRel (FractionRing R)).toPROP`.
   - Defines `IH.toLinRelFrac R : DaggerPROPFunctor (IH R) (LinRelDaggerPROP (FractionRing R))`
     and proves **BSZ Theorem 6.1**:
     `IH.equivLinRelFrac R : PROPEquiv (IH R).toPROP (LinRelPROP (FractionRing R))`,
     `IH.toLinRelFrac_isComplete`, `IH.toLinRelFrac_isFull`, `IH.toLinRelFrac_bijective`, and
     `IH.daggerEquivLinRelFGFreeFrac R`.
3. **Field Specialization (`[Field K]`)**:
   - Proves `(B1)` already holds in `IHRel K` (`IHRel.b1_of_field`), yielding
     `IHRel.equivIH_of_field K : PROPEquiv (IHRel K).toPROP (IH K).toPROP`,
     `IH.equivLinRel_of_field K : PROPEquiv (IH K).toPROP (LinRelPROP K)`, and
     `IH.daggerEquivLinRelFGFree_of_field K`.
-/

@[expose] public section

universe u v

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

namespace InteractingHopf

/-! ### 0. Auxiliary Combinators -/

section Helpers

/-- Construct a `DaggerEquivalence` on object categories from mutually inverse dagger PROP
functors. -/
noncomputable def daggerEquivOfInverse {P Q : DaggerPROP.{u}}
    (F : DaggerPROPFunctor P Q) (G : DaggerPROPFunctor Q P)
    (hleft : ∀ {m n : ℕ} (f : P.Hom m n), G.map (F.map f) = f)
    (hright : ∀ {m n : ℕ} (g : Q.Hom m n), F.map (G.map g) = g) :
    DaggerEquivalence P.toPROP.Obj Q.toPROP.Obj where
  functor := F.toPROPFunctor.toFunctor
  inverse := G.toPROPFunctor.toFunctor
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} f => by
    change f ≫ 𝟙 Y = 𝟙 X ≫ G.map (F.map f)
    rw [hleft, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} g => by
    change F.map (G.map g) ≫ 𝟙 Y = 𝟙 X ≫ g
    rw [hright, Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    change F.toPROPFunctor.toFunctor.map (𝟙 X) ≫ 𝟙 (F.toPROPFunctor.toFunctor.obj X) =
      𝟙 (F.toPROPFunctor.toFunctor.obj X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  functor_isDagger := inferInstance
  inverse_isDagger := inferInstance
  unitIso_isUnitary X := DaggerCategory.dagger_id X
  counitIso_isUnitary Y := DaggerCategory.dagger_id Y

/-- Compose two `DaggerEquivalence`s. -/
noncomputable def daggerEquivTrans {C D E : Type*}
    [Category C] [Category D] [Category E]
    [DaggerCategory C] [DaggerCategory D] [DaggerCategory E]
    (e₁ : DaggerEquivalence C D) (e₂ : DaggerEquivalence D E) :
    DaggerEquivalence C E where
  toEquivalence := e₁.toEquivalence.trans e₂.toEquivalence
  functor_isDagger := IsDaggerFunctor.comp e₁.functor e₂.functor
  inverse_isDagger := IsDaggerFunctor.comp e₂.inverse e₁.inverse
  unitIso_isUnitary X := by
    have h1 : (e₁.unitIso.hom.app X)† = e₁.unitIso.inv.app X := e₁.unitIso_isUnitary X
    have h2 : (e₂.unitIso.hom.app (e₁.functor.obj X))† =
        e₂.unitIso.inv.app (e₁.functor.obj X) := e₂.unitIso_isUnitary _
    simp only [DaggerCategory.Iso.IsUnitary, Equivalence.trans_unitIso, NatIso.trans_app,
      Iso.trans_hom, Iso.trans_inv, DaggerCategory.dagger_comp]
    simp [← IsDaggerFunctor.map_dagger, h1, h2]
  counitIso_isUnitary Y := by
    have h1 : (e₁.counitIso.hom.app (e₂.inverse.obj Y))† =
        e₁.counitIso.inv.app (e₂.inverse.obj Y) := e₁.counitIso_isUnitary _
    have h2 : (e₂.counitIso.hom.app Y)† = e₂.counitIso.inv.app Y := e₂.counitIso_isUnitary Y
    simp only [DaggerCategory.Iso.IsUnitary, Equivalence.trans_counitIso, NatIso.trans_app,
      Iso.trans_hom, Iso.trans_inv, DaggerCategory.dagger_comp]
    simp [← IsDaggerFunctor.map_dagger, h1, h2]

/-- Entrywise base-change PROP functor `MatAddPROP R ⟶ MatAddPROP S` induced by a ring
homomorphism `φ : R →+* S`. -/
def matAddMap {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) : PROPFunctor (MatAddPROP R) (MatAddPROP S) where
  map A := A.map φ
  map_id n := by
    apply Matrix.ext; intro i j
    change φ ((1 : Matrix (Fin n) (Fin n) R) i j) = (1 : Matrix (Fin n) (Fin n) S) i j
    simp [Matrix.one_apply, apply_ite φ]
  map_comp {m n k} A B := by
    let A' : Matrix (Fin n) (Fin m) R := A
    let B' : Matrix (Fin k) (Fin n) R := B
    apply Matrix.ext; intro i j
    change φ ((B' * A') i j) = (B'.map φ * A'.map φ) i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  map_tensor {m₁ n₁ m₂ n₂} A B := by
    let A' : Matrix (Fin n₁) (Fin m₁) R := A
    let B' : Matrix (Fin n₂) (Fin m₂) R := B
    apply Matrix.ext; intro i j
    change φ (addTensor A' B' i j) = addTensor (A'.map φ) (B'.map φ) i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
      simp [addTensor_apply_castAdd_castAdd, addTensor_apply_castAdd_natAdd,
        addTensor_apply_natAdd_castAdd, addTensor_apply_natAdd_natAdd]
  map_braid m n := by
    apply Matrix.ext; intro i j
    change φ (addBraid R m n i j) = addBraid S m n i j
    simp [addBraid, permMatrix_apply, apply_ite φ]

theorem matAddMap_addMul {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (addMul R).map φ = addMul S := by
  apply Matrix.ext; intro i j
  simp [addMul]

theorem matAddMap_addUnit {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (addUnit R).map φ = addUnit S := by
  apply Matrix.ext; intro _ j; exact j.elim0

theorem matAddMap_addComul {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (addComul R).map φ = addComul S := by
  apply Matrix.ext; intro i j
  simp [addComul]

theorem matAddMap_addCounit {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) :
    (addCounit R).map φ = addCounit S := by
  apply Matrix.ext; intro i _; exact i.elim0

theorem matAddMap_addScale {R : Type u} {S : Type v} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (r : R) :
    (addScale R r).map φ = addScale S (φ r) := by
  apply Matrix.ext; intro i j; rfl

end Helpers

/-! ### 1. Linear Relations over a PID `R` (`IHRel R ≅ LinRelDaggerPROP R`) -/

/-- The bone equation `cMat (addCounit R) ≫ gMat (addCounit R) = id 0` quotienting `IHSp R` to
the syntactic theory of linear relations `IHRel R`. -/
inductive IHRelBone (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHSp R).Hom m n → (IHSp R).Hom m n → Prop
  | bone :
      IHRelBone R
        ((IHSp R).comp (IHSp.cMat (addCounit R)) (IHSp.gMat (addCounit R)))
        ((IHSp R).id 0)

/-- The syntactic dagger PROP $\mathbf{IH}_R^{\mathrm{Rel}}$ of linear relations over `R`,
obtained by quotienting `IHSp R` by the single bone equation `bone = id 0`. -/
def IHRel (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHSp R) (IHRelBone R)

namespace IHSp

section WhiteSpecial

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Over any integral domain `R`, the white Frobenius separability composite
`cMat (addMul R) ≫ gMat (addMul R)` equals `id 1 ⊗ bone` in `IHSp R`. -/
theorem white_special_eq_id_tensor_bone :
    (IHSp R).comp (cMat (addMul R)) (gMat (addMul R)) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0)
        ((IHSp R).id 1) ((IHSp R).comp (cMat (addCounit R)) (gMat (addCounit R))) := by
  let U : (Matrix (Fin 2) (Fin 2) R)ˣ :=
    { val := !![1, 1; 0, 1]
      inv := !![1, -1; 0, 1]
      val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
      inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] }
  let M : Matrix (Fin 1) (Fin 2) R :=
    addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addCounit R)
  have hMU : M * (U : Matrix (Fin 2) (Fin 2) R) = addMul R := by
    ext i j
    fin_cases i; fin_cases j <;>
      simp [M, U, addMul, addCounit, Matrix.mul_apply, Matrix.one_apply, addTensor_apply_val]
  calc
    (IHSp R).comp (cMat (addMul R)) (gMat (addMul R))
      = (IHSp R).comp (cMat (M * (U : Matrix (Fin 2) (Fin 2) R)))
          (gMat (M * (U : Matrix (Fin 2) (Fin 2) R))) := by rw [hMU]
    _ = (IHSp R).comp (cMat M) (gMat M) := IHSp.span_iso_eq M M U
    _ = (IHSp R).comp
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
            ((IHSp R).id 1) (cMat (addCounit R)))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
            ((IHSp R).id 1) (gMat (addCounit R))) := by
        dsimp only [M]
        rw [cMat_addTensor, gMat_addTensor, cMat_one, gMat_one]
    _ = (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0)
          ((IHSp R).id 1) ((IHSp R).comp (cMat (addCounit R)) (gMat (addCounit R))) := by
        rw [(IHSp R).tensor_comp, (IHSp R).id_comp]

/-- Equivalence of the bone equation and white Frobenius separability: for any dagger PROP
functor `F : IHSp R ⟶ Q` over an integral domain `R`, `F` validates white Frobenius separability
`cMat (addMul R) ≫ gMat (addMul R) = id 1` if and only if `F` kills the bone scalar
`cMat (addCounit R) ≫ gMat (addCounit R) = id 0`. -/
theorem white_special_iff_bone {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q) :
    F.map ((IHSp R).comp (cMat (addMul R)) (gMat (addMul R))) = Q.id 1 ↔
      F.map ((IHSp R).comp (cMat (addCounit R)) (gMat (addCounit R))) = Q.id 0 := by
  let b : Q.Hom 0 0 := F.map ((IHSp R).comp (cMat (addCounit R)) (gMat (addCounit R)))
  have hws : F.map ((IHSp R).comp (cMat (addMul R)) (gMat (addMul R))) =
      Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b := by
    rw [white_special_eq_id_tensor_bone, F.map_tensor, F.map_id]
  constructor
  · intro h
    rw [hws] at h
    have h0 : Q.comp (F.map (gMat (addUnit R)))
        (Q.comp (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b)
          (F.map (cMat (addUnit R)))) =
        Q.comp (F.map (gMat (addUnit R))) (Q.comp (Q.id 1) (F.map (cMat (addUnit R)))) := by
      rw [h]
    have hRHS : Q.comp (F.map (gMat (addUnit R))) (Q.comp (Q.id 1) (F.map (cMat (addUnit R)))) =
        Q.id 0 := by
      rw [Q.id_comp, ← F.map_comp, IHSp.w2, F.map_id]
    have hLHS : Q.comp (F.map (gMat (addUnit R)))
        (Q.comp (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) (Q.id 1) b)
          (F.map (cMat (addUnit R)))) = b := by
      have hg : F.map (gMat (addUnit R)) =
          Q.tensor (m₁ := 0) (n₁ := 1) (m₂ := 0) (n₂ := 0) (F.map (gMat (addUnit R))) (Q.id 0) :=
        (Q.tensor_zero_right _).symm
      have hc : F.map (cMat (addUnit R)) =
          Q.tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0) (F.map (cMat (addUnit R))) (Q.id 0) :=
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

end WhiteSpecial

end IHSp

namespace IHRel

section Basic

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHSp R ⟶ IHRel R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHSp R) (IHRel R) :=
  DaggerQuotPROP.proj (IHSp R) (IHRelBone R)

/-- Graph embedding `MatAddPROP R ⟶ (IHRel R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHRel R).toPROP :=
  (IHSp.g R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IHRel R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHRel R).toPROP :=
  (IHSp.c R).comp (proj R).toPROPFunctor

/-- Graph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `m ⟶ n` in `IHRel R`. -/
def gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHRel R).Hom m n :=
  (g R).map A

/-- Cograph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `n ⟶ m` in `IHRel R`. -/
def cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHRel R).Hom n m :=
  (c R).map A

@[simp]
theorem proj_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (proj R).map (IHSp.gMat A) = gMat A :=
  rfl

@[simp]
theorem proj_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (proj R).map (IHSp.cMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHRel R).dagger (gMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHRel R).dagger (cMat A) = gMat A :=
  rfl

theorem gMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    gMat (B * A) = (IHRel R).comp (gMat A) (gMat B) :=
  (g R).map_comp A B

theorem cMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    cMat (B * A) = (IHRel R).comp (cMat B) (cMat A) :=
  (c R).map_comp B A

@[simp]
theorem gMat_one (n : ℕ) : gMat (1 : Matrix (Fin n) (Fin n) R) = (IHRel R).id n :=
  (g R).map_id n

@[simp]
theorem cMat_one (n : ℕ) : cMat (1 : Matrix (Fin n) (Fin n) R) = (IHRel R).id n :=
  (c R).map_id n

theorem gMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    gMat (addTensor A B) = (IHRel R).tensor (gMat A) (gMat B) :=
  (g R).map_tensor A B

theorem cMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    cMat (addTensor A B) = (IHRel R).tensor (cMat A) (cMat B) :=
  (c R).map_tensor A B

theorem gMat_braid (m n : ℕ) : gMat (addBraid R m n) = (IHRel R).braid m n :=
  (g R).map_braid m n

theorem cMat_braid (m n : ℕ) : cMat (addBraid R m n) = (IHRel R).braid n m :=
  (c R).map_braid n m

/-! #### Axioms in `IHRel R` -/

theorem bone_eq_id :
    (IHRel R).comp (cMat (addCounit R)) (gMat (addCounit R)) = (IHRel R).id 0 :=
  DaggerQuotPROP.sound .bone

theorem w1 (l : R) (hl : l ≠ 0) :
    (IHRel R).comp (gMat (addScale R l)) (cMat (addScale R l)) = (IHRel R).id 1 :=
  congrArg (proj R).map (IHSp.w1 l hl)

theorem w2 :
    (IHRel R).comp (gMat (addUnit R)) (cMat (addUnit R)) = (IHRel R).id 0 :=
  congrArg (proj R).map (IHSp.w2 (R := R))

theorem w3 :
    (IHRel R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IHRel R).comp (m := 2) (n := 3) (k := 2)
        ((IHRel R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (cMat (addMul R)) ((IHRel R).id 1))
        ((IHRel R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHRel R).id 1) (gMat (addMul R))) :=
  congrArg (proj R).map (IHSp.w3 (R := R))

theorem w4 :
    (IHRel R).comp (m := 2) (n := 3) (k := 2)
        ((IHRel R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHRel R).id 1))
        ((IHRel R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHRel R).id 1) (cMat (addComul R))) =
      (IHRel R).comp (cMat (addComul R)) (gMat (addComul R)) :=
  congrArg (proj R).map (IHSp.w4 (R := R))

theorem w5 :
    (IHRel R).comp (gMat (addUnit R)) (cMat (addMul R)) =
      (IHRel R).comp (cMat (addCounit R))
        ((IHRel R).comp (gMat (addComul R))
          ((IHRel R).tensor ((IHRel R).id 1) (gMat (addScale R (-1))))) :=
  congrArg (proj R).map (IHSp.w5 (R := R))

theorem w7 (k : R) :
    (IHRel R).comp (gMat (addComul R))
        ((IHRel R).tensor (cMat (addScale R k)) ((IHRel R).id 1)) =
      (IHRel R).comp (cMat (addScale R k))
        ((IHRel R).comp (gMat (addComul R))
          ((IHRel R).tensor ((IHRel R).id 1) (gMat (addScale R k)))) :=
  congrArg (proj R).map (IHSp.w7 k)

theorem w8 (k : R) :
    (IHRel R).comp
        ((IHRel R).tensor (gMat (addScale R k)) ((IHRel R).id 1))
        (cMat (addComul R)) =
      (IHRel R).comp
        ((IHRel R).tensor ((IHRel R).id 1) (cMat (addScale R k)))
        ((IHRel R).comp (cMat (addComul R)) (gMat (addScale R k))) :=
  congrArg (proj R).map (IHSp.w8 k)

/-- White Frobenius separability `cMat (addMul R) ≫ gMat (addMul R) = id 1` in `IHRel R`
over any integral domain `R`. -/
theorem white_special [IsDomain R] :
    (IHRel R).comp (cMat (addMul R)) (gMat (addMul R)) = (IHRel R).id 1 :=
  (IHSp.white_special_iff_bone (proj R)).mpr (bone_eq_id (R := R))

/-! #### Universal Properties of `IHRel R` -/

/-- Lift a dagger PROP functor `F : IHSp R ⟶ Q` that kills the bone scalar to `IHRel R ⟶ Q`. -/
def liftOfIHSp {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHSp R) Q)
    (hbone : F.map ((IHSp R).comp (IHSp.cMat (addCounit R)) (IHSp.gMat (addCounit R))) =
      Q.id 0) :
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

/-- Dagger universal property of `IHRel R`: any `F : MatAddPROP R ⟶ Q.toPROP` validating
`(W1)–(W5), (W7)` and the bone equation extends uniquely to a
`DaggerPROPFunctor (IHRel R) Q`. -/
def lift {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (addScale R l)) (Q.dagger (F.map (addScale R l))) = Q.id 1)
    (hw2 : Q.comp (F.map (addUnit R)) (Q.dagger (F.map (addUnit R))) = Q.id 0)
    (hw3 : Q.comp (F.map (addMul R)) (Q.dagger (F.map (addMul R))) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (Q.dagger (F.map (addMul R))) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (F.map (addMul R))))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (F.map (addComul R)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (Q.dagger (F.map (addComul R)))) =
      Q.comp (Q.dagger (F.map (addComul R))) (F.map (addComul R)))
    (hw5 : Q.comp (F.map (addUnit R)) (Q.dagger (F.map (addMul R))) =
      Q.comp (Q.dagger (F.map (addCounit R)))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R (-1))))))
    (hw7 : ∀ k : R,
      Q.comp (F.map (addComul R))
        (Q.tensor (Q.dagger (F.map (addScale R k))) (Q.id 1)) =
      Q.comp (Q.dagger (F.map (addScale R k)))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R k)))))
    (hbone : Q.comp (Q.dagger (F.map (addCounit R))) (F.map (addCounit R)) = Q.id 0) :
    DaggerPROPFunctor (IHRel R) Q :=
  liftOfIHSp (IHSp.lift F hw1 hw2 hw3 hw4 hw5 hw7) (by
    rw [(IHSp.lift F hw1 hw2 hw3 hw4 hw5 hw7).map_comp]
    exact hbone)

@[simp]
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone) {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map ((g R).map A) = F.map A :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone) {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map ((c R).map A) = Q.dagger (F.map A) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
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
`IHRel K`. -/
theorem cMat_addScale_eq_gMat_inv (l : K) (hl : l ≠ 0) :
    cMat (addScale K l) = gMat (addScale K l⁻¹) := by
  let U : (Matrix (Fin 1) (Fin 1) K)ˣ :=
    { val := addScale K l
      inv := addScale K l⁻¹
      val_inv := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, addScale, mul_inv_cancel₀ hl]
      inv_val := by
        ext i j; fin_cases i; fin_cases j
        simp [Matrix.mul_apply, addScale, inv_mul_cancel₀ hl] }
  exact congrArg (proj K).map (IHSp.isUnit_cograph_eq_inv U)

/-- Over a field `K`, axiom `(B1)` (`cMat [l] ≫ gMat [l] = id 1` for `l ≠ 0`) already holds in
`IHRel K`. -/
theorem b1_of_field (l : K) (hl : l ≠ 0) :
    (IHRel K).comp (cMat (addScale K l)) (gMat (addScale K l)) = (IHRel K).id 1 := by
  rw [cMat_addScale_eq_gMat_inv l hl, ← gMat_mul]
  have h1 : addScale K l * addScale K l⁻¹ = (1 : Matrix (Fin 1) (Fin 1) K) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.mul_apply, addScale, mul_inv_cancel₀ hl]
  rw [h1, gMat_one]

end FieldB1

/-! #### Completeness & Fullness of `IHRel R` for `LinRelDaggerPROP R` over a PID `R` -/

section PIDCompleteness

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Soundness functor `IHRel.toLinRel R`**: canonical dagger PROP functor interpreting
`IHRel R` into `LinRelDaggerPROP R` over any PID `R`. -/
noncomputable def toLinRel : DaggerPROPFunctor (IHRel R) (LinRelDaggerPROP R) :=
  liftOfIHSp ((IHSp.toSpanMat R).comp (spanMatToLinRel R)) (by
    change (spanMatToLinRel R).map
        ((IHSp.toSpanMat R).map
          ((IHSp R).comp (IHSp.cMat (addCounit R)) (IHSp.gMat (addCounit R)))) =
      (LinRelPROP R).id 0
    rw [IHSp.toSpanMat_bone, spanMatToLinRel_bone])

@[simp]
theorem toLinRel_proj {m n : ℕ} (f : (IHSp R).Hom m n) :
    (toLinRel R).map ((proj R).map f) = (spanMatToLinRel R).map ((IHSp.toSpanMat R).map f) :=
  rfl

@[simp]
theorem toLinRel_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toLinRel R).map (gMat A) = (graphFunctor R).map A := by
  let A' : (MatAddPROP R).Hom m n := A
  change (spanMatToLinRel R).map ((IHSp.toSpanMat R).map (IHSp.gMat A)) = (graphFunctor R).map A'
  rw [IHSp.toSpanMat_g]
  exact spanMatToLinRel_graph R A'

@[simp]
theorem toLinRel_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toLinRel R).map (cMat A) = cographRel A := by
  let A' : (MatAddPROP R).op.Hom n m := A
  change (spanMatToLinRel R).map ((IHSp.toSpanMat R).map (IHSp.cMat A)) = cographRel A'
  rw [IHSp.toSpanMat_c]
  exact spanMatToLinRel_cograph R A'

private theorem proj_toIHSp_bonePow (r : ℕ) :
    (proj R).map ((SpanMatPROP.toIHSp R).map (SpanMatPROP.bonePow R r)) = (IHRel R).id 0 := by
  induction r with
  | zero =>
    rw [SpanMatPROP.bonePow_zero, (SpanMatPROP.toIHSp R).map_id, (proj R).map_id]
  | succ r ih =>
    change (proj R).map
        ((SpanMatPROP.toIHSp R).map
          ((SpanMatPROP R).tensor (SpanMatPROP.bonePow R r) (SpanMatPROP.bone R))) =
      (IHRel R).id 0
    rw [(SpanMatPROP.toIHSp R).map_tensor, (proj R).map_tensor, ih]
    have hbone : (proj R).map ((SpanMatPROP.toIHSp R).map (SpanMatPROP.bone R)) =
        (IHRel R).id 0 := by
      rw [← IHSp.toSpanMat_bone, IHSp.toIHSp_comp_toSpanMat, (proj R).map_comp]
      exact bone_eq_id (R := R)
    rw [hbone]
    exact (IHRel R).tensor_id 0 0

private theorem proj_toIHSp_tensorBonePow {m n : ℕ} (s : (SpanMatPROP R).Hom m n) (r : ℕ) :
    (proj R).map ((SpanMatPROP.toIHSp R).map (SpanMatPROP.tensorBonePow s r)) =
      (proj R).map ((SpanMatPROP.toIHSp R).map s) := by
  unfold SpanMatPROP.tensorBonePow
  rw [(SpanMatPROP.toIHSp R).map_homCast, (proj R).map_homCast,
    (SpanMatPROP.toIHSp R).map_tensor, (proj R).map_tensor, proj_toIHSp_bonePow R r]
  exact (IHRel R).tensor_zero_right _

/-- **Fullness (Universality) of `IHRel.toLinRel R`**: every linear relation in `LinRelPROP R`
over a PID `R` is denoted by a diagram in `IHRel R`. -/
theorem toLinRel_isFull : (toLinRel R).toPROPFunctor.IsFull := by
  intro m n S
  obtain ⟨s, hs⟩ := spanMatToLinRel_isFull R S
  refine ⟨(proj R).map ((SpanMatPROP.toIHSp R).map s), ?_⟩
  rw [toLinRel_proj, IHSp.toSpanMat_comp_toIHSp, hs]

/-- **Completeness of `IHRel.toLinRel R`**: over any PID `R`, semantically equal diagrams in
`LinRelPROP R` are provably equal in `IHRel R`. -/
theorem toLinRel_isComplete : (toLinRel R).toPROPFunctor.IsComplete := by
  intro m n q₁ q₂ hq
  refine DaggerQuotPROP.inductionOn
    (motive := fun q₁ => ∀ q₂, (toLinRel R).map q₁ = (toLinRel R).map q₂ → q₁ = q₂)
    (fun f₁ q₂ => DaggerQuotPROP.inductionOn
      (motive := fun q₂ =>
        (toLinRel R).map ((proj R).map f₁) = (toLinRel R).map q₂ → (proj R).map f₁ = q₂)
      (fun f₂ h => ?_) q₂) q₁ q₂ hq
  change (toLinRel R).map ((proj R).map f₁) = (toLinRel R).map ((proj R).map f₂) at h
  rw [toLinRel_proj, toLinRel_proj] at h
  obtain ⟨r₁, r₂, hr⟩ :=
    (SpanMatPROP.spanMatToLinRel_eq_iff_bone ((IHSp.toSpanMat R).map f₁)
      ((IHSp.toSpanMat R).map f₂)).mp h
  have hmap := congrArg (fun s => (proj R).map ((SpanMatPROP.toIHSp R).map s)) hr
  rw [proj_toIHSp_tensorBonePow, proj_toIHSp_tensorBonePow,
    IHSp.toIHSp_comp_toSpanMat, IHSp.toIHSp_comp_toSpanMat] at hmap
  exact hmap

/-- Hom-set bijection between `IHRel R` and `LinRelDaggerPROP R` over any PID `R`. -/
theorem toLinRel_bijective {m n : ℕ} :
    Function.Bijective ((toLinRel R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toLinRel_isComplete R _ _ h, fun S => toLinRel_isFull R S⟩

/-- **Strict PROP Isomorphism**: `IHRel R ≅ LinRelPROP R` over any PID `R`. -/
noncomputable def equivLinRel : PROPEquiv (IHRel R).toPROP (LinRelPROP R) :=
  PROPEquiv.ofFullFaithful (toLinRel R).toPROPFunctor
    (toLinRel_isFull R) (PROPFunctor.IsComplete.isFaithful (toLinRel_isComplete R))

/-- Canonical dagger PROP inverse `LinRelDaggerPROP R ⟶ IHRel R` to `IHRel.toLinRel R`. -/
noncomputable def fromLinRel : DaggerPROPFunctor (LinRelDaggerPROP R) (IHRel R) where
  toPROPFunctor := (equivLinRel R).invFun
  map_dagger {m n} S := by
    let S' : (LinRelPROP R).Hom m n := S
    let Sd : (LinRelPROP R).Hom n m := (LinRelDaggerPROP R).dagger S
    apply toLinRel_isComplete R
    have h1 : (toLinRel R).map ((equivLinRel R).invFun.map Sd) = Sd :=
      (equivLinRel R).toFun_invFun_map Sd
    have h2 : (toLinRel R).map ((IHRel R).dagger ((equivLinRel R).invFun.map S')) = Sd := by
      rw [(toLinRel R).map_dagger]
      exact congrArg (LinRelDaggerPROP R).dagger ((equivLinRel R).toFun_invFun_map S')
    exact h1.trans h2.symm

@[simp]
theorem fromLinRel_comp_toLinRel {m n : ℕ} (f : (IHRel R).Hom m n) :
    (fromLinRel R).map ((toLinRel R).map f) = f :=
  (equivLinRel R).invFun_toFun_map f

@[simp]
theorem toLinRel_comp_fromLinRel {m n : ℕ} (S : (LinRelDaggerPROP R).Hom m n) :
    (toLinRel R).map ((fromLinRel R).map S) = S :=
  (equivLinRel R).toFun_invFun_map S

/-! #### Non-Strict Finite-Dimensional Transfer (`LinRelFGFree.{u} R`) -/

/-- Strict dagger equivalence `(IHRel R).toPROP.Obj ≌ (LinRelDaggerPROP R).toPROP.Obj`. -/
noncomputable def daggerEquivLinRel :
    DaggerEquivalence (IHRel R).toPROP.Obj (LinRelDaggerPROP R).toPROP.Obj :=
  daggerEquivOfInverse (toLinRel R) (fromLinRel R)
    (fun f => fromLinRel_comp_toLinRel R f) (fun S => toLinRel_comp_fromLinRel R S)

/-- Semantic interpretation functor `(IHRel R).toPROP.Obj ⥤ LinRelFGFree.{u} R` into the
non-strict category of finite-dimensional linear relations over a PID `R`. -/
noncomputable def toLinRelFGFree : (IHRel R).toPROP.Obj ⥤ LinRelFGFree.{u} R :=
  (toLinRel R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree R

/-- **Non-strict Dagger Equivalence**: `(IHRel R).toPROP.Obj ≌ LinRelFGFree.{u} R` as dagger
categories over any PID `R`. -/
noncomputable def daggerEquivLinRelFGFree :
    DaggerEquivalence (IHRel R).toPROP.Obj (LinRelFGFree.{u} R) :=
  daggerEquivTrans (daggerEquivLinRel R) (linRelPROPDaggerEquivFGFree R)

/-- `IHRel.toLinRelFGFree R` is an equivalence of categories. -/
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

/-- **Non-strict Completeness Corollary for `IHRel R`**: two diagrams in `IHRel R` are provably
equal iff their interpretations in `LinRelFGFree.{u} R` are equal. -/
theorem toLinRelFGFree_map_eq_iff {X Y : (IHRel R).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinRelFGFree R).map f = (toLinRelFGFree R).map g ↔ f = g :=
  ⟨fun h => (toLinRelFGFree R).map_injective h, fun h => congrArg (toLinRelFGFree R).map h⟩

end PIDCompleteness

end IHRel

/-! ### 2. Full Interacting Hopf Algebras `IH R` and BSZ Theorem 6.1 (`FractionRing R`) -/

/-- Axiom `(B1)`: every non-zero scalar `l ∈ R` satisfies `cMat [l] ≫ gMat [l] = id 1`
(inverting non-zero scalars, corresponding to BSZ's pushout of $\mathbf{IH}_R^{\mathrm{Sp}}$ and
$\mathbf{IH}_R^{\mathrm{Cp}}$). -/
inductive IHB1 (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHRel R).Hom m n → (IHRel R).Hom m n → Prop
  | b1 (l : R) (hl : l ≠ 0) :
      IHB1 R
        ((IHRel R).comp (IHRel.cMat (addScale R l)) (IHRel.gMat (addScale R l)))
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

/-- Graph embedding `MatAddPROP R ⟶ (IH R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IH R).toPROP :=
  (IHRel.g R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IH R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IH R).toPROP :=
  (IHRel.c R).comp (proj R).toPROPFunctor

/-- Graph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `m ⟶ n` in `IH R`. -/
def gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IH R).Hom m n :=
  (g R).map A

/-- Cograph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `n ⟶ m` in `IH R`. -/
def cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IH R).Hom n m :=
  (c R).map A

@[simp]
theorem proj_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (proj R).map (IHRel.gMat A) = gMat A :=
  rfl

@[simp]
theorem proj_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (proj R).map (IHRel.cMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IH R).dagger (gMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IH R).dagger (cMat A) = gMat A :=
  rfl

theorem gMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    gMat (B * A) = (IH R).comp (gMat A) (gMat B) :=
  (g R).map_comp A B

theorem cMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    cMat (B * A) = (IH R).comp (cMat B) (cMat A) :=
  (c R).map_comp B A

@[simp]
theorem gMat_one (n : ℕ) : gMat (1 : Matrix (Fin n) (Fin n) R) = (IH R).id n :=
  (g R).map_id n

@[simp]
theorem cMat_one (n : ℕ) : cMat (1 : Matrix (Fin n) (Fin n) R) = (IH R).id n :=
  (c R).map_id n

theorem gMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    gMat (addTensor A B) = (IH R).tensor (gMat A) (gMat B) :=
  (g R).map_tensor A B

theorem cMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    cMat (addTensor A B) = (IH R).tensor (cMat A) (cMat B) :=
  (c R).map_tensor A B

theorem gMat_braid (m n : ℕ) : gMat (addBraid R m n) = (IH R).braid m n :=
  (g R).map_braid m n

theorem cMat_braid (m n : ℕ) : cMat (addBraid R m n) = (IH R).braid n m :=
  (c R).map_braid n m

/-! #### Axioms in `IH R` -/

theorem b1 (l : R) (hl : l ≠ 0) :
    (IH R).comp (cMat (addScale R l)) (gMat (addScale R l)) = (IH R).id 1 :=
  DaggerQuotPROP.sound (.b1 l hl)

theorem bone_eq_id :
    (IH R).comp (cMat (addCounit R)) (gMat (addCounit R)) = (IH R).id 0 :=
  congrArg (proj R).map (IHRel.bone_eq_id (R := R))

theorem w1 (l : R) (hl : l ≠ 0) :
    (IH R).comp (gMat (addScale R l)) (cMat (addScale R l)) = (IH R).id 1 :=
  congrArg (proj R).map (IHRel.w1 l hl)

theorem w2 :
    (IH R).comp (gMat (addUnit R)) (cMat (addUnit R)) = (IH R).id 0 :=
  congrArg (proj R).map (IHRel.w2 (R := R))

theorem w3 :
    (IH R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IH R).comp (m := 2) (n := 3) (k := 2)
        ((IH R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (cMat (addMul R)) ((IH R).id 1))
        ((IH R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IH R).id 1) (gMat (addMul R))) :=
  congrArg (proj R).map (IHRel.w3 (R := R))

theorem w4 :
    (IH R).comp (m := 2) (n := 3) (k := 2)
        ((IH R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IH R).id 1))
        ((IH R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IH R).id 1) (cMat (addComul R))) =
      (IH R).comp (cMat (addComul R)) (gMat (addComul R)) :=
  congrArg (proj R).map (IHRel.w4 (R := R))

theorem w5 :
    (IH R).comp (gMat (addUnit R)) (cMat (addMul R)) =
      (IH R).comp (cMat (addCounit R))
        ((IH R).comp (gMat (addComul R))
          ((IH R).tensor ((IH R).id 1) (gMat (addScale R (-1))))) :=
  congrArg (proj R).map (IHRel.w5 (R := R))

theorem w7 (k : R) :
    (IH R).comp (gMat (addComul R))
        ((IH R).tensor (cMat (addScale R k)) ((IH R).id 1)) =
      (IH R).comp (cMat (addScale R k))
        ((IH R).comp (gMat (addComul R))
          ((IH R).tensor ((IH R).id 1) (gMat (addScale R k)))) :=
  congrArg (proj R).map (IHRel.w7 k)

theorem w8 (k : R) :
    (IH R).comp
        ((IH R).tensor (gMat (addScale R k)) ((IH R).id 1))
        (cMat (addComul R)) =
      (IH R).comp
        ((IH R).tensor ((IH R).id 1) (cMat (addScale R k)))
        ((IH R).comp (cMat (addComul R)) (gMat (addScale R k))) :=
  congrArg (proj R).map (IHRel.w8 k)

/-- White Frobenius separability `cMat (addMul R) ≫ gMat (addMul R) = id 1` in `IH R`. -/
theorem white_special [IsDomain R] :
    (IH R).comp (cMat (addMul R)) (gMat (addMul R)) = (IH R).id 1 :=
  congrArg (proj R).map (IHRel.white_special (R := R))

/-! #### Universal Properties of `IH R` -/

/-- Lift a dagger PROP functor `F : IHRel R ⟶ Q` respecting `(B1)` to `IH R ⟶ Q`. -/
def liftOfIHRel {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor (IHRel R) Q)
    (hb1 : ∀ l : R, l ≠ 0 →
      F.map ((IHRel R).comp (IHRel.cMat (addScale R l)) (IHRel.gMat (addScale R l))) = Q.id 1) :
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

/-- Dagger universal property of `IH R`: any `F : MatAddPROP R ⟶ Q.toPROP` validating
`(W1)–(W5), (W7)`, the bone equation, and `(B1)` extends uniquely to a
`DaggerPROPFunctor (IH R) Q`. -/
def lift {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (addScale R l)) (Q.dagger (F.map (addScale R l))) = Q.id 1)
    (hw2 : Q.comp (F.map (addUnit R)) (Q.dagger (F.map (addUnit R))) = Q.id 0)
    (hw3 : Q.comp (F.map (addMul R)) (Q.dagger (F.map (addMul R))) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (Q.dagger (F.map (addMul R))) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (F.map (addMul R))))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (F.map (addComul R)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          (Q.id 1) (Q.dagger (F.map (addComul R)))) =
      Q.comp (Q.dagger (F.map (addComul R))) (F.map (addComul R)))
    (hw5 : Q.comp (F.map (addUnit R)) (Q.dagger (F.map (addMul R))) =
      Q.comp (Q.dagger (F.map (addCounit R)))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R (-1))))))
    (hw7 : ∀ k : R,
      Q.comp (F.map (addComul R))
        (Q.tensor (Q.dagger (F.map (addScale R k))) (Q.id 1)) =
      Q.comp (Q.dagger (F.map (addScale R k)))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R k)))))
    (hbone : Q.comp (Q.dagger (F.map (addCounit R))) (F.map (addCounit R)) = Q.id 0)
    (hb1 : ∀ l : R, l ≠ 0 →
      Q.comp (Q.dagger (F.map (addScale R l))) (F.map (addScale R l)) = Q.id 1) :
    DaggerPROPFunctor (IH R) Q :=
  liftOfIHRel (IHRel.lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone) (fun l hl => by
    rw [(IHRel.lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone).map_comp]
    exact hb1 l hl)

@[simp]
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1).map ((g R).map A) = F.map A :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1).map ((c R).map A) = Q.dagger (F.map A) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1) (H : DaggerPROPFunctor (IH R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 hbone hb1 :=
  DaggerQuotPROP.hom_ext
    (IHRel.lift_unique F hw1 hw2 hw3 hw4 hw5 hw7 hbone ((proj R).comp H) hF)

/-! #### Scalar Cograph Bialgebra Laws in `IH R` -/

private theorem addScale_mul_eq (a b : R) :
    addScale R (a * b) = addScale R a * addScale R b := by
  ext i j; fin_cases i; fin_cases j
  simp [Matrix.mul_apply, addScale]

private theorem gScale_mul (a b : R) :
    gMat (addScale R (a * b)) = (IH R).comp (gMat (addScale R b)) (gMat (addScale R a)) := by
  rw [addScale_mul_eq, gMat_mul]

private theorem cScale_mul (a b : R) :
    cMat (addScale R (a * b)) = (IH R).comp (cMat (addScale R a)) (cMat (addScale R b)) := by
  rw [addScale_mul_eq, cMat_mul]

private theorem gScale_one : gMat (addScale R (1 : R)) = (IH R).id 1 := by
  have h1 : addScale R (1 : R) = (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j; fin_cases i; fin_cases j; simp [addScale]
  rw [h1, gMat_one]

private theorem cScale_one : cMat (addScale R (1 : R)) = (IH R).id 1 := by
  have h1 : addScale R (1 : R) = (1 : Matrix (Fin 1) (Fin 1) R) := by
    ext i j; fin_cases i; fin_cases j; simp [addScale]
  rw [h1, cMat_one]

/-- Every scalar graph commutes with every non-zero scalar cograph in `IH R`. -/
theorem gScale_cScale_comm (a b : R) (hb : b ≠ 0) :
    (IH R).comp (gMat (addScale R a)) (cMat (addScale R b)) =
      (IH R).comp (cMat (addScale R b)) (gMat (addScale R a)) := by
  calc
    (IH R).comp (gMat (addScale R a)) (cMat (addScale R b))
      = (IH R).comp ((IH R).id 1) ((IH R).comp (gMat (addScale R a)) (cMat (addScale R b))) :=
        ((IH R).id_comp _).symm
    _ = (IH R).comp ((IH R).comp (cMat (addScale R b)) (gMat (addScale R b)))
          ((IH R).comp (gMat (addScale R a)) (cMat (addScale R b))) := by
        rw [b1 b hb]
    _ = (IH R).comp (cMat (addScale R b))
          ((IH R).comp ((IH R).comp (gMat (addScale R b)) (gMat (addScale R a)))
            (cMat (addScale R b))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp (cMat (addScale R b))
          ((IH R).comp ((IH R).comp (gMat (addScale R a)) (gMat (addScale R b)))
            (cMat (addScale R b))) := by
        rw [← gScale_mul a b, mul_comm a b, gScale_mul b a]
    _ = (IH R).comp (cMat (addScale R b))
          ((IH R).comp (gMat (addScale R a))
            ((IH R).comp (gMat (addScale R b)) (cMat (addScale R b)))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp (cMat (addScale R b)) (gMat (addScale R a)) := by
        rw [w1 b hb, (IH R).comp_id]

/-- Non-zero scalar cographs commute with white multiplication `gMat (addMul R)` in `IH R`. -/
theorem cScale_μ (b : R) (hb : b ≠ 0) :
    (IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b))) (gMat (addMul R)) =
      (IH R).comp (gMat (addMul R)) (cMat (addScale R b)) := by
  have hμ := ((MatAddPROP.ringBialg R).map (g R)).scale_μ b
  change (IH R).comp ((IH R).tensor (gMat (addScale R b)) (gMat (addScale R b)))
      (gMat (addMul R)) = (IH R).comp (gMat (addMul R)) (gMat (addScale R b)) at hμ
  calc
    (IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b))) (gMat (addMul R))
      = (IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))
          ((IH R).comp (gMat (addMul R)) ((IH R).comp (gMat (addScale R b)) (cMat (addScale R b))))
        := by rw [w1 b hb, (IH R).comp_id]
    _ = (IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))
          ((IH R).comp ((IH R).comp (gMat (addMul R)) (gMat (addScale R b))) (cMat (addScale R b)))
        := by rw [(IH R).assoc]
    _ = (IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))
          ((IH R).comp
            ((IH R).comp ((IH R).tensor (gMat (addScale R b)) (gMat (addScale R b)))
              (gMat (addMul R)))
            (cMat (addScale R b))) := by rw [← hμ]
    _ = (IH R).comp
          ((IH R).comp
            ((IH R).comp ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))
              ((IH R).tensor (gMat (addScale R b)) (gMat (addScale R b))))
            (gMat (addMul R)))
          (cMat (addScale R b)) := by simp only [(IH R).assoc]
    _ = (IH R).comp (gMat (addMul R)) (cMat (addScale R b)) := by
        rw [(IH R).tensor_comp, b1 b hb, (IH R).tensor_id, (IH R).id_comp]

/-- Non-zero scalar cographs preserve the white unit `gMat (addUnit R)` in `IH R`. -/
theorem cScale_η (b : R) (hb : b ≠ 0) :
    (IH R).comp (gMat (addUnit R)) (cMat (addScale R b)) = gMat (addUnit R) := by
  have hη := ((MatAddPROP.ringBialg R).map (g R)).scale_η b
  change (IH R).comp (gMat (addUnit R)) (gMat (addScale R b)) = gMat (addUnit R) at hη
  calc
    (IH R).comp (gMat (addUnit R)) (cMat (addScale R b))
      = (IH R).comp ((IH R).comp (gMat (addUnit R)) (gMat (addScale R b))) (cMat (addScale R b)) :=
        by rw [hη]
    _ = (IH R).comp (gMat (addUnit R)) ((IH R).comp (gMat (addScale R b)) (cMat (addScale R b))) :=
        (IH R).assoc _ _ _
    _ = gMat (addUnit R) := by rw [w1 b hb, (IH R).comp_id]

/-- Non-zero scalar cographs commute with black comultiplication `gMat (addComul R)` in `IH R`. -/
theorem cScale_δ (b : R) (hb : b ≠ 0) :
    (IH R).comp (cMat (addScale R b)) (gMat (addComul R)) =
      (IH R).comp (gMat (addComul R)) ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b))) :=
  by
  have hδ := ((MatAddPROP.ringBialg R).map (g R)).scale_δ b
  change (IH R).comp (gMat (addScale R b)) (gMat (addComul R)) =
    (IH R).comp (gMat (addComul R)) ((IH R).tensor (gMat (addScale R b)) (gMat (addScale R b)))
    at hδ
  calc
    (IH R).comp (cMat (addScale R b)) (gMat (addComul R))
      = (IH R).comp (cMat (addScale R b))
          ((IH R).comp (gMat (addComul R))
            ((IH R).tensor ((IH R).comp (gMat (addScale R b)) (cMat (addScale R b)))
              ((IH R).comp (gMat (addScale R b)) (cMat (addScale R b))))) := by
        rw [w1 b hb, (IH R).tensor_id, (IH R).comp_id]
    _ = (IH R).comp (cMat (addScale R b))
          ((IH R).comp
            ((IH R).comp (gMat (addComul R))
              ((IH R).tensor (gMat (addScale R b)) (gMat (addScale R b))))
            ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))) := by
        rw [← (IH R).tensor_comp, (IH R).assoc]
    _ = (IH R).comp (cMat (addScale R b))
          ((IH R).comp ((IH R).comp (gMat (addScale R b)) (gMat (addComul R)))
            ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))) := by
        rw [← hδ]
    _ = (IH R).comp ((IH R).comp (cMat (addScale R b)) (gMat (addScale R b)))
          ((IH R).comp (gMat (addComul R))
            ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b)))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp (gMat (addComul R))
          ((IH R).tensor (cMat (addScale R b)) (cMat (addScale R b))) := by
        rw [b1 b hb, (IH R).id_comp]

/-- Non-zero scalar cographs preserve the black counit `gMat (addCounit R)` in `IH R`. -/
theorem cScale_ε (b : R) (hb : b ≠ 0) :
    (IH R).comp (cMat (addScale R b)) (gMat (addCounit R)) = gMat (addCounit R) := by
  have hε := ((MatAddPROP.ringBialg R).map (g R)).scale_ε b
  change (IH R).comp (gMat (addScale R b)) (gMat (addCounit R)) = gMat (addCounit R) at hε
  calc
    (IH R).comp (cMat (addScale R b)) (gMat (addCounit R))
      = (IH R).comp (cMat (addScale R b)) ((IH R).comp (gMat (addScale R b)) (gMat (addCounit R)))
        := by rw [hε]
    _ = (IH R).comp ((IH R).comp (cMat (addScale R b)) (gMat (addScale R b))) (gMat (addCounit R))
        := ((IH R).assoc _ _ _).symm
    _ = gMat (addCounit R) := by rw [b1 b hb, (IH R).id_comp]

private theorem gScale_cScale_eq_of_mul_eq {a₁ b₁ a₂ b₂ : R} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0)
    (h : a₁ * b₂ = a₂ * b₁) :
    (IH R).comp (gMat (addScale R a₁)) (cMat (addScale R b₁)) =
      (IH R).comp (gMat (addScale R a₂)) (cMat (addScale R b₂)) := by
  calc
    (IH R).comp (gMat (addScale R a₁)) (cMat (addScale R b₁))
      = (IH R).comp (gMat (addScale R a₁))
          ((IH R).comp ((IH R).comp (gMat (addScale R b₂)) (cMat (addScale R b₂)))
            (cMat (addScale R b₁))) := by
        rw [w1 b₂ hb₂, (IH R).id_comp]
    _ = (IH R).comp ((IH R).comp (gMat (addScale R a₁)) (gMat (addScale R b₂)))
          ((IH R).comp (cMat (addScale R b₂)) (cMat (addScale R b₁))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp (gMat (addScale R (b₂ * a₁))) (cMat (addScale R (b₂ * b₁))) := by
        rw [← gScale_mul b₂ a₁, ← cScale_mul b₂ b₁]
    _ = (IH R).comp (gMat (addScale R (b₁ * a₂))) (cMat (addScale R (b₁ * b₂))) := by
        rw [mul_comm b₂ a₁, h, mul_comm a₂ b₁, mul_comm b₂ b₁]
    _ = (IH R).comp ((IH R).comp (gMat (addScale R a₂)) (gMat (addScale R b₁)))
          ((IH R).comp (cMat (addScale R b₁)) (cMat (addScale R b₂))) := by
        rw [gScale_mul b₁ a₂, cScale_mul b₁ b₂]
    _ = (IH R).comp (gMat (addScale R a₂))
          ((IH R).comp ((IH R).comp (gMat (addScale R b₁)) (cMat (addScale R b₁)))
            (cMat (addScale R b₂))) := by
        simp only [(IH R).assoc]
    _ = (IH R).comp (gMat (addScale R a₂)) (cMat (addScale R b₂)) := by
        rw [w1 b₁ hb₁, (IH R).id_comp]

end Basic

/-! #### Fraction-Ring Bialgebra Structure on `IH R` and Equivalence `IH R ≅ IHRel (FractionRing R)`
-/

section FractionRingBialg

variable (R : Type u) [CommRing R] [IsDomain R]

/-- Fraction scalar endomorphism `a / b ↦ gMat [a] ≫ cMat [b]` in `IH R`, defined on
`FractionRing R = Localization (nonZeroDivisors R)` via `Localization.liftOn`. -/
noncomputable def scaleFrac (q : FractionRing R) : (IH R).Hom 1 1 :=
  Localization.liftOn q
    (fun (a : R) (b : nonZeroDivisors R) =>
      (IH R).comp (gMat (addScale R a)) (cMat (addScale R (b : R))))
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
      (IH R).comp (gMat (addScale R a)) (cMat (addScale R (b : R))) :=
  rfl

@[simp]
theorem scaleFrac_algebraMap (a : R) :
    scaleFrac R (algebraMap R (FractionRing R) a) = gMat (addScale R a) := by
  change scaleFrac R (Localization.mk a 1) = gMat (addScale R a)
  rw [scaleFrac_mk]
  change (IH R).comp (gMat (addScale R a)) (cMat (addScale R (1 : R))) = gMat (addScale R a)
  rw [cScale_one, (IH R).comp_id]

theorem dagger_scaleFrac_mk (a : R) (b : nonZeroDivisors R) :
    (IH R).dagger (scaleFrac R (Localization.mk a b)) =
      (IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R a)) := by
  rw [scaleFrac_mk, (IH R).dagger_comp, dagger_gMat, dagger_cMat]

/-- Canonical `FractionRing R`-bialgebra structure on `(IH R).toPROP` with fraction scalars
`scaleFrac R`. -/
noncomputable def fracRingBialg : RingBialgInPROP (FractionRing R) (IH R).toPROP where
  toCommBialgInPROP := (MatAddPROP.commBialg R).map (g R)
  scale := scaleFrac R
  scale_zero := by
    have h0 : (0 : FractionRing R) = algebraMap R (FractionRing R) 0 := (map_zero _).symm
    rw [h0, scaleFrac_algebraMap]
    exact ((MatAddPROP.ringBialg R).map (g R)).scale_zero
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
    have hadd := ((MatAddPROP.ringBialg R).map (g R)).scale_add ((b₂ : R) * a₁) ((b₁ : R) * a₂)
    change gMat (addScale R ((b₂ : R) * a₁ + (b₁ : R) * a₂)) =
      (IH R).comp (gMat (addComul R))
        ((IH R).comp
          ((IH R).tensor (gMat (addScale R ((b₂ : R) * a₁)))
            (gMat (addScale R ((b₁ : R) * a₂))))
          (gMat (addMul R))) at hadd
    have hL1 : (IH R).comp (gMat (addScale R ((b₂ : R) * a₁)))
          (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R))) =
        (IH R).comp (gMat (addScale R a₁)) (cMat (addScale R (b₁ : R))) := by
      change (IH R).comp (gMat (addScale R ((b₂ : R) * a₁)))
          (cMat (addScale R ((b₁ : R) * (b₂ : R)))) = _
      rw [mul_comm (b₁ : R) (b₂ : R), gScale_mul (b₂ : R) a₁, cScale_mul (b₂ : R) (b₁ : R),
        (IH R).assoc, ← (IH R).assoc (gMat (addScale R (b₂ : R))), w1 (b₂ : R) hb₂, (IH R).id_comp]
    have hL2 : (IH R).comp (gMat (addScale R ((b₁ : R) * a₂)))
          (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R))) =
        (IH R).comp (gMat (addScale R a₂)) (cMat (addScale R (b₂ : R))) := by
      change (IH R).comp (gMat (addScale R ((b₁ : R) * a₂)))
          (cMat (addScale R ((b₁ : R) * (b₂ : R)))) = _
      rw [gScale_mul (b₁ : R) a₂, cScale_mul (b₁ : R) (b₂ : R),
        (IH R).assoc, ← (IH R).assoc (gMat (addScale R (b₁ : R))), w1 (b₁ : R) hb₁, (IH R).id_comp]
    calc
      (IH R).comp (gMat (addScale R ((b₂ : R) * a₁ + (b₁ : R) * a₂)))
          (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R)))
        = (IH R).comp (gMat (addComul R))
            ((IH R).comp
              ((IH R).tensor (gMat (addScale R ((b₂ : R) * a₁)))
                (gMat (addScale R ((b₁ : R) * a₂))))
              ((IH R).comp (gMat (addMul R))
                (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R))))) := by
          rw [hadd]; simp only [(IH R).assoc]
      _ = (IH R).comp (gMat (addComul R))
            ((IH R).comp
              ((IH R).comp
                ((IH R).tensor (gMat (addScale R ((b₂ : R) * a₁)))
                  (gMat (addScale R ((b₁ : R) * a₂))))
                ((IH R).tensor (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R)))
                  (cMat (addScale R ((b₁ * b₂ : nonZeroDivisors R) : R)))))
              (gMat (addMul R))) := by
          rw [← cScale_μ ((b₁ * b₂ : nonZeroDivisors R) : R) hb₁₂]; simp only [(IH R).assoc]
      _ = (IH R).comp (gMat (addComul R))
            ((IH R).comp
              ((IH R).tensor
                ((IH R).comp (gMat (addScale R a₁)) (cMat (addScale R (b₁ : R))))
                ((IH R).comp (gMat (addScale R a₂)) (cMat (addScale R (b₂ : R)))))
              (gMat (addMul R))) := by
          rw [(IH R).tensor_comp, hL1, hL2]
  scale_mul q₁ q₂ := by
    refine Localization.induction_on₂ q₁ q₂ fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => ?_
    have hb₂ : (b₂ : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b₂.2
    rw [Localization.mk_mul, scaleFrac_mk, scaleFrac_mk, scaleFrac_mk]
    change (IH R).comp (gMat (addScale R (a₁ * a₂))) (cMat (addScale R ((b₁ : R) * (b₂ : R)))) = _
    rw [gScale_mul a₁ a₂, mul_comm (b₁ : R) (b₂ : R), cScale_mul (b₂ : R) (b₁ : R)]
    calc
      (IH R).comp ((IH R).comp (gMat (addScale R a₂)) (gMat (addScale R a₁)))
          ((IH R).comp (cMat (addScale R (b₂ : R))) (cMat (addScale R (b₁ : R))))
        = (IH R).comp (gMat (addScale R a₂))
            ((IH R).comp ((IH R).comp (gMat (addScale R a₁)) (cMat (addScale R (b₂ : R))))
              (cMat (addScale R (b₁ : R)))) := by simp only [(IH R).assoc]
      _ = (IH R).comp (gMat (addScale R a₂))
            ((IH R).comp ((IH R).comp (cMat (addScale R (b₂ : R))) (gMat (addScale R a₁)))
              (cMat (addScale R (b₁ : R)))) := by rw [gScale_cScale_comm a₁ (b₂ : R) hb₂]
      _ = (IH R).comp ((IH R).comp (gMat (addScale R a₂)) (cMat (addScale R (b₂ : R))))
            ((IH R).comp (gMat (addScale R a₁)) (cMat (addScale R (b₁ : R)))) := by
          simp only [(IH R).assoc]
  scale_μ q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hμa := ((MatAddPROP.ringBialg R).map (g R)).scale_μ a
    change (IH R).comp ((IH R).tensor (gMat (addScale R a)) (gMat (addScale R a)))
        (gMat (addMul R)) = (IH R).comp (gMat (addMul R)) (gMat (addScale R a)) at hμa
    change (IH R).comp ((IH R).tensor (scaleFrac R (Localization.mk a b))
        (scaleFrac R (Localization.mk a b))) (gMat (addMul R)) =
      (IH R).comp (gMat (addMul R)) (scaleFrac R (Localization.mk a b))
    rw [scaleFrac_mk, ← (IH R).tensor_comp, (IH R).assoc, cScale_μ (b : R) hb,
      ← (IH R).assoc, hμa, (IH R).assoc]
  scale_η q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hηa := ((MatAddPROP.ringBialg R).map (g R)).scale_η a
    change (IH R).comp (gMat (addUnit R)) (gMat (addScale R a)) = gMat (addUnit R) at hηa
    change (IH R).comp (gMat (addUnit R)) (scaleFrac R (Localization.mk a b)) = gMat (addUnit R)
    rw [scaleFrac_mk, ← (IH R).assoc, hηa, cScale_η (b : R) hb]
  scale_δ q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hδa := ((MatAddPROP.ringBialg R).map (g R)).scale_δ a
    change (IH R).comp (gMat (addScale R a)) (gMat (addComul R)) =
      (IH R).comp (gMat (addComul R)) ((IH R).tensor (gMat (addScale R a)) (gMat (addScale R a)))
      at hδa
    change (IH R).comp (scaleFrac R (Localization.mk a b)) (gMat (addComul R)) =
      (IH R).comp (gMat (addComul R))
        ((IH R).tensor (scaleFrac R (Localization.mk a b)) (scaleFrac R (Localization.mk a b)))
    rw [scaleFrac_mk, (IH R).assoc, cScale_δ (b : R) hb, ← (IH R).assoc, hδa, (IH R).assoc,
      (IH R).tensor_comp]
  scale_ε q := by
    refine Localization.induction_on q fun ⟨a, b⟩ => ?_
    have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
    have hεa := ((MatAddPROP.ringBialg R).map (g R)).scale_ε a
    change (IH R).comp (gMat (addScale R a)) (gMat (addCounit R)) = gMat (addCounit R) at hεa
    change (IH R).comp (scaleFrac R (Localization.mk a b)) (gMat (addCounit R)) = gMat (addCounit R)
    rw [scaleFrac_mk, (IH R).assoc, cScale_ε (b : R) hb, hεa]

/-- Canonical PROP functor `MatAddPROP (FractionRing R) ⟶ (IH R).toPROP` obtained via
`MatAddPROP.elim` from `IH.fracRingBialg R`. -/
noncomputable def gFrac : PROPFunctor (MatAddPROP (FractionRing R)) (IH R).toPROP :=
  MatAddPROP.elim (fracRingBialg R)

@[simp]
theorem gFrac_addMul : (gFrac R).map (addMul (FractionRing R)) = gMat (addMul R) :=
  MatAddPROP.elim_μ (fracRingBialg R)

@[simp]
theorem gFrac_addUnit : (gFrac R).map (addUnit (FractionRing R)) = gMat (addUnit R) :=
  MatAddPROP.elim_η (fracRingBialg R)

@[simp]
theorem gFrac_addComul : (gFrac R).map (addComul (FractionRing R)) = gMat (addComul R) :=
  MatAddPROP.elim_δ (fracRingBialg R)

@[simp]
theorem gFrac_addCounit : (gFrac R).map (addCounit (FractionRing R)) = gMat (addCounit R) :=
  MatAddPROP.elim_ε (fracRingBialg R)

@[simp]
theorem gFrac_addScale (q : FractionRing R) :
    (gFrac R).map (addScale (FractionRing R) q) = scaleFrac R q :=
  MatAddPROP.elim_scale (fracRingBialg R) q

/-- Canonical dagger PROP functor `IHRel (FractionRing R) ⟶ IH R` lifting `gFrac R`. -/
noncomputable def ofIHRelFrac : DaggerPROPFunctor (IHRel (FractionRing R)) (IH R) :=
  IHRel.lift (gFrac R)
    (fun q hq => by
      rw [gFrac_addScale]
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
        (IH R).comp ((IH R).comp (gMat (addScale R a)) (cMat (addScale R (b : R))))
            ((IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R a)))
          = (IH R).comp (gMat (addScale R a))
              ((IH R).comp ((IH R).comp (cMat (addScale R (b : R))) (gMat (addScale R (b : R))))
                (cMat (addScale R a))) := by simp only [(IH R).assoc]
        _ = (IH R).id 1 := by rw [b1 (b : R) hb, (IH R).id_comp, w1 a ha])
    (by
      rw [gFrac_addUnit, dagger_gMat]
      exact w2 (R := R))
    (by
      rw [gFrac_addMul, dagger_gMat]
      exact w3 (R := R))
    (by
      rw [gFrac_addComul, dagger_gMat]
      exact w4 (R := R))
    (by
      have hm1 : (-1 : FractionRing R) = algebraMap R (FractionRing R) (-1) := by simp
      rw [gFrac_addUnit, gFrac_addMul, gFrac_addCounit, gFrac_addComul, gFrac_addScale,
        hm1, scaleFrac_algebraMap, dagger_gMat, dagger_gMat]
      exact w5 (R := R))
    (fun q => by
      rw [gFrac_addComul, gFrac_addScale]
      refine Localization.induction_on q fun ⟨a, b⟩ => ?_
      have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hδb := ((MatAddPROP.ringBialg R).map (g R)).scale_δ (b : R)
      change (IH R).comp (gMat (addScale R (b : R))) (gMat (addComul R)) =
        (IH R).comp (gMat (addComul R))
          ((IH R).tensor (gMat (addScale R (b : R))) (gMat (addScale R (b : R)))) at hδb
      have hslide_b : (IH R).comp (gMat (addComul R))
            ((IH R).tensor (gMat (addScale R (b : R))) ((IH R).id 1)) =
          (IH R).comp (gMat (addScale R (b : R)))
            ((IH R).comp (gMat (addComul R))
              ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R))))) := by
        calc
          (IH R).comp (gMat (addComul R))
              ((IH R).tensor (gMat (addScale R (b : R))) ((IH R).id 1))
            = (IH R).comp (gMat (addComul R))
                ((IH R).tensor ((IH R).comp (gMat (addScale R (b : R))) ((IH R).id 1))
                  ((IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R (b : R))))) := by
              rw [(IH R).comp_id, w1 (b : R) hb]
          _ = (IH R).comp
                ((IH R).comp (gMat (addComul R))
                  ((IH R).tensor (gMat (addScale R (b : R))) (gMat (addScale R (b : R)))))
                ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R)))) := by
              rw [← (IH R).tensor_comp, (IH R).assoc]
          _ = (IH R).comp (gMat (addScale R (b : R)))
                ((IH R).comp (gMat (addComul R))
                  ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R))))) := by
              rw [← hδb, (IH R).assoc]
      rw [dagger_scaleFrac_mk, scaleFrac_mk]
      calc
        (IH R).comp (gMat (addComul R))
            ((IH R).tensor ((IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R a)))
              ((IH R).id 1))
          = (IH R).comp
              ((IH R).comp (gMat (addComul R))
                ((IH R).tensor (gMat (addScale R (b : R))) ((IH R).id 1)))
              ((IH R).tensor (cMat (addScale R a)) ((IH R).id 1)) := by
            have hid : (IH R).id 1 = (IH R).comp ((IH R).id 1) ((IH R).id 1) :=
              ((IH R).id_comp _).symm
            conv_lhs => rw [hid]
            rw [← (IH R).tensor_comp, (IH R).assoc]
        _ = (IH R).comp (gMat (addScale R (b : R)))
              ((IH R).comp (gMat (addComul R))
                ((IH R).comp ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R))))
                  ((IH R).tensor (cMat (addScale R a)) ((IH R).id 1)))) := by
            rw [hslide_b]; simp only [(IH R).assoc]
        _ = (IH R).comp (gMat (addScale R (b : R)))
              ((IH R).comp
                ((IH R).comp (gMat (addComul R))
                  ((IH R).tensor (cMat (addScale R a)) ((IH R).id 1)))
                ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R))))) := by
            have hswap :
                (IH R).comp ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R))))
                  ((IH R).tensor (cMat (addScale R a)) ((IH R).id 1)) =
                (IH R).comp ((IH R).tensor (cMat (addScale R a)) ((IH R).id 1))
                  ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R)))) := by
              rw [(IH R).tensor_comp, (IH R).tensor_comp, (IH R).id_comp, (IH R).comp_id,
                (IH R).comp_id, (IH R).id_comp]
            rw [hswap]; simp only [(IH R).assoc]
        _ = (IH R).comp ((IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R a)))
              ((IH R).comp (gMat (addComul R))
                ((IH R).comp ((IH R).tensor ((IH R).id 1) (gMat (addScale R a)))
                  ((IH R).tensor ((IH R).id 1) (cMat (addScale R (b : R)))))) := by
            rw [w7 a]; simp only [(IH R).assoc]
        _ = (IH R).comp ((IH R).comp (gMat (addScale R (b : R))) (cMat (addScale R a)))
              ((IH R).comp (gMat (addComul R))
                ((IH R).tensor ((IH R).id 1)
                  ((IH R).comp (gMat (addScale R a)) (cMat (addScale R (b : R)))))) := by
            rw [(IH R).tensor_comp, (IH R).id_comp])
    (by
      rw [gFrac_addCounit, dagger_gMat]
      exact bone_eq_id (R := R))

@[simp]
theorem ofIHRelFrac_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) (FractionRing R)) :
    (ofIHRelFrac R).map (IHRel.gMat A) = (gFrac R).map A :=
  rfl

@[simp]
theorem ofIHRelFrac_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) (FractionRing R)) :
    (ofIHRelFrac R).map (IHRel.cMat A) = (IH R).dagger ((gFrac R).map A) :=
  rfl

/-- Canonical forward dagger PROP functor `IH R ⟶ IHRel (FractionRing R)` sending each `R`-matrix
graph `gMat A` to the `FractionRing R`-matrix graph `IHRel.gMat (A.map (algebraMap R _))`. -/
noncomputable def toIHRelFrac : DaggerPROPFunctor (IH R) (IHRel (FractionRing R)) :=
  let φ := algebraMap R (FractionRing R)
  let F : PROPFunctor (MatAddPROP R) (IHRel (FractionRing R)).toPROP :=
    (matAddMap φ).comp (IHRel.g (FractionRing R))
  IH.lift F
    (fun l hl => by
      have hl' : φ l ≠ 0 := by
        intro h0
        apply hl
        exact IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero φ).symm)
      change (IHRel (FractionRing R)).comp
          (IHRel.gMat ((addScale R l).map φ))
          (IHRel.cMat ((addScale R l).map φ)) = _
      rw [matAddMap_addScale]
      exact IHRel.w1 (φ l) hl')
    (by
      change (IHRel (FractionRing R)).comp
          (IHRel.gMat ((addUnit R).map φ))
          (IHRel.cMat ((addUnit R).map φ)) = _
      rw [matAddMap_addUnit]
      exact IHRel.w2 (R := FractionRing R))
    (by
      change (IHRel (FractionRing R)).comp
          (IHRel.gMat ((addMul R).map φ))
          (IHRel.cMat ((addMul R).map φ)) =
        (IHRel (FractionRing R)).comp (m := 2) (n := 3) (k := 2)
          ((IHRel (FractionRing R)).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (IHRel.cMat ((addMul R).map φ)) ((IHRel (FractionRing R)).id 1))
          ((IHRel (FractionRing R)).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHRel (FractionRing R)).id 1) (IHRel.gMat ((addMul R).map φ)))
      rw [matAddMap_addMul]
      exact IHRel.w3 (R := FractionRing R))
    (by
      change (IHRel (FractionRing R)).comp (m := 2) (n := 3) (k := 2)
          ((IHRel (FractionRing R)).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (IHRel.gMat ((addComul R).map φ)) ((IHRel (FractionRing R)).id 1))
          ((IHRel (FractionRing R)).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHRel (FractionRing R)).id 1) (IHRel.cMat ((addComul R).map φ))) =
        (IHRel (FractionRing R)).comp
          (IHRel.cMat ((addComul R).map φ))
          (IHRel.gMat ((addComul R).map φ))
      rw [matAddMap_addComul]
      exact IHRel.w4 (R := FractionRing R))
    (by
      change (IHRel (FractionRing R)).comp
          (IHRel.gMat ((addUnit R).map φ))
          (IHRel.cMat ((addMul R).map φ)) =
        (IHRel (FractionRing R)).comp
          (IHRel.cMat ((addCounit R).map φ))
          ((IHRel (FractionRing R)).comp
            (IHRel.gMat ((addComul R).map φ))
            ((IHRel (FractionRing R)).tensor ((IHRel (FractionRing R)).id 1)
              (IHRel.gMat ((addScale R (-1)).map φ))))
      rw [matAddMap_addUnit, matAddMap_addMul, matAddMap_addCounit, matAddMap_addComul,
        matAddMap_addScale, map_neg, map_one]
      exact IHRel.w5 (R := FractionRing R))
    (fun k => by
      change (IHRel (FractionRing R)).comp
          (IHRel.gMat ((addComul R).map φ))
          ((IHRel (FractionRing R)).tensor
            (IHRel.cMat ((addScale R k).map φ)) ((IHRel (FractionRing R)).id 1)) =
        (IHRel (FractionRing R)).comp
          (IHRel.cMat ((addScale R k).map φ))
          ((IHRel (FractionRing R)).comp
            (IHRel.gMat ((addComul R).map φ))
            ((IHRel (FractionRing R)).tensor ((IHRel (FractionRing R)).id 1)
              (IHRel.gMat ((addScale R k).map φ))))
      rw [matAddMap_addComul, matAddMap_addScale]
      exact IHRel.w7 (φ k))
    (by
      change (IHRel (FractionRing R)).comp
          (IHRel.cMat ((addCounit R).map φ))
          (IHRel.gMat ((addCounit R).map φ)) = _
      rw [matAddMap_addCounit]
      exact IHRel.bone_eq_id (R := FractionRing R))
    (fun l hl => by
      have hl' : φ l ≠ 0 := by
        intro h0
        apply hl
        exact IsFractionRing.injective R (FractionRing R) (h0.trans (map_zero φ).symm)
      change (IHRel (FractionRing R)).comp
          (IHRel.cMat ((addScale R l).map φ))
          (IHRel.gMat ((addScale R l).map φ)) = _
      rw [matAddMap_addScale]
      exact IHRel.b1_of_field (φ l) hl')

@[simp]
theorem toIHRelFrac_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toIHRelFrac R).map (gMat A) = IHRel.gMat (A.map (algebraMap R (FractionRing R))) :=
  rfl

@[simp]
theorem toIHRelFrac_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toIHRelFrac R).map (cMat A) = IHRel.cMat (A.map (algebraMap R (FractionRing R))) :=
  rfl

/-- Left inverse: `ofIHRelFrac ∘ toIHRelFrac = id` on `IH R`. -/
@[simp]
theorem ofIHRelFrac_comp_toIHRelFrac {m n : ℕ} (f : (IH R).Hom m n) :
    (ofIHRelFrac R).map ((toIHRelFrac R).map f) = f := by
  have hEq : (toIHRelFrac R).comp (ofIHRelFrac R) = DaggerPROPFunctor.id (IH R) := by
    have hg : (g R).comp ((toIHRelFrac R).comp (ofIHRelFrac R)).toPROPFunctor = g R := by
      have h1 := MatAddPROP.elim_unique_eq ((MatAddPROP.ringBialg R).map (g R))
        ((g R).comp ((toIHRelFrac R).comp (ofIHRelFrac R)).toPROPFunctor)
        (by
          change (ofIHRelFrac R).map ((toIHRelFrac R).map (gMat (addMul R))) = gMat (addMul R)
          rw [toIHRelFrac_g, matAddMap_addMul, ofIHRelFrac_g, gFrac_addMul])
        (by
          change (ofIHRelFrac R).map ((toIHRelFrac R).map (gMat (addUnit R))) = gMat (addUnit R)
          rw [toIHRelFrac_g, matAddMap_addUnit, ofIHRelFrac_g, gFrac_addUnit])
        (by
          change (ofIHRelFrac R).map ((toIHRelFrac R).map (gMat (addComul R))) = gMat (addComul R)
          rw [toIHRelFrac_g, matAddMap_addComul, ofIHRelFrac_g, gFrac_addComul])
        (by
          change (ofIHRelFrac R).map ((toIHRelFrac R).map (gMat (addCounit R))) =
            gMat (addCounit R)
          rw [toIHRelFrac_g, matAddMap_addCounit, ofIHRelFrac_g, gFrac_addCounit])
        (fun r => by
          change (ofIHRelFrac R).map ((toIHRelFrac R).map (gMat (addScale R r))) =
            gMat (addScale R r)
          rw [toIHRelFrac_g, matAddMap_addScale, ofIHRelFrac_g, gFrac_addScale,
            scaleFrac_algebraMap])
      have h2 := MatAddPROP.elim_unique_eq ((MatAddPROP.ringBialg R).map (g R)) (g R)
        rfl rfl rfl rfl (fun _ => rfl)
      exact h1.trans h2.symm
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
      have h1 := MatAddPROP.elim_unique_eq ((MatAddPROP.ringBialg K).map (IHRel.g K))
        ((IHRel.g K).comp ((ofIHRelFrac R).comp (toIHRelFrac R)).toPROPFunctor)
        (by
          change (toIHRelFrac R).map ((ofIHRelFrac R).map (IHRel.gMat (addMul K))) =
            IHRel.gMat (addMul K)
          rw [ofIHRelFrac_g, gFrac_addMul, toIHRelFrac_g, matAddMap_addMul])
        (by
          change (toIHRelFrac R).map ((ofIHRelFrac R).map (IHRel.gMat (addUnit K))) =
            IHRel.gMat (addUnit K)
          rw [ofIHRelFrac_g, gFrac_addUnit, toIHRelFrac_g, matAddMap_addUnit])
        (by
          change (toIHRelFrac R).map ((ofIHRelFrac R).map (IHRel.gMat (addComul K))) =
            IHRel.gMat (addComul K)
          rw [ofIHRelFrac_g, gFrac_addComul, toIHRelFrac_g, matAddMap_addComul])
        (by
          change (toIHRelFrac R).map ((ofIHRelFrac R).map (IHRel.gMat (addCounit K))) =
            IHRel.gMat (addCounit K)
          rw [ofIHRelFrac_g, gFrac_addCounit, toIHRelFrac_g, matAddMap_addCounit])
        (fun q => by
          change (toIHRelFrac R).map ((ofIHRelFrac R).map (IHRel.gMat (addScale K q))) =
            IHRel.gMat (addScale K q)
          rw [ofIHRelFrac_g, gFrac_addScale]
          refine Localization.induction_on q fun ⟨a, b⟩ => ?_
          have hb : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
          have hbK : algebraMap R K (b : R) ≠ 0 := by
            intro h0
            exact hb (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
          rw [scaleFrac_mk, (toIHRelFrac R).map_comp, toIHRelFrac_g, toIHRelFrac_c,
            matAddMap_addScale, matAddMap_addScale,
            IHRel.cMat_addScale_eq_gMat_inv _ hbK, ← IHRel.gMat_mul]
          have hmul : addScale K (algebraMap R K (b : R))⁻¹ * addScale K (algebraMap R K a) =
              addScale K (Localization.mk a b) := by
            ext i j; fin_cases i; fin_cases j
            simp only [Matrix.mul_apply, Fin.sum_univ_one, addScale_apply]
            change (algebraMap R (FractionRing R) (b : R))⁻¹ * algebraMap R (FractionRing R) a =
              Localization.mk a b
            rw [FractionRing.mk_eq_div, div_eq_inv_mul]
          rw [hmul])
      have h2 := MatAddPROP.elim_unique_eq ((MatAddPROP.ringBialg K).map (IHRel.g K))
        (IHRel.g K) rfl rfl rfl rfl (fun _ => rfl)
      exact h1.trans h2.symm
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

/-- Strict PROP isomorphism `IH R ≅ IHRel (FractionRing R)` over any integral domain `R`. -/
noncomputable def equivIHRelFrac : PROPEquiv (IH R).toPROP (IHRel (FractionRing R)).toPROP where
  toFun := (toIHRelFrac R).toPROPFunctor
  invFun := (ofIHRelFrac R).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => ofIHRelFrac_comp_toIHRelFrac R f
  right_inv := PROPFunctor.ext fun f => toIHRelFrac_comp_ofIHRelFrac R f

/-! #### BSZ Theorem 6.1: Completeness of `IH R` for `LinRelDaggerPROP (FractionRing R)` -/

/-- **BSZ Theorem 6.1 semantic functor `IH.toLinRelFrac R`**: interprets `IH R` into
`LinRelDaggerPROP (FractionRing R)` (`SV_k`), sending each `R`-matrix graph `gMat A` to the
graph of `A.map (algebraMap R (FractionRing R))` and `cMat A` to its cograph. -/
noncomputable def toLinRelFrac :
    DaggerPROPFunctor (IH R) (LinRelDaggerPROP (FractionRing R)) :=
  (toIHRelFrac R).comp (IHRel.toLinRel (FractionRing R))

@[simp]
theorem toLinRelFrac_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toLinRelFrac R).map (gMat A) =
      (graphFunctor (FractionRing R)).map (A.map (algebraMap R (FractionRing R))) := by
  change (IHRel.toLinRel (FractionRing R)).map ((toIHRelFrac R).map (gMat A)) = _
  rw [toIHRelFrac_g, IHRel.toLinRel_g]

@[simp]
theorem toLinRelFrac_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toLinRelFrac R).map (cMat A) =
      cographRel (A.map (algebraMap R (FractionRing R))) := by
  change (IHRel.toLinRel (FractionRing R)).map ((toIHRelFrac R).map (cMat A)) = _
  rw [toIHRelFrac_c, IHRel.toLinRel_c]

/-- Canonical dagger PROP inverse `LinRelDaggerPROP (FractionRing R) ⟶ IH R` to
`IH.toLinRelFrac R`. -/
noncomputable def fromLinRelFrac :
    DaggerPROPFunctor (LinRelDaggerPROP (FractionRing R)) (IH R) :=
  (IHRel.fromLinRel (FractionRing R)).comp (ofIHRelFrac R)

@[simp]
theorem fromLinRelFrac_comp_toLinRelFrac {m n : ℕ} (f : (IH R).Hom m n) :
    (fromLinRelFrac R).map ((toLinRelFrac R).map f) = f := by
  change (ofIHRelFrac R).map
      ((IHRel.fromLinRel (FractionRing R)).map
        ((IHRel.toLinRel (FractionRing R)).map ((toIHRelFrac R).map f))) = f
  rw [IHRel.fromLinRel_comp_toLinRel, ofIHRelFrac_comp_toIHRelFrac]

@[simp]
theorem toLinRelFrac_comp_fromLinRelFrac {m n : ℕ}
    (S : (LinRelDaggerPROP (FractionRing R)).Hom m n) :
    (toLinRelFrac R).map ((fromLinRelFrac R).map S) = S := by
  change (IHRel.toLinRel (FractionRing R)).map
      ((toIHRelFrac R).map
        ((ofIHRelFrac R).map ((IHRel.fromLinRel (FractionRing R)).map S))) = S
  rw [toIHRelFrac_comp_ofIHRelFrac, IHRel.toLinRel_comp_fromLinRel]

/-- **BSZ Theorem 6.1 (Strict PROP Isomorphism)**: `IH R ≅ LinRelPROP (FractionRing R)` (`SV_k`)
over any integral domain (in particular, any PID) `R`. -/
noncomputable def equivLinRelFrac :
    PROPEquiv (IH R).toPROP (LinRelPROP (FractionRing R)) where
  toFun := (toLinRelFrac R).toPROPFunctor
  invFun := (fromLinRelFrac R).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => fromLinRelFrac_comp_toLinRelFrac R f
  right_inv := PROPFunctor.ext fun S => toLinRelFrac_comp_fromLinRelFrac R S

/-- **Completeness of $\mathbf{IH}_R$ for `LinRelPROP (FractionRing R)` (BSZ Theorem 6.1)**:
semantically equal diagrams over `FractionRing R` are provably equal in `IH R`. -/
theorem toLinRelFrac_isComplete : (toLinRelFrac R).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (equivLinRelFrac R).toFun_isFaithful

/-- **Fullness (Universality) of $\mathbf{IH}_R$ for `LinRelPROP (FractionRing R)`**:
every linear relation over `FractionRing R` is denoted by a diagram in `IH R`. -/
theorem toLinRelFrac_isFull : (toLinRelFrac R).toPROPFunctor.IsFull :=
  (equivLinRelFrac R).toFun_isFull

/-- Hom-set bijection between `IH R` and `LinRelDaggerPROP (FractionRing R)` (BSZ Theorem 6.1). -/
theorem toLinRelFrac_bijective {m n : ℕ} :
    Function.Bijective ((toLinRelFrac R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toLinRelFrac_isComplete R _ _ h, fun S => toLinRelFrac_isFull R S⟩

/-! #### Non-Strict Finite-Dimensional Transfer over `FractionRing R` -/

/-- Strict dagger equivalence
`(IH R).toPROP.Obj ≌ (LinRelDaggerPROP (FractionRing R)).toPROP.Obj`. -/
noncomputable def daggerEquivLinRelFrac :
    DaggerEquivalence (IH R).toPROP.Obj (LinRelDaggerPROP (FractionRing R)).toPROP.Obj :=
  daggerEquivOfInverse (toLinRelFrac R) (fromLinRelFrac R)
    (fun f => fromLinRelFrac_comp_toLinRelFrac R f)
    (fun S => toLinRelFrac_comp_fromLinRelFrac R S)

/-- Semantic interpretation functor
`(IH R).toPROP.Obj ⥤ LinRelFGFree.{u} (FractionRing R)` into the non-strict category of
finite-dimensional linear relations over `FractionRing R`. -/
noncomputable def toLinRelFGFreeFrac :
    (IH R).toPROP.Obj ⥤ LinRelFGFree.{u} (FractionRing R) :=
  (toLinRelFrac R).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree (FractionRing R)

/-- **Non-strict Dagger Equivalence (BSZ Theorem 6.1)**:
`(IH R).toPROP.Obj ≌ LinRelFGFree.{u} (FractionRing R)` as dagger categories. -/
noncomputable def daggerEquivLinRelFGFreeFrac :
    DaggerEquivalence (IH R).toPROP.Obj (LinRelFGFree.{u} (FractionRing R)) :=
  daggerEquivTrans (daggerEquivLinRelFrac R) (linRelPROPDaggerEquivFGFree (FractionRing R))

/-- `IH.toLinRelFGFreeFrac R` is an equivalence of categories. -/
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

/-- **Non-strict Completeness Corollary (BSZ Theorem 6.1)**: two diagrams in `IH R` are provably
equal iff their interpretations in `LinRelFGFree.{u} (FractionRing R)` are equal. -/
theorem toLinRelFGFreeFrac_map_eq_iff {X Y : (IH R).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinRelFGFreeFrac R).map f = (toLinRelFGFreeFrac R).map g ↔ f = g :=
  ⟨fun h => (toLinRelFGFreeFrac R).map_injective h,
   fun h => congrArg (toLinRelFGFreeFrac R).map h⟩

end FractionRingBialg

end IH

/-! ### 3. Field Specialization (`[Field K]`) -/

section FieldSpecialization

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

/-- **Field Specialization Isomorphism**: over any field `K`, `IHRel K ≅ IH K`. -/
def IHRel.equivIH_of_field : PROPEquiv (IHRel K).toPROP (IH K).toPROP where
  toFun := (IH.proj K).toPROPFunctor
  invFun := (IH.toIHRel_of_field K).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => IH.toIHRel_of_field_proj K f
  right_inv := PROPFunctor.ext fun f => IH.proj_comp_toIHRel_of_field K f

/-- Over a field `K`, direct semantic interpretation `IH K ⟶ LinRelDaggerPROP K` (without passing
through `FractionRing K`). -/
noncomputable def IH.toLinRel_of_field : DaggerPROPFunctor (IH K) (LinRelDaggerPROP K) :=
  (IH.toIHRel_of_field K).comp (IHRel.toLinRel K)

@[simp]
theorem IH.toLinRel_of_field_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    (IH.toLinRel_of_field K).map (IH.gMat A) = (graphFunctor K).map A :=
  IHRel.toLinRel_g K A

@[simp]
theorem IH.toLinRel_of_field_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) K) :
    (IH.toLinRel_of_field K).map (IH.cMat A) = cographRel A :=
  IHRel.toLinRel_c K A

/-- Direct dagger PROP inverse `LinRelDaggerPROP K ⟶ IH K` over a field `K`. -/
noncomputable def IH.fromLinRel_of_field : DaggerPROPFunctor (LinRelDaggerPROP K) (IH K) :=
  (IHRel.fromLinRel K).comp (IH.proj K)

@[simp]
theorem IH.fromLinRel_of_field_comp_toLinRel {m n : ℕ} (f : (IH K).Hom m n) :
    (IH.fromLinRel_of_field K).map ((IH.toLinRel_of_field K).map f) = f := by
  change (IH.proj K).map
      ((IHRel.fromLinRel K).map ((IHRel.toLinRel K).map ((IH.toIHRel_of_field K).map f))) = f
  rw [IHRel.fromLinRel_comp_toLinRel, IH.proj_comp_toIHRel_of_field]

@[simp]
theorem IH.toLinRel_of_field_comp_fromLinRel {m n : ℕ} (S : (LinRelDaggerPROP K).Hom m n) :
    (IH.toLinRel_of_field K).map ((IH.fromLinRel_of_field K).map S) = S := by
  change (IHRel.toLinRel K).map
      ((IH.toIHRel_of_field K).map ((IH.proj K).map ((IHRel.fromLinRel K).map S))) = S
  rw [IH.toIHRel_of_field_proj, IHRel.toLinRel_comp_fromLinRel]

/-- **Field Completeness Isomorphism**: over any field `K`, `IH K ≅ LinRelPROP K`. -/
noncomputable def IH.equivLinRel_of_field : PROPEquiv (IH K).toPROP (LinRelPROP K) where
  toFun := (IH.toLinRel_of_field K).toPROPFunctor
  invFun := (IH.fromLinRel_of_field K).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => IH.fromLinRel_of_field_comp_toLinRel K f
  right_inv := PROPFunctor.ext fun S => IH.toLinRel_of_field_comp_fromLinRel K S

/-- **Completeness of `IH K` for `LinRelPROP K`** over any field `K`. -/
theorem IH.toLinRel_of_field_isComplete : (IH.toLinRel_of_field K).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (IH.equivLinRel_of_field K).toFun_isFaithful

/-- **Fullness of `IH K` for `LinRelPROP K`** over any field `K`. -/
theorem IH.toLinRel_of_field_isFull : (IH.toLinRel_of_field K).toPROPFunctor.IsFull :=
  (IH.equivLinRel_of_field K).toFun_isFull

/-- Hom-set bijection between `IH K` and `LinRelDaggerPROP K` over any field `K`. -/
theorem IH.toLinRel_of_field_bijective {m n : ℕ} :
    Function.Bijective ((IH.toLinRel_of_field K).map (m := m) (n := n)) :=
  ⟨fun _ _ h => IH.toLinRel_of_field_isComplete K _ _ h,
   fun S => IH.toLinRel_of_field_isFull K S⟩

/-- Strict dagger equivalence `(IH K).toPROP.Obj ≌ (LinRelDaggerPROP K).toPROP.Obj` over any
field `K`. -/
noncomputable def IH.daggerEquivLinRel_of_field :
    DaggerEquivalence (IH K).toPROP.Obj (LinRelDaggerPROP K).toPROP.Obj :=
  daggerEquivOfInverse (IH.toLinRel_of_field K) (IH.fromLinRel_of_field K)
    (fun f => IH.fromLinRel_of_field_comp_toLinRel K f)
    (fun S => IH.toLinRel_of_field_comp_fromLinRel K S)

/-- Non-strict semantic functor `(IH K).toPROP.Obj ⥤ LinRelFGFree.{u} K` over any field `K`. -/
noncomputable def IH.toLinRelFGFree_of_field : (IH K).toPROP.Obj ⥤ LinRelFGFree.{u} K :=
  (IH.toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K

/-- **Non-strict Field Dagger Equivalence**: `(IH K).toPROP.Obj ≌ LinRelFGFree.{u} K` over any
field `K`. -/
noncomputable def IH.daggerEquivLinRelFGFree_of_field :
    DaggerEquivalence (IH K).toPROP.Obj (LinRelFGFree.{u} K) :=
  daggerEquivTrans (IH.daggerEquivLinRel_of_field K) (linRelPROPDaggerEquivFGFree K)

noncomputable instance IH.toLinRelFGFree_of_field_isEquivalence :
    (IH.toLinRelFGFree_of_field K).IsEquivalence :=
  (IH.daggerEquivLinRelFGFree_of_field K).toEquivalence.isEquivalence_functor

noncomputable instance : (IH.toLinRelFGFree_of_field K).Full :=
  inferInstance

noncomputable instance : (IH.toLinRelFGFree_of_field K).Faithful :=
  inferInstance

instance : IsDaggerFunctor (IH.toLinRelFGFree_of_field K) :=
  IsDaggerFunctor.comp (IH.toLinRel_of_field K).toPROPFunctor.toFunctor
    (linRelDaggerPROPToFGFree K)

noncomputable instance : (IH.toLinRelFGFree_of_field K).Monoidal := by
  letI : (linRelDaggerPROPToFGFree K).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree K).Monoidal)
  exact inferInstanceAs
    (((IH.toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K).Monoidal)

noncomputable instance : (IH.toLinRelFGFree_of_field K).Braided := by
  letI : (linRelDaggerPROPToFGFree K).Monoidal :=
    inferInstanceAs ((linRelPROPToFGFree K).Monoidal)
  letI : (linRelDaggerPROPToFGFree K).Braided :=
    inferInstanceAs ((linRelPROPToFGFree K).Braided)
  exact inferInstanceAs
    (((IH.toLinRel_of_field K).toPROPFunctor.toFunctor ⋙ linRelDaggerPROPToFGFree K).Braided)

/-- **Non-strict Field Completeness Corollary**: two diagrams in `IH K` are provably equal iff
their interpretations in `LinRelFGFree.{u} K` are equal. -/
theorem IH.toLinRelFGFree_of_field_map_eq_iff {X Y : (IH K).toPROP.Obj} (f g : X ⟶ Y) :
    (IH.toLinRelFGFree_of_field K).map f = (IH.toLinRelFGFree_of_field K).map g ↔ f = g :=
  ⟨fun h => (IH.toLinRelFGFree_of_field K).map_injective h,
   fun h => congrArg (IH.toLinRelFGFree_of_field K).map h⟩

end FieldSpecialization

end InteractingHopf

end CoherenceTheorems
