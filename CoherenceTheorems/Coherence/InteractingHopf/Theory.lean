/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.RingTheory.Localization.FractionRing
public import CoherenceTheorems.Algebra.Hopf
public import CoherenceTheorems.Algebra.SelfDualPROP
public import CoherenceTheorems.Basic.PROPCombinators
public import CoherenceTheorems.Coherence.MatAddCoherence

/-!
# Interacting Hopf Algebras: The Syntactic Theory $\mathbf{IH}_R^{\mathrm{Sp}}$

This file constructs the syntactic dagger PROP `IHSp R` of spans of `R`-matrices (Bonchi–
Sobociński–Zanasi, *Interacting Hopf Algebras*, JPAA 2017, Section 5) over a commutative ring
`R`, and establishes all core syntactic theorems of BSZ Section 5 over an arbitrary PID `R`
(with no Euclidean domain assumption):

* **Pre-theory `IHPre R`**: `CoprodPROP (MatAddPROP R) (MatAddPROP R).op` equipped with the
  canonical dagger involution swapping `inl A ↔ inr A`, with universal property `IHPre.elim`.
* **Syntactic theory `IHSp R`**: `DaggerQuotPROP (IHPre R) (IHSpRel R)` quotienting by the
  six equations `(W1)–(W5), (W7)` (closure under dagger automatically supplies `(W5)†` and
  `(W8) = (W7)†`), with graph embedding `IHSp.g`, cograph embedding `IHSp.c`, dagger universal
  property `IHSp.lift`, and non-dagger universal property `IHSp.liftPROP`.
* **Self-dual dagger compact closed structure (`toSelfDualPROP`, `toSelfDualDaggerPROP`)** and
  **BSZ Prop. 5.4 (`c_eq_transpose_g`, `dagger_eq_transpose`)**: compact-closed transposition
  coincides with the dagger on all morphisms of `IHSp R`.
* **Derived laws**: elementary shear cancellation `(D9)` (`shear_cancel`, `transvection_cancel`),
  black special `(D11)` (`black_special`), and `zero_copy_absorb`.
* **Arbitrary-domain determinant cancellation (`det_ne_zero_cancel`)**: for any integral domain
  `R` and any `M : Matrix (Fin n) (Fin n) R` with `M.det ≠ 0`, `g M ≫ c M = id n`.
* **BSZ Lemmas 5.8–5.9 (`isUnit_cograph_eq_inv`, `span_iso_eq`)**: cographs of invertible
  matrices equal graphs of their inverses, and isomorphic spans are equal.
* **BSZ Lemma 5.14 generalized (`injective_counit`)**: over any integral domain `R`, for any
  injective `B : Matrix (Fin m) (Fin s) R`, `g B ≫ c (addUnitN R m) = c (addUnitN R s)`.
* **BSZ Proposition 5.7 (`pullback_eq`)**: over any PID `R`, any pullback square `A * C = B * D`
  in `MatAddPROP R` satisfies `g A ≫ c B = c C ≫ g D` in `IHSp R`.
-/

@[expose] public section

universe u v

open CategoryTheory MonoidalCategory BraidedCategory Matrix
open CoherenceTheorems.MatAddCoherence

namespace CoherenceTheorems.InteractingHopf

/-! ### 1. The Pre-Theory `IHPre R` -/

/-- Underlying PROP of the pre-theory: coproduct of `MatAddPROP R` and `(MatAddPROP R).op`. -/
abbrev IHPreBase (R : Type u) [CommRing R] : PROP.{u} :=
  CoprodPROP (MatAddPROP R) (MatAddPROP R).op

namespace IHPre

/-- Embedding `MatAddPROP R ⟶ (IHPreBase R).op` sending `A` to `inr A`. -/
def toInrOp (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHPreBase R).op where
  map A := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map A
  map_id n := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_id n
  map_comp A B := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_comp B A
  map_tensor A B := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_tensor A B
  map_braid m n := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_braid n m

/-- Embedding `(MatAddPROP R).op ⟶ (IHPreBase R).op` sending `A` to `inl A`. -/
def toInlOp (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHPreBase R).op :=
  (CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op).op

/-- Contravariant involution on `IHPreBase R` swapping `inl A ↔ inr A`. -/
def rev (R : Type u) [CommRing R] : PROPFunctor (IHPreBase R) (IHPreBase R).op :=
  CoprodPROP.elim (toInrOp R) (toInlOp R)

@[simp]
theorem rev_inl (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (rev R).map ((CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op).map A) =
      (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map A :=
  rfl

@[simp]
theorem rev_inr (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).op.Hom m n) :
    (rev R).map ((CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map A) =
      (CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op).map A :=
  rfl

theorem rev_rev (R : Type u) [CommRing R] {m n : ℕ} (f : (IHPreBase R).Hom m n) :
    (rev R).map ((rev R).map f : (IHPreBase R).Hom n m) = f := by
  refine CoprodPROP.inductionOn
    (motive := fun f => (rev R).map ((rev R).map f : (IHPreBase R).Hom _ _) = f)
    (fun A => rfl)
    (fun A => rfl)
    (fun k => by
      have h1 : ((rev R).map ((IHPreBase R).id k) : (IHPreBase R).Hom k k) =
          (IHPreBase R).id k := (rev R).map_id k
      rw [h1]
      exact (rev R).map_id k)
    (fun {a b c f₁ f₂} ih₁ ih₂ => by
      let r₁ : (IHPreBase R).Hom b a := (rev R).map f₁
      let r₂ : (IHPreBase R).Hom c b := (rev R).map f₂
      have h1 : ((rev R).map ((IHPreBase R).comp f₁ f₂) : (IHPreBase R).Hom c a) =
          (IHPreBase R).comp r₂ r₁ := (rev R).map_comp f₁ f₂
      rw [h1]
      have h2 : ((rev R).map ((IHPreBase R).comp r₂ r₁) : (IHPreBase R).Hom a c) =
          (IHPreBase R).comp ((rev R).map r₁ : (IHPreBase R).Hom a b)
            ((rev R).map r₂ : (IHPreBase R).Hom b c) := (rev R).map_comp r₂ r₁
      rw [h2, ih₁, ih₂])
    (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
      let r₁ : (IHPreBase R).Hom b₁ a₁ := (rev R).map f₁
      let r₂ : (IHPreBase R).Hom b₂ a₂ := (rev R).map f₂
      have h1 : ((rev R).map ((IHPreBase R).tensor f₁ f₂) :
          (IHPreBase R).Hom (b₁ + b₂) (a₁ + a₂)) =
          (IHPreBase R).tensor r₁ r₂ := (rev R).map_tensor f₁ f₂
      rw [h1]
      have h2 : ((rev R).map ((IHPreBase R).tensor r₁ r₂) :
          (IHPreBase R).Hom (a₁ + a₂) (b₁ + b₂)) =
          (IHPreBase R).tensor ((rev R).map r₁ : (IHPreBase R).Hom a₁ b₁)
            ((rev R).map r₂ : (IHPreBase R).Hom a₂ b₂) := (rev R).map_tensor r₁ r₂
      rw [h2, ih₁, ih₂])
    (fun a b => by
      have h1 : ((rev R).map ((IHPreBase R).braid a b) : (IHPreBase R).Hom (b + a) (a + b)) =
          (IHPreBase R).braid b a := (rev R).map_braid a b
      rw [h1]
      exact (rev R).map_braid b a) f

end IHPre

/-- The pre-theory `IHPre R`: the coproduct `MatAddPROP R + (MatAddPROP R).op` equipped with the
canonical dagger involution swapping graphs (`inl A`) and cographs (`inr A`). -/
def IHPre (R : Type u) [CommRing R] : DaggerPROP.{u} where
  toPROP := IHPreBase R
  dagger f := (IHPre.rev R).map f
  dagger_id n := (IHPre.rev R).map_id n
  dagger_comp f g := (IHPre.rev R).map_comp f g
  dagger_dagger f := IHPre.rev_rev R f
  dagger_tensor f g := (IHPre.rev R).map_tensor f g
  dagger_braid m n := (IHPre.rev R).map_braid m n

namespace IHPre

/-- Graph embedding `MatAddPROP R ⟶ (IHPre R).toPROP`. -/
def inl (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHPre R).toPROP :=
  CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IHPre R).toPROP`. -/
def inr (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHPre R).toPROP :=
  CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op

@[simp]
theorem dagger_inl (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (IHPre R).dagger ((inl R).map A) = (inr R).map A :=
  rfl

@[simp]
theorem dagger_inr (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).op.Hom m n) :
    (IHPre R).dagger ((inr R).map A) = (inl R).map A :=
  rfl

/-- Contravariant dagger-composite of a PROP functor `F : MatAddPROP R ⟶ Q.toPROP`. -/
def daggerFun {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) :
    PROPFunctor (MatAddPROP R).op Q.toPROP where
  map A := Q.dagger (F.map A)
  map_id n := by
    change Q.dagger (F.map ((MatAddPROP R).id n)) = Q.id n
    rw [F.map_id, Q.dagger_id]
  map_comp {m n k} A B := by
    let A' : (MatAddPROP R).Hom n m := A
    let B' : (MatAddPROP R).Hom k n := B
    change Q.dagger (F.map ((MatAddPROP R).comp B' A')) =
      Q.comp (Q.dagger (F.map A')) (Q.dagger (F.map B'))
    rw [F.map_comp, Q.dagger_comp]
  map_tensor {m₁ n₁ m₂ n₂} A B := by
    let A' : (MatAddPROP R).Hom n₁ m₁ := A
    let B' : (MatAddPROP R).Hom n₂ m₂ := B
    change Q.dagger (F.map ((MatAddPROP R).tensor A' B')) =
      Q.tensor (Q.dagger (F.map A')) (Q.dagger (F.map B'))
    rw [F.map_tensor, Q.dagger_tensor]
  map_braid m n := by
    change Q.dagger (F.map ((MatAddPROP R).braid n m)) = Q.braid m n
    rw [F.map_braid, Q.dagger_braid]

/-- Universal eliminator for `IHPre R` into any `DaggerPROP Q`: any PROP functor
`F : MatAddPROP R ⟶ Q.toPROP` extends uniquely to a `DaggerPROPFunctor (IHPre R) Q`. -/
def elim {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) : DaggerPROPFunctor (IHPre R) Q where
  toPROPFunctor := CoprodPROP.elim F (daggerFun F)
  map_dagger {m n} f := by
    let E : PROPFunctor (IHPreBase R) Q.toPROP := CoprodPROP.elim F (daggerFun F)
    change E.map ((rev R).map f : (IHPreBase R).Hom n m) = Q.dagger (E.map f)
    refine CoprodPROP.inductionOn
      (motive := fun f => E.map ((rev R).map f : (IHPreBase R).Hom _ _) = Q.dagger (E.map f))
      (fun A => rfl)
      (fun A => by
        let A' : (MatAddPROP R).Hom _ _ := A
        change F.map A' = Q.dagger (Q.dagger (F.map A'))
        exact (Q.dagger_dagger (F.map A')).symm)
      (fun k => by
        have h1 : ((rev R).map ((IHPreBase R).id k) : (IHPreBase R).Hom k k) =
            (IHPreBase R).id k := (rev R).map_id k
        rw [h1, E.map_id, Q.dagger_id])
      (fun {a b c f₁ f₂} ih₁ ih₂ => by
        let r₁ : (IHPreBase R).Hom b a := (rev R).map f₁
        let r₂ : (IHPreBase R).Hom c b := (rev R).map f₂
        have h1 : ((rev R).map ((IHPreBase R).comp f₁ f₂) : (IHPreBase R).Hom c a) =
            (IHPreBase R).comp r₂ r₁ := (rev R).map_comp f₁ f₂
        rw [h1, E.map_comp, E.map_comp, Q.dagger_comp, ih₁, ih₂])
      (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
        let r₁ : (IHPreBase R).Hom b₁ a₁ := (rev R).map f₁
        let r₂ : (IHPreBase R).Hom b₂ a₂ := (rev R).map f₂
        have h1 : ((rev R).map ((IHPreBase R).tensor f₁ f₂) :
            (IHPreBase R).Hom (b₁ + b₂) (a₁ + a₂)) =
            (IHPreBase R).tensor r₁ r₂ := (rev R).map_tensor f₁ f₂
        rw [h1, E.map_tensor, E.map_tensor, Q.dagger_tensor, ih₁, ih₂])
      (fun a b => by
        have h1 : ((rev R).map ((IHPreBase R).braid a b) : (IHPreBase R).Hom (b + a) (a + b)) =
            (IHPreBase R).braid b a := (rev R).map_braid a b
        rw [h1, E.map_braid, E.map_braid, Q.dagger_braid]) f

@[simp]
theorem elim_inl {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (elim F).map ((inl R).map A) = F.map A :=
  rfl

@[simp]
theorem elim_inr {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (elim F).map ((inr R).map A) = Q.dagger (F.map A) :=
  rfl

theorem elim_unique {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) (H : DaggerPROPFunctor (IHPre R) Q)
    (hF : (inl R).comp H.toPROPFunctor = F) :
    H = elim F := by
  apply DaggerPROPFunctor.ext
  intro m n f
  have hinr : (inr R).comp H.toPROPFunctor = daggerFun F := by
    ext a b A
    let A' : (MatAddPROP R).Hom b a := A
    change H.map ((inr R).map A') = Q.dagger (F.map A')
    rw [← dagger_inl R A', H.map_dagger]
    exact congrArg Q.dagger (congrArg (fun K : PROPFunctor (MatAddPROP R) Q.toPROP => K.map A') hF)
  have hprop : H.toPROPFunctor = (elim F).toPROPFunctor :=
    CoprodPROP.elim_unique F (daggerFun F) H.toPROPFunctor hF hinr
  exact congrArg (fun K : PROPFunctor (IHPre R).toPROP Q.toPROP => K.map f) hprop

end IHPre

/-! ### 2. Equations `(W1)–(W7)` and the Syntactic Theory `IHSp R` -/

/-- The six generating equations `(W1)–(W5), (W7)` of $\mathbf{IH}_R^{\mathrm{Sp}}$ on `IHPre R`.
Since `IHSp R` is defined via `DaggerQuotPROP`, the daggers `(W5)†` and `(W8) = (W7)†` are
automatically enforced. -/
inductive IHSpRel (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHPre R).Hom m n → (IHPre R).Hom m n → Prop
  | w1 (l : R) (hl : l ≠ 0) :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (addScale R l)) ((IHPre.inr R).map (addScale R l)))
        ((IHPre R).id 1)
  | w2 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (addUnit R)) ((IHPre.inr R).map (addUnit R)))
        ((IHPre R).id 0)
  | w3 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (addMul R)) ((IHPre.inr R).map (addMul R)))
        ((IHPre R).comp (m := 2) (n := 3) (k := 2)
          ((IHPre R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPre.inr R).map (addMul R)) ((IHPre R).id 1))
          ((IHPre R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPre R).id 1) ((IHPre.inl R).map (addMul R))))
  | w4 :
      IHSpRel R
        ((IHPre R).comp (m := 2) (n := 3) (k := 2)
          ((IHPre R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPre.inl R).map (addComul R)) ((IHPre R).id 1))
          ((IHPre R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPre R).id 1) ((IHPre.inr R).map (addComul R))))
        ((IHPre R).comp ((IHPre.inr R).map (addComul R)) ((IHPre.inl R).map (addComul R)))
  | w5 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (addUnit R)) ((IHPre.inr R).map (addMul R)))
        ((IHPre R).comp ((IHPre.inr R).map (addCounit R))
          ((IHPre R).comp ((IHPre.inl R).map (addComul R))
            ((IHPre R).tensor ((IHPre R).id 1) ((IHPre.inl R).map (addScale R (-1))))))
  | w7 (k : R) :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (addComul R))
          ((IHPre R).tensor ((IHPre.inr R).map (addScale R k)) ((IHPre R).id 1)))
        ((IHPre R).comp ((IHPre.inr R).map (addScale R k))
          ((IHPre R).comp ((IHPre.inl R).map (addComul R))
            ((IHPre R).tensor ((IHPre R).id 1) ((IHPre.inl R).map (addScale R k)))))

/-- The syntactic dagger PROP $\mathbf{IH}_R^{\mathrm{Sp}}$ of spans of `R`-matrices. -/
def IHSp (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHPre R) (IHSpRel R)

namespace IHSp

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHPre R ⟶ IHSp R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHPre R) (IHSp R) :=
  DaggerQuotPROP.proj (IHPre R) (IHSpRel R)

/-- Graph embedding `MatAddPROP R ⟶ (IHSp R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHSp R).toPROP :=
  (IHPre.inl R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IHSp R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHSp R).toPROP :=
  (IHPre.inr R).comp (proj R).toPROPFunctor

/-- Graph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `m ⟶ n` in `IHSp R`. -/
def gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHSp R).Hom m n :=
  (g R).map A

/-- Cograph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `n ⟶ m` in `IHSp R`. -/
def cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHSp R).Hom n m :=
  (c R).map A

@[simp]
theorem dagger_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSp R).dagger (gMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSp R).dagger (cMat A) = gMat A :=
  rfl

theorem gMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    gMat (B * A) = (IHSp R).comp (gMat A) (gMat B) :=
  (g R).map_comp A B

theorem cMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    cMat (B * A) = (IHSp R).comp (cMat B) (cMat A) :=
  (c R).map_comp B A

@[simp]
theorem gMat_one (n : ℕ) : gMat (1 : Matrix (Fin n) (Fin n) R) = (IHSp R).id n :=
  (g R).map_id n

@[simp]
theorem cMat_one (n : ℕ) : cMat (1 : Matrix (Fin n) (Fin n) R) = (IHSp R).id n :=
  (c R).map_id n

theorem gMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    gMat (addTensor A B) = (IHSp R).tensor (gMat A) (gMat B) :=
  (g R).map_tensor A B

theorem cMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    cMat (addTensor A B) = (IHSp R).tensor (cMat A) (cMat B) :=
  (c R).map_tensor A B

theorem gMat_braid (m n : ℕ) : gMat (addBraid R m n) = (IHSp R).braid m n :=
  (g R).map_braid m n

theorem cMat_braid (m n : ℕ) : cMat (addBraid R m n) = (IHSp R).braid n m :=
  (c R).map_braid n m

theorem gMat_permMatrix {m n : ℕ} (e : Fin m ≃ Fin n) :
    gMat (permMatrix R e) = PermPROP.elimMap (IHSp R).toPROP e := by
  have hmat : PermPROP.elim (MatAddPROP R) =
      { map := fun σ => permMatrix R σ
        map_id := fun k => permMatrix_refl R k
        map_comp := fun σ₁ σ₂ => (permMatrix_mul R σ₁ σ₂).symm
        map_tensor := fun σ₁ σ₂ => (addTensor_permMatrix R σ₁ σ₂).symm
        map_braid := fun _ _ => rfl } := by
    apply (PermPROP.elim_unique (MatAddPROP R) _).symm
  have h1 : (PermPROP.elim (MatAddPROP R)).map e = permMatrix R e := by
    rw [hmat]
  have h2 : (PermPROP.elim (MatAddPROP R)).comp (g R) = PermPROP.elim (IHSp R).toPROP :=
    PermPROP.elim_unique (IHSp R).toPROP _
  have h3 := congrArg (fun F : PROPFunctor PermPROP (IHSp R).toPROP => F.map e) h2
  change (g R).map ((PermPROP.elim (MatAddPROP R)).map e) = PermPROP.elimMap (IHSp R).toPROP e at h3
  rwa [h1] at h3

theorem cMat_permMatrix {m n : ℕ} (e : Fin m ≃ Fin n) :
    cMat (permMatrix R e) = gMat (permMatrix R e.symm) := by
  rw [← dagger_gMat, gMat_permMatrix, gMat_permMatrix]
  exact ((PermDaggerPROP.elim (IHSp R)).map_dagger e).symm

/-! #### Axioms in `IHSp R` and their Daggers -/

theorem w1 (l : R) (hl : l ≠ 0) :
    (IHSp R).comp (gMat (addScale R l)) (cMat (addScale R l)) = (IHSp R).id 1 :=
  DaggerQuotPROP.sound (.w1 l hl)

theorem w2 :
    (IHSp R).comp (gMat (addUnit R)) (cMat (addUnit R)) = (IHSp R).id 0 :=
  DaggerQuotPROP.sound .w2

theorem w3 :
    (IHSp R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (cMat (addMul R)) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (gMat (addMul R))) :=
  DaggerQuotPROP.sound .w3

theorem w3_dagger :
    (IHSp R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) (cMat (addMul R)))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSp R).id 1)) := by
  have h := congrArg (IHSp R).dagger (w3 (R := R))
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat] using h

theorem w4 :
    (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (cMat (addComul R))) =
      (IHSp R).comp (cMat (addComul R)) (gMat (addComul R)) :=
  DaggerQuotPROP.sound .w4

theorem w4_dagger :
    (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) (gMat (addComul R)))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1)) =
      (IHSp R).comp (cMat (addComul R)) (gMat (addComul R)) := by
  have h := congrArg (IHSp R).dagger (w4 (R := R))
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat] using h

theorem w5 :
    (IHSp R).comp (gMat (addUnit R)) (cMat (addMul R)) =
      (IHSp R).comp (cMat (addCounit R))
        ((IHSp R).comp (gMat (addComul R))
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))) :=
  DaggerQuotPROP.sound .w5

theorem w5_dagger :
    (IHSp R).comp (gMat (addMul R)) (cMat (addUnit R)) =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R (-1))))
        ((IHSp R).comp (cMat (addComul R)) (gMat (addCounit R))) := by
  have h := congrArg (IHSp R).dagger (w5 (R := R))
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat, (IHSp R).assoc] using h

theorem w7 (k : R) :
    (IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor (cMat (addScale R k)) ((IHSp R).id 1)) =
      (IHSp R).comp (cMat (addScale R k))
        ((IHSp R).comp (gMat (addComul R))
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R k)))) :=
  DaggerQuotPROP.sound (.w7 k)

theorem w8 (k : R) :
    (IHSp R).comp
        ((IHSp R).tensor (gMat (addScale R k)) ((IHSp R).id 1))
        (cMat (addComul R)) =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R k)))
        ((IHSp R).comp (cMat (addComul R)) (gMat (addScale R k))) := by
  have h := congrArg (IHSp R).dagger (w7 (R := R) k)
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat, (IHSp R).assoc] using h

/-! #### Universal Properties of `IHSp R` -/

/-- Dagger universal property of `IHSp R`: any `PROPFunctor (MatAddPROP R) Q.toPROP` into a
`DaggerPROP Q` validating `(W1)–(W5)` and `(W7)` extends uniquely to a
`DaggerPROPFunctor (IHSp R) Q`. -/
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
          (Q.tensor (Q.id 1) (F.map (addScale R k))))) :
    DaggerPROPFunctor (IHSp R) Q :=
  DaggerQuotPROP.lift (IHPre.elim F) (by
    intro m n f₁ f₂ hr
    cases hr with
    | w1 l hl => exact hw1 l hl
    | w2 => exact hw2
    | w3 => exact hw3
    | w4 => exact hw4
    | w5 => exact hw5
    | w7 k => exact hw7 k)

@[simp]
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7).map ((g R).map A) = F.map A :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7).map ((c R).map A) = Q.dagger (F.map A) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (MatAddPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) (H : DaggerPROPFunctor (IHSp R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 :=
  DaggerQuotPROP.hom_ext (IHPre.elim_unique F ((proj R).comp H) hF)

/-- Non-dagger universal property of `IHSp R`: any pair of PROP functors
`F : MatAddPROP R ⟶ Q` and `G : (MatAddPROP R).op ⟶ Q` validating `(W1)–(W5), (W5)†, (W7), (W8)`
(plus the daggers of `(W3)` and `(W4)`) extends uniquely to a `PROPFunctor (IHSp R).toPROP Q`. -/
def liftPROP {Q : PROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q) (G : PROPFunctor (MatAddPROP R).op Q)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (addScale R l)) (G.map (addScale R l)) = Q.id 1)
    (hw2 : Q.comp (F.map (addUnit R)) (G.map (addUnit R)) = Q.id 0)
    (hw3 : Q.comp (F.map (addMul R)) (G.map (addMul R)) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (G.map (addMul R)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) (Q.id 1) (F.map (addMul R))))
    (hw3_dag : Q.comp (F.map (addMul R)) (G.map (addMul R)) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2) (Q.id 1) (G.map (addMul R)))
        (Q.tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1) (F.map (addMul R)) (Q.id 1)))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (F.map (addComul R)) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) (Q.id 1) (G.map (addComul R))) =
      Q.comp (G.map (addComul R)) (F.map (addComul R)))
    (hw4_dag : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2) (Q.id 1) (F.map (addComul R)))
        (Q.tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1) (G.map (addComul R)) (Q.id 1)) =
      Q.comp (G.map (addComul R)) (F.map (addComul R)))
    (hw5 : Q.comp (F.map (addUnit R)) (G.map (addMul R)) =
      Q.comp (G.map (addCounit R))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R (-1))))))
    (hw5_dag : Q.comp (F.map (addMul R)) (G.map (addUnit R)) =
      Q.comp (Q.tensor (Q.id 1) (G.map (addScale R (-1))))
        (Q.comp (G.map (addComul R)) (F.map (addCounit R))))
    (hw7 : ∀ k : R,
      Q.comp (F.map (addComul R)) (Q.tensor (G.map (addScale R k)) (Q.id 1)) =
      Q.comp (G.map (addScale R k))
        (Q.comp (F.map (addComul R))
          (Q.tensor (Q.id 1) (F.map (addScale R k)))))
    (hw8 : ∀ k : R,
      Q.comp (Q.tensor (F.map (addScale R k)) (Q.id 1)) (G.map (addComul R)) =
      Q.comp (Q.tensor (Q.id 1) (G.map (addScale R k)))
        (Q.comp (G.map (addComul R)) (F.map (addScale R k)))) :
    PROPFunctor (IHSp R).toPROP Q :=
  let E : PROPFunctor (IHPre R).toPROP Q := CoprodPROP.elim F G
  have hcon : ∀ {m n : ℕ} {f₁ f₂ : (IHPre R).Hom m n},
      DaggerPROPCon (IHPre R) (IHSpRel R) f₁ f₂ →
        E.map f₁ = E.map f₂ ∧ E.map ((IHPre R).dagger f₁) = E.map ((IHPre R).dagger f₂) := by
    intro m n f₁ f₂ h
    induction h with
    | of hr =>
      cases hr with
      | w1 l hl =>
        refine ⟨hw1 l hl, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_id]
        exact hw1 l hl
      | w2 =>
        refine ⟨hw2, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_id]
        exact hw2
      | w3 =>
        refine ⟨hw3, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_tensor, (IHPre R).dagger_id]
        exact hw3_dag
      | w4 =>
        refine ⟨hw4, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_tensor, (IHPre R).dagger_id]
        exact hw4_dag
      | w5 =>
        refine ⟨hw5, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_tensor, (IHPre R).dagger_id,
          E.map_comp, E.map_tensor, E.map_id, Q.assoc]
        exact hw5_dag
      | w7 k =>
        refine ⟨hw7 k, ?_⟩
        simp only [(IHPre R).dagger_comp, (IHPre R).dagger_tensor, (IHPre R).dagger_id,
          E.map_comp, E.map_tensor, E.map_id, Q.assoc]
        exact hw8 k
    | refl _ => exact ⟨rfl, rfl⟩
    | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
    | comp _ _ ih₁ ih₂ =>
      refine ⟨by rw [E.map_comp, E.map_comp, ih₁.1, ih₂.1], ?_⟩
      rw [(IHPre R).dagger_comp, (IHPre R).dagger_comp, E.map_comp, E.map_comp, ih₁.2, ih₂.2]
    | tensor _ _ ih₁ ih₂ =>
      refine ⟨by rw [E.map_tensor, E.map_tensor, ih₁.1, ih₂.1], ?_⟩
      rw [(IHPre R).dagger_tensor, (IHPre R).dagger_tensor,
        E.map_tensor, E.map_tensor, ih₁.2, ih₂.2]
    | dagger _ ih =>
      refine ⟨ih.2, ?_⟩
      rw [(IHPre R).dagger_dagger, (IHPre R).dagger_dagger]
      exact ih.1
  { map := Quot.lift E.map (fun _ _ h => (hcon h).1)
    map_id := E.map_id
    map_comp := fun f₁ f₂ =>
      Quot.inductionOn f₁ fun a => Quot.inductionOn f₂ fun b => E.map_comp a b
    map_tensor := fun f₁ f₂ =>
      Quot.inductionOn f₁ fun a => Quot.inductionOn f₂ fun b => E.map_tensor a b
    map_braid := E.map_braid }

@[simp]
theorem liftPROP_g {Q : PROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q) (G : PROPFunctor (MatAddPROP R).op Q)
    (hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8)
    {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map ((g R).map A) =
      F.map A :=
  rfl

@[simp]
theorem liftPROP_c {Q : PROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q) (G : PROPFunctor (MatAddPROP R).op Q)
    (hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8)
    {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map ((c R).map A) =
      G.map A :=
  rfl

theorem liftPROP_unique {Q : PROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q) (G : PROPFunctor (MatAddPROP R).op Q)
    (hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8)
    (H : PROPFunctor (IHSp R).toPROP Q)
    (hF : (g R).comp H = F) (hG : (c R).comp H = G) :
    H = liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8 := by
  ext m n q
  refine DaggerQuotPROP.inductionOn
    (motive := fun q =>
      H.map q = (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map q)
    (fun f => ?_) q
  have hpre : (proj R).toPROPFunctor.comp H = CoprodPROP.elim F G :=
    CoprodPROP.elim_unique F G ((proj R).toPROPFunctor.comp H) hF hG
  exact congrArg (fun K : PROPFunctor (IHPre R).toPROP Q => K.map f) hpre

/-! #### Basic `MatAddPROP` Laws Lifted to `gMat` and `cMat` -/

private theorem gMat_addMul_unit_left :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addUnit R)) ((IHSp R).id 1))
        (gMat (addMul R)) = (IHSp R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addMul R * addTensor (addUnit R) (1 : Matrix (Fin 1) (Fin 1) R) = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addMul_unit_left R
  rw [h, gMat_one]

private theorem cMat_addMul_unit_right :
    (IHSp R).comp (cMat (addMul R))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) (cMat (addUnit R))) = (IHSp R).id 1 := by
  rw [← cMat_one 1, ← cMat_addTensor, ← cMat_mul]
  have h : addMul R * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R) = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addMul_unit_right R
  rw [h, cMat_one]

private theorem gMat_addMul_assoc :
    (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSp R).id 1))
        (gMat (addMul R)) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (gMat (addMul R)))
        (gMat (addMul R)) := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_addTensor, ← gMat_mul, ← gMat_mul]
  have h : addMul R * addTensor (addMul R) (1 : Matrix (Fin 1) (Fin 1) R) =
      addMul R * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addMul R) := by
    simpa [MatAddPROP, homCast_rfl] using addMul_assoc R
  rw [h]

private theorem gMat_addMul_comm :
    (IHSp R).comp ((IHSp R).braid 1 1) (gMat (addMul R)) = gMat (addMul R) := by
  rw [← gMat_braid, ← gMat_mul]
  have h : addMul R * addBraid R 1 1 = addMul R := addMul_comm R
  rw [h]

private theorem gMat_addComul_counit_left :
    (IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (gMat (addCounit R)) ((IHSp R).id 1)) = (IHSp R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addTensor (addCounit R) (1 : Matrix (Fin 1) (Fin 1) R) * addComul R = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addComul_counit_left R
  rw [h, gMat_one]

private theorem gMat_addComul_counit_right :
    (IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) (gMat (addCounit R))) = (IHSp R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addCounit R) * addComul R = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addComul_counit_right R
  rw [h, gMat_one]

private theorem cMat_addComul_counit_left :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addCounit R)) ((IHSp R).id 1))
        (cMat (addComul R)) = (IHSp R).id 1 := by
  have h := congrArg (IHSp R).dagger (gMat_addComul_counit_left (R := R))
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat] using h

private theorem cMat_addComul_counit_right :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 1) (cMat (addCounit R)))
        (cMat (addComul R)) = (IHSp R).id 1 := by
  have h := congrArg (IHSp R).dagger (gMat_addComul_counit_right (R := R))
  simpa only [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_gMat, dagger_cMat] using h

private theorem gMat_addComul_cocomm :
    (IHSp R).comp (gMat (addComul R)) ((IHSp R).braid 1 1) = gMat (addComul R) := by
  rw [← gMat_braid, ← gMat_mul]
  have h : addBraid R 1 1 * addComul R = addComul R := addComul_cocomm R
  rw [h]

private theorem cMat_addComul_coassoc :
    (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1))
        (cMat (addComul R)) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (cMat (addComul R)))
        (cMat (addComul R)) := by
  rw [← cMat_one 1, ← cMat_addTensor, ← cMat_addTensor, ← cMat_mul, ← cMat_mul]
  have h : addTensor (addComul R) (1 : Matrix (Fin 1) (Fin 1) R) * addComul R =
      addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addComul R) * addComul R := by
    simpa [MatAddPROP, homCast_rfl] using addComul_coassoc R
  rw [h]

private theorem gMat_scale_μ (k : R) :
    (IHSp R).comp ((IHSp R).tensor (gMat (addScale R k)) (gMat (addScale R k)))
        (gMat (addMul R)) =
      (IHSp R).comp (gMat (addMul R)) (gMat (addScale R k)) := by
  rw [← gMat_addTensor, ← gMat_mul, ← gMat_mul]
  have h : addMul R * addTensor (addScale R k) (addScale R k) = addScale R k * addMul R :=
    (MatAddPROP.ringBialg R).scale_μ k
  rw [h]

private theorem cMat_scale_η (k : R) :
    (IHSp R).comp (cMat (addScale R k)) (cMat (addUnit R)) = cMat (addUnit R) := by
  rw [← cMat_mul]
  have h : addScale R k * addUnit R = addUnit R := (MatAddPROP.ringBialg R).scale_η k
  rw [h]

private theorem cMat_scale_ε (k : R) :
    (IHSp R).comp (cMat (addCounit R)) (cMat (addScale R k)) = cMat (addCounit R) := by
  rw [← cMat_mul]
  have h : addCounit R * addScale R k = addCounit R := (MatAddPROP.ringBialg R).scale_ε k
  rw [h]

/-! ### 3. Self-Dual Dagger Compact Closed Structure & BSZ Proposition 5.4 -/

/-- The black cup `c bε ≫ g bδ : 0 ⟶ 2` in `IHSp R`. -/
def blackCup (R : Type u) [CommRing R] : (IHSp R).Hom 0 2 :=
  (IHSp R).comp (cMat (addCounit R)) (gMat (addComul R))

/-- The black cap `c bδ ≫ g bε : 2 ⟶ 0` in `IHSp R`. -/
def blackCap (R : Type u) [CommRing R] : (IHSp R).Hom 2 0 :=
  (IHSp R).comp (cMat (addComul R)) (gMat (addCounit R))

@[simp]
theorem dagger_blackCup : (IHSp R).dagger (blackCup R) = blackCap R := by
  unfold blackCup blackCap
  rw [(IHSp R).dagger_comp, dagger_gMat, dagger_cMat]

@[simp]
theorem dagger_blackCap : (IHSp R).dagger (blackCap R) = blackCup R := by
  unfold blackCup blackCap
  rw [(IHSp R).dagger_comp, dagger_gMat, dagger_cMat]

/-- `IHSp R` is a self-dual compact closed PROP with the black cup and cap. -/
instance toSelfDualPROP (R : Type u) [CommRing R] : SelfDualPROP (IHSp R).toPROP where
  cup := blackCup R
  cap := blackCap R
  cup_cap := by
    unfold blackCup blackCap
    have h1 : ((IHSp R).tensor ((IHSp R).id 1)
        ((IHSp R).comp (cMat (addCounit R)) (gMat (addComul R))) : (IHSp R).Hom 1 3) =
        (IHSp R).comp (m := 1) (n := 2) (k := 3)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
            ((IHSp R).id 1) (cMat (addCounit R)))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
            ((IHSp R).id 1) (gMat (addComul R))) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    have h2 : ((IHSp R).tensor
        ((IHSp R).comp (cMat (addComul R)) (gMat (addCounit R))) ((IHSp R).id 1) :
          (IHSp R).Hom 3 1) =
        (IHSp R).comp (m := 3) (n := 2) (k := 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (gMat (addCounit R)) ((IHSp R).id 1)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
    rw [h1, h2]
    calc
      (IHSp R).comp
          ((IHSp R).comp (m := 1) (n := 2) (k := 3)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) (cMat (addCounit R)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
              ((IHSp R).id 1) (gMat (addComul R))))
          ((IHSp R).comp (m := 3) (n := 2) (k := 1)
            ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addComul R)) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (gMat (addCounit R)) ((IHSp R).id 1)))
        = (IHSp R).comp
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) (cMat (addCounit R)))
            ((IHSp R).comp
              ((IHSp R).comp (m := 2) (n := 3) (k := 2)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
                  ((IHSp R).id 1) (gMat (addComul R)))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  (cMat (addComul R)) ((IHSp R).id 1)))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (gMat (addCounit R)) ((IHSp R).id 1))) := by
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
                ((IHSp R).id 1) (cMat (addCounit R)))
              (cMat (addComul R)))
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (gMat (addCounit R)) ((IHSp R).id 1))) := by
          rw [w4_dagger]; simp only [(IHSp R).assoc]
      _ = (IHSp R).id 1 := by
          rw [cMat_addComul_counit_right, gMat_addComul_counit_left, (IHSp R).id_comp]
  cap_cup := by
    unfold blackCup blackCap
    have h1 : ((IHSp R).tensor
        ((IHSp R).comp (cMat (addCounit R)) (gMat (addComul R))) ((IHSp R).id 1) :
          (IHSp R).Hom 1 3) =
        (IHSp R).comp (m := 1) (n := 2) (k := 3)
          ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addCounit R)) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (gMat (addComul R)) ((IHSp R).id 1)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    have h2 : ((IHSp R).tensor ((IHSp R).id 1)
        ((IHSp R).comp (cMat (addComul R)) (gMat (addCounit R))) : (IHSp R).Hom 3 1) =
        (IHSp R).comp (m := 3) (n := 2) (k := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (cMat (addComul R)))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
            ((IHSp R).id 1) (gMat (addCounit R))) := by
      rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
    rw [h1, h2]
    calc
      (IHSp R).comp
          ((IHSp R).comp (m := 1) (n := 2) (k := 3)
            ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addCounit R)) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              (gMat (addComul R)) ((IHSp R).id 1)))
          ((IHSp R).comp (m := 3) (n := 2) (k := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
              ((IHSp R).id 1) (cMat (addComul R)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSp R).id 1) (gMat (addCounit R))))
        = (IHSp R).comp
            ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addCounit R)) ((IHSp R).id 1))
            ((IHSp R).comp
              ((IHSp R).comp (m := 2) (n := 3) (k := 2)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  (gMat (addComul R)) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 1) (cMat (addComul R))))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSp R).id 1) (gMat (addCounit R)))) := by
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                (cMat (addCounit R)) ((IHSp R).id 1))
              (cMat (addComul R)))
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSp R).id 1) (gMat (addCounit R)))) := by
          rw [w4]; simp only [(IHSp R).assoc]
      _ = (IHSp R).id 1 := by
          rw [cMat_addComul_counit_left, gMat_addComul_counit_right, (IHSp R).id_comp]
  cup_symm := by
    unfold blackCup
    rw [(IHSp R).assoc, gMat_addComul_cocomm]

/-- `IHSp R` is a self-dual dagger compact closed PROP (`blackCup† = blackCap`). -/
instance toSelfDualDaggerPROP (R : Type u) [CommRing R] : SelfDualDaggerPROP (IHSp R) where
  dagger_cup := dagger_blackCup

end IHSp

/-! #### General `SelfDualPROP` Transpose Functor -/

section SelfDualTranspose

variable {P : PROP.{u}} [SelfDualPROP P]

/-- Compact-closed transpose on a `SelfDualPROP P`, typed directly as `P.Hom m n → P.Hom n m`. -/
def propTranspose {P : PROP.{u}} [SelfDualPROP P] {m n : ℕ} (f : P.Hom m n) : P.Hom n m :=
  SelfDualCompactCategory.transpose (X := (⟨m⟩ : P.Obj)) (Y := ⟨n⟩) f

theorem propTranspose_id (n : ℕ) : propTranspose (P.id n) = P.id n :=
  SelfDualCompactCategory.transpose_id (⟨n⟩ : P.Obj)

theorem propTranspose_comp {l m n : ℕ} (f : P.Hom l m) (g : P.Hom m n) :
    propTranspose (P.comp f g) = P.comp (propTranspose g) (propTranspose f) :=
  SelfDualCompactCategory.transpose_comp (X := (⟨l⟩ : P.Obj)) (Y := ⟨m⟩) (Z := ⟨n⟩) f g

theorem propTranspose_transpose {m n : ℕ} (f : P.Hom m n) :
    propTranspose (propTranspose f) = f :=
  SelfDualCompactCategory.transpose_transpose (X := (⟨m⟩ : P.Obj)) (Y := ⟨n⟩) f

/-- Characterization of `propTranspose` via `cap_slide`. -/
theorem propTranspose_eq_of_cap_slide {m n : ℕ} {f : P.Hom m n} {h : P.Hom n m}
    (H : P.comp (P.tensor (P.id n) f) (SelfDualPROP.capN P n) =
      P.comp (P.tensor h (P.id m)) (SelfDualPROP.capN P m)) :
    propTranspose f = h := by
  let X : P.Obj := ⟨m⟩
  let Y : P.Obj := ⟨n⟩
  let f' : X ⟶ Y := f
  let h' : Y ⟶ X := h
  have H' : Y ◁ f' ≫ SelfDualCompactCategory.cap Y = h' ▷ X ≫ SelfDualCompactCategory.cap X := H
  change SelfDualCompactCategory.transpose f' = h'
  calc
    SelfDualCompactCategory.transpose f'
      = (ρ_ Y).inv ≫ Y ◁ SelfDualCompactCategory.cup X ≫ (α_ Y X X).inv ≫
          (Y ◁ f' ≫ SelfDualCompactCategory.cap Y) ▷ X ≫ (λ_ X).hom := rfl
    _ = (ρ_ Y).inv ≫ Y ◁ SelfDualCompactCategory.cup X ≫ (α_ Y X X).inv ≫
          (h' ▷ X ≫ SelfDualCompactCategory.cap X) ▷ X ≫ (λ_ X).hom := by rw [H']
    _ = (ρ_ Y).inv ≫ Y ◁ SelfDualCompactCategory.cup X ≫
          ((α_ Y X X).inv ≫ (h' ▷ X) ▷ X) ≫
          SelfDualCompactCategory.cap X ▷ X ≫ (λ_ X).hom := by
        simp only [comp_whiskerRight, Category.assoc]
    _ = (ρ_ Y).inv ≫ (Y ◁ SelfDualCompactCategory.cup X ≫ h' ▷ (X ⊗ X)) ≫
          (α_ X X X).inv ≫ SelfDualCompactCategory.cap X ▷ X ≫ (λ_ X).hom := by
        rw [← associator_inv_naturality_left]; simp only [Category.assoc]
    _ = ((ρ_ Y).inv ≫ h' ▷ 𝟙_ P.Obj) ≫ X ◁ SelfDualCompactCategory.cup X ≫
          (α_ X X X).inv ≫ SelfDualCompactCategory.cap X ▷ X ≫ (λ_ X).hom := by
        rw [whisker_exchange]; simp only [Category.assoc]
    _ = h' ≫ (ρ_ X).inv ≫
          (X ◁ SelfDualCompactCategory.cup X ≫ (α_ X X X).inv ≫
            SelfDualCompactCategory.cap X ▷ X) ≫ (λ_ X).hom := by
        rw [← rightUnitor_inv_naturality]; simp only [Category.assoc]
    _ = h' := by rw [SelfDualCompactCategory.cup_cap]; simp

/-- Characterization of `propTranspose` via `cup_slide`. -/
theorem propTranspose_eq_of_cup_slide {m n : ℕ} {f : P.Hom m n} {h : P.Hom n m}
    (H : P.comp (SelfDualPROP.cupN P m) (P.tensor f (P.id m)) =
      P.comp (SelfDualPROP.cupN P n) (P.tensor (P.id n) h)) :
    propTranspose f = h := by
  let X : P.Obj := ⟨m⟩
  let Y : P.Obj := ⟨n⟩
  let f' : X ⟶ Y := f
  let h' : Y ⟶ X := h
  have H' : SelfDualCompactCategory.cup X ≫ f' ▷ X = SelfDualCompactCategory.cup Y ≫ Y ◁ h' := H
  let _ : ExactPairing Y Y := SelfDualCompactCategory.exactPairingSelf Y
  have h1 : ExactPairing.coevaluation Y Y ≫ Y ◁ SelfDualCompactCategory.transpose f' =
      ExactPairing.coevaluation Y Y ≫ Y ◁ h' := by
    change SelfDualCompactCategory.cup Y ≫ Y ◁ SelfDualCompactCategory.transpose f' =
      SelfDualCompactCategory.cup Y ≫ Y ◁ h'
    rw [← SelfDualCompactCategory.cup_slide, H']
  have h2 := congrArg (tensorLeftHomEquiv (𝟙_ P.Obj) Y Y X).symm h1
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h2
  exact (cancel_epi (ρ_ Y).hom).1 h2

private theorem elimMap_homCast (P : PROP.{u}) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (e : Fin m₁ ≃ Fin n₁) :
    PermPROP.elimMap P (homCast (Hom := fun a b => Fin a ≃ Fin b) hm hn e) =
      homCast hm hn (PermPROP.elimMap P e) := by
  subst hm; subst hn; rfl

private theorem comp_homCast_mid {P : PROP.{u}} {a b b' c : ℕ} (hb : b = b')
    (f : P.Hom a b) (g : P.Hom b' c) :
    P.comp (homCast rfl hb f) g = P.comp f (homCast hb.symm rfl g) := by
  subst hb; rfl

private theorem cups_cast (P : PROP.{u}) [SelfDualPROP P] {a b : ℕ} (h : a = b) :
    SelfDualPROP.cups P b = homCast rfl (by omega : a + a = b + b) (SelfDualPROP.cups P a) := by
  subst h; rfl

private theorem cupN_add (P : PROP.{u}) [SelfDualPROP P] (a b : ℕ) :
    SelfDualPROP.cupN P (a + b) =
      P.comp
        (homCast (Nat.add_zero 0) rfl (P.tensor (SelfDualPROP.cupN P a) (SelfDualPROP.cupN P b)))
        (midSwap P a a b b) := by
  unfold SelfDualPROP.cupN
  have h1 : P.tensor
      (P.comp (SelfDualPROP.cups P a) (PermPROP.permHom P (SelfDualPROP.interleavePerm a)))
      (P.comp (SelfDualPROP.cups P b) (PermPROP.permHom P (SelfDualPROP.interleavePerm b))) =
      P.comp (P.tensor (SelfDualPROP.cups P a) (SelfDualPROP.cups P b))
        (P.tensor (PermPROP.permHom P (SelfDualPROP.interleavePerm a))
          (PermPROP.permHom P (SelfDualPROP.interleavePerm b))) :=
    (P.tensor_comp _ _ _ _).symm
  rw [h1, ← PermPROP.permHom_tensor]
  have hcups : SelfDualPROP.cups P (a + b) =
      homCast (Nat.add_zero 0) (by omega : (a + a) + (b + b) = (a + b) + (a + b))
        (P.tensor (SelfDualPROP.cups P a) (SelfDualPROP.cups P b)) :=
    (SelfDualPROP.cups_add P a b).symm
  have hms : midSwap P a a b b =
      PermPROP.elimMap P
        (homCast (Hom := fun x y => Fin x ≃ Fin y)
          (by omega : a + ((a + b) + b) = (a + a) + (b + b))
          (by omega : a + ((b + a) + b) = (a + b) + (a + b))
          (finEquivTensor (Equiv.refl (Fin a))
            (finEquivTensor (finEquivBraid a b) (Equiv.refl (Fin b))))) := by
    unfold midSwap
    rw [elimMap_homCast]
    congr 1
    have h1 := (PermPROP.elim P).map_tensor (PermPROP.id a)
      (PermPROP.tensor (PermPROP.braid a b) (PermPROP.id b))
    have h2 := (PermPROP.elim P).map_tensor (PermPROP.braid a b) (PermPROP.id b)
    rw [h2, (PermPROP.elim P).map_id, (PermPROP.elim P).map_id, (PermPROP.elim P).map_braid] at h1
    exact h1.symm
  rw [hcups, hms]
  have hcomp_perm :
      P.comp
        (homCast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl
          (PermPROP.permHom P
            (finEquivTensor (SelfDualPROP.interleavePerm a) (SelfDualPROP.interleavePerm b))))
        (PermPROP.elimMap P
          (homCast (Hom := fun x y => Fin x ≃ Fin y)
            (by omega : a + ((a + b) + b) = (a + a) + (b + b))
            (by omega : a + ((b + a) + b) = (a + b) + (a + b))
            (finEquivTensor (Equiv.refl (Fin a))
              (finEquivTensor (finEquivBraid a b) (Equiv.refl (Fin b)))))) =
      PermPROP.permHom P (SelfDualPROP.interleavePerm (a + b)) := by
    change P.comp
      (homCast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl
        (PermPROP.elimMap P
          (finEquivTensor (SelfDualPROP.interleavePerm a) (SelfDualPROP.interleavePerm b)))) _ = _
    rw [← elimMap_homCast P (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl]
    let e₁ : Fin ((a + b) + (a + b)) ≃ Fin ((a + a) + (b + b)) :=
      homCast (Hom := fun x y => Fin x ≃ Fin y)
        (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl
        (finEquivTensor (SelfDualPROP.interleavePerm a) (SelfDualPROP.interleavePerm b))
    let e₂ : Fin ((a + a) + (b + b)) ≃ Fin ((a + b) + (a + b)) :=
      homCast (Hom := fun x y => Fin x ≃ Fin y)
        (by omega : a + ((a + b) + b) = (a + a) + (b + b))
        (by omega : a + ((b + a) + b) = (a + b) + (a + b))
        (finEquivTensor (Equiv.refl (Fin a))
          (finEquivTensor (finEquivBraid a b) (Equiv.refl (Fin b))))
    have hc : P.comp (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) =
        PermPROP.elimMap P (e₁.trans e₂) :=
      ((PermPROP.elim P).map_comp e₁ e₂).symm
    refine hc.trans (congrArg (PermPROP.elimMap P) ?_)
    ext x
    have hx := x.isLt
    simp only [e₁, e₂, Equiv.trans_apply, homCast_finEquiv, Fin.val_cast,
      finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply,
      SelfDualPROP.interleavePerm, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hcast_eq :
      homCast (Nat.add_zero 0) rfl
        (P.comp (P.tensor (SelfDualPROP.cups P a) (SelfDualPROP.cups P b))
          (PermPROP.permHom P
            (finEquivTensor (SelfDualPROP.interleavePerm a) (SelfDualPROP.interleavePerm b)))) =
      P.comp
        (homCast (Nat.add_zero 0) (by omega : (a + a) + (b + b) = (a + b) + (a + b))
          (P.tensor (SelfDualPROP.cups P a) (SelfDualPROP.cups P b)))
        (homCast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) rfl
          (PermPROP.permHom P
            (finEquivTensor (SelfDualPROP.interleavePerm a) (SelfDualPROP.interleavePerm b)))) := by
    rw [homCast_comp]
  rw [hcast_eq, P.assoc]
  congr 1
  exact hcomp_perm.symm

/-- `propTranspose` respects tensor product on a `SelfDualPROP`. -/
theorem propTranspose_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : P.Hom m₁ n₁) (f₂ : P.Hom m₂ n₂) :
    propTranspose (P.tensor f₁ f₂) = P.tensor (propTranspose f₁) (propTranspose f₂) := by
  apply propTranspose_eq_of_cup_slide
  rw [cupN_add P m₁ m₂, cupN_add P n₁ n₂, ← P.tensor_id m₁ m₂, ← P.tensor_id n₁ n₂,
    P.assoc, P.assoc]
  have h1 : P.comp (midSwap P m₁ m₁ m₂ m₂)
      (P.tensor (P.tensor f₁ f₂) (P.tensor (P.id m₁) (P.id m₂))) =
      P.comp (P.tensor (P.tensor f₁ (P.id m₁)) (P.tensor f₂ (P.id m₂)))
        (midSwap P n₁ m₁ n₂ m₂) :=
    (midSwap_natural f₁ (P.id m₁) f₂ (P.id m₂)).symm
  have h2 : P.comp (midSwap P n₁ n₁ n₂ n₂)
      (P.tensor (P.tensor (P.id n₁) (P.id n₂))
        (P.tensor (propTranspose f₁) (propTranspose f₂))) =
      P.comp
        (P.tensor (P.tensor (P.id n₁) (propTranspose f₁))
          (P.tensor (P.id n₂) (propTranspose f₂)))
        (midSwap P n₁ m₁ n₂ m₂) :=
    (midSwap_natural (P.id n₁) (propTranspose f₁) (P.id n₂) (propTranspose f₂)).symm
  rw [h1, h2, ← P.assoc, ← P.assoc]
  congr 1
  have hc₁ : P.comp (SelfDualPROP.cupN P m₁) (P.tensor f₁ (P.id m₁)) =
      P.comp (SelfDualPROP.cupN P n₁) (P.tensor (P.id n₁) (propTranspose f₁)) :=
    SelfDualCompactCategory.cup_slide (X := (⟨m₁⟩ : P.Obj)) (Y := ⟨n₁⟩) f₁
  have hc₂ : P.comp (SelfDualPROP.cupN P m₂) (P.tensor f₂ (P.id m₂)) =
      P.comp (SelfDualPROP.cupN P n₂) (P.tensor (P.id n₂) (propTranspose f₂)) :=
    SelfDualCompactCategory.cup_slide (X := (⟨m₂⟩ : P.Obj)) (Y := ⟨n₂⟩) f₂
  have hL : P.comp
      (homCast (Nat.add_zero 0) rfl (P.tensor (SelfDualPROP.cupN P m₁) (SelfDualPROP.cupN P m₂)))
      (P.tensor (P.tensor f₁ (P.id m₁)) (P.tensor f₂ (P.id m₂))) =
      homCast (Nat.add_zero 0) rfl
        (P.tensor (P.comp (SelfDualPROP.cupN P m₁) (P.tensor f₁ (P.id m₁)))
          (P.comp (SelfDualPROP.cupN P m₂) (P.tensor f₂ (P.id m₂)))) := by
    conv_lhs => rw [← homCast_rfl (P.tensor (P.tensor f₁ (P.id m₁)) (P.tensor f₂ (P.id m₂)))]
    rw [homCast_comp, P.tensor_comp]
  have hR : P.comp
      (homCast (Nat.add_zero 0) rfl (P.tensor (SelfDualPROP.cupN P n₁) (SelfDualPROP.cupN P n₂)))
      (P.tensor (P.tensor (P.id n₁) (propTranspose f₁))
        (P.tensor (P.id n₂) (propTranspose f₂))) =
      homCast (Nat.add_zero 0) rfl
        (P.tensor (P.comp (SelfDualPROP.cupN P n₁) (P.tensor (P.id n₁) (propTranspose f₁)))
          (P.comp (SelfDualPROP.cupN P n₂) (P.tensor (P.id n₂) (propTranspose f₂)))) := by
    conv_lhs => rw [← homCast_rfl (P.tensor (P.tensor (P.id n₁) _) (P.tensor (P.id n₂) _))]
    rw [homCast_comp, P.tensor_comp]
  rw [hL, hR, hc₁, hc₂]

/-- `propTranspose` reverses braidings on a `SelfDualPROP`. -/
theorem propTranspose_braid (m n : ℕ) : propTranspose (P.braid m n) = P.braid n m := by
  apply propTranspose_eq_of_cup_slide
  unfold SelfDualPROP.cupN
  have hcast_cups : SelfDualPROP.cups P (n + m) =
      homCast rfl (by omega : (m + n) + (m + n) = (n + m) + (n + m))
        (SelfDualPROP.cups P (m + n)) :=
    cups_cast P (Nat.add_comm m n)
  have hL : P.comp (PermPROP.permHom P (SelfDualPROP.interleavePerm (m + n)))
      (P.tensor (P.braid m n) (P.id (m + n))) =
      PermPROP.elimMap P
        ((SelfDualPROP.interleavePerm (m + n)).trans
          (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin (m + n))))) := by
    have h := (PermPROP.elim P).map_comp (SelfDualPROP.interleavePerm (m + n))
      (PermPROP.tensor (PermPROP.braid m n) (PermPROP.id (m + n)))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h
    exact h.symm
  have hR : P.comp (PermPROP.permHom P (SelfDualPROP.interleavePerm (n + m)))
      (P.tensor (P.id (n + m)) (P.braid n m)) =
      PermPROP.elimMap P
        ((SelfDualPROP.interleavePerm (n + m)).trans
          (finEquivTensor (Equiv.refl (Fin (n + m))) (finEquivBraid n m))) := by
    have h := (PermPROP.elim P).map_comp (SelfDualPROP.interleavePerm (n + m))
      (PermPROP.tensor (PermPROP.id (n + m)) (PermPROP.braid n m))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_id, (PermPROP.elim P).map_braid] at h
    exact h.symm
  rw [P.assoc, P.assoc, hL, hR, hcast_cups]
  have hstep :
      P.comp
        (homCast rfl (by omega : (m + n) + (m + n) = (n + m) + (n + m))
          (SelfDualPROP.cups P (m + n)))
        (PermPROP.elimMap P
          ((SelfDualPROP.interleavePerm (n + m)).trans
            (finEquivTensor (Equiv.refl (Fin (n + m))) (finEquivBraid n m)))) =
      P.comp (SelfDualPROP.cups P (m + n))
        (PermPROP.elimMap P
          (homCast (Hom := fun x y => Fin x ≃ Fin y)
            (by omega : (m + n) + (m + n) = (n + m) + (n + m)).symm rfl
            ((SelfDualPROP.interleavePerm (n + m)).trans
              (finEquivTensor (Equiv.refl (Fin (n + m))) (finEquivBraid n m))))) := by
    rw [elimMap_homCast, comp_homCast_mid]
  rw [hstep]
  let π : Equiv.Perm (Fin (m + n)) := (finEquivBraid m n).trans (finCongr (Nat.add_comm n m))
  let eR : Fin ((m + n) + (m + n)) ≃ Fin ((n + m) + (m + n)) :=
    homCast (Hom := fun x y => Fin x ≃ Fin y)
      (by omega : (m + n) + (m + n) = (n + m) + (n + m)).symm rfl
      ((SelfDualPROP.interleavePerm (n + m)).trans
        (finEquivTensor (Equiv.refl (Fin (n + m))) (finEquivBraid n m)))
  have hperm_eq :
      ((SelfDualPROP.interleavePerm (m + n)).trans
        (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin (m + n))))) =
      (SelfDualPROP.blockPerm π).trans eR := by
    ext x
    have hx := x.isLt
    simp only [π, eR, Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finCongr_apply,
      SelfDualPROP.interleavePerm, SelfDualPROP.blockPerm, Equiv.coe_fn_mk,
      finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
    split_ifs <;> omega
  change P.comp (SelfDualPROP.cups P (m + n)) (PermPROP.elimMap P _) =
    P.comp (SelfDualPROP.cups P (m + n)) (PermPROP.elimMap P eR)
  rw [hperm_eq]
  have hc : PermPROP.elimMap P ((SelfDualPROP.blockPerm π).trans eR) =
      P.comp (PermPROP.permHom P (SelfDualPROP.blockPerm π)) (PermPROP.elimMap P eR) :=
    (PermPROP.elim P).map_comp (SelfDualPROP.blockPerm π) eR
  rw [hc, ← P.assoc, SelfDualPROP.cups_comp_blockPerm]

/-- On any `SelfDualPROP P`, compact-closed transposition is a `PROPFunctor P.op P`. -/
def transposeFunctor (P : PROP.{u}) [SelfDualPROP P] : PROPFunctor P.op P where
  map f := propTranspose (P := P) f
  map_id n := propTranspose_id (P := P) n
  map_comp {m n k} f g := by
    let f' : P.Hom n m := f
    let g' : P.Hom k n := g
    exact propTranspose_comp (P := P) g' f'
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    let f' : P.Hom n₁ m₁ := f
    let g' : P.Hom n₂ m₂ := g
    exact propTranspose_tensor (P := P) f' g'
  map_braid m n := propTranspose_braid (P := P) n m

end SelfDualTranspose

/-! #### Derived Generator Identities and BSZ Proposition 5.4 (`cMat A = propTranspose (gMat A)`) -/

namespace IHSp

variable {R : Type u} [CommRing R]

/-- The antipode `[-1]` is self-dagger (`g [-1] = c [-1]`) over every commutative ring `R`. -/
theorem g_scale_neg_one_eq_c :
    gMat (addScale R (-1)) = cMat (addScale R (-1)) := by
  by_cases h : (-1 : R) = 0
  · have h1 : (-1 : R) = 1 := by
      have h0 : (1 : R) = 0 := by
        have := congrArg Neg.neg h
        simpa using this
      rw [h, h0]
    have hs : addScale R (-1) = (1 : Matrix (Fin 1) (Fin 1) R) := by
      rw [h1]
      exact (MatAddPROP.ringBialg R).scale_one
    rw [hs, gMat_one, cMat_one]
  · have hw := w1 (-1 : R) h
    have hsq : addScale R (-1) * addScale R (-1) = (1 : Matrix (Fin 1) (Fin 1) R) := by
      apply Matrix.ext; intro i j; fin_cases i; fin_cases j
      simp [addScale, Matrix.mul_apply]
    calc
      gMat (addScale R (-1))
        = (IHSp R).comp (gMat (addScale R (-1))) ((IHSp R).id 1) :=
          ((IHSp R).comp_id _).symm
      _ = (IHSp R).comp (gMat (addScale R (-1)))
            ((IHSp R).comp (gMat (addScale R (-1))) (cMat (addScale R (-1)))) := by
          rw [hw]
      _ = (IHSp R).comp (gMat (addScale R (-1) * addScale R (-1)))
            (cMat (addScale R (-1))) := by
          rw [← (IHSp R).assoc, ← gMat_mul]
      _ = cMat (addScale R (-1)) := by
          rw [hsq, gMat_one, (IHSp R).id_comp]

/-- `blackCap = (id 1 ⊗ g [-1]) ≫ g wμ ≫ c wη`. -/
theorem blackCap_eq_sub_counit :
    blackCap R =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
        ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R))) := by
  have h := w5_dagger (R := R)
  rw [← g_scale_neg_one_eq_c] at h
  have hsq : addScale R (-1) * addScale R (-1) = (1 : Matrix (Fin 1) (Fin 1) R) := by
    apply Matrix.ext; intro i j; fin_cases i; fin_cases j
    simp [addScale, Matrix.mul_apply]
  have hinv : (IHSp R).comp
      ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
      ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1)))) = (IHSp R).id 2 := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp, ← gMat_mul, hsq, gMat_one, (IHSp R).tensor_id]
  calc
    blackCap R
      = (IHSp R).comp ((IHSp R).id 2) (blackCap R) := ((IHSp R).id_comp _).symm
    _ = (IHSp R).comp
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
          ((IHSp R).comp
            ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1)))) (blackCap R)) := by
        rw [← (IHSp R).assoc, hinv]
    _ = (IHSp R).comp
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
          ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R))) := by
        unfold blackCap
        rw [← h]

/-- Explicit formula for `c wμ` in terms of `blackCup`, `g [-1]`, and `g wμ`. -/
theorem c_addMul_eq :
    cMat (addMul R) =
      (IHSp R).comp (m := 1) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (blackCup R) ((IHSp R).id 1))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
            ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R)))) := by
  have hL : (IHSp R).comp
      ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        (gMat (addUnit R)) ((IHSp R).id 1))
      ((IHSp R).comp (gMat (addMul R)) (cMat (addMul R))) = cMat (addMul R) := by
    rw [← (IHSp R).assoc, gMat_addMul_unit_left, (IHSp R).id_comp]
  rw [← hL, w3, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, w5]
  have hcup : (IHSp R).comp (cMat (addCounit R))
      ((IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))) =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1)))) := by
    unfold blackCup
    rw [(IHSp R).assoc]
  rw [hcup]
  have hten : ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
      ((IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1)))))
      ((IHSp R).id 1)) =
      (IHSp R).comp (m := 1) (n := 3) (k := 3)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1) (blackCup R) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-1))))
          ((IHSp R).id 1)) := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [hten, (IHSp R).assoc]

/-- Bending the white unit via the black cup: `g wη = blackCup ≫ (id 1 ⊗ c wη)`. -/
theorem g_addUnit_eq_cup_c :
    gMat (addUnit R) =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) (cMat (addUnit R))) := by
  have hsc : (IHSp R).comp (gMat (addScale R (-1))) (cMat (addUnit R)) =
      cMat (addUnit R) := by
    rw [g_scale_neg_one_eq_c]
    exact cMat_scale_η (-1)
  have h5 := congrArg (fun f =>
    (IHSp R).comp f
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSp R).id 1) (cMat (addUnit R))))
    (w5 (R := R))
  rw [(IHSp R).assoc, cMat_addMul_unit_right, (IHSp R).comp_id] at h5
  rw [h5]
  unfold blackCup
  simp only [(IHSp R).assoc]
  rw [(IHSp R).tensor_comp, (IHSp R).id_comp, hsc]

/-- Bending a black dot with a black cap gives `c bδ`:
`(g bδ ⊗ id 1) ≫ (id 1 ⊗ blackCap) = c bδ`. -/
theorem g_addComul_cap_eq_c :
    (IHSp R).comp (m := 2) (n := 3) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
          ((IHSp R).id 1) (blackCap R)) =
      cMat (addComul R) := by
  unfold blackCap
  have h2 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0) ((IHSp R).id 1)
      ((IHSp R).comp (cMat (addComul R)) (gMat (addCounit R)))) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (cMat (addComul R)))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) (gMat (addCounit R))) := by
    rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
  rw [h2, ← (IHSp R).assoc, w4, (IHSp R).assoc, gMat_addComul_counit_right, (IHSp R).comp_id]

/-- Sliding a scalar across `blackCup`: `blackCup ≫ (c [k] ⊗ id 1) = blackCup ≫ (id 1 ⊗ g [k])`. -/
theorem blackCup_slide_scale (k : R) :
    (IHSp R).comp (blackCup R)
        ((IHSp R).tensor (cMat (addScale R k)) ((IHSp R).id 1)) =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R k))) := by
  unfold blackCup
  rw [(IHSp R).assoc, w7 k, ← (IHSp R).assoc, cMat_scale_ε k, (IHSp R).assoc]

private theorem cupN_zero (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.cupN P 0 = P.id 0 := by
  unfold SelfDualPROP.cupN SelfDualPROP.cups
  have h : SelfDualPROP.interleavePerm 0 = Equiv.refl (Fin 0) := by ext x; exact x.elim0
  rw [h, PermPROP.permHom_refl, P.id_comp]

private theorem cupN_one (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.cupN P 1 = SelfDualPROP.cup (P := P) := by
  unfold SelfDualPROP.cupN
  have h : SelfDualPROP.interleavePerm 1 = Equiv.refl (Fin 2) := by
    ext x; fin_cases x <;> decide
  rw [h, PermPROP.permHom_refl, P.comp_id]
  change homCast (Nat.add_zero 0) (by omega : 0 + 2 = 1 + 1)
    (P.tensor (P.id 0) (SelfDualPROP.cup (P := P))) = SelfDualPROP.cup (P := P)
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cup (P := P))

private theorem capN_one (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.capN P 1 = SelfDualPROP.cap (P := P) := by
  unfold SelfDualPROP.capN
  have h : (SelfDualPROP.interleavePerm 1).symm = Equiv.refl (Fin 2) := by
    ext x; fin_cases x <;> decide
  rw [h, PermPROP.permHom_refl, P.id_comp]
  change homCast (by omega : 0 + 2 = 1 + 1) (Nat.add_zero 0)
    (P.tensor (P.id 0) (SelfDualPROP.cap (P := P))) = SelfDualPROP.cap (P := P)
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cap (P := P))

private theorem capN_two_eq (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.capN P 2 =
      P.comp (midSwap P 1 1 1 1)
        (P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.cap (P := P))) := by
  unfold SelfDualPROP.capN
  have hc1 : SelfDualPROP.caps P 1 = SelfDualPROP.cap (P := P) := by
    change homCast (by omega : 0 + 2 = 1 + 1) (Nat.add_zero 0)
      (P.tensor (P.id 0) (SelfDualPROP.cap (P := P))) = SelfDualPROP.cap (P := P)
    simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cap (P := P))
  have hc2 : SelfDualPROP.caps P 2 =
      P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.cap (P := P)) := by
    change homCast (by omega : (1 + 1) + 2 = 2 + 2) (Nat.add_zero 0)
      (P.tensor (SelfDualPROP.caps P 1) (SelfDualPROP.cap (P := P))) = _
    rw [hc1, homCast_rfl]
  rw [hc2]
  have hperm :
      homCast (Hom := fun a b => Fin a ≃ Fin b)
        (by omega : 1 + ((1 + 1) + 1) = (1 + 1) + (1 + 1))
        (by omega : 1 + ((1 + 1) + 1) = (1 + 1) + (1 + 1))
        (finEquivTensor (Equiv.refl (Fin 1))
          (finEquivTensor (finEquivBraid 1 1) (Equiv.refl (Fin 1)))) =
      (SelfDualPROP.interleavePerm 2).symm := by
    ext x
    simp only [homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
      finEquivBraid_apply_val, Equiv.refl_apply, SelfDualPROP.interleavePerm,
      Equiv.coe_fn_symm_mk]
    have hx := x.isLt
    split_ifs <;> omega
  have hms : midSwap P 1 1 1 1 =
      PermPROP.permHom P (SelfDualPROP.interleavePerm 2).symm := by
    unfold midSwap
    change _ = PermPROP.elimMap P (SelfDualPROP.interleavePerm 2).symm
    rw [← hperm, elimMap_homCast]
    congr 1
    have h1 := (PermPROP.elim P).map_tensor (PermPROP.id 1)
      (PermPROP.tensor (PermPROP.braid 1 1) (PermPROP.id 1))
    have h2 := (PermPROP.elim P).map_tensor (PermPROP.braid 1 1) (PermPROP.id 1)
    rw [h2, (PermPROP.elim P).map_id, (PermPROP.elim P).map_braid] at h1
    exact h1.symm
  rw [hms]

private theorem transpose_g_addCounit :
    propTranspose (gMat (addCounit R)) = cMat (addCounit R) := by
  apply propTranspose_eq_of_cup_slide
  rw [cupN_one, cupN_zero, (IHSp R).id_comp]
  have hzl : ((IHSp R).tensor ((IHSp R).id 0) (cMat (addCounit R)) : (IHSp R).Hom 0 1) =
      cMat (addCounit R) := by
    simpa [homCast_rfl] using (IHSp R).tensor_zero_left (cMat (addCounit R))
  rw [hzl]
  change (IHSp R).comp (blackCup R)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        (gMat (addCounit R)) ((IHSp R).id 1)) = cMat (addCounit R)
  unfold blackCup
  rw [(IHSp R).assoc, gMat_addComul_counit_left, (IHSp R).comp_id]

private theorem transpose_g_addComul :
    propTranspose (gMat (addComul R)) = cMat (addComul R) := by
  have hc : propTranspose (cMat (addComul R)) = gMat (addComul R) := by
    apply propTranspose_eq_of_cap_slide
    rw [capN_one, capN_two_eq]
    change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addComul R))) (blackCap R) =
      (IHSp R).comp ((IHSp R).tensor (gMat (addComul R)) ((IHSp R).id 2))
        ((IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
          ((IHSp R).tensor (blackCap R) (blackCap R)))
    have hcap2 : (IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
        ((IHSp R).tensor (blackCap R) (blackCap R)) =
        (IHSp R).comp
          ((IHSp R).tensor ((IHSp R).braid 1 1) ((IHSp R).id 2) : (IHSp R).Hom 4 4)
          ((IHSp R).comp
            ((IHSp R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R))
              ((IHSp R).id 1))
            (blackCap R)) := by
      have h1 : ((IHSp R).tensor (blackCap R) (blackCap R) : (IHSp R).Hom 4 0) =
          (IHSp R).comp
            ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
              (blackCap R) ((IHSp R).id 2))
            (blackCap R) := by
        have hzl : ((IHSp R).tensor ((IHSp R).id 0) (blackCap R) : (IHSp R).Hom 2 0) =
            blackCap R := by
          simpa [homCast_rfl] using (IHSp R).tensor_zero_left (blackCap R)
        calc
          ((IHSp R).tensor (blackCap R) (blackCap R) : (IHSp R).Hom 4 0)
            = (IHSp R).comp
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSp R).id 2))
                ((IHSp R).tensor ((IHSp R).id 0) (blackCap R)) := by
              rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
          _ = _ := by rw [hzl]
      have hmid : (IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSp R).id 2)) =
          (IHSp R).comp
            ((IHSp R).tensor ((IHSp R).braid 1 1) ((IHSp R).id 2) : (IHSp R).Hom 4 4)
            ((IHSp R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R))
              ((IHSp R).id 1)) := by
        have hbraid3 : (IHSp R).comp
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSp R).braid 1 1) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
              ((IHSp R).id 1) (blackCap R)) =
            (IHSp R).comp
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).braid 1 1))
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)) := by
          have hb1 : (IHSp R).comp ((IHSp R).braid 1 2)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)) =
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R)) := by
            have hnat' := (IHSp R).braid_natural ((IHSp R).id 1) (blackCap R)
            have hbr10 : (IHSp R).braid 1 0 = (IHSp R).id 1 := by
              simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSp R).toPROP 1
            rw [hbr10, (IHSp R).comp_id] at hnat'
            exact hnat'.symm
          have hhex : (IHSp R).braid 1 2 =
              (IHSp R).comp (m := 3) (n := 3) (k := 3)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).braid 1 1) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).braid 1 1)) := by
            simpa [homCast_rfl] using (IHSp R).braid_hexagon 1 1 1
          rw [← hb1, hhex, ← (IHSp R).assoc, ← (IHSp R).assoc,
            (IHSp R).tensor_comp, (IHSp R).braid_symm, (IHSp R).id_comp, (IHSp R).tensor_id,
            (IHSp R).id_comp]
        have hten := congrArg
          (fun f : (IHSp R).Hom 3 1 => (IHSp R).tensor f ((IHSp R).id 1)) hbraid3
        have hLten : (IHSp R).tensor
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSp R).braid 1 1) ((IHSp R).id 1))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R)))
            ((IHSp R).id 1) =
            (IHSp R).comp
              ((IHSp R).tensor ((IHSp R).braid 1 1) ((IHSp R).id 2) : (IHSp R).Hom 4 4)
              ((IHSp R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                  ((IHSp R).id 1) (blackCap R))
                ((IHSp R).id 1)) := by
          rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
          congr 1
          have ha := (IHSp R).tensor_assoc ((IHSp R).braid 1 1) ((IHSp R).id 1) ((IHSp R).id 1)
          simpa [homCast_rfl, (IHSp R).tensor_id] using ha
        have hRten : (IHSp R).tensor
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).braid 1 1))
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)))
            ((IHSp R).id 1) =
            (IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                (blackCap R) ((IHSp R).id 2)) := by
          rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
          have ha1 := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).braid 1 1) ((IHSp R).id 1)
          have ha2 := (IHSp R).tensor_assoc (blackCap R) ((IHSp R).id 1) ((IHSp R).id 1)
          simp only [homCast_rfl, (IHSp R).tensor_id] at ha1 ha2
          unfold midSwap
          simp only [homCast_rfl]
          rw [ha1, ha2]
        rw [hLten, hRten] at hten
        exact hten.symm
      rw [h1, ← (IHSp R).assoc, hmid, (IHSp R).assoc]
    rw [hcap2, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, gMat_addComul_cocomm,
      ← (IHSp R).assoc]
    have hass : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        (gMat (addComul R)) ((IHSp R).id 2)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (gMat (addComul R)) ((IHSp R).id 1))
          ((IHSp R).id 1) := by
      have h := (IHSp R).tensor_assoc (gMat (addComul R)) ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    rw [hass, (IHSp R).tensor_comp, g_addComul_cap_eq_c, (IHSp R).id_comp]
    unfold blackCap
    rw [← (IHSp R).assoc, ← (IHSp R).assoc]
    congr 1
    exact cMat_addComul_coassoc.symm
  have hinv := congrArg propTranspose hc
  rw [propTranspose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_addScale (k : R) :
    propTranspose (gMat (addScale R k)) = cMat (addScale R k) := by
  have hc : propTranspose (cMat (addScale R k)) = gMat (addScale R k) := by
    apply propTranspose_eq_of_cup_slide
    rw [cupN_one]
    exact blackCup_slide_scale k
  have hinv := congrArg propTranspose hc
  rw [propTranspose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_addUnit :
    propTranspose (gMat (addUnit R)) = cMat (addUnit R) := by
  apply propTranspose_eq_of_cup_slide
  rw [cupN_zero, cupN_one, (IHSp R).id_comp]
  have hzr : ((IHSp R).tensor (gMat (addUnit R)) ((IHSp R).id 0) : (IHSp R).Hom 0 1) =
      gMat (addUnit R) := by
    simpa [homCast_rfl] using (IHSp R).tensor_zero_right (gMat (addUnit R))
  rw [hzr]
  exact g_addUnit_eq_cup_c

private theorem transpose_g_addMul :
    propTranspose (gMat (addMul R)) = cMat (addMul R) := by
  apply propTranspose_eq_of_cap_slide
  rw [capN_one, capN_two_eq]
  change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (gMat (addMul R))) (blackCap R) =
    (IHSp R).comp ((IHSp R).tensor (cMat (addMul R)) ((IHSp R).id 2))
      ((IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
        ((IHSp R).tensor (blackCap R) (blackCap R)))
  let S : (IHSp R).Hom 1 1 := gMat (addScale R (-1))
  have hstep1 : (IHSp R).comp (m := 2) (n := 3) (k := 1)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (cMat (addMul R)) ((IHSp R).id 1))
      ((IHSp R).comp (m := 3) (n := 3) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).braid 1 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (blackCap R) ((IHSp R).id 1))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) (gMat (addMul R)) := by
    rw [c_addMul_eq]
    have htenR : ∀ {a b c : ℕ} (f₁ : (IHSp R).Hom a b) (f₂ : (IHSp R).Hom b c),
        (IHSp R).tensor ((IHSp R).comp f₁ f₂) ((IHSp R).id 1) =
          (IHSp R).comp ((IHSp R).tensor f₁ ((IHSp R).id 1))
            ((IHSp R).tensor f₂ ((IHSp R).id 1)) := fun f₁ f₂ => by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    have hsplit : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).comp (m := 1) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (blackCup R) ((IHSp R).id 1))
          ((IHSp R).comp (m := 3) (n := 3) (k := 2)
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor ((IHSp R).id 1) S) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
              ((IHSp R).id 1) (gMat (addMul R)))))
        ((IHSp R).id 1)) =
        (IHSp R).comp (m := 2) (n := 4) (k := 3)
          ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
            (blackCup R) ((IHSp R).id 2))
          ((IHSp R).comp (m := 4) (n := 4) (k := 3)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
              ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 2)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
              ((IHSp R).id 1)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                (gMat (addMul R)) ((IHSp R).id 1)))) := by
      rw [htenR, htenR]
      congr 1
      · have h := (IHSp R).tensor_assoc (blackCup R) ((IHSp R).id 1) ((IHSp R).id 1)
        simpa [homCast_rfl, (IHSp R).tensor_id] using h
      · congr 1
        · have h1 := (IHSp R).tensor_assoc ((IHSp R).id 1) S ((IHSp R).id 1)
          have h2 := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 1))
            ((IHSp R).id 1)
          have h3 := (IHSp R).tensor_assoc S ((IHSp R).id 1) ((IHSp R).id 1)
          simp only [homCast_rfl, (IHSp R).tensor_id] at h1 h2 h3
          rw [h1, h2, h3]
        · have h := (IHSp R).tensor_assoc ((IHSp R).id 1) (gMat (addMul R)) ((IHSp R).id 1)
          simpa [homCast_rfl] using h
    rw [hsplit]
    have hnat_mul : (IHSp R).comp
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSp R).id 1))
        ((IHSp R).braid 1 1) =
        (IHSp R).comp ((IHSp R).braid 2 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R))) :=
      (IHSp R).braid_natural (gMat (addMul R)) ((IHSp R).id 1)
    have hnat_S : (IHSp R).comp
        ((IHSp R).tensor S ((IHSp R).id 2) : (IHSp R).Hom 3 3) ((IHSp R).braid 2 1) =
        (IHSp R).comp ((IHSp R).braid 2 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 1))) := by
      have ha1 := (IHSp R).tensor_assoc S ((IHSp R).id 1) ((IHSp R).id 1)
      simp only [homCast_rfl, (IHSp R).tensor_id] at ha1
      rw [← ha1]
      exact (IHSp R).braid_natural ((IHSp R).tensor S ((IHSp R).id 1)) ((IHSp R).id 1)
    have hsnake : (IHSp R).comp (m := 2) (n := 4) (k := 2)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
          (blackCup R) ((IHSp R).id 2))
        ((IHSp R).comp (m := 4) (n := 4) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
            ((IHSp R).id 1) ((IHSp R).braid 2 1))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSp R).id 2))) =
        (IHSp R).braid 1 1 := by
      have hhex : (IHSp R).braid 2 1 =
          (IHSp R).comp (m := 3) (n := 3) (k := 3)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSp R).braid 1 1) ((IHSp R).id 1)) := by
        have h := (IHSp R).braid_hexagon 1 1 1
        have hs := (IHSp R).braid_symm 2 1
        have h1 : (IHSp R).comp ((IHSp R).braid 1 2)
            ((IHSp R).comp (m := 3) (n := 3) (k := 3)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).braid 1 1))
              ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSp R).braid 1 1) ((IHSp R).id 1))) =
            (IHSp R).id 3 := by
          simp only [homCast_rfl] at h
          rw [h, (IHSp R).assoc,
            ← (IHSp R).assoc ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1)),
            (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).braid_symm, (IHSp R).tensor_id,
            (IHSp R).id_comp, (IHSp R).tensor_comp, (IHSp R).braid_symm, (IHSp R).id_comp,
            (IHSp R).tensor_id]
        calc
          (IHSp R).braid 2 1
            = (IHSp R).comp ((IHSp R).braid 2 1) ((IHSp R).id 3) := ((IHSp R).comp_id _).symm
          _ = (IHSp R).comp ((IHSp R).braid 2 1)
                ((IHSp R).comp ((IHSp R).braid 1 2)
                  ((IHSp R).comp (m := 3) (n := 3) (k := 3)
                    ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                      ((IHSp R).id 1) ((IHSp R).braid 1 1))
                    ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                      ((IHSp R).braid 1 1) ((IHSp R).id 1)))) := by
              rw [h1]
          _ = _ := by rw [← (IHSp R).assoc, hs, (IHSp R).id_comp]
      have hsnake1 : (IHSp R).comp (m := 1) (n := 3) (k := 1)
          ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (blackCup R) ((IHSp R).id 1))
          ((IHSp R).comp (m := 3) (n := 3) (k := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSp R).id 1))) =
          (IHSp R).id 1 := by
        have hcup_s : (IHSp R).comp (blackCup R) ((IHSp R).braid 1 1) = blackCup R :=
          SelfDualPROP.cup_symm (P := (IHSp R).toPROP)
        have hnat : (IHSp R).comp (m := 3) (n := 3) (k := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSp R).id 1)) =
            (IHSp R).comp (m := 3) (n := 3) (k := 1)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSp R).braid 1 1) ((IHSp R).id 1))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R)) := by
          have hb1 : (IHSp R).comp ((IHSp R).braid 1 2)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)) =
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSp R).id 1) (blackCap R)) := by
            have hnat' := (IHSp R).braid_natural ((IHSp R).id 1) (blackCap R)
            have hbr10 : (IHSp R).braid 1 0 = (IHSp R).id 1 := by
              simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSp R).toPROP 1
            rw [hbr10, (IHSp R).comp_id] at hnat'
            exact hnat'.symm
          have hhex' : (IHSp R).braid 1 2 =
              (IHSp R).comp (m := 3) (n := 3) (k := 3)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).braid 1 1) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).braid 1 1)) := by
            simpa [homCast_rfl] using (IHSp R).braid_hexagon 1 1 1
          rw [← hb1, hhex', ← (IHSp R).assoc, ← (IHSp R).assoc,
            (IHSp R).tensor_comp, (IHSp R).braid_symm, (IHSp R).id_comp, (IHSp R).tensor_id,
            (IHSp R).id_comp]
        rw [hnat, ← (IHSp R).assoc, (IHSp R).tensor_comp, hcup_s, (IHSp R).id_comp]
        exact SelfDualPROP.cap_cup (P := (IHSp R).toPROP)
      rw [hhex]
      have ha_t1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSp R).id 1)
          ((IHSp R).comp (m := 3) (n := 3) (k := 3)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSp R).braid 1 1) ((IHSp R).id 1)))) =
          (IHSp R).comp (m := 4) (n := 4) (k := 4)
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 2) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).braid 1 1))
              ((IHSp R).id 1)) := by
        rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
        congr 1
        · have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) ((IHSp R).braid 1 1)
          simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
        · have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).braid 1 1) ((IHSp R).id 1)
          simpa [homCast_rfl] using h.symm
      rw [ha_t1, ← (IHSp R).assoc, ← (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
      have hslide : ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
            (blackCup R) ((IHSp R).braid 1 1)) =
          (IHSp R).comp ((IHSp R).braid 1 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (blackCup R) ((IHSp R).id 1))
              ((IHSp R).id 1)) := by
        have h1 : ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSp R).braid 1 1)) =
            (IHSp R).comp
              ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 0) ((IHSp R).braid 1 1))
              ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                (blackCup R) ((IHSp R).id 2)) := by
          rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
        have h2 : ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 0) ((IHSp R).braid 1 1)) =
            (IHSp R).braid 1 1 := by
          simpa [homCast_rfl] using (IHSp R).tensor_zero_left ((IHSp R).braid 1 1)
        have h3 : ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSp R).id 2)) =
            (IHSp R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (blackCup R) ((IHSp R).id 1))
              ((IHSp R).id 1) := by
          have h := (IHSp R).tensor_assoc (blackCup R) ((IHSp R).id 1) ((IHSp R).id 1)
          simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
        rw [h1, h2, h3]
      have hcap_ass : ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSp R).id 2)) =
          (IHSp R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSp R).id 1))
            ((IHSp R).id 1) := by
        have h := (IHSp R).tensor_assoc (blackCap R) ((IHSp R).id 1) ((IHSp R).id 1)
        simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
      rw [hslide, hcap_ass, (IHSp R).assoc, (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).id_comp,
        hsnake1, (IHSp R).tensor_id, (IHSp R).comp_id]
    calc
      (IHSp R).comp (m := 2) (n := 3) (k := 1)
          ((IHSp R).comp (m := 2) (n := 4) (k := 3)
            ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSp R).id 2))
            ((IHSp R).comp (m := 4) (n := 4) (k := 3)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 2)))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
                ((IHSp R).id 1)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  (gMat (addMul R)) ((IHSp R).id 1)))))
          ((IHSp R).comp (m := 3) (n := 3) (k := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSp R).id 1) ((IHSp R).braid 1 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSp R).id 1)))
        = (IHSp R).comp (m := 2) (n := 4) (k := 1)
            ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSp R).id 2))
            ((IHSp R).comp (m := 4) (n := 4) (k := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 2)))
              ((IHSp R).comp (m := 4) (n := 3) (k := 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSp R).id 1)
                  ((IHSp R).comp ((IHSp R).braid 2 1)
                    ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                      ((IHSp R).id 1) (gMat (addMul R)))))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                  (blackCap R) ((IHSp R).id 1)))) := by
          simp only [(IHSp R).assoc]
          congr 2
          rw [← (IHSp R).assoc ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) _ _),
            (IHSp R).tensor_comp, (IHSp R).id_comp, hnat_mul]
      _ = (IHSp R).comp (m := 2) (n := 4) (k := 1)
            ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSp R).id 2))
            ((IHSp R).comp (m := 4) (n := 4) (k := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSp R).id 1) ((IHSp R).braid 2 1))
              ((IHSp R).comp (m := 4) (n := 3) (k := 1)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 2)
                  ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                  (blackCap R) ((IHSp R).id 1)))) := by
          congr 1
          have h1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSp R).id 1)
              ((IHSp R).comp ((IHSp R).braid 2 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 1) (gMat (addMul R))))) =
              (IHSp R).comp (m := 4) (n := 4) (k := 3)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSp R).id 1) ((IHSp R).braid 2 1))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 2) (gMat (addMul R))) := by
            rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
            congr 1
            have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) (gMat (addMul R))
            simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
          rw [h1, ← (IHSp R).assoc, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp,
            hnat_S]
          have h2 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSp R).id 1)
              ((IHSp R).comp ((IHSp R).braid 2 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).tensor S ((IHSp R).id 1))))) =
              (IHSp R).comp (m := 4) (n := 4) (k := 4)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSp R).id 1) ((IHSp R).braid 2 1))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 2) ((IHSp R).tensor S ((IHSp R).id 1))) := by
            rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
            congr 1
            have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1)
              ((IHSp R).tensor S ((IHSp R).id 1))
            simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
          rw [h2, (IHSp R).assoc, (IHSp R).assoc]
          congr 1
          rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp]
      _ = (IHSp R).comp
            ((IHSp R).comp (m := 2) (n := 4) (k := 2)
              ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                (blackCup R) ((IHSp R).id 2))
              ((IHSp R).comp (m := 4) (n := 4) (k := 2)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSp R).id 1) ((IHSp R).braid 2 1))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSp R).id 2))))
            ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))) := by
          have hswap : (IHSp R).comp (m := 4) (n := 3) (k := 1)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                ((IHSp R).id 2)
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))))
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)) =
              (IHSp R).comp (m := 4) (n := 2) (k := 1)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSp R).id 2))
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))) := by
            rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
            have hzl : ((IHSp R).tensor ((IHSp R).id 0)
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))) :
                (IHSp R).Hom 2 1) =
                (IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R)) := by
              simpa [homCast_rfl] using (IHSp R).tensor_zero_left
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R)))
            conv_rhs => rw [← hzl]
            rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
          rw [hswap]
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp ((IHSp R).braid 1 1)
            ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) (gMat (addMul R))) := by
          rw [hsnake]
      _ = (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) (gMat (addMul R)) := by
          rw [← (IHSp R).assoc, ← (IHSp R).braid_natural, (IHSp R).assoc, gMat_addMul_comm]
  have hRHS : (IHSp R).comp ((IHSp R).tensor (cMat (addMul R)) ((IHSp R).id 2))
      ((IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
        ((IHSp R).tensor (blackCap R) (blackCap R))) =
      (IHSp R).comp (m := 3) (n := 2) (k := 0)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) (gMat (addMul R)))
          ((IHSp R).id 1))
        (blackCap R) := by
    have h1 : ((IHSp R).tensor (blackCap R) (blackCap R) : (IHSp R).Hom 4 0) =
        (IHSp R).comp
          ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSp R).id 2))
          (blackCap R) := by
      have hzl : ((IHSp R).tensor ((IHSp R).id 0) (blackCap R) : (IHSp R).Hom 2 0) =
          blackCap R := by
        simpa [homCast_rfl] using (IHSp R).tensor_zero_left (blackCap R)
      calc
        ((IHSp R).tensor (blackCap R) (blackCap R) : (IHSp R).Hom 4 0)
          = (IHSp R).comp
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                (blackCap R) ((IHSp R).id 2))
              ((IHSp R).tensor ((IHSp R).id 0) (blackCap R)) := by
            rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
        _ = _ := by rw [hzl]
    have h2 : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        (cMat (addMul R)) ((IHSp R).id 2)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (cMat (addMul R)) ((IHSp R).id 1))
          ((IHSp R).id 1) := by
      have h := (IHSp R).tensor_assoc (cMat (addMul R)) ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    have h3 : (midSwap (IHSp R).toPROP 1 1 1 1 : (IHSp R).Hom 4 4) =
        (IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).braid 1 1))
          ((IHSp R).id 1) := by
      unfold midSwap
      have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).braid 1 1) ((IHSp R).id 1)
      simpa [homCast_rfl] using h.symm
    have h4 : ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
        (blackCap R) ((IHSp R).id 2)) =
        (IHSp R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (blackCap R) ((IHSp R).id 1))
          ((IHSp R).id 1) := by
      have h := (IHSp R).tensor_assoc (blackCap R) ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    rw [h1, h2, h3, h4, ← (IHSp R).assoc, ← (IHSp R).assoc,
      (IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).id_comp,
      (IHSp R).assoc ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (cMat (addMul R)) ((IHSp R).id 1)), hstep1]
  rw [hRHS, blackCap_eq_sub_counit]
  have hSμ : (IHSp R).comp ((IHSp R).tensor S S) (gMat (addMul R)) =
      (IHSp R).comp (gMat (addMul R)) S := gMat_scale_μ (-1)
  have hL : (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (gMat (addMul R)))
      ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S)
        ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R)))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((IHSp R).tensor S S) : (IHSp R).Hom 3 3)
        ((IHSp R).comp (m := 3) (n := 2) (k := 0)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R)))
          ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R)))) := by
    rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, ← hSμ,
      ← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).assoc]
  have hR : (IHSp R).comp (m := 3) (n := 2) (k := 0)
      ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) (gMat (addMul R)))
        ((IHSp R).id 1))
      ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S)
        ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R)))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((IHSp R).tensor S S) : (IHSp R).Hom 3 3)
        ((IHSp R).comp (m := 3) (n := 2) (k := 0)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (gMat (addMul R)) ((IHSp R).id 1))
          ((IHSp R).comp (gMat (addMul R)) (cMat (addUnit R)))) := by
    have ha := (IHSp R).tensor_assoc ((IHSp R).id 1) S S
    simp only [homCast_rfl] at ha
    rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp,
      ← (IHSp R).comp_id S, ← (IHSp R).tensor_comp, (IHSp R).comp_id, ha, (IHSp R).assoc]
  rw [hL, hR]
  simp only [← (IHSp R).assoc]
  rw [(IHSp R).assoc _ ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
      ((IHSp R).id 1) (gMat (addMul R))),
    (IHSp R).assoc _ ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
      (gMat (addMul R)) ((IHSp R).id 1)),
    gMat_addMul_assoc]

/-- **BSZ Proposition 5.4 (matrices)**: for every matrix `A : Matrix (Fin n) (Fin m) R`,
its cograph equals the compact-closed transpose of its graph: `cMat A = propTranspose (gMat A)`. -/
theorem c_eq_transpose_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    cMat A = propTranspose (gMat A) := by
  let Fop : PROPFunctor (MatAddPROP R) (IHSp R).toPROP.op := (c R).op
  let Gop : PROPFunctor (MatAddPROP R) (IHSp R).toPROP.op :=
    ((g R).op.comp (transposeFunctor (IHSp R).toPROP)).op
  let B : RingBialgInPROP R (IHSp R).toPROP.op := (MatAddPROP.ringBialg R).map Fop
  have hF : Fop = MatAddPROP.elim B :=
    MatAddPROP.elim_unique_eq B Fop rfl rfl rfl rfl (fun _ => rfl)
  have hG : Gop = MatAddPROP.elim B :=
    MatAddPROP.elim_unique_eq B Gop
      transpose_g_addMul transpose_g_addUnit transpose_g_addComul transpose_g_addCounit
      transpose_g_addScale
  have hFG : Fop = Gop := hF.trans hG.symm
  exact congrArg (fun K : PROPFunctor (MatAddPROP R) (IHSp R).toPROP.op => K.map A) hFG

/-- Dual form of BSZ Proposition 5.4: `gMat A = propTranspose (cMat A)`. -/
theorem g_eq_transpose_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    gMat A = propTranspose (cMat A) := by
  rw [c_eq_transpose_g, propTranspose_transpose]

/-- **BSZ Proposition 5.4 (all morphisms)**: on every morphism of `IHSp R`, the dagger coincides
with the compact-closed transpose (`f† = propTranspose f`). -/
theorem dagger_eq_transpose {m n : ℕ} (f : (IHSp R).Hom m n) :
    (IHSp R).dagger f = propTranspose f := by
  refine Quot.inductionOn (motive := fun (q : (IHSp R).Hom m n) =>
    (IHSp R).dagger q = propTranspose q) f fun t => ?_
  change (IHSp R).dagger ((proj R).map t) = propTranspose ((proj R).map t)
  refine CoprodPROP.inductionOn
    (motive := fun t => (IHSp R).dagger ((proj R).map t) = propTranspose ((proj R).map t))
    (fun A => by
      let A' : Matrix (Fin _) (Fin _) R := A
      change cMat A' = propTranspose (gMat A')
      exact c_eq_transpose_g A')
    (fun A => by
      let A' : Matrix (Fin _) (Fin _) R := A
      change gMat A' = propTranspose (cMat A')
      exact g_eq_transpose_c A')
    (fun k => by
      have h1 : (proj R).map ((IHPreBase R).id k) = (IHSp R).id k := (proj R).map_id k
      rw [h1, (IHSp R).dagger_id, propTranspose_id])
    (fun {a b c f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreBase R).comp f₁ f₂) =
          (IHSp R).comp ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_comp f₁ f₂
      rw [h1, (IHSp R).dagger_comp, ih₁, ih₂, propTranspose_comp])
    (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreBase R).tensor f₁ f₂) =
          (IHSp R).tensor ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_tensor f₁ f₂
      rw [h1, (IHSp R).dagger_tensor, ih₁, ih₂, propTranspose_tensor])
    (fun a b => by
      have h1 : (proj R).map ((IHPreBase R).braid a b) = (IHSp R).braid a b :=
        (proj R).map_braid a b
      rw [h1, (IHSp R).dagger_braid, propTranspose_braid]) t

/-! ### 4. Elementary Shear Cancellation `(D9)`, Black Special `(D11)`, and `zero_copy_absorb` -/

/-- The `2 × 2` lower-triangular elementary shear matrix `![![1, 0], ![r, 1]]`. -/
def shearMat (R : Type u) [CommRing R] (r : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, 0; r, 1]

private theorem shearMat_eq_comp (r : R) :
    shearMat R r =
      addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addMul R) *
        (addTensor (1 : Matrix (Fin 1) (Fin 1) R)
          (addTensor (addScale R r) (1 : Matrix (Fin 1) (Fin 1) R)) *
        addTensor (addComul R) (1 : Matrix (Fin 1) (Fin 1) R)) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMat, addMul, addComul, addScale, addTensor_apply_val, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_three]

private theorem shearMat_neg_mul (r : R) : shearMat R (-r) * shearMat R r = 1 := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem blackCup_c_addComul_eq_g :
    (IHSp R).comp (m := 1) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
          ((IHSp R).id 1) (blackCup R))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1)) =
      gMat (addComul R) := by
  unfold blackCup
  have h1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1)
      ((IHSp R).comp (cMat (addCounit R)) (gMat (addComul R)))) =
      (IHSp R).comp (m := 1) (n := 2) (k := 3)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 1) (cMat (addCounit R)))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) (gMat (addComul R))) := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [h1, (IHSp R).assoc, w4_dagger, ← (IHSp R).assoc, cMat_addComul_counit_right, (IHSp R).id_comp]

/-- Cograph of a `2 × 2` elementary shear equals the graph of its inverse shear:
`cMat (shearMat R r) = gMat (shearMat R (-r))`. -/
theorem c_shearMat_eq_g_neg (r : R) :
    cMat (shearMat R r) = gMat (shearMat R (-r)) := by
  have hL : cMat (shearMat R r) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) (cMat (addMul R)))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor (cMat (addScale R r)) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSp R).id 1))) := by
    rw [shearMat_eq_comp r, cMat_mul, cMat_mul, cMat_addTensor, cMat_addTensor, cMat_addTensor,
      cMat_addTensor, cMat_one]
  have hR : gMat (shearMat R (-r)) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSp R).id 1))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor (gMat (addScale R (-r))) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R)))) := by
    rw [shearMat_eq_comp (-r), gMat_mul, gMat_mul, gMat_addTensor, gMat_addTensor, gMat_addTensor,
      gMat_addTensor, gMat_one, (IHSp R).assoc]
  rw [hL, hR, c_addMul_eq]
  let S : (IHSp R).Hom 1 1 := gMat (addScale R (-1))
  have htenL : ∀ {a b c : ℕ} (f₁ : (IHSp R).Hom a b) (f₂ : (IHSp R).Hom b c),
      (IHSp R).tensor ((IHSp R).id 1) ((IHSp R).comp f₁ f₂) =
        (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) f₁)
          ((IHSp R).tensor ((IHSp R).id 1) f₂) := fun f₁ f₂ => by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [htenL, htenL]
  have ha1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 3) ((IHSp R).id 1)
      ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1) (blackCup R) ((IHSp R).id 1))) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
        ((IHSp R).id 1) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) (blackCup R) ((IHSp R).id 1)
    simpa [homCast_rfl] using h.symm
  have ha2 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSp R).id 1)
      ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor ((IHSp R).id 1) S) ((IHSp R).id 1))) =
      (IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
        ((IHSp R).id 1) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S)
      ((IHSp R).id 1)
    simpa [homCast_rfl] using h.symm
  have ha3 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSp R).id 1)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((IHSp R).id 1) (gMat (addMul R)))) =
      (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSp R).id 2) (gMat (addMul R)) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) (gMat (addMul R))
    simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
  have ha4 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) ((IHSp R).id 1)
      ((IHSp R).tensor (cMat (addScale R r)) ((IHSp R).id 1))) =
      (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r))) ((IHSp R).id 1) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) (cMat (addScale R r)) ((IHSp R).id 1)
    simpa [homCast_rfl] using h.symm
  -- Swap `(id 2 ⊗ g wμ)` past `((id 1 ⊗ c [r]) ≫ c bδ) ⊗ id 1`.
  have hpush : (IHSp R).comp (m := 4) (n := 3) (k := 2)
      ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSp R).id 2) (gMat (addMul R)))
      ((IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r))) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1))) =
      (IHSp R).comp (m := 4) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
              (cMat (addComul R)))
            ((IHSp R).id 1))
          ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) (gMat (addMul R))) := by
    have hcomp_left : (IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r))) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSp R).id 1) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    rw [hcomp_left, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
    have hL2 : (IHSp R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSp R).id 1))
        ((IHSp R).id 1) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSp R).id 2) := by
      have h := (IHSp R).tensor_assoc
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r))) (cMat (addComul R)))
        ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h
    rw [hL2, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
  -- Core `1 ⟶ 2` identity on wire 0:
  have hcore : (IHSp R).comp (m := 1) (n := 3) (k := 2)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
      ((IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSp R).id 1))) =
      (IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))) := by
    have hsplit_c : ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
          (cMat (addComul R)))
        ((IHSp R).id 1)) =
        (IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor (cMat (addScale R r)) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSp R).id 1)) := by
      rw [ha4, (IHSp R).tensor_comp, (IHSp R).id_comp]
    have hslide : (IHSp R).comp (blackCup R)
        ((IHSp R).tensor (cMat (addScale R r)) S) =
        (IHSp R).comp (blackCup R)
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))) := by
      have hfac : ((IHSp R).tensor (cMat (addScale R r)) S) =
          (IHSp R).comp ((IHSp R).tensor (cMat (addScale R r)) ((IHSp R).id 1))
            ((IHSp R).tensor ((IHSp R).id 1) S) := by
        rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
      have hmul : addScale R (-1) * addScale R r = addScale R (-r) := by
        apply Matrix.ext; intro i j; fin_cases i; fin_cases j
        simp [addScale, Matrix.mul_apply]
      rw [hfac, ← (IHSp R).assoc, blackCup_slide_scale r, (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).id_comp, ← gMat_mul, hmul]
    have hmid : (IHSp R).comp (m := 3) (n := 3) (k := 3)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor (cMat (addScale R r)) ((IHSp R).id 1))) =
        (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor (cMat (addScale R r)) S) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).tensor_comp,
        (IHSp R).id_comp, (IHSp R).comp_id]
    rw [hsplit_c, ← (IHSp R).assoc ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) _ _),
      hmid, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, hslide]
    have hpull : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1)
        ((IHSp R).comp (blackCup R)
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))))) =
        (IHSp R).comp (m := 1) (n := 3) (k := 3)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).id 2) (gMat (addScale R (-r)))) := by
      rw [htenL]
      congr 1
      have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) (gMat (addScale R (-r)))
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    rw [hpull, (IHSp R).assoc]
    have hcomm : (IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).id 2) (gMat (addScale R (-r))))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSp R).id 1)) =
        (IHSp R).comp (m := 3) (n := 2) (k := 2)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSp R).id 1))
          ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))) := by
      rw [(IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id,
        (IHSp R).comp_id, (IHSp R).id_comp]
    rw [hcomm, ← (IHSp R).assoc, blackCup_c_addComul_eq_g]
  -- Assemble using `ha1, ha2, ha3, ha4, hpush, hcore`.
  rw [ha1, ha2, ha3, ha4]
  calc
    (IHSp R).comp
        ((IHSp R).comp
          ((IHSp R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
            ((IHSp R).id 1))
          ((IHSp R).comp
            ((IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
              ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
              ((IHSp R).id 2) (gMat (addMul R)))))
        ((IHSp R).comp
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r))) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSp R).id 1)))
      = (IHSp R).comp
          ((IHSp R).comp
            ((IHSp R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
                ((IHSp R).id 1) (blackCup R))
              ((IHSp R).id 1))
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
                ((IHSp R).id 1))
              ((IHSp R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) (cMat (addScale R r)))
                    (cMat (addComul R)))
                  ((IHSp R).id 1))
                ((IHSp R).id 1))))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R))) := by
        rw [(IHSp R).assoc, (IHSp R).assoc, hpush, ← (IHSp R).assoc, ← (IHSp R).assoc,
          ← (IHSp R).assoc]
    _ = (IHSp R).comp
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))))
            ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) (gMat (addMul R))) := by
        rw [(IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).id_comp, hcore]
    _ = _ := by
        have htenR : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))))
            ((IHSp R).id 1)) =
            (IHSp R).comp (m := 2) (n := 3) (k := 3)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (gMat (addComul R)) ((IHSp R).id 1))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).tensor (gMat (addScale R (-r))) ((IHSp R).id 1))) := by
          have hassoc :
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).tensor (gMat (addScale R (-r))) ((IHSp R).id 1))) =
                (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).tensor ((IHSp R).id 1) (gMat (addScale R (-r)))) ((IHSp R).id 1) := by
            have h := (IHSp R).tensor_assoc ((IHSp R).id 1) (gMat (addScale R (-r))) ((IHSp R).id 1)
            simpa [homCast_rfl] using h.symm
          rw [hassoc, (IHSp R).tensor_comp, (IHSp R).id_comp]
        rw [htenR, (IHSp R).assoc]

/-- **(D9) Elementary shear cancellation**: `gMat (shearMat R r) ≫ cMat (shearMat R r) = id 2`. -/
theorem shear_cancel (r : R) :
    (IHSp R).comp (gMat (shearMat R r)) (cMat (shearMat R r)) = (IHSp R).id 2 := by
  rw [c_shearMat_eq_g_neg, ← gMat_mul, shearMat_neg_mul, gMat_one]

private theorem exists_equiv_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∃ (k : ℕ) (e : Fin n ≃ Fin (2 + k)),
      e j = Fin.castAdd k (0 : Fin 2) ∧ e i = Fin.castAdd k (1 : Fin 2) := by
  have hn : 2 ≤ n := by
    by_contra h
    have hi := i.isLt
    have hj := j.isLt
    exact hij (Fin.ext (by omega))
  refine ⟨n - 2, ?_⟩
  have hk : 2 + (n - 2) = n := by omega
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hp01 : p0 ≠ p1 := fun h => by have := congrArg Fin.val h; simp [p0, p1] at this
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap j p0
  have hσ₁j : σ₁ j = p0 := Equiv.swap_apply_left j p0
  have hσ₁i_ne : σ₁ i ≠ p0 := by
    intro h
    exact hij (σ₁.injective (h.trans hσ₁j.symm))
  let σ₂ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i) p1
  have hσ₂0 : σ₂ p0 = p0 := Equiv.swap_apply_of_ne_of_ne hσ₁i_ne.symm hp01
  have hσ₂i : σ₂ (σ₁ i) = p1 := Equiv.swap_apply_left (σ₁ i) p1
  let e : Fin n ≃ Fin (2 + (n - 2)) := (σ₁.trans σ₂).trans (finCongr hk.symm)
  refine ⟨e, ?_, ?_⟩
  · apply Fin.ext
    simp [e, hσ₁j, hσ₂0, p0]
  · apply Fin.ext
    simp [e, hσ₂i, p1]

/-- Cograph of any elementary transvection `transvection i j r` (`i ≠ j`) equals the graph of its
inverse transvection `transvection i j (-r)`. -/
theorem c_transvection_eq_g_neg {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : R) :
    cMat (Matrix.transvection i j r) = gMat (Matrix.transvection i j (-r)) := by
  obtain ⟨k, e, hej, hei⟩ := exists_equiv_pair hij
  have hsplit_fin : ∀ x : Fin (2 + k),
      (∃ x₁ : Fin 2, x = Fin.castAdd k x₁) ∨ (∃ x₂ : Fin k, x = Fin.natAdd 2 x₂) :=
    Fin.addCases (fun x₁ => Or.inl ⟨x₁, rfl⟩) (fun x₂ => Or.inr ⟨x₂, rfl⟩)
  have hconj : ∀ s : R,
      Matrix.transvection i j s =
        permMatrix R e.symm *
          (addTensor (shearMat R s) (1 : Matrix (Fin k) (Fin k) R) * permMatrix R e) := by
    intro s
    apply Matrix.ext; intro a b
    rw [permMatrix_mul_left, mul_permMatrix, Equiv.symm_symm]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    rcases hsplit_fin (e a) with ⟨a₁, hae⟩ | ⟨a₂, hae⟩ <;>
      rcases hsplit_fin (e b) with ⟨b₁, hbe⟩ | ⟨b₂, hbe⟩
    · rw [hae, hbe, addTensor_apply_castAdd_castAdd]
      fin_cases a₁ <;> fin_cases b₁
      · have ha : a ≠ i := fun h => by
          subst h; rw [hei] at hae; have := congrArg Fin.val hae; simp at this
        have hab : a = b := e.injective (hae.trans hbe.symm)
        subst hab
        simp [shearMat, ha.symm]
      · have ha : a ≠ i := fun h => by
          subst h; rw [hei] at hae; have := congrArg Fin.val hae; simp at this
        have hab : a ≠ b := fun h => by
          subst h; have := congrArg Fin.val (hae.symm.trans hbe); simp at this
        simp [shearMat, ha.symm, hab]
      · have ha : a = i := e.injective (hae.trans hei.symm)
        have hb : b = j := e.injective (hbe.trans hej.symm)
        subst ha; subst hb
        simp [shearMat, hij]
      · have hb : b ≠ j := fun h => by
          subst h; rw [hej] at hbe; have := congrArg Fin.val hbe; simp at this
        have hab : a = b := e.injective (hae.trans hbe.symm)
        subst hab
        simp [shearMat, hb.symm]
    · rw [hae, hbe, addTensor_apply_castAdd_natAdd]
      have hab : a ≠ b := fun h => by
        subst h; have := congrArg Fin.val (hae.symm.trans hbe); simp at this; omega
      have hb : b ≠ j := fun h => by
        subst h; rw [hej] at hbe; have := congrArg Fin.val hbe; simp at this; omega
      simp [hab, hb.symm]
    · rw [hae, hbe, addTensor_apply_natAdd_castAdd]
      have hab : a ≠ b := fun h => by
        subst h; have := congrArg Fin.val (hae.symm.trans hbe); simp at this; omega
      have ha : a ≠ i := fun h => by
        subst h; rw [hei] at hae; have := congrArg Fin.val hae; simp at this; omega
      simp [hab, ha.symm]
    · rw [hae, hbe, addTensor_apply_natAdd_natAdd, Matrix.one_apply]
      have ha : a ≠ i := fun h => by
        subst h; rw [hei] at hae; have := congrArg Fin.val hae; simp at this; omega
      have heq : (a = b) ↔ (a₂ = b₂) := by
        constructor
        · intro h; subst h
          exact Fin.ext (by have := congrArg Fin.val (hae.symm.trans hbe); simp at this; omega)
        · intro h; subst h; exact e.injective (hae.trans hbe.symm)
      simp [ha.symm, heq]
  rw [hconj r, hconj (-r), cMat_mul, cMat_mul, cMat_permMatrix, cMat_permMatrix, Equiv.symm_symm,
    cMat_addTensor, c_shearMat_eq_g_neg, cMat_one, ← gMat_one k, ← gMat_addTensor,
    ← gMat_mul, ← gMat_mul, Matrix.mul_assoc]

/-- Cancellation of any elementary transvection `transvection i j r` (`i ≠ j`):
`gMat (transvection i j r) ≫ cMat (transvection i j r) = id n`. -/
theorem transvection_cancel {n : ℕ} {i j : Fin n} (hij : i ≠ j) (r : R) :
    (IHSp R).comp (gMat (Matrix.transvection i j r)) (cMat (Matrix.transvection i j r)) =
      (IHSp R).id n := by
  rw [c_transvection_eq_g_neg hij r, ← gMat_mul,
    Matrix.transvection_mul_transvection_same i j hij (-r) r, neg_add_cancel,
    Matrix.transvection_zero, gMat_one]

/-- **(D11) Black special law**: `gMat (addComul R) ≫ cMat (addComul R) = id 1`. -/
theorem black_special :
    (IHSp R).comp (gMat (addComul R)) (cMat (addComul R)) = (IHSp R).id 1 := by
  have hfac : addComul R =
      shearMat R 1 * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [addComul, shearMat, addUnit, addTensor_apply_val, Matrix.mul_apply, Matrix.one_apply]
  rw [hfac, gMat_mul, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (gMat (shearMat R 1)),
    shear_cancel 1, (IHSp R).id_comp, gMat_addTensor, cMat_addTensor, gMat_one, cMat_one,
    (IHSp R).tensor_comp, (IHSp R).id_comp, w2]
  simpa [homCast_rfl] using (IHSp R).tensor_zero_right ((IHSp R).id 1)

/-- Zero-copy absorption: `g bδ ≫ (id 1 ⊗ c wη) = c wη ≫ g wη`. -/
theorem zero_copy_absorb :
    (IHSp R).comp (gMat (addComul R))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) (cMat (addUnit R))) =
      (IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
  have hleft :
      (IHSp R).comp (gMat (addComul R))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (cMat (addUnit R)) ((IHSp R).id 1)) =
        (IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
    have hsc0 : addScale R 0 = addUnit R * addCounit R := by
      apply Matrix.ext; intro i j; fin_cases i; fin_cases j
      simp [addScale, addUnit, addCounit, Matrix.mul_apply]
    have hεη : (IHSp R).comp (cMat (addCounit R)) (cMat (addUnit R)) = (IHSp R).id 0 := by
      rw [← cMat_mul]
      have h : addCounit R * addUnit R = (1 : Matrix (Fin 0) (Fin 0) R) := by
        apply Matrix.ext; intro i _; exact i.elim0
      rw [h, cMat_one]
    have h7 := w7 (R := R) 0
    rw [hsc0, gMat_mul, cMat_mul] at h7
    have hpost := congrArg (fun f =>
      (IHSp R).comp f
        ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (cMat (addUnit R)) ((IHSp R).id 1))) h7
    have hLHS :
        (IHSp R).comp
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor ((IHSp R).comp (cMat (addUnit R)) (cMat (addCounit R)))
                ((IHSp R).id 1)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSp R).id 1)) =
          (IHSp R).comp (gMat (addComul R))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSp R).id 1)) := by
      rw [(IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).assoc, hεη, (IHSp R).comp_id,
        (IHSp R).id_comp]
    have hRHS :
        (IHSp R).comp
            ((IHSp R).comp ((IHSp R).comp (cMat (addUnit R)) (cMat (addCounit R)))
              ((IHSp R).comp (gMat (addComul R))
                ((IHSp R).tensor ((IHSp R).id 1)
                  ((IHSp R).comp (gMat (addCounit R)) (gMat (addUnit R))))))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSp R).id 1)) =
          (IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
      have htenR : ((IHSp R).tensor ((IHSp R).id 1)
          ((IHSp R).comp (gMat (addCounit R)) (gMat (addUnit R))) : (IHSp R).Hom 2 2) =
          (IHSp R).comp (m := 2) (n := 1) (k := 2)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSp R).id 1) (gMat (addCounit R)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) (gMat (addUnit R))) := by
        rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
      rw [htenR, ← (IHSp R).assoc (gMat (addComul R)), gMat_addComul_counit_right,
        (IHSp R).id_comp, (IHSp R).assoc, (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
      have hzl : ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 0) (gMat (addUnit R))) = gMat (addUnit R) := by
        simpa [homCast_rfl] using (IHSp R).tensor_zero_left (gMat (addUnit R))
      have hsplit : ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          (cMat (addUnit R)) (gMat (addUnit R))) =
          (IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
        calc
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
              (cMat (addUnit R)) (gMat (addUnit R)))
            = (IHSp R).comp
                ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  (cMat (addUnit R)) ((IHSp R).id 0))
                ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
                  ((IHSp R).id 0) (gMat (addUnit R))) := by
              rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
          _ = (IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
              have hzr : ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  (cMat (addUnit R)) ((IHSp R).id 0)) = cMat (addUnit R) := by
                simpa [homCast_rfl] using (IHSp R).tensor_zero_right (cMat (addUnit R))
              rw [hzr, hzl]
      rw [hsplit, ← (IHSp R).assoc (cMat (addCounit R)), hεη, (IHSp R).id_comp]
    rw [hLHS, hRHS] at hpost
    exact hpost
  have hbraid : (IHSp R).comp ((IHSp R).braid 1 1)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSp R).id 1) (cMat (addUnit R))) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        (cMat (addUnit R)) ((IHSp R).id 1) := by
    have hnat := (IHSp R).braid_natural (cMat (addUnit R)) ((IHSp R).id 1)
    have hb01 : (IHSp R).braid 0 1 = (IHSp R).id 1 := by
      have hs := (IHSp R).braid_symm 1 0
      have hb10 : (IHSp R).braid 1 0 = (IHSp R).id 1 := by
        simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSp R).toPROP 1
      rw [hb10, (IHSp R).id_comp] at hs
      exact hs
    rw [hb01, (IHSp R).comp_id] at hnat
    exact hnat.symm
  rw [← gMat_addComul_cocomm, (IHSp R).assoc, hbraid, hleft]

/-- Left-multiplying `M` by any matrix `L` satisfying `gMat L ≫ cMat L = id` preserves
`gMat M ≫ cMat M`. -/
theorem cancel_mul_left {m n k : ℕ} (L : Matrix (Fin k) (Fin n) R) (M : Matrix (Fin n) (Fin m) R)
    (hL : (IHSp R).comp (gMat L) (cMat L) = (IHSp R).id n) :
    (IHSp R).comp (gMat (L * M)) (cMat (L * M)) = (IHSp R).comp (gMat M) (cMat M) := by
  rw [gMat_mul, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (gMat L), hL, (IHSp R).id_comp]

/-! ### 5. Arbitrary-Domain Determinant Cancellation, Unit Inversion, and Span Isomorphism -/

/-- Cancellation of any diagonal matrix with nonzero diagonal entries. -/
theorem diagonal_cancel {n : ℕ} (d : Fin n → R) (hd : ∀ i, d i ≠ 0) :
    (IHSp R).comp (gMat (Matrix.diagonal d)) (cMat (Matrix.diagonal d)) = (IHSp R).id n := by
  induction n with
  | zero =>
    have h1 : Matrix.diagonal d = 1 := by ext i _; exact i.elim0
    rw [h1, gMat_one, cMat_one, (IHSp R).id_comp]
  | succ n ih =>
    let d' : Fin n → R := fun i => d i.castSucc
    have hsplit :
        Matrix.diagonal d = addTensor (Matrix.diagonal d') (addScale R (d (Fin.last n))) := by
      apply Matrix.ext; intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        rw [hl, addTensor_apply_natAdd_natAdd]
        simp [Matrix.diagonal, addScale]
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        have hj' : j'.castSucc = Fin.castAdd 1 j' := rfl
        rw [hl, hj', addTensor_apply_natAdd_castAdd]
        have hne : Fin.natAdd n (0 : Fin 1) ≠ Fin.castAdd 1 j' := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [Matrix.diagonal, hne]
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        have hi' : i'.castSucc = Fin.castAdd 1 i' := rfl
        rw [hl, hi', addTensor_apply_castAdd_natAdd]
        have hne : Fin.castAdd 1 i' ≠ Fin.natAdd n (0 : Fin 1) := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [Matrix.diagonal, hne]
      · change Matrix.diagonal d i'.castSucc j'.castSucc =
          addTensor (Matrix.diagonal d') (addScale R (d (Fin.last n)))
            (Fin.castAdd 1 i') (Fin.castAdd 1 j')
        rw [addTensor_apply_castAdd_castAdd]
        simp [Matrix.diagonal, d']
    rw [hsplit, gMat_addTensor, cMat_addTensor, (IHSp R).tensor_comp,
      ih d' (fun i => hd i.castSucc), w1 (d (Fin.last n)) (hd (Fin.last n)), (IHSp R).tensor_id]

/-- Recursive product of transvections clearing the first `k` entries of the last column. -/
private def clearColProd {n : ℕ} (c : Fin n → R) :
    ∀ k : ℕ, k ≤ n → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | 0, _ => 1
  | k + 1, hk =>
    Matrix.transvection ⟨k, by omega⟩ (Fin.last n) (c ⟨k, by omega⟩) *
      clearColProd c k (by omega)

private theorem clearColProd_cancel {n : ℕ} (c : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    (IHSp R).comp (gMat (clearColProd c k hk)) (cMat (clearColProd c k hk)) =
      (IHSp R).id (n + 1) := by
  induction k with
  | zero => simp [clearColProd, (IHSp R).id_comp]
  | succ k ih =>
    unfold clearColProd
    have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [cancel_mul_left _ _ (transvection_cancel hne _), ih (by omega)]

private theorem clearColProd_det {n : ℕ} (c : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    (clearColProd c k hk).det = 1 := by
  induction k with
  | zero => simp [clearColProd]
  | succ k ih =>
    unfold clearColProd
    have hne : (⟨k, by omega⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [Matrix.det_mul, Matrix.det_transvection_of_ne _ _ hne, ih (by omega), mul_one]

private theorem clearColProd_mul_apply {n : ℕ} (c : Fin n → R)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) (hk : k ≤ n)
    (i j : Fin (n + 1)) :
    (clearColProd c k hk * M) i j =
      if hi : i.val < k then M i j + c ⟨i.val, by omega⟩ * M (Fin.last n) j else M i j := by
  induction k generalizing i with
  | zero => simp [clearColProd]
  | succ k ih =>
    unfold clearColProd
    rw [Matrix.mul_assoc]
    by_cases hik : i = ⟨k, by omega⟩
    · subst hik
      rw [Matrix.transvection_mul_apply_same, ih (by omega), ih (by omega)]
      have h2 : ¬n < k := by omega
      simp [h2]
    · rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hik, ih (by omega)]
      have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
      by_cases hlt : i.val < k
      · have hlt' : i.val < k + 1 := by omega
        simp [hlt, hlt']
      · have hlt' : ¬i.val < k + 1 := by omega
        simp [hlt, hlt']

/-- Recursive product of transvections adding a combination of rows `0..k-1` to row `last n`. -/
private def clearRowProd {n : ℕ} (u : Fin n → R) :
    ∀ k : ℕ, k ≤ n → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | 0, _ => 1
  | k + 1, hk =>
    Matrix.transvection (Fin.last n) ⟨k, by omega⟩ (u ⟨k, by omega⟩) *
      clearRowProd u k (by omega)

private theorem clearRowProd_cancel {n : ℕ} (u : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    (IHSp R).comp (gMat (clearRowProd u k hk)) (cMat (clearRowProd u k hk)) =
      (IHSp R).id (n + 1) := by
  induction k with
  | zero => simp [clearRowProd, (IHSp R).id_comp]
  | succ k ih =>
    unfold clearRowProd
    have hne : Fin.last n ≠ (⟨k, by omega⟩ : Fin (n + 1)) := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    rw [cancel_mul_left _ _ (transvection_cancel hne _), ih (by omega)]

private theorem clearRowProd_mul_castSucc {n : ℕ} (u : Fin n → R)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) (hk : k ≤ n)
    (i : Fin n) (j : Fin (n + 1)) :
    (clearRowProd u k hk * M) i.castSucc j = M i.castSucc j := by
  induction k with
  | zero => simp [clearRowProd]
  | succ k ih =>
    unfold clearRowProd
    rw [Matrix.mul_assoc]
    have hne : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    rw [Matrix.transvection_mul_apply_of_ne _ _ _ _ hne, ih (by omega)]

private theorem clearRowProd_mul_last {n : ℕ} (u : Fin n → R)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (k : ℕ) (hk : k ≤ n)
    (j : Fin (n + 1)) :
    (clearRowProd u k hk * M) (Fin.last n) j =
      M (Fin.last n) j + ∑ t : Fin k, u ⟨t.val, by omega⟩ * M ⟨t.val, by omega⟩ j := by
  induction k with
  | zero => simp [clearRowProd]
  | succ k ih =>
    unfold clearRowProd
    rw [Matrix.mul_assoc, Matrix.transvection_mul_apply_same, ih (by omega)]
    have hrow : (clearRowProd u k (by omega) * M) ⟨k, by omega⟩ j = M ⟨k, by omega⟩ j :=
      clearRowProd_mul_castSucc u M k (by omega) ⟨k, by omega⟩ j
    rw [hrow, Fin.sum_univ_castSucc, add_assoc]
    rfl

section DomainResults

variable [IsDomain R]

/-- **Arbitrary-domain determinant cancellation**: over ANY integral domain `R` (no Euclidean
domain assumption needed), every square matrix `M` with `M.det ≠ 0` satisfies
`gMat M ≫ cMat M = id n` in `IHSp R`. -/
theorem det_ne_zero_cancel :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R), M.det ≠ 0 →
      (IHSp R).comp (gMat M) (cMat M) = (IHSp R).id n
  | 0, M, _ => by
    have h1 : M = 1 := by ext i _; exact i.elim0
    rw [h1, gMat_one, cMat_one, (IHSp R).id_comp]
  | n + 1, M, hdet => by
    -- 1. Find a nonzero entry in the last column and permute it to `(Fin.last n, Fin.last n)`.
    have hex : ∃ i₀ : Fin (n + 1), M i₀ (Fin.last n) ≠ 0 := by
      by_contra h
      push Not at h
      exact hdet (Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) h)
    obtain ⟨i₀, hi₀⟩ := hex
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ (Fin.last n)
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := permMatrix R σ
    have hP_cancel : (IHSp R).comp (gMat P) (cMat P) = (IHSp R).id (n + 1) := by
      rw [cMat_permMatrix, ← gMat_mul, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl,
        gMat_one]
    have hP_det : P.det ≠ 0 := by
      intro h0
      have hmul : permMatrix R σ.symm * P = 1 := by
        rw [permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
      have hd := congrArg Matrix.det hmul
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
      exact one_ne_zero hd.symm
    let M₀ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := P * M
    have ha : M₀ (Fin.last n) (Fin.last n) ≠ 0 := by
      change (permMatrix R σ * M) (Fin.last n) (Fin.last n) ≠ 0
      rw [permMatrix_mul_left]
      have hs : σ.symm (Fin.last n) = i₀ := by
        simp [σ]
      rw [hs]
      exact hi₀
    set a : R := M₀ (Fin.last n) (Fin.last n)
    have hM₀_det : M₀.det ≠ 0 := by
      rw [Matrix.det_mul]
      exact mul_ne_zero hP_det hdet
    -- 2. Scale rows `0..n-1` by `a` and clear column `Fin.last n` via transvections.
    let d₁ : Fin (n + 1) → R := fun k => if k = Fin.last n then 1 else a
    have hd₁ : ∀ k, d₁ k ≠ 0 := fun k => by
      dsimp only [d₁]; split_ifs
      · exact one_ne_zero
      · exact ha
    let D₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.diagonal d₁
    let M₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := D₁ * M₀
    let colCoeff : Fin n → R := fun i => -M₀ i.castSucc (Fin.last n)
    let L : Matrix (Fin (n + 1)) (Fin (n + 1)) R := clearColProd colCoeff n le_rfl
    let M₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := L * M₁
    have hM₂_last_col : ∀ i : Fin n, M₂ i.castSucc (Fin.last n) = 0 := by
      intro i
      change (clearColProd colCoeff n le_rfl * (D₁ * M₀)) i.castSucc (Fin.last n) = 0
      rw [clearColProd_mul_apply]
      have hi : i.castSucc.val < n := i.isLt
      simp only [hi, ↓reduceDIte, D₁, Matrix.diagonal_mul, d₁, Fin.castSucc_ne_last, ↓reduceIte,
        colCoeff]
      change a * M₀ i.castSucc (Fin.last n) + -M₀ i.castSucc (Fin.last n) * (1 * a) = 0
      ring
    have hM₂_last_row : ∀ j : Fin (n + 1), M₂ (Fin.last n) j = M₀ (Fin.last n) j := by
      intro j
      change (clearColProd colCoeff n le_rfl * (D₁ * M₀)) (Fin.last n) j = M₀ (Fin.last n) j
      rw [clearColProd_mul_apply]
      simp [D₁, Matrix.diagonal_mul, d₁]
    have hM₂_det : M₂.det ≠ 0 := by
      have hD₁_det : D₁.det ≠ 0 := by
        rw [Matrix.det_diagonal]
        exact Finset.prod_ne_zero_iff.mpr fun k _ => hd₁ k
      rw [Matrix.det_mul, Matrix.det_mul, clearColProd_det, one_mul]
      exact mul_ne_zero hD₁_det hM₀_det
    -- 3. Extract the `n × n` top-left block `W` and verify `W.det ≠ 0`.
    let W : Matrix (Fin n) (Fin n) R := fun i j => M₂ i.castSucc j.castSucc
    let v : Fin n → R := fun j => M₂ (Fin.last n) j.castSucc
    have hM₂_block :
        Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M₂ =
          Matrix.fromBlocks W 0 (Matrix.of fun (_ : Fin 1) j => v j) (addScale R a) := by
      have hcast : ∀ x : Fin n, finSumFinEquiv (Sum.inl x) = x.castSucc := fun _ => rfl
      have hfin : ∀ x : Fin 1, finSumFinEquiv (Sum.inr x) = Fin.last n := fun x =>
        Fin.ext (by simp)
      apply Matrix.ext; intro i j
      cases i with
      | inl i' =>
        cases j with
        | inl j' =>
          change M₂ (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inl j')) = W i' j'
          rw [hcast, hcast]
        | inr j' =>
          change M₂ (finSumFinEquiv (Sum.inl i')) (finSumFinEquiv (Sum.inr j')) = 0
          rw [hcast, hfin]
          exact hM₂_last_col i'
      | inr i' =>
        cases j with
        | inl j' =>
          change M₂ (finSumFinEquiv (Sum.inr i')) (finSumFinEquiv (Sum.inl j')) = v j'
          rw [hfin, hcast]
        | inr j' =>
          change M₂ (finSumFinEquiv (Sum.inr i')) (finSumFinEquiv (Sum.inr j')) =
            addScale R a i' j'
          rw [hfin, hfin, hM₂_last_row]
          rfl
    have hW_det : W.det ≠ 0 := by
      have hdet_eq : M₂.det = W.det * a := by
        have h1 : (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm M₂).det = M₂.det :=
          Matrix.det_reindex_self _ _
        rw [← h1, hM₂_block, Matrix.det_fromBlocks_zero₁₂]
        have ha_det : (addScale R a).det = a := by simp [addScale]
        rw [ha_det]
      intro h0
      rw [h0, zero_mul] at hdet_eq
      exact hM₂_det hdet_eq
    -- 4. Scale the last row by `W.det` and clear it using `-v * W.adjugate`.
    let d₂ : Fin (n + 1) → R := fun k => if k = Fin.last n then W.det else 1
    have hd₂ : ∀ k, d₂ k ≠ 0 := fun k => by
      dsimp only [d₂]; split_ifs
      · exact hW_det
      · exact one_ne_zero
    let D₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.diagonal d₂
    let M₃ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := D₂ * M₂
    let u : Fin n → R := fun k => -∑ l : Fin n, v l * W.adjugate l k
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) R := clearRowProd u n le_rfl
    let M₄ : Matrix (Fin (n + 1)) (Fin (n + 1)) R := U * M₃
    have hM₄_eq : M₄ = addTensor W (addScale R (W.det * a)) := by
      apply Matrix.ext; intro i j
      refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        rw [hl, addTensor_apply_natAdd_natAdd]
        change (clearRowProd u n le_rfl * (D₂ * M₂)) (Fin.last n) (Fin.last n) = W.det * a
        rw [clearRowProd_mul_last]
        have hzero : ∀ t : Fin n,
            u t * (D₂ * M₂) t.castSucc (Fin.last n) = 0 := by
          intro t
          simp [D₂, Matrix.diagonal_mul, d₂, Fin.castSucc_ne_last, hM₂_last_col]
        have hsum : (∑ t : Fin n, u ⟨t.val, t.isLt⟩ * (D₂ * M₂) ⟨t.val, by omega⟩ (Fin.last n)) =
            0 := by
          exact Finset.sum_eq_zero fun t _ => hzero t
        rw [hsum, add_zero]
        simp [D₂, Matrix.diagonal_mul, d₂, hM₂_last_row, a]
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        have hj' : j'.castSucc = Fin.castAdd 1 j' := rfl
        rw [hl, hj', addTensor_apply_natAdd_castAdd]
        change (clearRowProd u n le_rfl * (D₂ * M₂)) (Fin.last n) j'.castSucc = 0
        rw [clearRowProd_mul_last]
        have hterm : ∀ t : Fin n,
            u ⟨t.val, t.isLt⟩ * (D₂ * M₂) ⟨t.val, by omega⟩ j'.castSucc = u t * W t j' := by
          intro t
          have ht : (⟨t.val, by omega⟩ : Fin (n + 1)) = t.castSucc := rfl
          rw [ht]
          simp [D₂, Matrix.diagonal_mul, d₂, Fin.castSucc_ne_last, W]
        rw [Finset.sum_congr rfl fun t _ => hterm t]
        have hsum : (∑ t : Fin n, u t * W t j') = -(W.det * v j') := by
          have hadj : ∀ l : Fin n, (∑ t : Fin n, W.adjugate l t * W t j') =
              if l = j' then W.det else 0 := by
            intro l
            have h := congrFun (congrFun (Matrix.adjugate_mul W) l) j'
            simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
          calc
            (∑ t : Fin n, u t * W t j')
              = -(∑ t : Fin n, (∑ l : Fin n, v l * W.adjugate l t) * W t j') := by
                simp only [u, neg_mul, Finset.sum_neg_distrib]
            _ = -(∑ l : Fin n, v l * (∑ t : Fin n, W.adjugate l t * W t j')) := by
                congr 1
                simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
                exact Finset.sum_comm
            _ = -(∑ l : Fin n, v l * (if l = j' then W.det else 0)) := by
                congr 1
                exact Finset.sum_congr rfl fun l _ => by rw [hadj l]
            _ = -(W.det * v j') := by
                simp [mul_comm]
        rw [hsum]
        simp only [D₂, Matrix.diagonal_mul, d₂, ↓reduceIte, v]
        ring
      · have hl : Fin.last n = Fin.natAdd n (0 : Fin 1) := Fin.ext (by simp)
        have hi' : i'.castSucc = Fin.castAdd 1 i' := rfl
        rw [hl, hi', addTensor_apply_castAdd_natAdd]
        change (clearRowProd u n le_rfl * (D₂ * M₂)) i'.castSucc (Fin.last n) = 0
        rw [clearRowProd_mul_castSucc]
        simp [D₂, Matrix.diagonal_mul, d₂, Fin.castSucc_ne_last, hM₂_last_col]
      · have hi' : i'.castSucc = Fin.castAdd 1 i' := rfl
        have hj' : j'.castSucc = Fin.castAdd 1 j' := rfl
        rw [hi', hj', addTensor_apply_castAdd_castAdd]
        change (clearRowProd u n le_rfl * (D₂ * M₂)) i'.castSucc j'.castSucc = W i' j'
        rw [clearRowProd_mul_castSucc]
        simp [D₂, Matrix.diagonal_mul, d₂, Fin.castSucc_ne_last, W]
    -- 5. Cancel `M₄` by IH on `W` and `w1` on `W.det * a`, then unwind left factors.
    have hM₄_cancel : (IHSp R).comp (gMat M₄) (cMat M₄) = (IHSp R).id (n + 1) := by
      rw [hM₄_eq, gMat_addTensor, cMat_addTensor, (IHSp R).tensor_comp,
        det_ne_zero_cancel W hW_det, w1 (W.det * a) (mul_ne_zero hW_det ha), (IHSp R).tensor_id]
    have hstep : (IHSp R).comp (gMat M₄) (cMat M₄) = (IHSp R).comp (gMat M) (cMat M) := by
      change (IHSp R).comp (gMat (U * (D₂ * (L * (D₁ * (P * M))))))
          (cMat (U * (D₂ * (L * (D₁ * (P * M)))))) = _
      rw [cancel_mul_left U _ (clearRowProd_cancel u n le_rfl),
        cancel_mul_left D₂ _ (diagonal_cancel d₂ hd₂),
        cancel_mul_left L _ (clearColProd_cancel colCoeff n le_rfl),
        cancel_mul_left D₁ _ (diagonal_cancel d₁ hd₁),
        cancel_mul_left P _ hP_cancel]
    exact hstep.symm.trans hM₄_cancel

/-- **BSZ Lemma 5.8**: for any invertible matrix `U : (Matrix (Fin n) (Fin n) R)ˣ` over an
integral domain `R`, its cograph equals the graph of its inverse (`cMat U = gMat U⁻¹`). -/
theorem isUnit_cograph_eq_inv {n : ℕ} (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    cMat (U : Matrix (Fin n) (Fin n) R) = gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have hdet : (U : Matrix (Fin n) (Fin n) R).det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det U.mul_inv
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact one_ne_zero h1.symm
  have hcancel := det_ne_zero_cancel (U : Matrix (Fin n) (Fin n) R) hdet
  calc
    cMat (U : Matrix (Fin n) (Fin n) R)
      = (IHSp R).comp ((IHSp R).id n) (cMat (U : Matrix (Fin n) (Fin n) R)) :=
        ((IHSp R).id_comp _).symm
    _ = (IHSp R).comp (gMat ((U : Matrix (Fin n) (Fin n) R) * (↑U⁻¹ : Matrix (Fin n) (Fin n) R)))
          (cMat (U : Matrix (Fin n) (Fin n) R)) := by
        rw [U.mul_inv, gMat_one]
    _ = (IHSp R).comp (gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R))
          ((IHSp R).comp (gMat (U : Matrix (Fin n) (Fin n) R))
            (cMat (U : Matrix (Fin n) (Fin n) R))) := by
        rw [gMat_mul, (IHSp R).assoc]
    _ = gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
        rw [hcancel, (IHSp R).comp_id]

/-- Dual form of BSZ Lemma 5.8: `gMat U = cMat U⁻¹`. -/
theorem isUnit_graph_eq_inv {n : ℕ} (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    gMat (U : Matrix (Fin n) (Fin n) R) = cMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have h := congrArg (IHSp R).dagger (isUnit_cograph_eq_inv U)
  simpa only [dagger_cMat, dagger_gMat] using h

/-- **BSZ Lemma 5.9 (span isomorphism invariance)**: isomorphic spans are equal in `IHSp R`. -/
theorem span_iso_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R)
    (U : (Matrix (Fin k) (Fin k) R)ˣ) :
    (IHSp R).comp (cMat (A * (U : Matrix (Fin k) (Fin k) R)))
        (gMat (B * (U : Matrix (Fin k) (Fin k) R))) =
      (IHSp R).comp (cMat A) (gMat B) := by
  rw [cMat_mul, gMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (cMat (U : Matrix (Fin k) (Fin k) R)),
    isUnit_cograph_eq_inv U, ← gMat_mul, U.mul_inv, gMat_one, (IHSp R).id_comp]

/-- Dual form of BSZ Lemma 5.9 (cospan isomorphism invariance). -/
theorem cospan_iso_eq {m n k : ℕ} (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin k) (Fin n) R)
    (U : (Matrix (Fin k) (Fin k) R)ˣ) :
    (IHSp R).comp (gMat ((U : Matrix (Fin k) (Fin k) R) * A))
        (cMat ((U : Matrix (Fin k) (Fin k) R) * B)) =
      (IHSp R).comp (gMat A) (cMat B) := by
  rw [gMat_mul, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (gMat (U : Matrix (Fin k) (Fin k) R)),
    isUnit_graph_eq_inv U, ← cMat_mul, U.inv_mul, cMat_one, (IHSp R).id_comp]

end DomainResults

/-! ### 6. Generalized Injective Counit Absorption (BSZ Lemma 5.14) -/

/-- The `n`-wire white unit `0 ⟶ n` in `MatAddPROP R` (the `n × 0` empty matrix). -/
def addUnitN (R : Type u) [CommRing R] (n : ℕ) : Matrix (Fin n) (Fin 0) R := 0

/-- The `n`-wire black counit `n ⟶ 0` in `MatAddPROP R` (the `0 × n` empty matrix). -/
def addCounitN (R : Type u) [CommRing R] (n : ℕ) : Matrix (Fin 0) (Fin n) R := 0

@[simp]
theorem addUnitN_zero : addUnitN R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by
  ext i _; exact i.elim0

@[simp]
theorem addUnitN_one : addUnitN R 1 = addUnit R := by
  ext _ j; exact j.elim0

@[simp]
theorem addCounitN_zero : addCounitN R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by
  ext i _; exact i.elim0

@[simp]
theorem addCounitN_one : addCounitN R 1 = addCounit R := by
  ext i _; exact i.elim0

theorem addUnitN_add (m n : ℕ) :
    addUnitN R (m + n) = addTensor (addUnitN R m) (addUnitN R n) := by
  ext _ j; exact j.elim0

theorem addCounitN_add (m n : ℕ) :
    addCounitN R (m + n) = addTensor (addCounitN R m) (addCounitN R n) := by
  ext i _; exact i.elim0

theorem mul_addUnitN {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    A * addUnitN R m = addUnitN R n := by
  ext _ j; exact j.elim0

theorem addCounitN_mul {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    addCounitN R n * A = addCounitN R m := by
  ext i _; exact i.elim0

/-- `n`-wire version of `(W2)`: `g (addUnitN R n) ≫ c (addUnitN R n) = id 0`. -/
theorem addUnitN_cancel (n : ℕ) :
    (IHSp R).comp (gMat (addUnitN R n)) (cMat (addUnitN R n)) = (IHSp R).id 0 := by
  induction n with
  | zero =>
    rw [addUnitN_zero, gMat_one, cMat_one, (IHSp R).id_comp]
  | succ n ih =>
    rw [addUnitN_add n 1, addUnitN_one, gMat_addTensor, cMat_addTensor, (IHSp R).tensor_comp,
      ih, w2, (IHSp R).tensor_id]

/-- Permutation rearranging `(s + s) + 2` (two `s`-blocks then two `1`-blocks) to
`(s + 1) + (s + 1)` by swapping the middle `s` and `1` blocks. -/
private def dupStepEquiv (s : ℕ) : Fin ((s + s) + 2) ≃ Fin ((s + 1) + (s + 1)) where
  toFun x :=
    ⟨if x.val < s then x.val
     else if x.val < s + s then x.val + 1
     else if x.val = s + s then s
     else s + s + 1, by split_ifs <;> omega⟩
  invFun y :=
    ⟨if y.val < s then y.val
     else if y.val = s then s + s
     else if y.val < s + 1 + s then y.val - 1
     else s + s + 1, by split_ifs <;> omega⟩
  left_inv x := by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv y := by apply Fin.ext; dsimp only; split_ifs <;> omega

private theorem finDupOp_succ_mat (s : ℕ) :
    finSetOpMat R (finDup (s + 1)) =
      permMatrix R (dupStepEquiv s) * addTensor (finSetOpMat R (finDup s)) (addComul R) := by
  apply Matrix.ext; intro i j
  rw [permMatrix_mul_left]
  simp only [finSetOpMat_apply, addTensor_apply_val, dupStepEquiv, Equiv.coe_fn_symm_mk,
    addComul, Matrix.of_apply, Fin.ext_iff, finDup_val]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `s`-wire zero-copy absorption:
`g (finDup s) ≫ (id s ⊗ c (addUnitN R s)) = c (addUnitN R s) ≫ g (addUnitN R s)`. -/
theorem splitPair_zero_absorb (s : ℕ) :
    (IHSp R).comp (gMat (finSetOpMat R (finDup s)))
        ((IHSp R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
          ((IHSp R).id s) (cMat (addUnitN R s))) =
      (IHSp R).comp (cMat (addUnitN R s)) (gMat (addUnitN R s)) := by
  induction s with
  | zero =>
    have hdup0 : finSetOpMat R (finDup 0) = (1 : Matrix (Fin 0) (Fin 0) R) := by
      ext i _; exact i.elim0
    rw [hdup0, addUnitN_zero, gMat_one, cMat_one, (IHSp R).tensor_id, (IHSp R).id_comp]
  | succ s ih =>
    let C₁ : Matrix (Fin ((s + 1) + (s + 1))) (Fin ((s + 1) + 0)) R :=
      addTensor (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) R) (addUnitN R (s + 1))
    let C₂ : Matrix (Fin ((s + s) + 2)) (Fin ((s + 0) + (1 + 0))) R :=
      addTensor
        (addTensor (1 : Matrix (Fin s) (Fin s) R) (addUnitN R s))
        (addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R))
    have hC₁ : cMat C₁ =
        (IHSp R).tensor (m₁ := s + 1) (n₁ := s + 1) (m₂ := s + 1) (n₂ := 0)
          ((IHSp R).id (s + 1)) (cMat (addUnitN R (s + 1))) := by
      rw [cMat_addTensor, cMat_one]
    have hpermC : permMatrix R (dupStepEquiv s).symm * C₁ = C₂ := by
      apply Matrix.ext; intro i j
      rw [permMatrix_mul_left]
      simp only [C₁, C₂, addTensor_apply_val, addUnitN, addUnit, Matrix.zero_apply,
        Matrix.one_apply, dupStepEquiv, Equiv.symm_symm, Equiv.coe_fn_mk, Fin.ext_iff]
      split_ifs <;> first | rfl | (exfalso; omega)
    have hperm_c :
        gMat (permMatrix R (dupStepEquiv s)) = cMat (permMatrix R (dupStepEquiv s).symm) := by
      rw [cMat_permMatrix, Equiv.symm_symm]
    calc
      (IHSp R).comp (gMat (finSetOpMat R (finDup (s + 1))))
          ((IHSp R).tensor (m₁ := s + 1) (n₁ := s + 1) (m₂ := s + 1) (n₂ := 0)
            ((IHSp R).id (s + 1)) (cMat (addUnitN R (s + 1))))
        = (IHSp R).comp
            (gMat (addTensor (finSetOpMat R (finDup s)) (addComul R)))
            ((IHSp R).comp (gMat (permMatrix R (dupStepEquiv s))) (cMat C₁)) := by
          rw [finDupOp_succ_mat, gMat_mul, ← hC₁, (IHSp R).assoc]
      _ = (IHSp R).comp
            (gMat (addTensor (finSetOpMat R (finDup s)) (addComul R)))
            (cMat C₂) := by
          rw [hperm_c, ← cMat_mul, hpermC]
      _ = (IHSp R).tensor
            ((IHSp R).comp (gMat (finSetOpMat R (finDup s)))
              ((IHSp R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
                ((IHSp R).id s) (cMat (addUnitN R s))))
            ((IHSp R).comp (gMat (addComul R))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSp R).id 1) (cMat (addUnit R)))) := by
          simp only [C₂, gMat_addTensor, cMat_addTensor, cMat_one, (IHSp R).tensor_comp]
      _ = (IHSp R).tensor
            ((IHSp R).comp (cMat (addUnitN R s)) (gMat (addUnitN R s)))
            ((IHSp R).comp (cMat (addUnit R)) (gMat (addUnit R))) := by
          rw [ih, zero_copy_absorb]
      _ = (IHSp R).comp (cMat (addUnitN R (s + 1))) (gMat (addUnitN R (s + 1))) := by
          rw [← (IHSp R).tensor_comp, ← cMat_addTensor, ← gMat_addTensor,
            ← addUnitN_one, ← addUnitN_add]

section InjectiveCounit

variable [IsDomain R]

/-- Over an integral domain `R`, any matrix `B : Matrix (Fin m) (Fin s) R` with injective
`B.mulVec` admits a row permutation `e : Fin m ≃ Fin (r + s)` whose bottom `s × s` block has
nonzero determinant. -/
private theorem exists_rowPerm_bot_det_ne_zero {m s : ℕ} (B : Matrix (Fin m) (Fin s) R)
    (hB : Function.Injective B.mulVec) :
    ∃ (r : ℕ) (e : Fin m ≃ Fin (r + s)),
      (Matrix.of fun i j : Fin s => (permMatrix R e * B) (Fin.natAdd r i) j).det ≠ 0 := by
  classical
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι : Function.Injective ι := IsFractionRing.injective R K
  let BK : Matrix (Fin m) (Fin s) K := B.map ι
  -- 1. `BK.mulVec` is injective over `FractionRing R` by clearing denominators.
  have hBK_inj : Function.Injective BK.mulVec := by
    intro v w hvw
    let u : Fin s → K := v - w
    have hu : BK *ᵥ u = 0 := by
      rw [Matrix.mulVec_sub, hvw, sub_self]
    let a : Fin s → R := fun j => (IsLocalization.sec (nonZeroDivisors R) (u j)).1
    let d : Fin s → nonZeroDivisors R := fun j => (IsLocalization.sec (nonZeroDivisors R) (u j)).2
    have hsec : ∀ j : Fin s, ι (a j) = u j * ι (d j : R) := fun j =>
      (IsLocalization.sec_spec (nonZeroDivisors R) (u j)).symm
    let D : R := ∏ j : Fin s, (d j : R)
    have hD_ne : D ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (d j).2
    let x : Fin s → R := fun j => a j * ∏ k ∈ Finset.univ.erase j, (d k : R)
    have hx_eq : ∀ j : Fin s, ι (x j) = ι D * u j := by
      intro j
      have hD_split : D = (d j : R) * ∏ k ∈ Finset.univ.erase j, (d k : R) :=
        (Finset.mul_prod_erase Finset.univ (fun k : Fin s => (d k : R)) (Finset.mem_univ j)).symm
      rw [map_mul, hsec j, hD_split, map_mul]
      ring
    have hBx : B *ᵥ x = 0 := by
      funext i
      apply hι
      rw [Pi.zero_apply, map_zero]
      have h1 : ι ((B *ᵥ x) i) = (BK *ᵥ (fun j => ι (x j))) i := by
        simp [Matrix.mulVec, dotProduct, BK, map_sum, map_mul]
      rw [h1]
      have h2 : (fun j => ι (x j)) = ι D • u := by
        funext j; exact hx_eq j
      rw [h2, Matrix.mulVec_smul, hu, Pi.smul_apply, Pi.zero_apply, smul_zero]
    have hx0 : x = 0 := hB (by rw [hBx, Matrix.mulVec_zero])
    have hu0 : u = 0 := by
      funext j
      have h0 : ι D * u j = 0 := by
        rw [← hx_eq j, hx0, Pi.zero_apply, map_zero]
      have hιD : ι D ≠ 0 := fun h => hD_ne (hι (h.trans (map_zero ι).symm))
      exact (mul_eq_zero.mp h0).resolve_left hιD
    exact sub_eq_zero.mp hu0
  -- 2. Rank of `BK` is `s`, so its rows span `Fin s → K`, yielding `s` independent rows.
  have hker : LinearMap.ker BK.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact hBK_inj
  have hrank : BK.rank = s := by
    have h := LinearMap.finrank_range_add_finrank_ker BK.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at h
    exact h
  have hspan_top : Submodule.span K (Set.range BK.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, hrank, Module.finrank_fin_fun]
  obtain ⟨κ, f, hf_inj, hspan_f, hli_f⟩ := exists_linearIndependent' K BK.row
  rw [hspan_top] at hspan_f
  let _ : Fintype κ := Fintype.ofInjective f hf_inj
  let bκ : Module.Basis κ K (Fin s → K) := Module.Basis.mk hli_f hspan_f.ge
  have hcard : Fintype.card κ = s := by
    have h := Module.finrank_eq_card_basis bκ
    rw [Module.finrank_fin_fun] at h
    exact h.symm
  let eκ : Fin s ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let rowIdx : Fin s → Fin m := f ∘ eκ
  have hrowIdx_inj : Function.Injective rowIdx := hf_inj.comp eκ.injective
  have hli_s : LinearIndependent K (fun i : Fin s => BK (rowIdx i)) :=
    hli_f.comp eκ eκ.injective
  -- 3. Extend `rowIdx` to a permutation `e : Fin m ≃ Fin (r + s)` placing `rowIdx` at the bottom.
  let S : Finset (Fin m) := Finset.univ.image rowIdx
  have hS_card : S.card = s := by
    rw [Finset.card_image_of_injective _ hrowIdx_inj, Finset.card_fin]
  let r : ℕ := m - s
  have hcard_compl : Fintype.card {x : Fin m // x ∉ S} = r := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hS_card, Fintype.card_fin]
  let eS : Fin s ≃ {x : Fin m // x ∈ S} :=
    Equiv.ofBijective (fun i => ⟨rowIdx i, Finset.mem_image_of_mem rowIdx (Finset.mem_univ i)⟩)
      ⟨fun i j hij => hrowIdx_inj (congrArg Subtype.val hij), fun ⟨x, hx⟩ => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact ⟨i, rfl⟩⟩
  let eC : Fin r ≃ {x : Fin m // x ∉ S} := (Fintype.equivFinOfCardEq hcard_compl).symm
  let e_inv : Fin (r + s) ≃ Fin m :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr eC eS).trans ((Equiv.sumComm _ _).trans (Equiv.sumCompl (· ∈ S))))
  let e : Fin m ≃ Fin (r + s) := e_inv.symm
  have he_bot : ∀ i : Fin s, e.symm (Fin.natAdd r i) = rowIdx i := by
    intro i
    change e_inv (Fin.natAdd r i) = rowIdx i
    simp [e_inv]
    rfl
  -- 4. The bottom `s × s` block `M` has linearly independent rows over `K`, hence `M.det ≠ 0`.
  refine ⟨r, e, ?_⟩
  let M : Matrix (Fin s) (Fin s) R :=
    Matrix.of fun i j => (permMatrix R e * B) (Fin.natAdd r i) j
  let MK : Matrix (Fin s) (Fin s) K := M.map ι
  have hMK_rows : MK.row = fun i : Fin s => BK (rowIdx i) := by
    funext i j
    simp [MK, M, BK, permMatrix_mul_left, he_bot]
  have hMK_li : LinearIndependent K MK.row := by
    rw [hMK_rows]; exact hli_s
  have hMK_rank : MK.rank = s := by
    simpa [Fintype.card_fin] using hMK_li.rank_matrix
  have hMK_surj : Function.Surjective MK.mulVec :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Fintype.card_fin] using hMK_rank)
  have hMK_inj : Function.Injective MK.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker MK.mulVecLin
    have h2 : Module.finrank K (LinearMap.range MK.mulVecLin) = s := hMK_rank
    rw [h2, Module.finrank_fin_fun] at h1
    have hker0 : Module.finrank K (LinearMap.ker MK.mulVecLin) = 0 := by omega
    have hker_bot : LinearMap.ker MK.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hker_bot
  let φ : (Fin s → K) ≃ₗ[K] (Fin s → K) := LinearEquiv.ofBijective MK.mulVecLin ⟨hMK_inj, hMK_surj⟩
  let NK : Matrix (Fin s) (Fin s) K := Matrix.of fun i j => φ.symm (Pi.single j 1) i
  have hmul_one : MK * NK = 1 := by
    apply Matrix.ext; intro i j
    have h1 : (MK * NK) i j = (MK *ᵥ φ.symm (Pi.single j 1)) i := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, NK]
    have h2 : MK *ᵥ φ.symm (Pi.single j 1) = φ (φ.symm (Pi.single j 1)) := rfl
    rw [h1, h2, φ.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply]
  have hMK_det : MK.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hmul_one
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hd
    exact one_ne_zero hd.symm
  intro hM0
  apply hMK_det
  change (ι.mapMatrix M).det = 0
  rw [← RingHom.map_det, hM0, map_zero]

/-- **BSZ Lemma 5.14 (generalized to arbitrary integral domains)**: for any injective matrix
`B : Matrix (Fin m) (Fin s) R` over an integral domain `R`,
`gMat B ≫ cMat (addUnitN R m) = cMat (addUnitN R s)` in `IHSp R`. -/
theorem injective_counit {m s : ℕ} (B : Matrix (Fin m) (Fin s) R)
    (hB : Function.Injective B.mulVec) :
    (IHSp R).comp (gMat B) (cMat (addUnitN R m)) = cMat (addUnitN R s) := by
  obtain ⟨r, e, hM_det⟩ := exists_rowPerm_bot_det_ne_zero B hB
  let N : Matrix (Fin r) (Fin s) R :=
    Matrix.of fun i j => (permMatrix R e * B) (Fin.castAdd s i) j
  let M : Matrix (Fin s) (Fin s) R :=
    Matrix.of fun i j => (permMatrix R e * B) (Fin.natAdd r i) j
  have hB_fac :
      B = permMatrix R e.symm * (addTensor N M * finSetOpMat R (finDup s)) := by
    have hPB : permMatrix R e * B = addTensor N M * finSetOpMat R (finDup s) := by
      apply Matrix.ext; intro i j
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
      · change N i₁ j = (addTensor N M * finSetOpMat R (finDup s)) (Fin.castAdd s i₁) j
        rw [Matrix.mul_apply]
        have hsum : ∀ k : Fin (s + s),
            addTensor N M (Fin.castAdd s i₁) k * finSetOpMat R (finDup s) k j =
              if k = Fin.castAdd s j then N i₁ j else 0 := by
          intro k
          refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
          · rw [addTensor_apply_castAdd_castAdd, finSetOpMat_apply, finDup_castAdd]
            by_cases hk : k₁ = j
            · subst hk; simp
            · have hk' : Fin.castAdd s k₁ ≠ Fin.castAdd s j := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))
              simp only [hk, hk', ↓reduceIte, mul_zero]
          · rw [addTensor_apply_castAdd_natAdd, zero_mul]
            have hne : Fin.natAdd s k₂ ≠ Fin.castAdd s j := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [hne, ↓reduceIte]
        simp_rw [hsum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · change M i₂ j = (addTensor N M * finSetOpMat R (finDup s)) (Fin.natAdd r i₂) j
        rw [Matrix.mul_apply]
        have hsum : ∀ k : Fin (s + s),
            addTensor N M (Fin.natAdd r i₂) k * finSetOpMat R (finDup s) k j =
              if k = Fin.natAdd s j then M i₂ j else 0 := by
          intro k
          refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
          · rw [addTensor_apply_natAdd_castAdd, zero_mul]
            have hne : Fin.castAdd s k₁ ≠ Fin.natAdd s j := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [hne, ↓reduceIte]
          · rw [addTensor_apply_natAdd_natAdd, finSetOpMat_apply, finDup_natAdd]
            by_cases hk : k₂ = j
            · subst hk; simp
            · have hk' : Fin.natAdd s k₂ ≠ Fin.natAdd s j := fun h =>
                hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
              simp only [hk, hk', ↓reduceIte, mul_zero]
        simp_rw [hsum]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (permMatrix R e.symm * permMatrix R e) * B := by
        rw [permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl]
      _ = permMatrix R e.symm * (permMatrix R e * B) := Matrix.mul_assoc _ _ _
      _ = permMatrix R e.symm * (addTensor N M * finSetOpMat R (finDup s)) := by rw [hPB]
  have hM_counit : (IHSp R).comp (gMat M) (cMat (addUnitN R s)) = cMat (addUnitN R s) := by
    calc
      (IHSp R).comp (gMat M) (cMat (addUnitN R s))
        = (IHSp R).comp (gMat M) (cMat (M * addUnitN R s)) := by rw [mul_addUnitN]
      _ = (IHSp R).comp ((IHSp R).comp (gMat M) (cMat M)) (cMat (addUnitN R s)) := by
          rw [cMat_mul, ← (IHSp R).assoc]
      _ = cMat (addUnitN R s) := by rw [det_ne_zero_cancel M hM_det, (IHSp R).id_comp]
  have hten_split :
      (IHSp R).tensor (m₁ := s) (n₁ := 0) (m₂ := s) (n₂ := 0)
        ((IHSp R).comp (gMat N) (cMat (addUnitN R r))) (cMat (addUnitN R s)) =
      (IHSp R).comp (m := s + s) (n := s) (k := 0)
        ((IHSp R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
          ((IHSp R).id s) (cMat (addUnitN R s)))
        ((IHSp R).comp (gMat N) (cMat (addUnitN R r))) := by
    have hzr :
        (IHSp R).tensor (m₁ := s) (n₁ := 0) (m₂ := 0) (n₂ := 0)
          ((IHSp R).comp (gMat N) (cMat (addUnitN R r))) ((IHSp R).id 0) =
        (IHSp R).comp (gMat N) (cMat (addUnitN R r)) := by
      simpa [homCast_rfl] using
        (IHSp R).tensor_zero_right ((IHSp R).comp (gMat N) (cMat (addUnitN R r)))
    conv_rhs => rw [← hzr]
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
  calc
    (IHSp R).comp (gMat B) (cMat (addUnitN R m))
      = (IHSp R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSp R).comp (gMat (addTensor N M))
            ((IHSp R).comp (gMat (permMatrix R e.symm)) (cMat (addUnitN R m)))) := by
        rw [hB_fac, gMat_mul, gMat_mul, (IHSp R).assoc, (IHSp R).assoc]
    _ = (IHSp R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSp R).comp (gMat (addTensor N M)) (cMat (addUnitN R (r + s)))) := by
        rw [← cMat_permMatrix, ← cMat_mul, mul_addUnitN]
    _ = (IHSp R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSp R).tensor (m₁ := s) (n₁ := 0) (m₂ := s) (n₂ := 0)
            ((IHSp R).comp (gMat N) (cMat (addUnitN R r))) (cMat (addUnitN R s))) := by
        rw [addUnitN_add r s, gMat_addTensor, cMat_addTensor, (IHSp R).tensor_comp, hM_counit]
    _ = (IHSp R).comp
          ((IHSp R).comp (gMat (finSetOpMat R (finDup s)))
            ((IHSp R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
              ((IHSp R).id s) (cMat (addUnitN R s))))
          ((IHSp R).comp (gMat N) (cMat (addUnitN R r))) := by
        rw [hten_split, ← (IHSp R).assoc]
    _ = (IHSp R).comp (cMat (addUnitN R s))
          ((IHSp R).comp (gMat (N * addUnitN R s)) (cMat (addUnitN R r))) := by
        rw [splitPair_zero_absorb s, (IHSp R).assoc, ← (IHSp R).assoc (gMat (addUnitN R s)),
          ← gMat_mul]
    _ = cMat (addUnitN R s) := by
        rw [mul_addUnitN, addUnitN_cancel r, (IHSp R).comp_id]

end InjectiveCounit

/-! ### 7. Pullback Square Theorem over an Arbitrary PID (BSZ Proposition 5.7) -/

/-- The `z × (z + z)` subtraction matrix `[I_z | -I_z]`. -/
def subMat (R : Type u) [CommRing R] (z : ℕ) : Matrix (Fin z) (Fin (z + z)) R :=
  Matrix.of fun i j =>
    if j.val < z then (if i.val = j.val then 1 else 0)
    else (if i.val = j.val - z then -1 else 0)

/-- Adjacent-pair subtraction matrix `z × (z + z)` sending `(2i, 2i+1)` to `x_{2i} - x_{2i+1}`. -/
private def adjSubMat (R : Type u) [CommRing R] (z : ℕ) : Matrix (Fin z) (Fin (z + z)) R :=
  Matrix.of fun i j =>
    if j.val = 2 * i.val then 1
    else if j.val = 2 * i.val + 1 then -1
    else 0

/-- Adjacent-pair duplication matrix `(z + z) × z` sending `i` to `(2i, 2i+1)`. -/
private def adjDupMat (R : Type u) [CommRing R] (z : ℕ) : Matrix (Fin (z + z)) (Fin z) R :=
  Matrix.of fun j i => if j.val = 2 * i.val ∨ j.val = 2 * i.val + 1 then 1 else 0

private theorem gMat_perm_finCongr {a b : ℕ} (h : a = b) :
    gMat (permMatrix R (finCongr h)) = homCast h.symm rfl ((IHSp R).id b) := by
  subst h
  simp [homCast_rfl]

private theorem caps_eq_adjSub (z : ℕ) :
    SelfDualPROP.caps (IHSp R).toPROP z =
      (IHSp R).comp (gMat (adjSubMat R z)) (cMat (addUnitN R z)) := by
  induction z with
  | zero =>
    have h0 : adjSubMat R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by ext i _; exact i.elim0
    rw [SelfDualPROP.caps, h0, addUnitN_zero, gMat_one, cMat_one, (IHSp R).id_comp]
  | succ z ih =>
    have h1 : (SelfDualPROP.cap (P := (IHSp R).toPROP) : (IHSp R).Hom 2 0) =
        (IHSp R).comp (gMat (adjSubMat R 1)) (cMat (addUnit R)) := by
      change blackCap R = _
      rw [blackCap_eq_sub_counit, ← (IHSp R).assoc]
      congr 1
      have hsub1 : addMul R * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addScale R (-1)) =
          adjSubMat R 1 := by
        apply Matrix.ext; intro i j
        fin_cases i; fin_cases j <;>
          simp [addMul, addScale, addTensor_apply_val, Matrix.mul_apply, Matrix.one_apply,
            adjSubMat, Fin.sum_univ_two]
      rw [← hsub1, gMat_mul, gMat_addTensor, gMat_one]
    have hcast_eq :
        homCast (by omega : (z + z) + 2 = (z + 1) + (z + 1)) (Nat.add_zero 0)
          ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
            (SelfDualPROP.cap (P := (IHSp R).toPROP))) =
        (IHSp R).comp
          (gMat (permMatrix R (finCongr (by omega : (z + 1) + (z + 1) = (z + z) + 2))))
          ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
            (SelfDualPROP.cap (P := (IHSp R).toPROP))) := by
      rw [gMat_perm_finCongr]
      have hcomp := PermPROP.homCast_comp (P := (IHSp R).toPROP)
        (by omega : (z + z) + 2 = (z + 1) + (z + 1)) rfl (Nat.add_zero 0)
        ((IHSp R).id ((z + z) + 2))
        ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
          (SelfDualPROP.cap (P := (IHSp R).toPROP)))
      simpa only [(IHSp R).id_comp, homCast_rfl] using hcomp.symm
    have hmat :
        addTensor (adjSubMat R z) (adjSubMat R 1) *
            permMatrix R (finCongr (by omega : (z + 1) + (z + 1) = (z + z) + 2)) =
          adjSubMat R (z + 1) := by
      apply Matrix.ext; intro i j
      rw [mul_permMatrix]
      simp only [addTensor_apply_val, adjSubMat, Matrix.of_apply, finCongr_apply, Fin.val_cast]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [SelfDualPROP.caps, hcast_eq, ih, h1, ← (IHSp R).tensor_comp, ← gMat_addTensor,
      ← cMat_addTensor, ← addUnitN_one, ← addUnitN_add, ← (IHSp R).assoc, ← gMat_mul, hmat]

private theorem caps_eq_adjDup (z : ℕ) :
    SelfDualPROP.caps (IHSp R).toPROP z =
      (IHSp R).comp (cMat (adjDupMat R z)) (gMat (addCounitN R z)) := by
  induction z with
  | zero =>
    have h0 : adjDupMat R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by ext i _; exact i.elim0
    rw [SelfDualPROP.caps, h0, addCounitN_zero, gMat_one, cMat_one, (IHSp R).id_comp]
  | succ z ih =>
    have h1 : (SelfDualPROP.cap (P := (IHSp R).toPROP) : (IHSp R).Hom 2 0) =
        (IHSp R).comp (cMat (adjDupMat R 1)) (gMat (addCounit R)) := by
      change blackCap R = _
      unfold blackCap
      congr 1
      have hdup1 : addComul R = adjDupMat R 1 := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [addComul, adjDupMat]
      rw [hdup1]
    have hcast_eq :
        homCast (by omega : (z + z) + 2 = (z + 1) + (z + 1)) (Nat.add_zero 0)
          ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
            (SelfDualPROP.cap (P := (IHSp R).toPROP))) =
        (IHSp R).comp
          (cMat (permMatrix R (finCongr (by omega : (z + z) + 2 = (z + 1) + (z + 1)))))
          ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
            (SelfDualPROP.cap (P := (IHSp R).toPROP))) := by
      rw [cMat_permMatrix, finCongr_symm, gMat_perm_finCongr]
      have hcomp := PermPROP.homCast_comp (P := (IHSp R).toPROP)
        (by omega : (z + z) + 2 = (z + 1) + (z + 1)) rfl (Nat.add_zero 0)
        ((IHSp R).id ((z + z) + 2))
        ((IHSp R).tensor (SelfDualPROP.caps (IHSp R).toPROP z)
          (SelfDualPROP.cap (P := (IHSp R).toPROP)))
      simpa only [(IHSp R).id_comp, homCast_rfl] using hcomp.symm
    have hmat :
        permMatrix R (finCongr (by omega : (z + z) + 2 = (z + 1) + (z + 1))) *
            addTensor (adjDupMat R z) (adjDupMat R 1) =
          adjDupMat R (z + 1) := by
      apply Matrix.ext; intro i j
      rw [permMatrix_mul_left]
      simp only [addTensor_apply_val, adjDupMat, Matrix.of_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [SelfDualPROP.caps, hcast_eq, ih, h1, ← (IHSp R).tensor_comp, ← cMat_addTensor,
      ← gMat_addTensor, ← addCounitN_one, ← addCounitN_add, ← (IHSp R).assoc, ← cMat_mul, hmat]

/-- `capN z` equals `gMat (subMat R z) ≫ cMat (addUnitN R z)`. -/
theorem capN_eq_sub_counit (z : ℕ) :
    SelfDualPROP.capN (IHSp R).toPROP z =
      (IHSp R).comp (gMat (subMat R z)) (cMat (addUnitN R z)) := by
  unfold SelfDualPROP.capN
  change (IHSp R).comp (PermPROP.elimMap (IHSp R).toPROP (SelfDualPROP.interleavePerm z).symm)
    (SelfDualPROP.caps (IHSp R).toPROP z) = _
  rw [caps_eq_adjSub, ← gMat_permMatrix, ← (IHSp R).assoc, ← gMat_mul]
  congr 2
  apply Matrix.ext; intro i j
  rw [mul_permMatrix]
  simp only [adjSubMat, subMat, Matrix.of_apply, SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `capN r` equals `cMat (finSetOpMat R (finDup r)) ≫ gMat (addCounitN R r)`. -/
theorem capN_eq_split_counit (r : ℕ) :
    SelfDualPROP.capN (IHSp R).toPROP r =
      (IHSp R).comp (cMat (finSetOpMat R (finDup r))) (gMat (addCounitN R r)) := by
  unfold SelfDualPROP.capN
  change (IHSp R).comp (PermPROP.elimMap (IHSp R).toPROP (SelfDualPROP.interleavePerm r).symm)
    (SelfDualPROP.caps (IHSp R).toPROP r) = _
  rw [caps_eq_adjDup, ← gMat_permMatrix, ← cMat_permMatrix, ← (IHSp R).assoc, ← cMat_mul]
  congr 2
  apply Matrix.ext; intro i j
  rw [permMatrix_mul_left]
  simp only [adjDupMat, finSetOpMat_apply, finDup_val, Matrix.of_apply,
    SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Compact-closed wire-bending faithfulness: two morphisms `f₁ f₂ : Hom m n` agree if their
bent forms `(f_i ⊗ id n) ≫ capN n` agree. -/
theorem eq_of_comp_capN {m n : ℕ} {f₁ f₂ : (IHSp R).Hom m n}
    (H : (IHSp R).comp ((IHSp R).tensor f₁ ((IHSp R).id n))
        (SelfDualPROP.capN (IHSp R).toPROP n) =
      (IHSp R).comp ((IHSp R).tensor f₂ ((IHSp R).id n))
        (SelfDualPROP.capN (IHSp R).toPROP n)) :
    f₁ = f₂ := by
  have h1 : propTranspose (propTranspose f₁) = f₂ := by
    apply propTranspose_eq_of_cap_slide
    have hslide : (IHSp R).comp ((IHSp R).tensor ((IHSp R).id m) (propTranspose f₁))
        (SelfDualPROP.capN (IHSp R).toPROP m) =
        (IHSp R).comp ((IHSp R).tensor f₁ ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) := by
      have h := SelfDualCompactCategory.cap_slide (X := (⟨n⟩ : (IHSp R).Obj)) (Y := ⟨m⟩)
        (propTranspose f₁)
      change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id m) (propTranspose f₁))
          (SelfDualPROP.capN (IHSp R).toPROP m) =
        (IHSp R).comp ((IHSp R).tensor (propTranspose (propTranspose f₁)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) at h
      rw [propTranspose_transpose] at h
      exact h
    exact hslide.trans H
  rw [propTranspose_transpose] at h1
  exact h1

section PIDResults

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **BSZ Proposition 5.7 (pullback squares in `IHSp R` over an arbitrary PID)**:
given matrices `A : z × m`, `B : z × n`, `C : m × r`, `D : n × r` forming a pullback square
in `MatAddPROP R` (`A * C = B * D` with the universal property), we have
`gMat A ≫ cMat B = cMat C ≫ gMat D` in `IHSp R`. -/
theorem pullback_eq {z m n r : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R)
    (C : Matrix (Fin m) (Fin r) R) (D : Matrix (Fin n) (Fin r) R)
    (hcomm : A * C = B * D)
    (huniv : ∀ {k : ℕ} (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin n) (Fin k) R),
      A * P = B * Q → ∃! H : Matrix (Fin r) (Fin k) R, C * H = P ∧ D * H = Q) :
    (IHSp R).comp (gMat A) (cMat B) = (IHSp R).comp (cMat C) (gMat D) := by
  -- 1. Bend both sides via `capN n`, reducing to
  --    `gMat M ≫ cMat (addUnitN R z) = cMat CD ≫ gMat (addCounitN R r)`.
  let M : Matrix (Fin z) (Fin (m + n)) R := subMat R z * addTensor A B
  let CD : Matrix (Fin (m + n)) (Fin r) R := addTensor C D * finSetOpMat R (finDup r)
  have hM_cast : ∀ i j, M i (Fin.castAdd n j) = A i j := by
    intro i j
    simp only [M, Matrix.mul_apply, subMat, Matrix.of_apply]
    have hsum : ∀ k : Fin (z + z),
        (if k.val < z then (if i.val = k.val then (1 : R) else 0)
         else (if i.val = k.val - z then -1 else 0)) *
          addTensor A B k (Fin.castAdd n j) =
          if k = Fin.castAdd z i then A i j else 0 := by
      intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · rw [addTensor_apply_castAdd_castAdd]
        simp only [Fin.val_castAdd, k₁.isLt, ↓reduceIte]
        by_cases hk : k₁ = i
        · subst hk; simp
        · have hk' : Fin.castAdd z k₁ ≠ Fin.castAdd z i := fun h =>
            hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          have hval : i.val ≠ k₁.val := fun h => hk (Fin.ext h.symm)
          simp only [hval, hk', ↓reduceIte, zero_mul]
      · rw [addTensor_apply_natAdd_castAdd, mul_zero]
        have hne : Fin.natAdd z k₂ ≠ Fin.castAdd z i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte]
    simp_rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM_nat : ∀ i j, M i (Fin.natAdd m j) = -B i j := by
    intro i j
    simp only [M, Matrix.mul_apply, subMat, Matrix.of_apply]
    have hsum : ∀ k : Fin (z + z),
        (if k.val < z then (if i.val = k.val then (1 : R) else 0)
         else (if i.val = k.val - z then -1 else 0)) *
          addTensor A B k (Fin.natAdd m j) =
          if k = Fin.natAdd z i then -B i j else 0 := by
      intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · rw [addTensor_apply_castAdd_natAdd, mul_zero]
        have hne : Fin.castAdd z k₁ ≠ Fin.natAdd z i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte]
      · rw [addTensor_apply_natAdd_natAdd]
        rw [Fin.val_natAdd, Nat.add_sub_cancel_left]
        have hge : ¬z + k₂.val < z := by omega
        simp only [hge, ↓reduceIte]
        by_cases hk : k₂ = i
        · subst hk; simp
        · have hk' : Fin.natAdd z k₂ ≠ Fin.natAdd z i := fun h =>
            hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          have hval : i.val ≠ k₂.val := fun h => hk (Fin.ext h.symm)
          simp only [hval, hk', ↓reduceIte, zero_mul]
    simp_rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hCD_cast : ∀ i j, CD (Fin.castAdd n i) j = C i j := by
    intro i j
    simp only [CD, Matrix.mul_apply]
    have hsum : ∀ k : Fin (r + r),
        addTensor C D (Fin.castAdd n i) k * finSetOpMat R (finDup r) k j =
          if k = Fin.castAdd r j then C i j else 0 := by
      intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · rw [addTensor_apply_castAdd_castAdd, finSetOpMat_apply, finDup_castAdd]
        by_cases hk : k₁ = j
        · subst hk; simp
        · have hk' : Fin.castAdd r k₁ ≠ Fin.castAdd r j := fun h =>
            hk (Fin.ext (by have := congrArg Fin.val h; simpa using this))
          simp only [hk, hk', ↓reduceIte, mul_zero]
      · rw [addTensor_apply_castAdd_natAdd, zero_mul]
        have hne : Fin.natAdd r k₂ ≠ Fin.castAdd r j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte]
    simp_rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hCD_nat : ∀ i j, CD (Fin.natAdd m i) j = D i j := by
    intro i j
    simp only [CD, Matrix.mul_apply]
    have hsum : ∀ k : Fin (r + r),
        addTensor C D (Fin.natAdd m i) k * finSetOpMat R (finDup r) k j =
          if k = Fin.natAdd r j then D i j else 0 := by
      intro k
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => ?_) k
      · rw [addTensor_apply_natAdd_castAdd, zero_mul]
        have hne : Fin.castAdd r k₁ ≠ Fin.natAdd r j := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [hne, ↓reduceIte]
      · rw [addTensor_apply_natAdd_natAdd, finSetOpMat_apply, finDup_natAdd]
        by_cases hk : k₂ = j
        · subst hk; simp
        · have hk' : Fin.natAdd r k₂ ≠ Fin.natAdd r j := fun h =>
            hk (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
          simp only [hk, hk', ↓reduceIte, mul_zero]
    simp_rw [hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hM_mulVec : ∀ x : Fin (m + n) → R, ∀ i : Fin z,
      (M *ᵥ x) i = (A *ᵥ fun j => x (Fin.castAdd n j)) i -
        (B *ᵥ fun j => x (Fin.natAdd m j)) i := by
    intro x i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, hM_cast, hM_nat, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have hCD_mulVec_cast : ∀ h : Fin r → R, ∀ i : Fin m,
      (CD *ᵥ h) (Fin.castAdd n i) = (C *ᵥ h) i := by
    intro h i
    simp only [Matrix.mulVec, dotProduct, hCD_cast]
  have hCD_mulVec_nat : ∀ h : Fin r → R, ∀ i : Fin n,
      (CD *ᵥ h) (Fin.natAdd m i) = (D *ᵥ h) i := by
    intro h i
    simp only [Matrix.mulVec, dotProduct, hCD_nat]
  have hMCD : M * CD = 0 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add, hM_cast, hM_nat, hCD_cast, hCD_nat, neg_mul,
      Finset.sum_neg_distrib, Matrix.zero_apply]
    have hAC : (∑ k : Fin m, A i k * C k j) = (A * C) i j := rfl
    have hBD : (∑ k : Fin n, B i k * D k j) = (B * D) i j := rfl
    rw [hAC, hBD, hcomm, add_neg_cancel]
  -- 2. Kernel characterization of `M` from the pullback universal property at `k = 1`.
  have hker_univ : ∀ x : Fin (m + n) → R, M *ᵥ x = 0 → ∃! h : Fin r → R, CD *ᵥ h = x := by
    intro x hx
    let P : Matrix (Fin m) (Fin 1) R := Matrix.of fun i _ => x (Fin.castAdd n i)
    let Q : Matrix (Fin n) (Fin 1) R := Matrix.of fun i _ => x (Fin.natAdd m i)
    have hPQ : A * P = B * Q := by
      apply Matrix.ext; intro i j; fin_cases j
      have h0 : (M *ᵥ x) i = 0 := congrFun hx i
      rw [hM_mulVec] at h0
      exact sub_eq_zero.mp h0
    obtain ⟨H, ⟨hCH, hDH⟩, huniq⟩ := huniv P Q hPQ
    refine ⟨fun j => H j 0, ?_, ?_⟩
    · funext idx
      refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
      · rw [hCD_mulVec_cast]
        exact congrFun (congrFun hCH i) 0
      · rw [hCD_mulVec_nat]
        exact congrFun (congrFun hDH i) 0
    · intro h hh
      let H' : Matrix (Fin r) (Fin 1) R := Matrix.of fun j _ => h j
      have hH' : C * H' = P ∧ D * H' = Q := by
        constructor
        · apply Matrix.ext; intro i j; fin_cases j
          change (C *ᵥ h) i = x (Fin.castAdd n i)
          rw [← hCD_mulVec_cast, hh]
        · apply Matrix.ext; intro i j; fin_cases j
          change (D *ᵥ h) i = x (Fin.natAdd m i)
          rw [← hCD_mulVec_nat, hh]
      have heq := huniq H' hH'
      funext j
      exact congrFun (congrFun heq j) 0
  have hCD_inj : Function.Injective CD.mulVec := by
    intro h₁ h₂ h12
    have hx : M *ᵥ (CD *ᵥ h₁) = 0 := by
      rw [Matrix.mulVec_mulVec, hMCD, Matrix.zero_mulVec]
    obtain ⟨h₀, _, huniq⟩ := hker_univ (CD *ᵥ h₁) hx
    exact (huniq h₁ rfl).trans (huniq h₂ h12.symm).symm
  -- 3. Obtain a PID basis `bI` of `range M.mulVecLin` and lift it to a splitting `W`.
  obtain ⟨s, bI⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin z)) (LinearMap.range M.mulVecLin)
  have hmem : ∀ l : Fin s, ∃ v : Fin (m + n) → R, M *ᵥ v = (bI l).val := fun l => (bI l).2
  choose v hv using hmem
  let E : Matrix (Fin z) (Fin s) R := Matrix.of fun i l => (bI l).val i
  have hE_mulVec : ∀ y : Fin s → R, E *ᵥ y = ∑ l : Fin s, y l • (bI l).val := by
    intro y
    funext i
    simp [Matrix.mulVec, dotProduct, E, mul_comm]
  have hE_inj : Function.Injective E.mulVec := by
    intro y₁ y₂ hy
    have hsub : E *ᵥ (y₁ - y₂) = 0 := by rw [Matrix.mulVec_sub, hy, sub_self]
    have hsum : (∑ l : Fin s, (y₁ - y₂) l • bI l) = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simp only [SetLike.val_smul]
      rw [← hE_mulVec, hsub]
    have h0 := Fintype.linearIndependent_iff.mp bI.linearIndependent (y₁ - y₂) hsum
    exact sub_eq_zero.mp (funext h0)
  let W : Matrix (Fin (m + n)) (Fin (r + s)) R :=
    Matrix.of fun i k =>
      if hk : k.val < r then CD i ⟨k.val, hk⟩ else v ⟨k.val - r, by omega⟩ i
  have hW_mulVec : ∀ y : Fin (r + s) → R,
      W *ᵥ y = CD *ᵥ (fun j => y (Fin.castAdd s j)) +
        ∑ l : Fin s, y (Fin.natAdd r l) • v l := by
    intro y
    funext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, W, Matrix.of_apply, Fin.val_castAdd, Fin.val_natAdd]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [j.isLt]
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hge : ¬r + l.val < r := by omega
      simp [hge, mul_comm]
  have hW_inj : Function.Injective W.mulVecLin := by
    intro y₁ y₂ hy
    have hsub : W *ᵥ (y₁ - y₂) = 0 := by
      change W.mulVecLin (y₁ - y₂) = 0
      rw [map_sub, hy, sub_self]
    let y := y₁ - y₂
    have hy0 : CD *ᵥ (fun j => y (Fin.castAdd s j)) +
        ∑ l : Fin s, y (Fin.natAdd r l) • v l = 0 := by
      rw [← hW_mulVec]; exact hsub
    have hM0 : E *ᵥ (fun l => y (Fin.natAdd r l)) = 0 := by
      have h1 := congrArg M.mulVec hy0
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hMCD, Matrix.zero_mulVec, zero_add,
        Matrix.mulVec_zero] at h1
      have h2 : M *ᵥ (∑ l : Fin s, y (Fin.natAdd r l) • v l) =
          ∑ l : Fin s, y (Fin.natAdd r l) • (bI l).val := by
        change M.mulVecLin (∑ l : Fin s, y (Fin.natAdd r l) • v l) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul]; exact congrArg (y (Fin.natAdd r l) • ·) (hv l)
      rw [hE_mulVec, ← h2, h1]
    have hy₂ : (fun l => y (Fin.natAdd r l)) = 0 :=
      hE_inj (by rw [hM0, Matrix.mulVec_zero])
    have hCD0 : CD *ᵥ (fun j => y (Fin.castAdd s j)) = 0 := by
      have hsum0 : (∑ l : Fin s, y (Fin.natAdd r l) • v l) = 0 := by
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [congrFun hy₂ l, Pi.zero_apply, zero_smul]
      rw [hsum0, add_zero] at hy0
      exact hy0
    have hy₁ : (fun j => y (Fin.castAdd s j)) = 0 :=
      hCD_inj (by rw [hCD0, Matrix.mulVec_zero])
    apply sub_eq_zero.mp
    funext k
    refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · exact congrFun hy₁ j
    · exact congrFun hy₂ l
  have hW_surj : Function.Surjective W.mulVecLin := by
    intro x
    let y₂ : Fin s → R := bI.repr ⟨M *ᵥ x, x, rfl⟩
    have hy₂_sum : (∑ l : Fin s, y₂ l • (bI l).val) = M *ᵥ x := by
      have h := congrArg Subtype.val (bI.sum_repr ⟨M *ᵥ x, x, rfl⟩)
      simpa only [Submodule.coe_sum, SetLike.val_smul] using h
    let x' : Fin (m + n) → R := x - ∑ l : Fin s, y₂ l • v l
    have hx' : M *ᵥ x' = 0 := by
      change M.mulVecLin (x - ∑ l : Fin s, y₂ l • v l) = 0
      rw [map_sub, map_sum]
      have hsum : (∑ l : Fin s, M.mulVecLin (y₂ l • v l)) = M *ᵥ x := by
        rw [← hy₂_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul]; exact congrArg (y₂ l • ·) (hv l)
      rw [hsum]; exact sub_self _
    obtain ⟨y₁, hy₁, _⟩ := hker_univ x' hx'
    let y : Fin (r + s) → R := Fin.addCases y₁ y₂
    refine ⟨y, ?_⟩
    change W *ᵥ y = x
    rw [hW_mulVec]
    have h1 : (fun j => y (Fin.castAdd s j)) = y₁ := funext fun j => Fin.addCases_left j
    have h2 : ∀ l, y (Fin.natAdd r l) = y₂ l := fun l => Fin.addCases_right l
    rw [h1, hy₁]
    simp_rw [h2]
    simp [x']
  let φ : (Fin (r + s) → R) ≃ₗ[R] (Fin (m + n) → R) :=
    LinearEquiv.ofBijective W.mulVecLin ⟨hW_inj, hW_surj⟩
  have hrs : r + s = m + n := by
    let b1 : Module.Basis (Fin (r + s)) R (Fin (m + n) → R) := (Pi.basisFun R (Fin (r + s))).map φ
    let b2 : Module.Basis (Fin (m + n)) R (Fin (m + n) → R) := Pi.basisFun R (Fin (m + n))
    have e_idx : Fin (r + s) ≃ Fin (m + n) := b1.indexEquiv b2
    simpa [Fintype.card_fin] using Fintype.card_eq.mpr ⟨e_idx⟩
  -- 4. Package `W` as `U_mat * permMatrix R (finCongr hrs)` with invertible `U_mat`.
  let e_rs : Fin (r + s) ≃ Fin (m + n) := finCongr hrs
  let U_mat : Matrix (Fin (m + n)) (Fin (m + n)) R := W * permMatrix R e_rs.symm
  let U_inv : Matrix (Fin (m + n)) (Fin (m + n)) R :=
    Matrix.of fun i j => φ.symm (Pi.single j 1) (e_rs.symm i)
  have hU_mul_inv : U_mat * U_inv = 1 := by
    apply Matrix.ext; intro i j
    have h1 : (U_mat * U_inv) i j = (W *ᵥ φ.symm (Pi.single j 1)) i := by
      rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      refine Fintype.sum_equiv e_rs.symm _ _ fun k => ?_
      change (W * permMatrix R e_rs.symm) i k * U_inv k j = _
      rw [mul_permMatrix]
      rfl
    have h2 : W *ᵥ φ.symm (Pi.single j 1) = φ (φ.symm (Pi.single j 1)) := rfl
    rw [h1, h2, φ.apply_symm_apply]
    simp [Pi.single_apply, Matrix.one_apply]
  have hU_inv_mul : U_inv * U_mat = 1 := by
    apply Matrix.ext; intro i j
    have hcol : (fun k => U_mat k j) = φ (Pi.single (e_rs.symm j) 1) := by
      funext k
      change (W * permMatrix R e_rs.symm) k j = (W *ᵥ Pi.single (e_rs.symm j) 1) k
      rw [mul_permMatrix, Matrix.mulVec, dotProduct]
      simp [Pi.single_apply]
    have h1 : (U_inv * U_mat) i j =
        (φ.symm (∑ k : Fin (m + n), U_mat k j • Pi.single k 1)) (e_rs.symm i) := by
      rw [map_sum, Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    have hvec : (∑ k : Fin (m + n), U_mat k j • Pi.single k (1 : R)) = fun k => U_mat k j := by
      funext t
      rw [Finset.sum_apply]
      have hterm : ∀ k : Fin (m + n),
          (U_mat k j • Pi.single k (1 : R)) t = if k = t then U_mat t j else 0 := by
        intro k
        rw [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hk : k = t
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      simp_rw [hterm]
      simp
    rw [h1, hvec, hcol, φ.symm_apply_apply, Pi.single_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have h' : e_rs.symm i ≠ e_rs.symm j := fun heq => h (e_rs.symm.injective heq)
      simp [h, h']
  let U : (Matrix (Fin (m + n)) (Fin (m + n)) R)ˣ :=
    { val := U_mat
      inv := U_inv
      val_inv := hU_mul_inv
      inv_val := hU_inv_mul }
  have hW_eq : W = U_mat * permMatrix R e_rs := by
    simp only [U_mat, Matrix.mul_assoc, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl,
      Matrix.mul_one]
  have hW_cancel_R : (IHSp R).comp (gMat W) (cMat W) = (IHSp R).id (r + s) := by
    have hinv : (↑U⁻¹ : Matrix (Fin (m + n)) (Fin (m + n)) R) * U_mat = 1 := hU_inv_mul
    rw [hW_eq, gMat_mul, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (gMat U_mat),
      isUnit_cograph_eq_inv U, ← gMat_mul, hinv, gMat_one, (IHSp R).id_comp,
      cMat_permMatrix, ← gMat_mul, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl, gMat_one]
  have hW_cancel_L : (IHSp R).comp (cMat W) (gMat W) = (IHSp R).id (m + n) := by
    have hmul : U_mat * (↑U⁻¹ : Matrix (Fin (m + n)) (Fin (m + n)) R) = 1 := hU_mul_inv
    rw [hW_eq, gMat_mul, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (cMat (permMatrix R e_rs)),
      cMat_permMatrix, ← gMat_mul, permMatrix_mul, Equiv.symm_trans_self, permMatrix_refl, gMat_one,
      (IHSp R).id_comp, isUnit_cograph_eq_inv U, ← gMat_mul, hmul, gMat_one]
  -- 5. Compute `M * W` and `W * [I_r; 0]`, then equate both sides after precomposing by `gMat W`.
  have hMW : M * W =
      permMatrix R (finCongr (Nat.zero_add z)) * addTensor (addCounitN R r) E := by
    apply Matrix.ext; intro i k
    rw [permMatrix_mul_left]
    refine Fin.addCases (fun j => ?_) (fun l => ?_) k
    · have hleft : (M * W) i (Fin.castAdd s j) = (M * CD) i j := by
        simp only [Matrix.mul_apply, W, Matrix.of_apply, Fin.val_castAdd, j.isLt, ↓reduceDIte]
      rw [hleft, hMCD, Matrix.zero_apply]
      have hidx : (finCongr (Nat.zero_add z)).symm i = Fin.natAdd 0 i := by
        apply Fin.ext; simp
      rw [hidx, addTensor_apply_natAdd_castAdd]
    · have hright : (M * W) i (Fin.natAdd r l) = (M *ᵥ v l) i := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, W, Matrix.of_apply, Fin.val_natAdd]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hge : ¬r + l.val < r := by omega
        simp [hge]
      rw [hright, hv l]
      have hidx : (finCongr (Nat.zero_add z)).symm i = Fin.natAdd 0 i := by
        apply Fin.ext; simp
      rw [hidx, addTensor_apply_natAdd_natAdd]
      rfl
  have hWCD :
      W * addTensor (1 : Matrix (Fin r) (Fin r) R) (addUnitN R s) = CD := by
    apply Matrix.ext; intro i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add]
    have h1 : ∀ k : Fin r,
        W i (Fin.castAdd s k) *
          addTensor (1 : Matrix (Fin r) (Fin r) R) (addUnitN R s) (Fin.castAdd s k) j =
          if k = j then CD i j else 0 := by
      intro k
      have hj : j = Fin.castAdd 0 j := Fin.ext (by simp)
      rw [hj, addTensor_apply_castAdd_castAdd, Matrix.one_apply]
      simp only [W, Matrix.of_apply, Fin.val_castAdd, k.isLt, ↓reduceDIte]
      by_cases h : k = j
      · subst h; simp
      · simp [h]
    have h2 : ∀ l : Fin s,
        W i (Fin.natAdd r l) *
          addTensor (1 : Matrix (Fin r) (Fin r) R) (addUnitN R s) (Fin.natAdd r l) j = 0 := by
      intro l
      have hj : j = Fin.castAdd 0 j := Fin.ext (by simp)
      rw [hj, addTensor_apply_natAdd_castAdd, mul_zero]
    simp_rw [h1, h2]
    simp
  have hLHS_W :
      (IHSp R).comp (gMat W) ((IHSp R).comp (gMat M) (cMat (addUnitN R z))) =
        (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
          (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
    have hperm0 :
        gMat (permMatrix R (finCongr (Nat.zero_add z))) =
          cMat (permMatrix R (finCongr (Nat.zero_add z)).symm) := by
      rw [cMat_permMatrix, Equiv.symm_symm]
    calc
      (IHSp R).comp (gMat W) ((IHSp R).comp (gMat M) (cMat (addUnitN R z)))
        = (IHSp R).comp (gMat (M * W)) (cMat (addUnitN R z)) := by
          rw [← (IHSp R).assoc, ← gMat_mul]
      _ = (IHSp R).comp (gMat (addTensor (addCounitN R r) E))
            ((IHSp R).comp (gMat (permMatrix R (finCongr (Nat.zero_add z))))
              (cMat (addUnitN R z))) := by
          rw [hMW, gMat_mul, (IHSp R).assoc]
      _ = (IHSp R).comp (gMat (addTensor (addCounitN R r) E))
            (cMat (addUnitN R (0 + z))) := by
          rw [hperm0, ← cMat_mul, mul_addUnitN]
      _ = (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            ((IHSp R).comp (gMat (addCounitN R r)) (cMat (addUnitN R 0)))
            ((IHSp R).comp (gMat E) (cMat (addUnitN R z))) := by
          rw [addUnitN_add 0 z, gMat_addTensor, cMat_addTensor, (IHSp R).tensor_comp]
      _ = (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
          rw [addUnitN_zero, cMat_one, (IHSp R).comp_id, injective_counit E hE_inj]
  have hRHS_W :
      (IHSp R).comp (gMat W) ((IHSp R).comp (cMat CD) (gMat (addCounitN R r))) =
        (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
          (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
    have hzr : (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := 0) (n₂ := 0)
        (gMat (addCounitN R r)) ((IHSp R).id 0) = gMat (addCounitN R r) := by
      simpa [homCast_rfl] using (IHSp R).tensor_zero_right (gMat (addCounitN R r))
    calc
      (IHSp R).comp (gMat W) ((IHSp R).comp (cMat CD) (gMat (addCounitN R r)))
        = (IHSp R).comp
            ((IHSp R).comp (gMat W) (cMat W))
            ((IHSp R).comp
              (cMat (addTensor (1 : Matrix (Fin r) (Fin r) R) (addUnitN R s)))
              (gMat (addCounitN R r))) := by
          rw [← hWCD, cMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (gMat W)]
      _ = (IHSp R).comp
            ((IHSp R).tensor (m₁ := r) (n₁ := r) (m₂ := s) (n₂ := 0)
              ((IHSp R).id r) (cMat (addUnitN R s)))
            ((IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := 0) (n₂ := 0)
              (gMat (addCounitN R r)) ((IHSp R).id 0)) := by
          rw [hW_cancel_R, (IHSp R).id_comp, cMat_addTensor, cMat_one, hzr]
      _ = (IHSp R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
          rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
  have hbent :
      (IHSp R).comp (gMat M) (cMat (addUnitN R z)) =
        (IHSp R).comp (cMat CD) (gMat (addCounitN R r)) := by
    have h := congrArg (fun f => (IHSp R).comp (cMat W) f) (hLHS_W.trans hRHS_W.symm)
    simpa only [← (IHSp R).assoc, hW_cancel_L, (IHSp R).id_comp] using h
  -- 6. Apply `eq_of_comp_capN` to deduce `gMat A ≫ cMat B = cMat C ≫ gMat D`.
  apply eq_of_comp_capN
  have hcapL :
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).comp (gMat A) (cMat B)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) =
        (IHSp R).comp (gMat M) (cMat (addUnitN R z)) := by
    have hslideB :
        (IHSp R).comp ((IHSp R).tensor (cMat B) ((IHSp R).id n))
            (SelfDualPROP.capN (IHSp R).toPROP n) =
          (IHSp R).comp ((IHSp R).tensor ((IHSp R).id z) (gMat B))
            (SelfDualPROP.capN (IHSp R).toPROP z) := by
      have h := SelfDualCompactCategory.cap_slide (X := (⟨n⟩ : (IHSp R).Obj)) (Y := ⟨z⟩) (gMat B)
      change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id z) (gMat B))
          (SelfDualPROP.capN (IHSp R).toPROP z) =
        (IHSp R).comp ((IHSp R).tensor (propTranspose (gMat B)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) at h
      rw [← c_eq_transpose_g] at h
      exact h.symm
    calc
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).comp (gMat A) (cMat B)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n)
        = (IHSp R).comp ((IHSp R).tensor (gMat A) ((IHSp R).id n))
            ((IHSp R).comp ((IHSp R).tensor (cMat B) ((IHSp R).id n))
              (SelfDualPROP.capN (IHSp R).toPROP n)) := by
          rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp]
      _ = (IHSp R).comp ((IHSp R).tensor (gMat A) (gMat B))
            (SelfDualPROP.capN (IHSp R).toPROP z) := by
          rw [hslideB, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
      _ = (IHSp R).comp (gMat M) (cMat (addUnitN R z)) := by
          rw [capN_eq_sub_counit z, ← gMat_addTensor, ← (IHSp R).assoc, ← gMat_mul]
  have hcapR :
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).comp (cMat C) (gMat D)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) =
        (IHSp R).comp (cMat CD) (gMat (addCounitN R r)) := by
    have hslideD :
        (IHSp R).comp ((IHSp R).tensor (gMat D) ((IHSp R).id n))
            (SelfDualPROP.capN (IHSp R).toPROP n) =
          (IHSp R).comp ((IHSp R).tensor ((IHSp R).id r) (cMat D))
            (SelfDualPROP.capN (IHSp R).toPROP r) := by
      have h := SelfDualCompactCategory.cap_slide (X := (⟨n⟩ : (IHSp R).Obj)) (Y := ⟨r⟩) (cMat D)
      change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id r) (cMat D))
          (SelfDualPROP.capN (IHSp R).toPROP r) =
        (IHSp R).comp ((IHSp R).tensor (propTranspose (cMat D)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n) at h
      rw [← g_eq_transpose_c] at h
      exact h.symm
    calc
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).comp (cMat C) (gMat D)) ((IHSp R).id n))
          (SelfDualPROP.capN (IHSp R).toPROP n)
        = (IHSp R).comp ((IHSp R).tensor (cMat C) ((IHSp R).id n))
            ((IHSp R).comp ((IHSp R).tensor (gMat D) ((IHSp R).id n))
              (SelfDualPROP.capN (IHSp R).toPROP n)) := by
          rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp]
      _ = (IHSp R).comp ((IHSp R).tensor (cMat C) (cMat D))
            (SelfDualPROP.capN (IHSp R).toPROP r) := by
          rw [hslideD, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
      _ = (IHSp R).comp (cMat CD) (gMat (addCounitN R r)) := by
          rw [capN_eq_split_counit r, ← cMat_addTensor, ← (IHSp R).assoc, ← cMat_mul]
  rw [hcapL, hcapR]
  exact hbent

end PIDResults

end IHSp

end CoherenceTheorems.InteractingHopf
