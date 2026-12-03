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
public import CoherenceTheorems.CategoryTheory.PROP.Combinators
public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.Algebra.Hopf
public import CoherenceTheorems.Syntax.InteractingHopf.Span
public import CoherenceTheorems.Completeness.RingBialgebra

/-!
# Matrix Presentation `IHSpMat R` and Isomorphism `Syntax.IHSp R ≅ IHSpMat R`

This file constructs the matrix-presented dagger PROP `IHSpMat R` of spans of `R`-matrices
(co-product of `MatAddPROP R` and `(MatAddPROP R).op` quotiented by `(W1)–(W5), (W7)`), proves
the core matrix-elimination theorems of Bonchi–Sobociński–Zanasi Section 5 over an arbitrary PID
`R`, and establishes the canonical dagger PROP isomorphism `Syntax.IHSp R ≅ IHSpMat R` via the
universal properties of `Syntax.HAPROP R` and `MatAddPROP R`:

* **Matrix presentation `IHSpMat R`**: `IHPreMat R`, `IHSpMat R`, `IHSpMat.g`, `IHSpMat.c`,
  `IHSpMat.gMat`, `IHSpMat.cMat`, universal properties `IHSpMat.lift` and `IHSpMat.liftPROP`.
* **Self-dual dagger compact closed structure (`toSelfDualPROP`, `toSelfDualDaggerPROP`)** and
  **BSZ Prop. 5.4 (`c_eq_transpose_g`, `dagger_eq_transpose`)** reusing `SelfDualPROP.transpose`
  and `SelfDualPROP.transposeFunctor` from `CategoryTheory.PROP.SelfDual`.
* **Matrix elimination over domains and PIDs**:
  - `IHSpMat.det_ne_zero_cancel` (arbitrary integral domain `R`)
  - `IHSpMat.isUnit_cograph_eq_inv`, `IHSpMat.span_iso_eq` (BSZ Lemmas 5.8–5.9)
  - `IHSpMat.injective_counit` (BSZ Lemma 5.14 generalized)
  - `IHSpMat.pullback_eq` (BSZ Proposition 5.7 over any PID `R`)
* **Dagger PROP isomorphism `Syntax.IHSp R ≅ IHSpMat R`**:
  - `Syntax.IHSp.toIHSpMat R : DaggerPROPFunctor (Syntax.IHSp R) (IHSpMat R)`
  - `IHSpMat.toSyntaxIHSp R : DaggerPROPFunctor (IHSpMat R) (Syntax.IHSp R)`
  - `Syntax.IHSp.equivIHSpMat R : PROPEquiv (Syntax.IHSp R).toPROP (IHSpMat R).toPROP`
  - Transported matrix operations and elimination theorems directly on `Syntax.IHSp R`:
    `Syntax.IHSp.gMat`, `Syntax.IHSp.cMat`, `Syntax.IHSp.det_ne_zero_cancel`,
    `Syntax.IHSp.isUnit_cograph_eq_inv`, `Syntax.IHSp.span_iso_eq`,
    `Syntax.IHSp.injective_counit`, and `Syntax.IHSp.pullback_eq`.
-/

@[expose] public section

universe u v

open CategoryTheory MonoidalCategory BraidedCategory Matrix
open CoherenceTheorems.MatAddCoherence

namespace CoherenceTheorems.InteractingHopf

/-! ### 1. The Pre-Theory `IHPreMat R` -/

/-- Underlying PROP of the pre-theory: coproduct of `MatAddPROP R` and `(MatAddPROP R).op`. -/
abbrev IHPreMatBase (R : Type u) [CommRing R] : PROP.{u} :=
  CoprodPROP (MatAddPROP R) (MatAddPROP R).op

namespace IHPreMat

/-- Embedding `MatAddPROP R ⟶ (IHPreMatBase R).op` sending `A` to `inr A`. -/
def toInrOp (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHPreMatBase R).op where
  map A := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map A
  map_id n := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_id n
  map_comp A B := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_comp B A
  map_tensor A B := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_tensor A B
  map_braid m n := (CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op).map_braid n m

/-- Embedding `(MatAddPROP R).op ⟶ (IHPreMatBase R).op` sending `A` to `inl A`. -/
def toInlOp (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHPreMatBase R).op :=
  (CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op).op

/-- Contravariant involution on `IHPreMatBase R` swapping `inl A ↔ inr A`. -/
def rev (R : Type u) [CommRing R] : PROPFunctor (IHPreMatBase R) (IHPreMatBase R).op :=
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

theorem rev_rev (R : Type u) [CommRing R] {m n : ℕ} (f : (IHPreMatBase R).Hom m n) :
    (rev R).map ((rev R).map f : (IHPreMatBase R).Hom n m) = f := by
  refine CoprodPROP.inductionOn
    (motive := fun f => (rev R).map ((rev R).map f : (IHPreMatBase R).Hom _ _) = f)
    (fun A => rfl)
    (fun A => rfl)
    (fun k => by
      have h1 : ((rev R).map ((IHPreMatBase R).id k) : (IHPreMatBase R).Hom k k) =
          (IHPreMatBase R).id k := (rev R).map_id k
      rw [h1]
      exact (rev R).map_id k)
    (fun {a b c f₁ f₂} ih₁ ih₂ => by
      let r₁ : (IHPreMatBase R).Hom b a := (rev R).map f₁
      let r₂ : (IHPreMatBase R).Hom c b := (rev R).map f₂
      have h1 : ((rev R).map ((IHPreMatBase R).comp f₁ f₂) : (IHPreMatBase R).Hom c a) =
          (IHPreMatBase R).comp r₂ r₁ := (rev R).map_comp f₁ f₂
      rw [h1]
      have h2 : ((rev R).map ((IHPreMatBase R).comp r₂ r₁) : (IHPreMatBase R).Hom a c) =
          (IHPreMatBase R).comp ((rev R).map r₁ : (IHPreMatBase R).Hom a b)
            ((rev R).map r₂ : (IHPreMatBase R).Hom b c) := (rev R).map_comp r₂ r₁
      rw [h2, ih₁, ih₂])
    (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
      let r₁ : (IHPreMatBase R).Hom b₁ a₁ := (rev R).map f₁
      let r₂ : (IHPreMatBase R).Hom b₂ a₂ := (rev R).map f₂
      have h1 : ((rev R).map ((IHPreMatBase R).tensor f₁ f₂) :
          (IHPreMatBase R).Hom (b₁ + b₂) (a₁ + a₂)) =
          (IHPreMatBase R).tensor r₁ r₂ := (rev R).map_tensor f₁ f₂
      rw [h1]
      have h2 : ((rev R).map ((IHPreMatBase R).tensor r₁ r₂) :
          (IHPreMatBase R).Hom (a₁ + a₂) (b₁ + b₂)) =
          (IHPreMatBase R).tensor ((rev R).map r₁ : (IHPreMatBase R).Hom a₁ b₁)
            ((rev R).map r₂ : (IHPreMatBase R).Hom a₂ b₂) := (rev R).map_tensor r₁ r₂
      rw [h2, ih₁, ih₂])
    (fun a b => by
      have h1 : ((rev R).map ((IHPreMatBase R).braid a b) : (IHPreMatBase R).Hom (b + a) (a + b)) =
          (IHPreMatBase R).braid b a := (rev R).map_braid a b
      rw [h1]
      exact (rev R).map_braid b a) f

end IHPreMat

/-- The pre-theory `IHPreMat R`: the coproduct `MatAddPROP R + (MatAddPROP R).op` equipped with the
canonical dagger involution swapping graphs (`inl A`) and cographs (`inr A`). -/
def IHPreMat (R : Type u) [CommRing R] : DaggerPROP.{u} where
  toPROP := IHPreMatBase R
  dagger f := (IHPreMat.rev R).map f
  dagger_id n := (IHPreMat.rev R).map_id n
  dagger_comp f g := (IHPreMat.rev R).map_comp f g
  dagger_dagger f := IHPreMat.rev_rev R f
  dagger_tensor f g := (IHPreMat.rev R).map_tensor f g
  dagger_braid m n := (IHPreMat.rev R).map_braid m n

namespace IHPreMat

/-- Graph embedding `MatAddPROP R ⟶ (IHPreMat R).toPROP`. -/
def inl (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHPreMat R).toPROP :=
  CoprodPROP.inl (MatAddPROP R) (MatAddPROP R).op

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IHPreMat R).toPROP`. -/
def inr (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHPreMat R).toPROP :=
  CoprodPROP.inr (MatAddPROP R) (MatAddPROP R).op

@[simp]
theorem dagger_inl (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (IHPreMat R).dagger ((inl R).map A) = (inr R).map A :=
  rfl

@[simp]
theorem dagger_inr (R : Type u) [CommRing R] {m n : ℕ} (A : (MatAddPROP R).op.Hom m n) :
    (IHPreMat R).dagger ((inr R).map A) = (inl R).map A :=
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

/-- Universal eliminator for `IHPreMat R` into any `DaggerPROP Q`: any PROP functor
`F : MatAddPROP R ⟶ Q.toPROP` extends uniquely to a `DaggerPROPFunctor (IHPreMat R) Q`. -/
def elim {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) : DaggerPROPFunctor (IHPreMat R) Q where
  toPROPFunctor := CoprodPROP.elim F (daggerFun F)
  map_dagger {m n} f := by
    let E : PROPFunctor (IHPreMatBase R) Q.toPROP := CoprodPROP.elim F (daggerFun F)
    change E.map ((rev R).map f : (IHPreMatBase R).Hom n m) = Q.dagger (E.map f)
    refine CoprodPROP.inductionOn
      (motive := fun f => E.map ((rev R).map f : (IHPreMatBase R).Hom _ _) = Q.dagger (E.map f))
      (fun A => rfl)
      (fun A => by
        let A' : (MatAddPROP R).Hom _ _ := A
        change F.map A' = Q.dagger (Q.dagger (F.map A'))
        exact (Q.dagger_dagger (F.map A')).symm)
      (fun k => by
        have h1 : ((rev R).map ((IHPreMatBase R).id k) : (IHPreMatBase R).Hom k k) =
            (IHPreMatBase R).id k := (rev R).map_id k
        rw [h1, E.map_id, Q.dagger_id])
      (fun {a b c f₁ f₂} ih₁ ih₂ => by
        let r₁ : (IHPreMatBase R).Hom b a := (rev R).map f₁
        let r₂ : (IHPreMatBase R).Hom c b := (rev R).map f₂
        have h1 : ((rev R).map ((IHPreMatBase R).comp f₁ f₂) : (IHPreMatBase R).Hom c a) =
            (IHPreMatBase R).comp r₂ r₁ := (rev R).map_comp f₁ f₂
        rw [h1, E.map_comp, E.map_comp, Q.dagger_comp, ih₁, ih₂])
      (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
        let r₁ : (IHPreMatBase R).Hom b₁ a₁ := (rev R).map f₁
        let r₂ : (IHPreMatBase R).Hom b₂ a₂ := (rev R).map f₂
        have h1 : ((rev R).map ((IHPreMatBase R).tensor f₁ f₂) :
            (IHPreMatBase R).Hom (b₁ + b₂) (a₁ + a₂)) =
            (IHPreMatBase R).tensor r₁ r₂ := (rev R).map_tensor f₁ f₂
        rw [h1, E.map_tensor, E.map_tensor, Q.dagger_tensor, ih₁, ih₂])
      (fun a b => by
        have h1 : ((rev R).map ((IHPreMatBase R).braid a b) :
            (IHPreMatBase R).Hom (b + a) (a + b)) =
            (IHPreMatBase R).braid b a := (rev R).map_braid a b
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
    (F : PROPFunctor (MatAddPROP R) Q.toPROP) (H : DaggerPROPFunctor (IHPreMat R) Q)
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
  exact congrArg (fun K : PROPFunctor (IHPreMat R).toPROP Q.toPROP => K.map f) hprop

end IHPreMat

/-! ### 2. Equations `(W1)–(W7)` and the Syntactic Theory `IHSpMat R` -/

/-- The six generating equations `(W1)–(W5), (W7)` of $\mathbf{IH}_R^{\mathrm{Sp}}$ on `IHPreMat R`.
Since `IHSpMat R` is defined via `DaggerQuotPROP`, the daggers `(W5)†` and `(W8) = (W7)†` are
automatically enforced. -/
inductive IHSpMatRel (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHPreMat R).Hom m n → (IHPreMat R).Hom m n → Prop
  | w1 (l : R) (hl : l ≠ 0) :
      IHSpMatRel R
        ((IHPreMat R).comp ((IHPreMat.inl R).map (addScale R l))
          ((IHPreMat.inr R).map (addScale R l)))
        ((IHPreMat R).id 1)
  | w2 :
      IHSpMatRel R
        ((IHPreMat R).comp ((IHPreMat.inl R).map (addUnit R)) ((IHPreMat.inr R).map (addUnit R)))
        ((IHPreMat R).id 0)
  | w3 :
      IHSpMatRel R
        ((IHPreMat R).comp ((IHPreMat.inl R).map (addMul R)) ((IHPreMat.inr R).map (addMul R)))
        ((IHPreMat R).comp (m := 2) (n := 3) (k := 2)
          ((IHPreMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPreMat.inr R).map (addMul R)) ((IHPreMat R).id 1))
          ((IHPreMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPreMat R).id 1) ((IHPreMat.inl R).map (addMul R))))
  | w4 :
      IHSpMatRel R
        ((IHPreMat R).comp (m := 2) (n := 3) (k := 2)
          ((IHPreMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPreMat.inl R).map (addComul R)) ((IHPreMat R).id 1))
          ((IHPreMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPreMat R).id 1) ((IHPreMat.inr R).map (addComul R))))
        ((IHPreMat R).comp ((IHPreMat.inr R).map (addComul R)) ((IHPreMat.inl R).map (addComul R)))
  | w5 :
      IHSpMatRel R
        ((IHPreMat R).comp ((IHPreMat.inl R).map (addUnit R)) ((IHPreMat.inr R).map (addMul R)))
        ((IHPreMat R).comp ((IHPreMat.inr R).map (addCounit R))
          ((IHPreMat R).comp ((IHPreMat.inl R).map (addComul R))
            ((IHPreMat R).tensor ((IHPreMat R).id 1) ((IHPreMat.inl R).map (addScale R (-1))))))
  | w7 (k : R) :
      IHSpMatRel R
        ((IHPreMat R).comp ((IHPreMat.inl R).map (addComul R))
          ((IHPreMat R).tensor ((IHPreMat.inr R).map (addScale R k)) ((IHPreMat R).id 1)))
        ((IHPreMat R).comp ((IHPreMat.inr R).map (addScale R k))
          ((IHPreMat R).comp ((IHPreMat.inl R).map (addComul R))
            ((IHPreMat R).tensor ((IHPreMat R).id 1) ((IHPreMat.inl R).map (addScale R k)))))

/-- The syntactic dagger PROP $\mathbf{IH}_R^{\mathrm{Sp}}$ of spans of `R`-matrices. -/
def IHSpMat (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHPreMat R) (IHSpMatRel R)

namespace IHSpMat

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHPreMat R ⟶ IHSpMat R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHPreMat R) (IHSpMat R) :=
  DaggerQuotPROP.proj (IHPreMat R) (IHSpMatRel R)

/-- Graph embedding `MatAddPROP R ⟶ (IHSpMat R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R) (IHSpMat R).toPROP :=
  (IHPreMat.inl R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(MatAddPROP R).op ⟶ (IHSpMat R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (MatAddPROP R).op (IHSpMat R).toPROP :=
  (IHPreMat.inr R).comp (proj R).toPROPFunctor

/-- Graph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `m ⟶ n` in `IHSpMat R`. -/
def gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHSpMat R).Hom m n :=
  (g R).map A

/-- Cograph of a matrix `A : Matrix (Fin n) (Fin m) R` as a morphism `n ⟶ m` in `IHSpMat R`. -/
def cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (IHSpMat R).Hom n m :=
  (c R).map A

@[simp]
theorem dagger_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSpMat R).dagger (gMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSpMat R).dagger (cMat A) = gMat A :=
  rfl

theorem gMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    gMat (B * A) = (IHSpMat R).comp (gMat A) (gMat B) :=
  (g R).map_comp A B

theorem cMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    cMat (B * A) = (IHSpMat R).comp (cMat B) (cMat A) :=
  (c R).map_comp B A

@[simp]
theorem gMat_one (n : ℕ) : gMat (1 : Matrix (Fin n) (Fin n) R) = (IHSpMat R).id n :=
  (g R).map_id n

@[simp]
theorem cMat_one (n : ℕ) : cMat (1 : Matrix (Fin n) (Fin n) R) = (IHSpMat R).id n :=
  (c R).map_id n

theorem gMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    gMat (addTensor A B) = (IHSpMat R).tensor (gMat A) (gMat B) :=
  (g R).map_tensor A B

theorem cMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    cMat (addTensor A B) = (IHSpMat R).tensor (cMat A) (cMat B) :=
  (c R).map_tensor A B

theorem gMat_braid (m n : ℕ) : gMat (addBraid R m n) = (IHSpMat R).braid m n :=
  (g R).map_braid m n

theorem cMat_braid (m n : ℕ) : cMat (addBraid R m n) = (IHSpMat R).braid n m :=
  (c R).map_braid n m

theorem gMat_permMatrix {m n : ℕ} (e : Fin m ≃ Fin n) :
    gMat (permMatrix R e) = PermPROP.elimMap (IHSpMat R).toPROP e := by
  have hmat : PermPROP.elim (MatAddPROP R) =
      { map := fun σ => permMatrix R σ
        map_id := fun k => permMatrix_refl R k
        map_comp := fun σ₁ σ₂ => (permMatrix_mul R σ₁ σ₂).symm
        map_tensor := fun σ₁ σ₂ => (addTensor_permMatrix R σ₁ σ₂).symm
        map_braid := fun _ _ => rfl } := by
    apply (PermPROP.elim_unique (MatAddPROP R) _).symm
  have h1 : (PermPROP.elim (MatAddPROP R)).map e = permMatrix R e := by
    rw [hmat]
  have h2 : (PermPROP.elim (MatAddPROP R)).comp (g R) = PermPROP.elim (IHSpMat R).toPROP :=
    PermPROP.elim_unique (IHSpMat R).toPROP _
  have h3 := congrArg (fun F : PROPFunctor PermPROP (IHSpMat R).toPROP => F.map e) h2
  change (g R).map ((PermPROP.elim (MatAddPROP R)).map e) =
    PermPROP.elimMap (IHSpMat R).toPROP e at h3
  rwa [h1] at h3

theorem cMat_permMatrix {m n : ℕ} (e : Fin m ≃ Fin n) :
    cMat (permMatrix R e) = gMat (permMatrix R e.symm) := by
  rw [← dagger_gMat, gMat_permMatrix, gMat_permMatrix]
  exact ((PermDaggerPROP.elim (IHSpMat R)).map_dagger e).symm

/-! #### Axioms in `IHSpMat R` and their Daggers -/

theorem w1 (l : R) (hl : l ≠ 0) :
    (IHSpMat R).comp (gMat (addScale R l)) (cMat (addScale R l)) = (IHSpMat R).id 1 :=
  DaggerQuotPROP.sound (.w1 l hl)

theorem w2 :
    (IHSpMat R).comp (gMat (addUnit R)) (cMat (addUnit R)) = (IHSpMat R).id 0 :=
  DaggerQuotPROP.sound .w2

theorem w3 :
    (IHSpMat R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (cMat (addMul R)) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (gMat (addMul R))) :=
  DaggerQuotPROP.sound .w3

theorem w3_dagger :
    (IHSpMat R).comp (gMat (addMul R)) (cMat (addMul R)) =
      (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSpMat R).id 1) (cMat (addMul R)))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSpMat R).id 1)) := by
  have h := congrArg (IHSpMat R).dagger (w3 (R := R))
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat] using h

theorem w4 :
    (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (cMat (addComul R))) =
      (IHSpMat R).comp (cMat (addComul R)) (gMat (addComul R)) :=
  DaggerQuotPROP.sound .w4

theorem w4_dagger :
    (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSpMat R).id 1) (gMat (addComul R)))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1)) =
      (IHSpMat R).comp (cMat (addComul R)) (gMat (addComul R)) := by
  have h := congrArg (IHSpMat R).dagger (w4 (R := R))
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat] using h

theorem w5 :
    (IHSpMat R).comp (gMat (addUnit R)) (cMat (addMul R)) =
      (IHSpMat R).comp (cMat (addCounit R))
        ((IHSpMat R).comp (gMat (addComul R))
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))) :=
  DaggerQuotPROP.sound .w5

theorem w5_dagger :
    (IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R)) =
      (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R (-1))))
        ((IHSpMat R).comp (cMat (addComul R)) (gMat (addCounit R))) := by
  have h := congrArg (IHSpMat R).dagger (w5 (R := R))
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat, (IHSpMat R).assoc] using h

theorem w7 (k : R) :
    (IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor (cMat (addScale R k)) ((IHSpMat R).id 1)) =
      (IHSpMat R).comp (cMat (addScale R k))
        ((IHSpMat R).comp (gMat (addComul R))
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R k)))) :=
  DaggerQuotPROP.sound (.w7 k)

theorem w8 (k : R) :
    (IHSpMat R).comp
        ((IHSpMat R).tensor (gMat (addScale R k)) ((IHSpMat R).id 1))
        (cMat (addComul R)) =
      (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R k)))
        ((IHSpMat R).comp (cMat (addComul R)) (gMat (addScale R k))) := by
  have h := congrArg (IHSpMat R).dagger (w7 (R := R) k)
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat, (IHSpMat R).assoc] using h

/-! #### Universal Properties of `IHSpMat R` -/

/-- Dagger universal property of `IHSpMat R`: any `PROPFunctor (MatAddPROP R) Q.toPROP` into a
`DaggerPROP Q` validating `(W1)–(W5)` and `(W7)` extends uniquely to a
`DaggerPROPFunctor (IHSpMat R) Q`. -/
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
    DaggerPROPFunctor (IHSpMat R) Q :=
  DaggerQuotPROP.lift (IHPreMat.elim F) (by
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
    (hw1 hw2 hw3 hw4 hw5 hw7) (H : DaggerPROPFunctor (IHSpMat R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 :=
  DaggerQuotPROP.hom_ext (IHPreMat.elim_unique F ((proj R).comp H) hF)

/-- Non-dagger universal property of `IHSpMat R`: any pair of PROP functors
`F : MatAddPROP R ⟶ Q` and `G : (MatAddPROP R).op ⟶ Q` validating `(W1)–(W5), (W5)†, (W7), (W8)`
(plus the daggers of `(W3)` and `(W4)`) extends uniquely to a `PROPFunctor (IHSpMat R).toPROP Q`. -/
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
    PROPFunctor (IHSpMat R).toPROP Q :=
  let E : PROPFunctor (IHPreMat R).toPROP Q := CoprodPROP.elim F G
  have hcon : ∀ {m n : ℕ} {f₁ f₂ : (IHPreMat R).Hom m n},
      DaggerPROPCon (IHPreMat R) (IHSpMatRel R) f₁ f₂ →
        E.map f₁ = E.map f₂ ∧ E.map ((IHPreMat R).dagger f₁) = E.map ((IHPreMat R).dagger f₂) := by
    intro m n f₁ f₂ h
    induction h with
    | of hr =>
      cases hr with
      | w1 l hl =>
        refine ⟨hw1 l hl, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_id]
        exact hw1 l hl
      | w2 =>
        refine ⟨hw2, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_id]
        exact hw2
      | w3 =>
        refine ⟨hw3, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_tensor, (IHPreMat R).dagger_id]
        exact hw3_dag
      | w4 =>
        refine ⟨hw4, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_tensor, (IHPreMat R).dagger_id]
        exact hw4_dag
      | w5 =>
        refine ⟨hw5, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_tensor, (IHPreMat R).dagger_id,
          E.map_comp, E.map_tensor, E.map_id, Q.assoc]
        exact hw5_dag
      | w7 k =>
        refine ⟨hw7 k, ?_⟩
        simp only [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_tensor, (IHPreMat R).dagger_id,
          E.map_comp, E.map_tensor, E.map_id, Q.assoc]
        exact hw8 k
    | refl _ => exact ⟨rfl, rfl⟩
    | symm _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ ih₁ ih₂ => exact ⟨ih₁.1.trans ih₂.1, ih₁.2.trans ih₂.2⟩
    | comp _ _ ih₁ ih₂ =>
      refine ⟨by rw [E.map_comp, E.map_comp, ih₁.1, ih₂.1], ?_⟩
      rw [(IHPreMat R).dagger_comp, (IHPreMat R).dagger_comp, E.map_comp, E.map_comp, ih₁.2, ih₂.2]
    | tensor _ _ ih₁ ih₂ =>
      refine ⟨by rw [E.map_tensor, E.map_tensor, ih₁.1, ih₂.1], ?_⟩
      rw [(IHPreMat R).dagger_tensor, (IHPreMat R).dagger_tensor,
        E.map_tensor, E.map_tensor, ih₁.2, ih₂.2]
    | dagger _ ih =>
      refine ⟨ih.2, ?_⟩
      rw [(IHPreMat R).dagger_dagger, (IHPreMat R).dagger_dagger]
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
    (H : PROPFunctor (IHSpMat R).toPROP Q)
    (hF : (g R).comp H = F) (hG : (c R).comp H = G) :
    H = liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8 := by
  ext m n q
  refine DaggerQuotPROP.inductionOn
    (motive := fun q =>
      H.map q = (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map q)
    (fun f => ?_) q
  have hpre : (proj R).toPROPFunctor.comp H = CoprodPROP.elim F G :=
    CoprodPROP.elim_unique F G ((proj R).toPROPFunctor.comp H) hF hG
  exact congrArg (fun K : PROPFunctor (IHPreMat R).toPROP Q => K.map f) hpre

/-! #### Basic `MatAddPROP` Laws Lifted to `gMat` and `cMat` -/

private theorem gMat_addMul_unit_left :
    (IHSpMat R).comp
        ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addUnit R)) ((IHSpMat R).id 1))
        (gMat (addMul R)) = (IHSpMat R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addMul R * addTensor (addUnit R) (1 : Matrix (Fin 1) (Fin 1) R) = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addMul_unit_left R
  rw [h, gMat_one]

private theorem cMat_addMul_unit_right :
    (IHSpMat R).comp (cMat (addMul R))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSpMat R).id 1) (cMat (addUnit R))) = (IHSpMat R).id 1 := by
  rw [← cMat_one 1, ← cMat_addTensor, ← cMat_mul]
  have h : addMul R * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R) = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addMul_unit_right R
  rw [h, cMat_one]

private theorem gMat_addMul_assoc :
    (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSpMat R).id 1))
        (gMat (addMul R)) =
      (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (gMat (addMul R)))
        (gMat (addMul R)) := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_addTensor, ← gMat_mul, ← gMat_mul]
  have h : addMul R * addTensor (addMul R) (1 : Matrix (Fin 1) (Fin 1) R) =
      addMul R * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addMul R) := by
    simpa [MatAddPROP, homCast_rfl] using addMul_assoc R
  rw [h]

private theorem gMat_addMul_comm :
    (IHSpMat R).comp ((IHSpMat R).braid 1 1) (gMat (addMul R)) = gMat (addMul R) := by
  rw [← gMat_braid, ← gMat_mul]
  have h : addMul R * addBraid R 1 1 = addMul R := addMul_comm R
  rw [h]

private theorem gMat_addComul_counit_left :
    (IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (gMat (addCounit R)) ((IHSpMat R).id 1)) = (IHSpMat R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addTensor (addCounit R) (1 : Matrix (Fin 1) (Fin 1) R) * addComul R = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addComul_counit_left R
  rw [h, gMat_one]

private theorem gMat_addComul_counit_right :
    (IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSpMat R).id 1) (gMat (addCounit R))) = (IHSpMat R).id 1 := by
  rw [← gMat_one 1, ← gMat_addTensor, ← gMat_mul]
  have h : addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addCounit R) * addComul R = 1 := by
    simpa [MatAddPROP, homCast_rfl] using addComul_counit_right R
  rw [h, gMat_one]

private theorem cMat_addComul_counit_left :
    (IHSpMat R).comp
        ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addCounit R)) ((IHSpMat R).id 1))
        (cMat (addComul R)) = (IHSpMat R).id 1 := by
  have h := congrArg (IHSpMat R).dagger (gMat_addComul_counit_left (R := R))
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat] using h

private theorem cMat_addComul_counit_right :
    (IHSpMat R).comp
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSpMat R).id 1) (cMat (addCounit R)))
        (cMat (addComul R)) = (IHSpMat R).id 1 := by
  have h := congrArg (IHSpMat R).dagger (gMat_addComul_counit_right (R := R))
  simpa only [(IHSpMat R).dagger_comp, (IHSpMat R).dagger_tensor, (IHSpMat R).dagger_id,
    dagger_gMat, dagger_cMat] using h

private theorem gMat_addComul_cocomm :
    (IHSpMat R).comp (gMat (addComul R)) ((IHSpMat R).braid 1 1) = gMat (addComul R) := by
  rw [← gMat_braid, ← gMat_mul]
  have h : addBraid R 1 1 * addComul R = addComul R := addComul_cocomm R
  rw [h]

private theorem cMat_addComul_coassoc :
    (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1))
        (cMat (addComul R)) =
      (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (cMat (addComul R)))
        (cMat (addComul R)) := by
  rw [← cMat_one 1, ← cMat_addTensor, ← cMat_addTensor, ← cMat_mul, ← cMat_mul]
  have h : addTensor (addComul R) (1 : Matrix (Fin 1) (Fin 1) R) * addComul R =
      addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addComul R) * addComul R := by
    simpa [MatAddPROP, homCast_rfl] using addComul_coassoc R
  rw [h]

private theorem gMat_scale_μ (k : R) :
    (IHSpMat R).comp ((IHSpMat R).tensor (gMat (addScale R k)) (gMat (addScale R k)))
        (gMat (addMul R)) =
      (IHSpMat R).comp (gMat (addMul R)) (gMat (addScale R k)) := by
  rw [← gMat_addTensor, ← gMat_mul, ← gMat_mul]
  have h : addMul R * addTensor (addScale R k) (addScale R k) = addScale R k * addMul R :=
    (MatAddPROP.ringBialg R).scale_μ k
  rw [h]

private theorem cMat_scale_η (k : R) :
    (IHSpMat R).comp (cMat (addScale R k)) (cMat (addUnit R)) = cMat (addUnit R) := by
  rw [← cMat_mul]
  have h : addScale R k * addUnit R = addUnit R := (MatAddPROP.ringBialg R).scale_η k
  rw [h]

private theorem cMat_scale_ε (k : R) :
    (IHSpMat R).comp (cMat (addCounit R)) (cMat (addScale R k)) = cMat (addCounit R) := by
  rw [← cMat_mul]
  have h : addCounit R * addScale R k = addCounit R := (MatAddPROP.ringBialg R).scale_ε k
  rw [h]

/-! ### 3. Self-Dual Dagger Compact Closed Structure & BSZ Proposition 5.4 -/

/-- The black cup `c bε ≫ g bδ : 0 ⟶ 2` in `IHSpMat R`. -/
def blackCup (R : Type u) [CommRing R] : (IHSpMat R).Hom 0 2 :=
  (IHSpMat R).comp (cMat (addCounit R)) (gMat (addComul R))

/-- The black cap `c bδ ≫ g bε : 2 ⟶ 0` in `IHSpMat R`. -/
def blackCap (R : Type u) [CommRing R] : (IHSpMat R).Hom 2 0 :=
  (IHSpMat R).comp (cMat (addComul R)) (gMat (addCounit R))

@[simp]
theorem dagger_blackCup : (IHSpMat R).dagger (blackCup R) = blackCap R := by
  unfold blackCup blackCap
  rw [(IHSpMat R).dagger_comp, dagger_gMat, dagger_cMat]

@[simp]
theorem dagger_blackCap : (IHSpMat R).dagger (blackCap R) = blackCup R := by
  unfold blackCup blackCap
  rw [(IHSpMat R).dagger_comp, dagger_gMat, dagger_cMat]

/-- `IHSpMat R` is a self-dual compact closed PROP with the black cup and cap. -/
instance toSelfDualPROP (R : Type u) [CommRing R] : SelfDualPROP (IHSpMat R).toPROP where
  cup := blackCup R
  cap := blackCap R
  cup_cap := by
    unfold blackCup blackCap
    have h1 : ((IHSpMat R).tensor ((IHSpMat R).id 1)
        ((IHSpMat R).comp (cMat (addCounit R)) (gMat (addComul R))) : (IHSpMat R).Hom 1 3) =
        (IHSpMat R).comp (m := 1) (n := 2) (k := 3)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
            ((IHSpMat R).id 1) (cMat (addCounit R)))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
            ((IHSpMat R).id 1) (gMat (addComul R))) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
    have h2 : ((IHSpMat R).tensor
        ((IHSpMat R).comp (cMat (addComul R)) (gMat (addCounit R))) ((IHSpMat R).id 1) :
          (IHSpMat R).Hom 3 1) =
        (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSpMat R).id 1))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (gMat (addCounit R)) ((IHSpMat R).id 1)) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id]
    rw [h1, h2]
    calc
      (IHSpMat R).comp
          ((IHSpMat R).comp (m := 1) (n := 2) (k := 3)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSpMat R).id 1) (cMat (addCounit R)))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
              ((IHSpMat R).id 1) (gMat (addComul R))))
          ((IHSpMat R).comp (m := 3) (n := 2) (k := 1)
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addComul R)) ((IHSpMat R).id 1))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (gMat (addCounit R)) ((IHSpMat R).id 1)))
        = (IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSpMat R).id 1) (cMat (addCounit R)))
            ((IHSpMat R).comp
              ((IHSpMat R).comp (m := 2) (n := 3) (k := 2)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
                  ((IHSpMat R).id 1) (gMat (addComul R)))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  (cMat (addComul R)) ((IHSpMat R).id 1)))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (gMat (addCounit R)) ((IHSpMat R).id 1))) := by
          simp only [(IHSpMat R).assoc]
      _ = (IHSpMat R).comp
            ((IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
                ((IHSpMat R).id 1) (cMat (addCounit R)))
              (cMat (addComul R)))
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (gMat (addCounit R)) ((IHSpMat R).id 1))) := by
          rw [w4_dagger]; simp only [(IHSpMat R).assoc]
      _ = (IHSpMat R).id 1 := by
          rw [cMat_addComul_counit_right, gMat_addComul_counit_left, (IHSpMat R).id_comp]
  cap_cup := by
    unfold blackCup blackCap
    have h1 : ((IHSpMat R).tensor
        ((IHSpMat R).comp (cMat (addCounit R)) (gMat (addComul R))) ((IHSpMat R).id 1) :
          (IHSpMat R).Hom 1 3) =
        (IHSpMat R).comp (m := 1) (n := 2) (k := 3)
          ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addCounit R)) ((IHSpMat R).id 1))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (gMat (addComul R)) ((IHSpMat R).id 1)) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
    have h2 : ((IHSpMat R).tensor ((IHSpMat R).id 1)
        ((IHSpMat R).comp (cMat (addComul R)) (gMat (addCounit R))) : (IHSpMat R).Hom 3 1) =
        (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (cMat (addComul R)))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
            ((IHSpMat R).id 1) (gMat (addCounit R))) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id]
    rw [h1, h2]
    calc
      (IHSpMat R).comp
          ((IHSpMat R).comp (m := 1) (n := 2) (k := 3)
            ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addCounit R)) ((IHSpMat R).id 1))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              (gMat (addComul R)) ((IHSpMat R).id 1)))
          ((IHSpMat R).comp (m := 3) (n := 2) (k := 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
              ((IHSpMat R).id 1) (cMat (addComul R)))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSpMat R).id 1) (gMat (addCounit R))))
        = (IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              (cMat (addCounit R)) ((IHSpMat R).id 1))
            ((IHSpMat R).comp
              ((IHSpMat R).comp (m := 2) (n := 3) (k := 2)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  (gMat (addComul R)) ((IHSpMat R).id 1))
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSpMat R).id 1) (cMat (addComul R))))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSpMat R).id 1) (gMat (addCounit R)))) := by
          simp only [(IHSpMat R).assoc]
      _ = (IHSpMat R).comp
            ((IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                (cMat (addCounit R)) ((IHSpMat R).id 1))
              (cMat (addComul R)))
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSpMat R).id 1) (gMat (addCounit R)))) := by
          rw [w4]; simp only [(IHSpMat R).assoc]
      _ = (IHSpMat R).id 1 := by
          rw [cMat_addComul_counit_left, gMat_addComul_counit_right, (IHSpMat R).id_comp]
  cup_symm := by
    unfold blackCup
    rw [(IHSpMat R).assoc, gMat_addComul_cocomm]

/-- `IHSpMat R` is a self-dual dagger compact closed PROP (`blackCup† = blackCap`). -/
instance toSelfDualDaggerPROP (R : Type u) [CommRing R] : SelfDualDaggerPROP (IHSpMat R) where
  dagger_cup := dagger_blackCup

end IHSpMat


/-! #### Derived Generator Identities and BSZ Proposition 5.4 (`cMat A = transpose (gMat A)`) -/

namespace IHSpMat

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
        = (IHSpMat R).comp (gMat (addScale R (-1))) ((IHSpMat R).id 1) :=
          ((IHSpMat R).comp_id _).symm
      _ = (IHSpMat R).comp (gMat (addScale R (-1)))
            ((IHSpMat R).comp (gMat (addScale R (-1))) (cMat (addScale R (-1)))) := by
          rw [hw]
      _ = (IHSpMat R).comp (gMat (addScale R (-1) * addScale R (-1)))
            (cMat (addScale R (-1))) := by
          rw [← (IHSpMat R).assoc, ← gMat_mul]
      _ = cMat (addScale R (-1)) := by
          rw [hsq, gMat_one, (IHSpMat R).id_comp]

/-- `blackCap = (id 1 ⊗ g [-1]) ≫ g wμ ≫ c wη`. -/
theorem blackCap_eq_sub_counit :
    blackCap R =
      (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
        ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R))) := by
  have h := w5_dagger (R := R)
  rw [← g_scale_neg_one_eq_c] at h
  have hsq : addScale R (-1) * addScale R (-1) = (1 : Matrix (Fin 1) (Fin 1) R) := by
    apply Matrix.ext; intro i j; fin_cases i; fin_cases j
    simp [addScale, Matrix.mul_apply]
  have hinv : (IHSpMat R).comp
      ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
      ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1)))) = (IHSpMat R).id 2 := by
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, ← gMat_mul, hsq, gMat_one,
      (IHSpMat R).tensor_id]
  calc
    blackCap R
      = (IHSpMat R).comp ((IHSpMat R).id 2) (blackCap R) := ((IHSpMat R).id_comp _).symm
    _ = (IHSpMat R).comp
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
          ((IHSpMat R).comp
            ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1)))) (blackCap R)) := by
        rw [← (IHSpMat R).assoc, hinv]
    _ = (IHSpMat R).comp
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
          ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R))) := by
        unfold blackCap
        rw [← h]

/-- Explicit formula for `c wμ` in terms of `blackCup`, `g [-1]`, and `g wμ`. -/
theorem c_addMul_eq :
    cMat (addMul R) =
      (IHSpMat R).comp (m := 1) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (blackCup R) ((IHSpMat R).id 1))
        ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
            ((IHSpMat R).id 1))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R)))) := by
  have hL : (IHSpMat R).comp
      ((IHSpMat R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        (gMat (addUnit R)) ((IHSpMat R).id 1))
      ((IHSpMat R).comp (gMat (addMul R)) (cMat (addMul R))) = cMat (addMul R) := by
    rw [← (IHSpMat R).assoc, gMat_addMul_unit_left, (IHSpMat R).id_comp]
  rw [← hL, w3, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, w5]
  have hcup : (IHSpMat R).comp (cMat (addCounit R))
      ((IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))) =
      (IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1)))) := by
    unfold blackCup
    rw [(IHSpMat R).assoc]
  rw [hcup]
  have hten : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
      ((IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1)))))
      ((IHSpMat R).id 1)) =
      (IHSpMat R).comp (m := 1) (n := 3) (k := 3)
        ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1) (blackCup R) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-1))))
          ((IHSpMat R).id 1)) := by
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
  rw [hten, (IHSpMat R).assoc]

/-- Bending the white unit via the black cup: `g wη = blackCup ≫ (id 1 ⊗ c wη)`. -/
theorem g_addUnit_eq_cup_c :
    gMat (addUnit R) =
      (IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSpMat R).id 1) (cMat (addUnit R))) := by
  have hsc : (IHSpMat R).comp (gMat (addScale R (-1))) (cMat (addUnit R)) =
      cMat (addUnit R) := by
    rw [g_scale_neg_one_eq_c]
    exact cMat_scale_η (-1)
  have h5 := congrArg (fun f =>
    (IHSpMat R).comp f
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSpMat R).id 1) (cMat (addUnit R))))
    (w5 (R := R))
  rw [(IHSpMat R).assoc, cMat_addMul_unit_right, (IHSpMat R).comp_id] at h5
  rw [h5]
  unfold blackCup
  simp only [(IHSpMat R).assoc]
  rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, hsc]

/-- Bending a black dot with a black cap gives `c bδ`:
`(g bδ ⊗ id 1) ≫ (id 1 ⊗ blackCap) = c bδ`. -/
theorem g_addComul_cap_eq_c :
    (IHSpMat R).comp (m := 2) (n := 3) (k := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
          ((IHSpMat R).id 1) (blackCap R)) =
      cMat (addComul R) := by
  unfold blackCap
  have h2 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0) ((IHSpMat R).id 1)
      ((IHSpMat R).comp (cMat (addComul R)) (gMat (addCounit R)))) =
      (IHSpMat R).comp (m := 3) (n := 2) (k := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (cMat (addComul R)))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSpMat R).id 1) (gMat (addCounit R))) := by
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id]
  rw [h2, ← (IHSpMat R).assoc, w4, (IHSpMat R).assoc, gMat_addComul_counit_right,
    (IHSpMat R).comp_id]

/-- Sliding a scalar across `blackCup`: `blackCup ≫ (c [k] ⊗ id 1) = blackCup ≫ (id 1 ⊗ g [k])`. -/
theorem blackCup_slide_scale (k : R) :
    (IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor (cMat (addScale R k)) ((IHSpMat R).id 1)) =
      (IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R k))) := by
  unfold blackCup
  rw [(IHSpMat R).assoc, w7 k, ← (IHSpMat R).assoc, cMat_scale_ε k, (IHSpMat R).assoc]

private theorem capN_two_eq (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.capN P 2 =
      P.comp (midSwap P 1 1 1 1)
        (P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.cap (P := P))) := by
  simpa [SelfDualPROP.capN_one, homCast_rfl] using SelfDualPROP.capN_add P 1 1

private theorem transpose_g_addCounit :
    SelfDualPROP.transpose (gMat (addCounit R)) = cMat (addCounit R) := by
  apply SelfDualPROP.transpose_eq_of_cupN_slide
  rw [SelfDualPROP.cupN_one, SelfDualPROP.cupN_zero, (IHSpMat R).id_comp]
  have hzl : ((IHSpMat R).tensor ((IHSpMat R).id 0) (cMat (addCounit R)) : (IHSpMat R).Hom 0 1) =
      cMat (addCounit R) := by
    simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left (cMat (addCounit R))
  rw [hzl]
  change (IHSpMat R).comp (blackCup R)
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        (gMat (addCounit R)) ((IHSpMat R).id 1)) = cMat (addCounit R)
  unfold blackCup
  rw [(IHSpMat R).assoc, gMat_addComul_counit_left, (IHSpMat R).comp_id]

private theorem transpose_g_addComul :
    SelfDualPROP.transpose (gMat (addComul R)) = cMat (addComul R) := by
  have hc : SelfDualPROP.transpose (cMat (addComul R)) = gMat (addComul R) := by
    apply SelfDualPROP.transpose_eq_of_capN_slide
    rw [SelfDualPROP.capN_one, capN_two_eq]
    change (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addComul R)))
        (blackCap R) =
      (IHSpMat R).comp ((IHSpMat R).tensor (gMat (addComul R)) ((IHSpMat R).id 2))
        ((IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
          ((IHSpMat R).tensor (blackCap R) (blackCap R)))
    have hcap2 : (IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
        ((IHSpMat R).tensor (blackCap R) (blackCap R)) =
        (IHSpMat R).comp
          ((IHSpMat R).tensor ((IHSpMat R).braid 1 1) ((IHSpMat R).id 2) : (IHSpMat R).Hom 4 4)
          ((IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R))
              ((IHSpMat R).id 1))
            (blackCap R)) := by
      have h1 : ((IHSpMat R).tensor (blackCap R) (blackCap R) : (IHSpMat R).Hom 4 0) =
          (IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
              (blackCap R) ((IHSpMat R).id 2))
            (blackCap R) := by
        have hzl : ((IHSpMat R).tensor ((IHSpMat R).id 0) (blackCap R) : (IHSpMat R).Hom 2 0) =
            blackCap R := by
          simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left (blackCap R)
        calc
          ((IHSpMat R).tensor (blackCap R) (blackCap R) : (IHSpMat R).Hom 4 0)
            = (IHSpMat R).comp
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSpMat R).id 2))
                ((IHSpMat R).tensor ((IHSpMat R).id 0) (blackCap R)) := by
              rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
          _ = _ := by rw [hzl]
      have hmid : (IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSpMat R).id 2)) =
          (IHSpMat R).comp
            ((IHSpMat R).tensor ((IHSpMat R).braid 1 1) ((IHSpMat R).id 2) : (IHSpMat R).Hom 4 4)
            ((IHSpMat R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R))
              ((IHSpMat R).id 1)) := by
        have hbraid3 : (IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
              ((IHSpMat R).id 1) (blackCap R)) =
            (IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSpMat R).id 1)) := by
          have hb1 : (IHSpMat R).comp ((IHSpMat R).braid 1 2)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSpMat R).id 1)) =
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R)) := by
            have hnat' := (IHSpMat R).braid_natural ((IHSpMat R).id 1) (blackCap R)
            have hbr10 : (IHSpMat R).braid 1 0 = (IHSpMat R).id 1 := by
              simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSpMat R).toPROP 1
            rw [hbr10, (IHSpMat R).comp_id] at hnat'
            exact hnat'.symm
          have hhex : (IHSpMat R).braid 1 2 =
              (IHSpMat R).comp (m := 3) (n := 3) (k := 3)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)) := by
            simpa [homCast_rfl] using (IHSpMat R).braid_hexagon 1 1 1
          rw [← hb1, hhex, ← (IHSpMat R).assoc, ← (IHSpMat R).assoc,
            (IHSpMat R).tensor_comp, (IHSpMat R).braid_symm, (IHSpMat R).id_comp,
            (IHSpMat R).tensor_id,
            (IHSpMat R).id_comp]
        have hten := congrArg
          (fun f : (IHSpMat R).Hom 3 1 => (IHSpMat R).tensor f ((IHSpMat R).id 1)) hbraid3
        have hLten : (IHSpMat R).tensor
            ((IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R)))
            ((IHSpMat R).id 1) =
            (IHSpMat R).comp
              ((IHSpMat R).tensor ((IHSpMat R).braid 1 1) ((IHSpMat R).id 2) : (IHSpMat R).Hom 4 4)
              ((IHSpMat R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                  ((IHSpMat R).id 1) (blackCap R))
                ((IHSpMat R).id 1)) := by
          rw [← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
            (IHSpMat R).id_comp]
          congr 1
          have ha := (IHSpMat R).tensor_assoc ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1)
            ((IHSpMat R).id 1)
          simpa [homCast_rfl, (IHSpMat R).tensor_id] using ha
        have hRten : (IHSpMat R).tensor
            ((IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSpMat R).id 1)))
            ((IHSpMat R).id 1) =
            (IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                (blackCap R) ((IHSpMat R).id 2)) := by
          rw [← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
            (IHSpMat R).id_comp]
          have ha1 := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)
            ((IHSpMat R).id 1)
          have ha2 := (IHSpMat R).tensor_assoc (blackCap R) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
          simp only [homCast_rfl, (IHSpMat R).tensor_id] at ha1 ha2
          unfold midSwap
          simp only [homCast_rfl]
          rw [ha1, ha2]
        rw [hLten, hRten] at hten
        exact hten.symm
      rw [h1, ← (IHSpMat R).assoc, hmid, (IHSpMat R).assoc]
    rw [hcap2, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp,
      gMat_addComul_cocomm,
      ← (IHSpMat R).assoc]
    have hass : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        (gMat (addComul R)) ((IHSpMat R).id 2)) =
        (IHSpMat R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (gMat (addComul R)) ((IHSpMat R).id 1))
          ((IHSpMat R).id 1) := by
      have h := (IHSpMat R).tensor_assoc (gMat (addComul R)) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
      simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
    rw [hass, (IHSpMat R).tensor_comp, g_addComul_cap_eq_c, (IHSpMat R).id_comp]
    unfold blackCap
    rw [← (IHSpMat R).assoc, ← (IHSpMat R).assoc]
    congr 1
    exact cMat_addComul_coassoc.symm
  have hinv := congrArg SelfDualPROP.transpose hc
  rw [SelfDualPROP.transpose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_addScale (k : R) :
    SelfDualPROP.transpose (gMat (addScale R k)) = cMat (addScale R k) := by
  have hc : SelfDualPROP.transpose (cMat (addScale R k)) = gMat (addScale R k) := by
    apply SelfDualPROP.transpose_eq_of_cupN_slide
    rw [SelfDualPROP.cupN_one]
    exact blackCup_slide_scale k
  have hinv := congrArg SelfDualPROP.transpose hc
  rw [SelfDualPROP.transpose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_addUnit :
    SelfDualPROP.transpose (gMat (addUnit R)) = cMat (addUnit R) := by
  apply SelfDualPROP.transpose_eq_of_cupN_slide
  rw [SelfDualPROP.cupN_zero, SelfDualPROP.cupN_one, (IHSpMat R).id_comp]
  have hzr : ((IHSpMat R).tensor (gMat (addUnit R)) ((IHSpMat R).id 0) : (IHSpMat R).Hom 0 1) =
      gMat (addUnit R) := by
    simpa [homCast_rfl] using (IHSpMat R).tensor_zero_right (gMat (addUnit R))
  rw [hzr]
  exact g_addUnit_eq_cup_c

private theorem transpose_g_addMul :
    SelfDualPROP.transpose (gMat (addMul R)) = cMat (addMul R) := by
  apply SelfDualPROP.transpose_eq_of_capN_slide
  rw [SelfDualPROP.capN_one, capN_two_eq]
  change (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addMul R))) (blackCap R) =
    (IHSpMat R).comp ((IHSpMat R).tensor (cMat (addMul R)) ((IHSpMat R).id 2))
      ((IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
        ((IHSpMat R).tensor (blackCap R) (blackCap R)))
  let S : (IHSpMat R).Hom 1 1 := gMat (addScale R (-1))
  have hstep1 : (IHSpMat R).comp (m := 2) (n := 3) (k := 1)
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (cMat (addMul R)) ((IHSpMat R).id 1))
      ((IHSpMat R).comp (m := 3) (n := 3) (k := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (blackCap R) ((IHSpMat R).id 1))) =
      (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S) (gMat (addMul R)) := by
    rw [c_addMul_eq]
    have htenR : ∀ {a b c : ℕ} (f₁ : (IHSpMat R).Hom a b) (f₂ : (IHSpMat R).Hom b c),
        (IHSpMat R).tensor ((IHSpMat R).comp f₁ f₂) ((IHSpMat R).id 1) =
          (IHSpMat R).comp ((IHSpMat R).tensor f₁ ((IHSpMat R).id 1))
            ((IHSpMat R).tensor f₂ ((IHSpMat R).id 1)) := fun f₁ f₂ => by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
    have hsplit : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).comp (m := 1) (n := 3) (k := 2)
          ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (blackCup R) ((IHSpMat R).id 1))
          ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor ((IHSpMat R).id 1) S) ((IHSpMat R).id 1))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
              ((IHSpMat R).id 1) (gMat (addMul R)))))
        ((IHSpMat R).id 1)) =
        (IHSpMat R).comp (m := 2) (n := 4) (k := 3)
          ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
            (blackCup R) ((IHSpMat R).id 2))
          ((IHSpMat R).comp (m := 4) (n := 4) (k := 3)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
              ((IHSpMat R).id 1) ((IHSpMat R).tensor S ((IHSpMat R).id 2)))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
              ((IHSpMat R).id 1)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                (gMat (addMul R)) ((IHSpMat R).id 1)))) := by
      rw [htenR, htenR]
      congr 1
      · have h := (IHSpMat R).tensor_assoc (blackCup R) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
        simpa [homCast_rfl, (IHSpMat R).tensor_id] using h
      · congr 1
        · have h1 := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) S ((IHSpMat R).id 1)
          have h2 := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1)
            ((IHSpMat R).tensor S ((IHSpMat R).id 1))
            ((IHSpMat R).id 1)
          have h3 := (IHSpMat R).tensor_assoc S ((IHSpMat R).id 1) ((IHSpMat R).id 1)
          simp only [homCast_rfl, (IHSpMat R).tensor_id] at h1 h2 h3
          rw [h1, h2, h3]
        · have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) (gMat (addMul R)) ((IHSpMat R).id 1)
          simpa [homCast_rfl] using h
    rw [hsplit]
    have hnat_mul : (IHSpMat R).comp
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (gMat (addMul R)) ((IHSpMat R).id 1))
        ((IHSpMat R).braid 1 1) =
        (IHSpMat R).comp ((IHSpMat R).braid 2 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R))) :=
      (IHSpMat R).braid_natural (gMat (addMul R)) ((IHSpMat R).id 1)
    have hnat_S : (IHSpMat R).comp
        ((IHSpMat R).tensor S ((IHSpMat R).id 2) : (IHSpMat R).Hom 3 3) ((IHSpMat R).braid 2 1) =
        (IHSpMat R).comp ((IHSpMat R).braid 2 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSpMat R).id 1) ((IHSpMat R).tensor S ((IHSpMat R).id 1))) := by
      have ha1 := (IHSpMat R).tensor_assoc S ((IHSpMat R).id 1) ((IHSpMat R).id 1)
      simp only [homCast_rfl, (IHSpMat R).tensor_id] at ha1
      rw [← ha1]
      exact (IHSpMat R).braid_natural ((IHSpMat R).tensor S ((IHSpMat R).id 1)) ((IHSpMat R).id 1)
    have hsnake : (IHSpMat R).comp (m := 2) (n := 4) (k := 2)
        ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
          (blackCup R) ((IHSpMat R).id 2))
        ((IHSpMat R).comp (m := 4) (n := 4) (k := 2)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
            ((IHSpMat R).id 1) ((IHSpMat R).braid 2 1))
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSpMat R).id 2))) =
        (IHSpMat R).braid 1 1 := by
      have hhex : (IHSpMat R).braid 2 1 =
          (IHSpMat R).comp (m := 3) (n := 3) (k := 3)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1)) := by
        have h := (IHSpMat R).braid_hexagon 1 1 1
        have hs := (IHSpMat R).braid_symm 2 1
        have h1 : (IHSpMat R).comp ((IHSpMat R).braid 1 2)
            ((IHSpMat R).comp (m := 3) (n := 3) (k := 3)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))) =
            (IHSpMat R).id 3 := by
          simp only [homCast_rfl] at h
          rw [h, (IHSpMat R).assoc,
            ← (IHSpMat R).assoc ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)),
            (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).braid_symm,
            (IHSpMat R).tensor_id,
            (IHSpMat R).id_comp, (IHSpMat R).tensor_comp, (IHSpMat R).braid_symm,
            (IHSpMat R).id_comp,
            (IHSpMat R).tensor_id]
        calc
          (IHSpMat R).braid 2 1
            = (IHSpMat R).comp ((IHSpMat R).braid 2 1) ((IHSpMat R).id 3) :=
              ((IHSpMat R).comp_id _).symm
          _ = (IHSpMat R).comp ((IHSpMat R).braid 2 1)
                ((IHSpMat R).comp ((IHSpMat R).braid 1 2)
                  ((IHSpMat R).comp (m := 3) (n := 3) (k := 3)
                    ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                      ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
                    ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                      ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1)))) := by
              rw [h1]
          _ = _ := by rw [← (IHSpMat R).assoc, hs, (IHSpMat R).id_comp]
      have hsnake1 : (IHSpMat R).comp (m := 1) (n := 3) (k := 1)
          ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (blackCup R) ((IHSpMat R).id 1))
          ((IHSpMat R).comp (m := 3) (n := 3) (k := 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSpMat R).id 1))) =
          (IHSpMat R).id 1 := by
        have hcup_s : (IHSpMat R).comp (blackCup R) ((IHSpMat R).braid 1 1) = blackCup R :=
          SelfDualPROP.cup_symm (P := (IHSpMat R).toPROP)
        have hnat : (IHSpMat R).comp (m := 3) (n := 3) (k := 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSpMat R).id 1)) =
            (IHSpMat R).comp (m := 3) (n := 3) (k := 1)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R)) := by
          have hb1 : (IHSpMat R).comp ((IHSpMat R).braid 1 2)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSpMat R).id 1)) =
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
                ((IHSpMat R).id 1) (blackCap R)) := by
            have hnat' := (IHSpMat R).braid_natural ((IHSpMat R).id 1) (blackCap R)
            have hbr10 : (IHSpMat R).braid 1 0 = (IHSpMat R).id 1 := by
              simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSpMat R).toPROP 1
            rw [hbr10, (IHSpMat R).comp_id] at hnat'
            exact hnat'.symm
          have hhex' : (IHSpMat R).braid 1 2 =
              (IHSpMat R).comp (m := 3) (n := 3) (k := 3)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1))
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)) := by
            simpa [homCast_rfl] using (IHSpMat R).braid_hexagon 1 1 1
          rw [← hb1, hhex', ← (IHSpMat R).assoc, ← (IHSpMat R).assoc,
            (IHSpMat R).tensor_comp, (IHSpMat R).braid_symm, (IHSpMat R).id_comp,
            (IHSpMat R).tensor_id,
            (IHSpMat R).id_comp]
        rw [hnat, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, hcup_s, (IHSpMat R).id_comp]
        exact SelfDualPROP.cap_cup (P := (IHSpMat R).toPROP)
      rw [hhex]
      have ha_t1 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSpMat R).id 1)
          ((IHSpMat R).comp (m := 3) (n := 3) (k := 3)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).braid 1 1) ((IHSpMat R).id 1)))) =
          (IHSpMat R).comp (m := 4) (n := 4) (k := 4)
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 2) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
              ((IHSpMat R).id 1)) := by
        rw [← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
          (IHSpMat R).id_comp]
        congr 1
        · have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).id 1)
            ((IHSpMat R).braid 1 1)
          simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
        · have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)
            ((IHSpMat R).id 1)
          simpa [homCast_rfl] using h.symm
      rw [ha_t1, ← (IHSpMat R).assoc, ← (IHSpMat R).assoc,
        (IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
      have hslide : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
            (blackCup R) ((IHSpMat R).braid 1 1)) =
          (IHSpMat R).comp ((IHSpMat R).braid 1 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (blackCup R) ((IHSpMat R).id 1))
              ((IHSpMat R).id 1)) := by
        have h1 : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSpMat R).braid 1 1)) =
            (IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 0) ((IHSpMat R).braid 1 1))
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                (blackCup R) ((IHSpMat R).id 2)) := by
          rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
        have h2 : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 0) ((IHSpMat R).braid 1 1)) =
            (IHSpMat R).braid 1 1 := by
          simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left ((IHSpMat R).braid 1 1)
        have h3 : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSpMat R).id 2)) =
            (IHSpMat R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (blackCup R) ((IHSpMat R).id 1))
              ((IHSpMat R).id 1) := by
          have h := (IHSpMat R).tensor_assoc (blackCup R) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
          simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
        rw [h1, h2, h3]
      have hcap_ass : ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSpMat R).id 2)) =
          (IHSpMat R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSpMat R).id 1))
            ((IHSpMat R).id 1) := by
        have h := (IHSpMat R).tensor_assoc (blackCap R) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
        simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
      rw [hslide, hcap_ass, (IHSpMat R).assoc, (IHSpMat R).assoc,
        (IHSpMat R).tensor_comp, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).id_comp,
        hsnake1, (IHSpMat R).tensor_id, (IHSpMat R).comp_id]
    calc
      (IHSpMat R).comp (m := 2) (n := 3) (k := 1)
          ((IHSpMat R).comp (m := 2) (n := 4) (k := 3)
            ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSpMat R).id 2))
            ((IHSpMat R).comp (m := 4) (n := 4) (k := 3)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSpMat R).id 1) ((IHSpMat R).tensor S ((IHSpMat R).id 2)))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2)
                ((IHSpMat R).id 1)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  (gMat (addMul R)) ((IHSpMat R).id 1)))))
          ((IHSpMat R).comp (m := 3) (n := 3) (k := 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
              ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (blackCap R) ((IHSpMat R).id 1)))
        = (IHSpMat R).comp (m := 2) (n := 4) (k := 1)
            ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSpMat R).id 2))
            ((IHSpMat R).comp (m := 4) (n := 4) (k := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSpMat R).id 1) ((IHSpMat R).tensor S ((IHSpMat R).id 2)))
              ((IHSpMat R).comp (m := 4) (n := 3) (k := 1)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSpMat R).id 1)
                  ((IHSpMat R).comp ((IHSpMat R).braid 2 1)
                    ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                      ((IHSpMat R).id 1) (gMat (addMul R)))))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                  (blackCap R) ((IHSpMat R).id 1)))) := by
          simp only [(IHSpMat R).assoc]
          congr 2
          rw [← (IHSpMat R).assoc ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) _ _),
            (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, hnat_mul]
      _ = (IHSpMat R).comp (m := 2) (n := 4) (k := 1)
            ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
              (blackCup R) ((IHSpMat R).id 2))
            ((IHSpMat R).comp (m := 4) (n := 4) (k := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                ((IHSpMat R).id 1) ((IHSpMat R).braid 2 1))
              ((IHSpMat R).comp (m := 4) (n := 3) (k := 1)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                  ((IHSpMat R).id 2)
                  ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                  (blackCap R) ((IHSpMat R).id 1)))) := by
          congr 1
          have h1 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSpMat R).id 1)
              ((IHSpMat R).comp ((IHSpMat R).braid 2 1)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSpMat R).id 1) (gMat (addMul R))))) =
              (IHSpMat R).comp (m := 4) (n := 4) (k := 3)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSpMat R).id 1) ((IHSpMat R).braid 2 1))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                  ((IHSpMat R).id 2) (gMat (addMul R))) := by
            rw [← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
              (IHSpMat R).id_comp]
            congr 1
            have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).id 1)
              (gMat (addMul R))
            simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
          rw [h1, ← (IHSpMat R).assoc, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp,
            (IHSpMat R).id_comp,
            hnat_S]
          have h2 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSpMat R).id 1)
              ((IHSpMat R).comp ((IHSpMat R).braid 2 1)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSpMat R).id 1) ((IHSpMat R).tensor S ((IHSpMat R).id 1))))) =
              (IHSpMat R).comp (m := 4) (n := 4) (k := 4)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSpMat R).id 1) ((IHSpMat R).braid 2 1))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                  ((IHSpMat R).id 2) ((IHSpMat R).tensor S ((IHSpMat R).id 1))) := by
            rw [← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
              (IHSpMat R).id_comp]
            congr 1
            have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).id 1)
              ((IHSpMat R).tensor S ((IHSpMat R).id 1))
            simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
          rw [h2, (IHSpMat R).assoc, (IHSpMat R).assoc]
          congr 1
          rw [← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
      _ = (IHSpMat R).comp
            ((IHSpMat R).comp (m := 2) (n := 4) (k := 2)
              ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 2) (n₂ := 2)
                (blackCup R) ((IHSpMat R).id 2))
              ((IHSpMat R).comp (m := 4) (n := 4) (k := 2)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSpMat R).id 1) ((IHSpMat R).braid 2 1))
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSpMat R).id 2))))
            ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))) := by
          have hswap : (IHSpMat R).comp (m := 4) (n := 3) (k := 1)
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                ((IHSpMat R).id 2)
                ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))))
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSpMat R).id 1)) =
              (IHSpMat R).comp (m := 4) (n := 2) (k := 1)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSpMat R).id 2))
                ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))) := by
            rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
            have hzl : ((IHSpMat R).tensor ((IHSpMat R).id 0)
                ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))) :
                (IHSpMat R).Hom 2 1) =
                (IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R)) := by
              simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left
                ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R)))
            conv_rhs => rw [← hzl]
            rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
          rw [hswap]
          simp only [(IHSpMat R).assoc]
      _ = (IHSpMat R).comp ((IHSpMat R).braid 1 1)
            ((IHSpMat R).comp ((IHSpMat R).tensor S ((IHSpMat R).id 1)) (gMat (addMul R))) := by
          rw [hsnake]
      _ = (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S) (gMat (addMul R)) := by
          rw [← (IHSpMat R).assoc, ← (IHSpMat R).braid_natural, (IHSpMat R).assoc, gMat_addMul_comm]
  have hRHS : (IHSpMat R).comp ((IHSpMat R).tensor (cMat (addMul R)) ((IHSpMat R).id 2))
      ((IHSpMat R).comp (midSwap (IHSpMat R).toPROP 1 1 1 1)
        ((IHSpMat R).tensor (blackCap R) (blackCap R))) =
      (IHSpMat R).comp (m := 3) (n := 2) (k := 0)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S) (gMat (addMul R)))
          ((IHSpMat R).id 1))
        (blackCap R) := by
    have h1 : ((IHSpMat R).tensor (blackCap R) (blackCap R) : (IHSpMat R).Hom 4 0) =
        (IHSpMat R).comp
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
            (blackCap R) ((IHSpMat R).id 2))
          (blackCap R) := by
      have hzl : ((IHSpMat R).tensor ((IHSpMat R).id 0) (blackCap R) : (IHSpMat R).Hom 2 0) =
          blackCap R := by
        simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left (blackCap R)
      calc
        ((IHSpMat R).tensor (blackCap R) (blackCap R) : (IHSpMat R).Hom 4 0)
          = (IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                (blackCap R) ((IHSpMat R).id 2))
              ((IHSpMat R).tensor ((IHSpMat R).id 0) (blackCap R)) := by
            rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
        _ = _ := by rw [hzl]
    have h2 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        (cMat (addMul R)) ((IHSpMat R).id 2)) =
        (IHSpMat R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            (cMat (addMul R)) ((IHSpMat R).id 1))
          ((IHSpMat R).id 1) := by
      have h := (IHSpMat R).tensor_assoc (cMat (addMul R)) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
      simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
    have h3 : (midSwap (IHSpMat R).toPROP 1 1 1 1 : (IHSpMat R).Hom 4 4) =
        (IHSpMat R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1))
          ((IHSpMat R).id 1) := by
      unfold midSwap
      have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).braid 1 1)
        ((IHSpMat R).id 1)
      simpa [homCast_rfl] using h.symm
    have h4 : ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
        (blackCap R) ((IHSpMat R).id 2)) =
        (IHSpMat R).tensor (m₁ := 3) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (blackCap R) ((IHSpMat R).id 1))
          ((IHSpMat R).id 1) := by
      have h := (IHSpMat R).tensor_assoc (blackCap R) ((IHSpMat R).id 1) ((IHSpMat R).id 1)
      simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
    rw [h1, h2, h3, h4, ← (IHSpMat R).assoc, ← (IHSpMat R).assoc,
      (IHSpMat R).tensor_comp, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).id_comp,
      (IHSpMat R).assoc ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (cMat (addMul R)) ((IHSpMat R).id 1)), hstep1]
  rw [hRHS, blackCap_eq_sub_counit]
  have hSμ : (IHSpMat R).comp ((IHSpMat R).tensor S S) (gMat (addMul R)) =
      (IHSpMat R).comp (gMat (addMul R)) S := gMat_scale_μ (-1)
  have hL : (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addMul R)))
      ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S)
        ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R)))) =
      (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id 1) ((IHSpMat R).tensor S S) : (IHSpMat R).Hom 3 3)
        ((IHSpMat R).comp (m := 3) (n := 2) (k := 0)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R)))
          ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R)))) := by
    rw [← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, ← hSμ,
      ← (IHSpMat R).id_comp ((IHSpMat R).id 1), ← (IHSpMat R).tensor_comp,
      (IHSpMat R).id_comp, (IHSpMat R).assoc]
  have hR : (IHSpMat R).comp (m := 3) (n := 2) (k := 0)
      ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S) (gMat (addMul R)))
        ((IHSpMat R).id 1))
      ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) S)
        ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R)))) =
      (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id 1) ((IHSpMat R).tensor S S) : (IHSpMat R).Hom 3 3)
        ((IHSpMat R).comp (m := 3) (n := 2) (k := 0)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (gMat (addMul R)) ((IHSpMat R).id 1))
          ((IHSpMat R).comp (gMat (addMul R)) (cMat (addUnit R)))) := by
    have ha := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) S S
    simp only [homCast_rfl] at ha
    rw [← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp,
      ← (IHSpMat R).comp_id S, ← (IHSpMat R).tensor_comp, (IHSpMat R).comp_id, ha,
      (IHSpMat R).assoc]
  rw [hL, hR]
  simp only [← (IHSpMat R).assoc]
  rw [(IHSpMat R).assoc _ ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
      ((IHSpMat R).id 1) (gMat (addMul R))),
    (IHSpMat R).assoc _ ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
      (gMat (addMul R)) ((IHSpMat R).id 1)),
    gMat_addMul_assoc]

/-- **BSZ Proposition 5.4 (matrices)**: for every matrix `A : Matrix (Fin n) (Fin m) R`,
its cograph equals the compact-closed transpose of its graph:
`cMat A = SelfDualPROP.transpose (gMat A)`. -/
theorem c_eq_transpose_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    cMat A = SelfDualPROP.transpose (gMat A) := by
  let Fop : PROPFunctor (MatAddPROP R) (IHSpMat R).toPROP.op := (c R).op
  let Gop : PROPFunctor (MatAddPROP R) (IHSpMat R).toPROP.op :=
    ((g R).op.comp (SelfDualPROP.transposeFunctor (IHSpMat R).toPROP)).op
  let B : RingBialgInPROP R (IHSpMat R).toPROP.op := (MatAddPROP.ringBialg R).map Fop
  have hF : Fop = MatAddPROP.elim B :=
    MatAddPROP.elim_unique_eq B Fop rfl rfl rfl rfl (fun _ => rfl)
  have hG : Gop = MatAddPROP.elim B :=
    MatAddPROP.elim_unique_eq B Gop
      transpose_g_addMul transpose_g_addUnit transpose_g_addComul transpose_g_addCounit
      transpose_g_addScale
  have hFG : Fop = Gop := hF.trans hG.symm
  exact congrArg (fun K : PROPFunctor (MatAddPROP R) (IHSpMat R).toPROP.op => K.map A) hFG

/-- Dual form of BSZ Proposition 5.4: `gMat A = SelfDualPROP.transpose (cMat A)`. -/
theorem g_eq_transpose_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    gMat A = SelfDualPROP.transpose (cMat A) := by
  rw [c_eq_transpose_g, SelfDualPROP.transpose_transpose]

/-- **BSZ Proposition 5.4 (all morphisms)**: on every morphism of `IHSpMat R`, the dagger coincides
with the compact-closed transpose (`f† = SelfDualPROP.transpose f`). -/
theorem dagger_eq_transpose {m n : ℕ} (f : (IHSpMat R).Hom m n) :
    (IHSpMat R).dagger f = SelfDualPROP.transpose f := by
  refine Quot.inductionOn (motive := fun (q : (IHSpMat R).Hom m n) =>
    (IHSpMat R).dagger q = SelfDualPROP.transpose q) f fun t => ?_
  change (IHSpMat R).dagger ((proj R).map t) = SelfDualPROP.transpose ((proj R).map t)
  refine CoprodPROP.inductionOn
    (motive := fun t =>
      (IHSpMat R).dagger ((proj R).map t) = SelfDualPROP.transpose ((proj R).map t))
    (fun A => by
      let A' : Matrix (Fin _) (Fin _) R := A
      change cMat A' = SelfDualPROP.transpose (gMat A')
      exact c_eq_transpose_g A')
    (fun A => by
      let A' : Matrix (Fin _) (Fin _) R := A
      change gMat A' = SelfDualPROP.transpose (cMat A')
      exact g_eq_transpose_c A')
    (fun k => by
      have h1 : (proj R).map ((IHPreMatBase R).id k) = (IHSpMat R).id k := (proj R).map_id k
      rw [h1, (IHSpMat R).dagger_id, SelfDualPROP.transpose_id])
    (fun {a b c f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreMatBase R).comp f₁ f₂) =
          (IHSpMat R).comp ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_comp f₁ f₂
      rw [h1, (IHSpMat R).dagger_comp, ih₁, ih₂, SelfDualPROP.transpose_comp])
    (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreMatBase R).tensor f₁ f₂) =
          (IHSpMat R).tensor ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_tensor f₁ f₂
      rw [h1, (IHSpMat R).dagger_tensor, ih₁, ih₂, SelfDualPROP.transpose_tensor])
    (fun a b => by
      have h1 : (proj R).map ((IHPreMatBase R).braid a b) = (IHSpMat R).braid a b :=
        (proj R).map_braid a b
      rw [h1, (IHSpMat R).dagger_braid, SelfDualPROP.transpose_braid]) t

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
    (IHSpMat R).comp (m := 1) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
          ((IHSpMat R).id 1) (blackCup R))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1)) =
      gMat (addComul R) := by
  unfold blackCup
  have h1 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSpMat R).id 1)
      ((IHSpMat R).comp (cMat (addCounit R)) (gMat (addComul R)))) =
      (IHSpMat R).comp (m := 1) (n := 2) (k := 3)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSpMat R).id 1) (cMat (addCounit R)))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSpMat R).id 1) (gMat (addComul R))) := by
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
  rw [h1, (IHSpMat R).assoc, w4_dagger, ← (IHSpMat R).assoc, cMat_addComul_counit_right,
    (IHSpMat R).id_comp]

/-- Cograph of a `2 × 2` elementary shear equals the graph of its inverse shear:
`cMat (shearMat R r) = gMat (shearMat R (-r))`. -/
theorem c_shearMat_eq_g_neg (r : R) :
    cMat (shearMat R r) = gMat (shearMat R (-r)) := by
  have hL : cMat (shearMat R r) =
      (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSpMat R).id 1) (cMat (addMul R)))
        ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSpMat R).id 1) ((IHSpMat R).tensor (cMat (addScale R r)) ((IHSpMat R).id 1)))
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSpMat R).id 1))) := by
    rw [shearMat_eq_comp r, cMat_mul, cMat_mul, cMat_addTensor, cMat_addTensor, cMat_addTensor,
      cMat_addTensor, cMat_one]
  have hR : gMat (shearMat R (-r)) =
      (IHSpMat R).comp (m := 2) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (gMat (addComul R)) ((IHSpMat R).id 1))
        ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSpMat R).id 1) ((IHSpMat R).tensor (gMat (addScale R (-r))) ((IHSpMat R).id 1)))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R)))) := by
    rw [shearMat_eq_comp (-r), gMat_mul, gMat_mul, gMat_addTensor, gMat_addTensor, gMat_addTensor,
      gMat_addTensor, gMat_one, (IHSpMat R).assoc]
  rw [hL, hR, c_addMul_eq]
  let S : (IHSpMat R).Hom 1 1 := gMat (addScale R (-1))
  have htenL : ∀ {a b c : ℕ} (f₁ : (IHSpMat R).Hom a b) (f₂ : (IHSpMat R).Hom b c),
      (IHSpMat R).tensor ((IHSpMat R).id 1) ((IHSpMat R).comp f₁ f₂) =
        (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) f₁)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) f₂) := fun f₁ f₂ => by
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
  rw [htenL, htenL]
  have ha1 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 3) ((IHSpMat R).id 1)
      ((IHSpMat R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        (blackCup R) ((IHSpMat R).id 1))) =
      (IHSpMat R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSpMat R).id 1) (blackCup R))
        ((IHSpMat R).id 1) := by
    have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) (blackCup R) ((IHSpMat R).id 1)
    simpa [homCast_rfl] using h.symm
  have ha2 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3) ((IHSpMat R).id 1)
      ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).tensor ((IHSpMat R).id 1) S) ((IHSpMat R).id 1))) =
      (IHSpMat R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S))
        ((IHSpMat R).id 1) := by
    have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S)
      ((IHSpMat R).id 1)
    simpa [homCast_rfl] using h.symm
  have ha3 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSpMat R).id 1)
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
        ((IHSpMat R).id 1) (gMat (addMul R)))) =
      (IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSpMat R).id 2) (gMat (addMul R)) := by
    have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).id 1) (gMat (addMul R))
    simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
  have ha4 : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) ((IHSpMat R).id 1)
      ((IHSpMat R).tensor (cMat (addScale R r)) ((IHSpMat R).id 1))) =
      (IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r))) ((IHSpMat R).id 1) := by
    have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) (cMat (addScale R r)) ((IHSpMat R).id 1)
    simpa [homCast_rfl] using h.symm
  -- Swap `(id 2 ⊗ g wμ)` past `((id 1 ⊗ c [r]) ≫ c bδ) ⊗ id 1`.
  have hpush : (IHSpMat R).comp (m := 4) (n := 3) (k := 2)
      ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSpMat R).id 2) (gMat (addMul R)))
      ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r))) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1))) =
      (IHSpMat R).comp (m := 4) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
              (cMat (addComul R)))
            ((IHSpMat R).id 1))
          ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSpMat R).id 1) (gMat (addMul R))) := by
    have hcomp_left : (IHSpMat R).comp (m := 3) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r))) ((IHSpMat R).id 1))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1)) =
        (IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSpMat R).id 1) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
    rw [hcomp_left, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
    have hL2 : (IHSpMat R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSpMat R).id 1))
        ((IHSpMat R).id 1) =
        (IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSpMat R).id 2) := by
      have h := (IHSpMat R).tensor_assoc
        ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
          (cMat (addComul R)))
        ((IHSpMat R).id 1) ((IHSpMat R).id 1)
      simpa [homCast_rfl, (IHSpMat R).tensor_id] using h
    rw [hL2, (IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
  -- Core `1 ⟶ 2` identity on wire 0:
  have hcore : (IHSpMat R).comp (m := 1) (n := 3) (k := 2)
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSpMat R).id 1) (blackCup R))
      ((IHSpMat R).comp (m := 3) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
            (cMat (addComul R)))
          ((IHSpMat R).id 1))) =
      (IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))) := by
    have hsplit_c : ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
          (cMat (addComul R)))
        ((IHSpMat R).id 1)) =
        (IHSpMat R).comp (m := 3) (n := 3) (k := 2)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSpMat R).id 1) ((IHSpMat R).tensor (cMat (addScale R r)) ((IHSpMat R).id 1)))
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSpMat R).id 1)) := by
      rw [ha4, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
    have hslide : (IHSpMat R).comp (blackCup R)
        ((IHSpMat R).tensor (cMat (addScale R r)) S) =
        (IHSpMat R).comp (blackCup R)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))) := by
      have hfac : ((IHSpMat R).tensor (cMat (addScale R r)) S) =
          (IHSpMat R).comp ((IHSpMat R).tensor (cMat (addScale R r)) ((IHSpMat R).id 1))
            ((IHSpMat R).tensor ((IHSpMat R).id 1) S) := by
        rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
      have hmul : addScale R (-1) * addScale R r = addScale R (-r) := by
        apply Matrix.ext; intro i j; fin_cases i; fin_cases j
        simp [addScale, Matrix.mul_apply]
      rw [hfac, ← (IHSpMat R).assoc, blackCup_slide_scale r, (IHSpMat R).assoc,
        (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, ← gMat_mul, hmul]
    have hmid : (IHSpMat R).comp (m := 3) (n := 3) (k := 3)
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).tensor (cMat (addScale R r)) ((IHSpMat R).id 1))) =
        (IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSpMat R).id 1) ((IHSpMat R).tensor (cMat (addScale R r)) S) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).tensor_comp,
        (IHSpMat R).id_comp, (IHSpMat R).comp_id]
    rw [hsplit_c,
      ← (IHSpMat R).assoc ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) _ _),
      hmid, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, hslide]
    have hpull : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSpMat R).id 1)
        ((IHSpMat R).comp (blackCup R)
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))))) =
        (IHSpMat R).comp (m := 1) (n := 3) (k := 3)
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
            ((IHSpMat R).id 1) (blackCup R))
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).id 2) (gMat (addScale R (-r)))) := by
      rw [htenL]
      congr 1
      have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) ((IHSpMat R).id 1)
        (gMat (addScale R (-r)))
      simpa [homCast_rfl, (IHSpMat R).tensor_id] using h.symm
    rw [hpull, (IHSpMat R).assoc]
    have hcomm : (IHSpMat R).comp (m := 3) (n := 3) (k := 2)
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSpMat R).id 2) (gMat (addScale R (-r))))
        ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          (cMat (addComul R)) ((IHSpMat R).id 1)) =
        (IHSpMat R).comp (m := 3) (n := 2) (k := 2)
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSpMat R).id 1))
          ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))) := by
      rw [(IHSpMat R).tensor_comp, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp,
        (IHSpMat R).comp_id,
        (IHSpMat R).comp_id, (IHSpMat R).id_comp]
    rw [hcomm, ← (IHSpMat R).assoc, blackCup_c_addComul_eq_g]
  -- Assemble using `ha1, ha2, ha3, ha4, hpush, hcore`.
  rw [ha1, ha2, ha3, ha4]
  calc
    (IHSpMat R).comp
        ((IHSpMat R).comp
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
              ((IHSpMat R).id 1) (blackCup R))
            ((IHSpMat R).id 1))
          ((IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S))
              ((IHSpMat R).id 1))
            ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
              ((IHSpMat R).id 2) (gMat (addMul R)))))
        ((IHSpMat R).comp
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r))) ((IHSpMat R).id 1))
          ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            (cMat (addComul R)) ((IHSpMat R).id 1)))
      = (IHSpMat R).comp
          ((IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 3) (m₂ := 1) (n₂ := 1)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
                ((IHSpMat R).id 1) (blackCup R))
              ((IHSpMat R).id 1))
            ((IHSpMat R).comp
              ((IHSpMat R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSpMat R).id 1) ((IHSpMat R).tensor ((IHSpMat R).id 1) S))
                ((IHSpMat R).id 1))
              ((IHSpMat R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((IHSpMat R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  ((IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id 1) (cMat (addScale R r)))
                    (cMat (addComul R)))
                  ((IHSpMat R).id 1))
                ((IHSpMat R).id 1))))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R))) := by
        rw [(IHSpMat R).assoc, (IHSpMat R).assoc, hpush, ← (IHSpMat R).assoc, ← (IHSpMat R).assoc,
          ← (IHSpMat R).assoc]
    _ = (IHSpMat R).comp
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))))
            ((IHSpMat R).id 1))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSpMat R).id 1) (gMat (addMul R))) := by
        rw [(IHSpMat R).tensor_comp, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp,
          (IHSpMat R).id_comp, hcore]
    _ = _ := by
        have htenR : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r)))))
            ((IHSpMat R).id 1)) =
            (IHSpMat R).comp (m := 2) (n := 3) (k := 3)
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                (gMat (addComul R)) ((IHSpMat R).id 1))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1)
                ((IHSpMat R).tensor (gMat (addScale R (-r))) ((IHSpMat R).id 1))) := by
          have hassoc :
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSpMat R).id 1)
                ((IHSpMat R).tensor (gMat (addScale R (-r))) ((IHSpMat R).id 1))) =
                (IHSpMat R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSpMat R).tensor ((IHSpMat R).id 1) (gMat (addScale R (-r))))
                  ((IHSpMat R).id 1) := by
            have h := (IHSpMat R).tensor_assoc ((IHSpMat R).id 1) (gMat (addScale R (-r)))
              ((IHSpMat R).id 1)
            simpa [homCast_rfl] using h.symm
          rw [hassoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
        rw [htenR, (IHSpMat R).assoc]

/-- **(D9) Elementary shear cancellation**: `gMat (shearMat R r) ≫ cMat (shearMat R r) = id 2`. -/
theorem shear_cancel (r : R) :
    (IHSpMat R).comp (gMat (shearMat R r)) (cMat (shearMat R r)) = (IHSpMat R).id 2 := by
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
    (IHSpMat R).comp (gMat (Matrix.transvection i j r)) (cMat (Matrix.transvection i j r)) =
      (IHSpMat R).id n := by
  rw [c_transvection_eq_g_neg hij r, ← gMat_mul,
    Matrix.transvection_mul_transvection_same i j hij (-r) r, neg_add_cancel,
    Matrix.transvection_zero, gMat_one]

/-- **(D11) Black special law**: `gMat (addComul R) ≫ cMat (addComul R) = id 1`. -/
theorem black_special :
    (IHSpMat R).comp (gMat (addComul R)) (cMat (addComul R)) = (IHSpMat R).id 1 := by
  have hfac : addComul R =
      shearMat R 1 * addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R) := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [addComul, shearMat, addUnit, addTensor_apply_val, Matrix.mul_apply, Matrix.one_apply]
  rw [hfac, gMat_mul, cMat_mul, (IHSpMat R).assoc, ← (IHSpMat R).assoc (gMat (shearMat R 1)),
    shear_cancel 1, (IHSpMat R).id_comp, gMat_addTensor, cMat_addTensor, gMat_one, cMat_one,
    (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, w2]
  simpa [homCast_rfl] using (IHSpMat R).tensor_zero_right ((IHSpMat R).id 1)

/-- Zero-copy absorption: `g bδ ≫ (id 1 ⊗ c wη) = c wη ≫ g wη`. -/
theorem zero_copy_absorb :
    (IHSpMat R).comp (gMat (addComul R))
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSpMat R).id 1) (cMat (addUnit R))) =
      (IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
  have hleft :
      (IHSpMat R).comp (gMat (addComul R))
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            (cMat (addUnit R)) ((IHSpMat R).id 1)) =
        (IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
    have hsc0 : addScale R 0 = addUnit R * addCounit R := by
      apply Matrix.ext; intro i j; fin_cases i; fin_cases j
      simp [addScale, addUnit, addCounit, Matrix.mul_apply]
    have hεη : (IHSpMat R).comp (cMat (addCounit R)) (cMat (addUnit R)) = (IHSpMat R).id 0 := by
      rw [← cMat_mul]
      have h : addCounit R * addUnit R = (1 : Matrix (Fin 0) (Fin 0) R) := by
        apply Matrix.ext; intro i _; exact i.elim0
      rw [h, cMat_one]
    have h7 := w7 (R := R) 0
    rw [hsc0, gMat_mul, cMat_mul] at h7
    have hpost := congrArg (fun f =>
      (IHSpMat R).comp f
        ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (cMat (addUnit R)) ((IHSpMat R).id 1))) h7
    have hLHS :
        (IHSpMat R).comp
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor ((IHSpMat R).comp (cMat (addUnit R)) (cMat (addCounit R)))
                ((IHSpMat R).id 1)))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSpMat R).id 1)) =
          (IHSpMat R).comp (gMat (addComul R))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSpMat R).id 1)) := by
      rw [(IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).assoc, hεη, (IHSpMat R).comp_id,
        (IHSpMat R).id_comp]
    have hRHS :
        (IHSpMat R).comp
            ((IHSpMat R).comp ((IHSpMat R).comp (cMat (addUnit R)) (cMat (addCounit R)))
              ((IHSpMat R).comp (gMat (addComul R))
                ((IHSpMat R).tensor ((IHSpMat R).id 1)
                  ((IHSpMat R).comp (gMat (addCounit R)) (gMat (addUnit R))))))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              (cMat (addUnit R)) ((IHSpMat R).id 1)) =
          (IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
      have htenR : ((IHSpMat R).tensor ((IHSpMat R).id 1)
          ((IHSpMat R).comp (gMat (addCounit R)) (gMat (addUnit R))) : (IHSpMat R).Hom 2 2) =
          (IHSpMat R).comp (m := 2) (n := 1) (k := 2)
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSpMat R).id 1) (gMat (addCounit R)))
            ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSpMat R).id 1) (gMat (addUnit R))) := by
        rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
      rw [htenR, ← (IHSpMat R).assoc (gMat (addComul R)), gMat_addComul_counit_right,
        (IHSpMat R).id_comp, (IHSpMat R).assoc, (IHSpMat R).assoc,
        (IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
      have hzl : ((IHSpMat R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          ((IHSpMat R).id 0) (gMat (addUnit R))) = gMat (addUnit R) := by
        simpa [homCast_rfl] using (IHSpMat R).tensor_zero_left (gMat (addUnit R))
      have hsplit : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          (cMat (addUnit R)) (gMat (addUnit R))) =
          (IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
        calc
          ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
              (cMat (addUnit R)) (gMat (addUnit R)))
            = (IHSpMat R).comp
                ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  (cMat (addUnit R)) ((IHSpMat R).id 0))
                ((IHSpMat R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
                  ((IHSpMat R).id 0) (gMat (addUnit R))) := by
              rw [(IHSpMat R).tensor_comp, (IHSpMat R).comp_id, (IHSpMat R).id_comp]
          _ = (IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R)) := by
              have hzr : ((IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  (cMat (addUnit R)) ((IHSpMat R).id 0)) = cMat (addUnit R) := by
                simpa [homCast_rfl] using (IHSpMat R).tensor_zero_right (cMat (addUnit R))
              rw [hzr, hzl]
      rw [hsplit, ← (IHSpMat R).assoc (cMat (addCounit R)), hεη, (IHSpMat R).id_comp]
    rw [hLHS, hRHS] at hpost
    exact hpost
  have hbraid : (IHSpMat R).comp ((IHSpMat R).braid 1 1)
      ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSpMat R).id 1) (cMat (addUnit R))) =
      (IHSpMat R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        (cMat (addUnit R)) ((IHSpMat R).id 1) := by
    have hnat := (IHSpMat R).braid_natural (cMat (addUnit R)) ((IHSpMat R).id 1)
    have hb01 : (IHSpMat R).braid 0 1 = (IHSpMat R).id 1 := by
      have hs := (IHSpMat R).braid_symm 1 0
      have hb10 : (IHSpMat R).braid 1 0 = (IHSpMat R).id 1 := by
        simpa [homCast_rfl] using PermPROP.braid_zero_right (IHSpMat R).toPROP 1
      rw [hb10, (IHSpMat R).id_comp] at hs
      exact hs
    rw [hb01, (IHSpMat R).comp_id] at hnat
    exact hnat.symm
  rw [← gMat_addComul_cocomm, (IHSpMat R).assoc, hbraid, hleft]

/-- Left-multiplying `M` by any matrix `L` satisfying `gMat L ≫ cMat L = id` preserves
`gMat M ≫ cMat M`. -/
theorem cancel_mul_left {m n k : ℕ} (L : Matrix (Fin k) (Fin n) R) (M : Matrix (Fin n) (Fin m) R)
    (hL : (IHSpMat R).comp (gMat L) (cMat L) = (IHSpMat R).id n) :
    (IHSpMat R).comp (gMat (L * M)) (cMat (L * M)) = (IHSpMat R).comp (gMat M) (cMat M) := by
  rw [gMat_mul, cMat_mul, (IHSpMat R).assoc, ← (IHSpMat R).assoc (gMat L), hL, (IHSpMat R).id_comp]

/-! ### 5. Arbitrary-Domain Determinant Cancellation, Unit Inversion, and Span Isomorphism -/

/-- Cancellation of any diagonal matrix with nonzero diagonal entries. -/
theorem diagonal_cancel {n : ℕ} (d : Fin n → R) (hd : ∀ i, d i ≠ 0) :
    (IHSpMat R).comp (gMat (Matrix.diagonal d)) (cMat (Matrix.diagonal d)) = (IHSpMat R).id n := by
  induction n with
  | zero =>
    have h1 : Matrix.diagonal d = 1 := by ext i _; exact i.elim0
    rw [h1, gMat_one, cMat_one, (IHSpMat R).id_comp]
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
    rw [hsplit, gMat_addTensor, cMat_addTensor, (IHSpMat R).tensor_comp,
      ih d' (fun i => hd i.castSucc), w1 (d (Fin.last n)) (hd (Fin.last n)), (IHSpMat R).tensor_id]

/-- Recursive product of transvections clearing the first `k` entries of the last column. -/
private def clearColProd {n : ℕ} (c : Fin n → R) :
    ∀ k : ℕ, k ≤ n → Matrix (Fin (n + 1)) (Fin (n + 1)) R
  | 0, _ => 1
  | k + 1, hk =>
    Matrix.transvection ⟨k, by omega⟩ (Fin.last n) (c ⟨k, by omega⟩) *
      clearColProd c k (by omega)

private theorem clearColProd_cancel {n : ℕ} (c : Fin n → R) (k : ℕ) (hk : k ≤ n) :
    (IHSpMat R).comp (gMat (clearColProd c k hk)) (cMat (clearColProd c k hk)) =
      (IHSpMat R).id (n + 1) := by
  induction k with
  | zero => simp [clearColProd, (IHSpMat R).id_comp]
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
    (IHSpMat R).comp (gMat (clearRowProd u k hk)) (cMat (clearRowProd u k hk)) =
      (IHSpMat R).id (n + 1) := by
  induction k with
  | zero => simp [clearRowProd, (IHSpMat R).id_comp]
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
`gMat M ≫ cMat M = id n` in `IHSpMat R`. -/
theorem det_ne_zero_cancel :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) R), M.det ≠ 0 →
      (IHSpMat R).comp (gMat M) (cMat M) = (IHSpMat R).id n
  | 0, M, _ => by
    have h1 : M = 1 := by ext i _; exact i.elim0
    rw [h1, gMat_one, cMat_one, (IHSpMat R).id_comp]
  | n + 1, M, hdet => by
    -- 1. Find a nonzero entry in the last column and permute it to `(Fin.last n, Fin.last n)`.
    have hex : ∃ i₀ : Fin (n + 1), M i₀ (Fin.last n) ≠ 0 := by
      by_contra h
      push Not at h
      exact hdet (Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) h)
    obtain ⟨i₀, hi₀⟩ := hex
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i₀ (Fin.last n)
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) R := permMatrix R σ
    have hP_cancel : (IHSpMat R).comp (gMat P) (cMat P) = (IHSpMat R).id (n + 1) := by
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
    have hM₄_cancel : (IHSpMat R).comp (gMat M₄) (cMat M₄) = (IHSpMat R).id (n + 1) := by
      rw [hM₄_eq, gMat_addTensor, cMat_addTensor, (IHSpMat R).tensor_comp,
        det_ne_zero_cancel W hW_det, w1 (W.det * a) (mul_ne_zero hW_det ha), (IHSpMat R).tensor_id]
    have hstep : (IHSpMat R).comp (gMat M₄) (cMat M₄) = (IHSpMat R).comp (gMat M) (cMat M) := by
      change (IHSpMat R).comp (gMat (U * (D₂ * (L * (D₁ * (P * M))))))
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
      = (IHSpMat R).comp ((IHSpMat R).id n) (cMat (U : Matrix (Fin n) (Fin n) R)) :=
        ((IHSpMat R).id_comp _).symm
    _ = (IHSpMat R).comp (gMat ((U : Matrix (Fin n) (Fin n) R) * (↑U⁻¹ : Matrix (Fin n) (Fin n) R)))
          (cMat (U : Matrix (Fin n) (Fin n) R)) := by
        rw [U.mul_inv, gMat_one]
    _ = (IHSpMat R).comp (gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R))
          ((IHSpMat R).comp (gMat (U : Matrix (Fin n) (Fin n) R))
            (cMat (U : Matrix (Fin n) (Fin n) R))) := by
        rw [gMat_mul, (IHSpMat R).assoc]
    _ = gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
        rw [hcancel, (IHSpMat R).comp_id]

/-- Dual form of BSZ Lemma 5.8: `gMat U = cMat U⁻¹`. -/
theorem isUnit_graph_eq_inv {n : ℕ} (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    gMat (U : Matrix (Fin n) (Fin n) R) = cMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) := by
  have h := congrArg (IHSpMat R).dagger (isUnit_cograph_eq_inv U)
  simpa only [dagger_cMat, dagger_gMat] using h

/-- **BSZ Lemma 5.9 (span isomorphism invariance)**: isomorphic spans are equal in `IHSpMat R`. -/
theorem span_iso_eq {m n k : ℕ} (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R)
    (U : (Matrix (Fin k) (Fin k) R)ˣ) :
    (IHSpMat R).comp (cMat (A * (U : Matrix (Fin k) (Fin k) R)))
        (gMat (B * (U : Matrix (Fin k) (Fin k) R))) =
      (IHSpMat R).comp (cMat A) (gMat B) := by
  rw [cMat_mul, gMat_mul, (IHSpMat R).assoc,
    ← (IHSpMat R).assoc (cMat (U : Matrix (Fin k) (Fin k) R)),
    isUnit_cograph_eq_inv U, ← gMat_mul, U.mul_inv, gMat_one, (IHSpMat R).id_comp]

/-- Dual form of BSZ Lemma 5.9 (cospan isomorphism invariance). -/
theorem cospan_iso_eq {m n k : ℕ} (A : Matrix (Fin k) (Fin m) R) (B : Matrix (Fin k) (Fin n) R)
    (U : (Matrix (Fin k) (Fin k) R)ˣ) :
    (IHSpMat R).comp (gMat ((U : Matrix (Fin k) (Fin k) R) * A))
        (cMat ((U : Matrix (Fin k) (Fin k) R) * B)) =
      (IHSpMat R).comp (gMat A) (cMat B) := by
  rw [gMat_mul, cMat_mul, (IHSpMat R).assoc,
    ← (IHSpMat R).assoc (gMat (U : Matrix (Fin k) (Fin k) R)),
    isUnit_graph_eq_inv U, ← cMat_mul, U.inv_mul, cMat_one, (IHSpMat R).id_comp]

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
    (IHSpMat R).comp (gMat (addUnitN R n)) (cMat (addUnitN R n)) = (IHSpMat R).id 0 := by
  induction n with
  | zero =>
    rw [addUnitN_zero, gMat_one, cMat_one, (IHSpMat R).id_comp]
  | succ n ih =>
    rw [addUnitN_add n 1, addUnitN_one, gMat_addTensor, cMat_addTensor, (IHSpMat R).tensor_comp,
      ih, w2, (IHSpMat R).tensor_id]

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
    (IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
        ((IHSpMat R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
          ((IHSpMat R).id s) (cMat (addUnitN R s))) =
      (IHSpMat R).comp (cMat (addUnitN R s)) (gMat (addUnitN R s)) := by
  induction s with
  | zero =>
    have hdup0 : finSetOpMat R (finDup 0) = (1 : Matrix (Fin 0) (Fin 0) R) := by
      ext i _; exact i.elim0
    rw [hdup0, addUnitN_zero, gMat_one, cMat_one, (IHSpMat R).tensor_id, (IHSpMat R).id_comp]
  | succ s ih =>
    let C₁ : Matrix (Fin ((s + 1) + (s + 1))) (Fin ((s + 1) + 0)) R :=
      addTensor (1 : Matrix (Fin (s + 1)) (Fin (s + 1)) R) (addUnitN R (s + 1))
    let C₂ : Matrix (Fin ((s + s) + 2)) (Fin ((s + 0) + (1 + 0))) R :=
      addTensor
        (addTensor (1 : Matrix (Fin s) (Fin s) R) (addUnitN R s))
        (addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addUnit R))
    have hC₁ : cMat C₁ =
        (IHSpMat R).tensor (m₁ := s + 1) (n₁ := s + 1) (m₂ := s + 1) (n₂ := 0)
          ((IHSpMat R).id (s + 1)) (cMat (addUnitN R (s + 1))) := by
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
      (IHSpMat R).comp (gMat (finSetOpMat R (finDup (s + 1))))
          ((IHSpMat R).tensor (m₁ := s + 1) (n₁ := s + 1) (m₂ := s + 1) (n₂ := 0)
            ((IHSpMat R).id (s + 1)) (cMat (addUnitN R (s + 1))))
        = (IHSpMat R).comp
            (gMat (addTensor (finSetOpMat R (finDup s)) (addComul R)))
            ((IHSpMat R).comp (gMat (permMatrix R (dupStepEquiv s))) (cMat C₁)) := by
          rw [finDupOp_succ_mat, gMat_mul, ← hC₁, (IHSpMat R).assoc]
      _ = (IHSpMat R).comp
            (gMat (addTensor (finSetOpMat R (finDup s)) (addComul R)))
            (cMat C₂) := by
          rw [hperm_c, ← cMat_mul, hpermC]
      _ = (IHSpMat R).tensor
            ((IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
              ((IHSpMat R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
                ((IHSpMat R).id s) (cMat (addUnitN R s))))
            ((IHSpMat R).comp (gMat (addComul R))
              ((IHSpMat R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSpMat R).id 1) (cMat (addUnit R)))) := by
          simp only [C₂, gMat_addTensor, cMat_addTensor, cMat_one, (IHSpMat R).tensor_comp]
      _ = (IHSpMat R).tensor
            ((IHSpMat R).comp (cMat (addUnitN R s)) (gMat (addUnitN R s)))
            ((IHSpMat R).comp (cMat (addUnit R)) (gMat (addUnit R))) := by
          rw [ih, zero_copy_absorb]
      _ = (IHSpMat R).comp (cMat (addUnitN R (s + 1))) (gMat (addUnitN R (s + 1))) := by
          rw [← (IHSpMat R).tensor_comp, ← cMat_addTensor, ← gMat_addTensor,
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
`gMat B ≫ cMat (addUnitN R m) = cMat (addUnitN R s)` in `IHSpMat R`. -/
theorem injective_counit {m s : ℕ} (B : Matrix (Fin m) (Fin s) R)
    (hB : Function.Injective B.mulVec) :
    (IHSpMat R).comp (gMat B) (cMat (addUnitN R m)) = cMat (addUnitN R s) := by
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
  have hM_counit : (IHSpMat R).comp (gMat M) (cMat (addUnitN R s)) = cMat (addUnitN R s) := by
    calc
      (IHSpMat R).comp (gMat M) (cMat (addUnitN R s))
        = (IHSpMat R).comp (gMat M) (cMat (M * addUnitN R s)) := by rw [mul_addUnitN]
      _ = (IHSpMat R).comp ((IHSpMat R).comp (gMat M) (cMat M)) (cMat (addUnitN R s)) := by
          rw [cMat_mul, ← (IHSpMat R).assoc]
      _ = cMat (addUnitN R s) := by rw [det_ne_zero_cancel M hM_det, (IHSpMat R).id_comp]
  have hten_split :
      (IHSpMat R).tensor (m₁ := s) (n₁ := 0) (m₂ := s) (n₂ := 0)
        ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r))) (cMat (addUnitN R s)) =
      (IHSpMat R).comp (m := s + s) (n := s) (k := 0)
        ((IHSpMat R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
          ((IHSpMat R).id s) (cMat (addUnitN R s)))
        ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r))) := by
    have hzr :
        (IHSpMat R).tensor (m₁ := s) (n₁ := 0) (m₂ := 0) (n₂ := 0)
          ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r))) ((IHSpMat R).id 0) =
        (IHSpMat R).comp (gMat N) (cMat (addUnitN R r)) := by
      simpa [homCast_rfl] using
        (IHSpMat R).tensor_zero_right ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r)))
    conv_rhs => rw [← hzr]
    rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
  calc
    (IHSpMat R).comp (gMat B) (cMat (addUnitN R m))
      = (IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSpMat R).comp (gMat (addTensor N M))
            ((IHSpMat R).comp (gMat (permMatrix R e.symm)) (cMat (addUnitN R m)))) := by
        rw [hB_fac, gMat_mul, gMat_mul, (IHSpMat R).assoc, (IHSpMat R).assoc]
    _ = (IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSpMat R).comp (gMat (addTensor N M)) (cMat (addUnitN R (r + s)))) := by
        rw [← cMat_permMatrix, ← cMat_mul, mul_addUnitN]
    _ = (IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
          ((IHSpMat R).tensor (m₁ := s) (n₁ := 0) (m₂ := s) (n₂ := 0)
            ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r))) (cMat (addUnitN R s))) := by
        rw [addUnitN_add r s, gMat_addTensor, cMat_addTensor, (IHSpMat R).tensor_comp, hM_counit]
    _ = (IHSpMat R).comp
          ((IHSpMat R).comp (gMat (finSetOpMat R (finDup s)))
            ((IHSpMat R).tensor (m₁ := s) (n₁ := s) (m₂ := s) (n₂ := 0)
              ((IHSpMat R).id s) (cMat (addUnitN R s))))
          ((IHSpMat R).comp (gMat N) (cMat (addUnitN R r))) := by
        rw [hten_split, ← (IHSpMat R).assoc]
    _ = (IHSpMat R).comp (cMat (addUnitN R s))
          ((IHSpMat R).comp (gMat (N * addUnitN R s)) (cMat (addUnitN R r))) := by
        rw [splitPair_zero_absorb s, (IHSpMat R).assoc, ← (IHSpMat R).assoc (gMat (addUnitN R s)),
          ← gMat_mul]
    _ = cMat (addUnitN R s) := by
        rw [mul_addUnitN, addUnitN_cancel r, (IHSpMat R).comp_id]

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
    gMat (permMatrix R (finCongr h)) = homCast h.symm rfl ((IHSpMat R).id b) := by
  subst h
  simp [homCast_rfl]

private theorem caps_eq_adjSub (z : ℕ) :
    SelfDualPROP.caps (IHSpMat R).toPROP z =
      (IHSpMat R).comp (gMat (adjSubMat R z)) (cMat (addUnitN R z)) := by
  induction z with
  | zero =>
    have h0 : adjSubMat R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by ext i _; exact i.elim0
    rw [SelfDualPROP.caps, h0, addUnitN_zero, gMat_one, cMat_one, (IHSpMat R).id_comp]
  | succ z ih =>
    have h1 : (SelfDualPROP.cap (P := (IHSpMat R).toPROP) : (IHSpMat R).Hom 2 0) =
        (IHSpMat R).comp (gMat (adjSubMat R 1)) (cMat (addUnit R)) := by
      change blackCap R = _
      rw [blackCap_eq_sub_counit, ← (IHSpMat R).assoc]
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
          ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
            (SelfDualPROP.cap (P := (IHSpMat R).toPROP))) =
        (IHSpMat R).comp
          (gMat (permMatrix R (finCongr (by omega : (z + 1) + (z + 1) = (z + z) + 2))))
          ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
            (SelfDualPROP.cap (P := (IHSpMat R).toPROP))) := by
      rw [gMat_perm_finCongr]
      have hcomp := PermPROP.homCast_comp (P := (IHSpMat R).toPROP)
        (by omega : (z + z) + 2 = (z + 1) + (z + 1)) rfl (Nat.add_zero 0)
        ((IHSpMat R).id ((z + z) + 2))
        ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
          (SelfDualPROP.cap (P := (IHSpMat R).toPROP)))
      simpa only [(IHSpMat R).id_comp, homCast_rfl] using hcomp.symm
    have hmat :
        addTensor (adjSubMat R z) (adjSubMat R 1) *
            permMatrix R (finCongr (by omega : (z + 1) + (z + 1) = (z + z) + 2)) =
          adjSubMat R (z + 1) := by
      apply Matrix.ext; intro i j
      rw [mul_permMatrix]
      simp only [addTensor_apply_val, adjSubMat, Matrix.of_apply, finCongr_apply, Fin.val_cast]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [SelfDualPROP.caps, hcast_eq, ih, h1, ← (IHSpMat R).tensor_comp, ← gMat_addTensor,
      ← cMat_addTensor, ← addUnitN_one, ← addUnitN_add, ← (IHSpMat R).assoc, ← gMat_mul, hmat]

private theorem caps_eq_adjDup (z : ℕ) :
    SelfDualPROP.caps (IHSpMat R).toPROP z =
      (IHSpMat R).comp (cMat (adjDupMat R z)) (gMat (addCounitN R z)) := by
  induction z with
  | zero =>
    have h0 : adjDupMat R 0 = (1 : Matrix (Fin 0) (Fin 0) R) := by ext i _; exact i.elim0
    rw [SelfDualPROP.caps, h0, addCounitN_zero, gMat_one, cMat_one, (IHSpMat R).id_comp]
  | succ z ih =>
    have h1 : (SelfDualPROP.cap (P := (IHSpMat R).toPROP) : (IHSpMat R).Hom 2 0) =
        (IHSpMat R).comp (cMat (adjDupMat R 1)) (gMat (addCounit R)) := by
      change blackCap R = _
      unfold blackCap
      congr 1
      have hdup1 : addComul R = adjDupMat R 1 := by
        apply Matrix.ext; intro i j
        fin_cases i <;> fin_cases j <;> simp [addComul, adjDupMat]
      rw [hdup1]
    have hcast_eq :
        homCast (by omega : (z + z) + 2 = (z + 1) + (z + 1)) (Nat.add_zero 0)
          ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
            (SelfDualPROP.cap (P := (IHSpMat R).toPROP))) =
        (IHSpMat R).comp
          (cMat (permMatrix R (finCongr (by omega : (z + z) + 2 = (z + 1) + (z + 1)))))
          ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
            (SelfDualPROP.cap (P := (IHSpMat R).toPROP))) := by
      rw [cMat_permMatrix, finCongr_symm, gMat_perm_finCongr]
      have hcomp := PermPROP.homCast_comp (P := (IHSpMat R).toPROP)
        (by omega : (z + z) + 2 = (z + 1) + (z + 1)) rfl (Nat.add_zero 0)
        ((IHSpMat R).id ((z + z) + 2))
        ((IHSpMat R).tensor (SelfDualPROP.caps (IHSpMat R).toPROP z)
          (SelfDualPROP.cap (P := (IHSpMat R).toPROP)))
      simpa only [(IHSpMat R).id_comp, homCast_rfl] using hcomp.symm
    have hmat :
        permMatrix R (finCongr (by omega : (z + z) + 2 = (z + 1) + (z + 1))) *
            addTensor (adjDupMat R z) (adjDupMat R 1) =
          adjDupMat R (z + 1) := by
      apply Matrix.ext; intro i j
      rw [permMatrix_mul_left]
      simp only [addTensor_apply_val, adjDupMat, Matrix.of_apply, finCongr_symm, finCongr_apply,
        Fin.val_cast]
      split_ifs <;> first | rfl | (exfalso; omega)
    rw [SelfDualPROP.caps, hcast_eq, ih, h1, ← (IHSpMat R).tensor_comp, ← cMat_addTensor,
      ← gMat_addTensor, ← addCounitN_one, ← addCounitN_add, ← (IHSpMat R).assoc, ← cMat_mul, hmat]

/-- `capN z` equals `gMat (subMat R z) ≫ cMat (addUnitN R z)`. -/
theorem capN_eq_sub_counit (z : ℕ) :
    SelfDualPROP.capN (IHSpMat R).toPROP z =
      (IHSpMat R).comp (gMat (subMat R z)) (cMat (addUnitN R z)) := by
  unfold SelfDualPROP.capN
  change (IHSpMat R).comp (PermPROP.elimMap (IHSpMat R).toPROP (SelfDualPROP.interleavePerm z).symm)
    (SelfDualPROP.caps (IHSpMat R).toPROP z) = _
  rw [caps_eq_adjSub, ← gMat_permMatrix, ← (IHSpMat R).assoc, ← gMat_mul]
  congr 2
  apply Matrix.ext; intro i j
  rw [mul_permMatrix]
  simp only [adjSubMat, subMat, Matrix.of_apply, SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `capN r` equals `cMat (finSetOpMat R (finDup r)) ≫ gMat (addCounitN R r)`. -/
theorem capN_eq_split_counit (r : ℕ) :
    SelfDualPROP.capN (IHSpMat R).toPROP r =
      (IHSpMat R).comp (cMat (finSetOpMat R (finDup r))) (gMat (addCounitN R r)) := by
  unfold SelfDualPROP.capN
  change (IHSpMat R).comp (PermPROP.elimMap (IHSpMat R).toPROP (SelfDualPROP.interleavePerm r).symm)
    (SelfDualPROP.caps (IHSpMat R).toPROP r) = _
  rw [caps_eq_adjDup, ← gMat_permMatrix, ← cMat_permMatrix, ← (IHSpMat R).assoc, ← cMat_mul]
  congr 2
  apply Matrix.ext; intro i j
  rw [permMatrix_mul_left]
  simp only [adjDupMat, finSetOpMat_apply, finDup_val, Matrix.of_apply,
    SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Compact-closed wire-bending faithfulness: two morphisms `f₁ f₂ : Hom m n` agree if their
bent forms `(f_i ⊗ id n) ≫ capN n` agree. -/
theorem eq_of_comp_capN {m n : ℕ} {f₁ f₂ : (IHSpMat R).Hom m n}
    (H : (IHSpMat R).comp ((IHSpMat R).tensor f₁ ((IHSpMat R).id n))
        (SelfDualPROP.capN (IHSpMat R).toPROP n) =
      (IHSpMat R).comp ((IHSpMat R).tensor f₂ ((IHSpMat R).id n))
        (SelfDualPROP.capN (IHSpMat R).toPROP n)) :
    f₁ = f₂ := by
  have h1 : SelfDualPROP.transpose (SelfDualPROP.transpose f₁) = f₂ := by
    apply SelfDualPROP.transpose_eq_of_capN_slide
    have hslide : (IHSpMat R).comp
        ((IHSpMat R).tensor ((IHSpMat R).id m) (SelfDualPROP.transpose f₁))
        (SelfDualPROP.capN (IHSpMat R).toPROP m) =
        (IHSpMat R).comp ((IHSpMat R).tensor f₁ ((IHSpMat R).id n))
          (SelfDualPROP.capN (IHSpMat R).toPROP n) := by
      have h := SelfDualPROP.capN_slide (P := (IHSpMat R).toPROP) (SelfDualPROP.transpose f₁)
      rwa [SelfDualPROP.transpose_transpose] at h
    exact hslide.trans H
  rw [SelfDualPROP.transpose_transpose] at h1
  exact h1

section PIDResults

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **BSZ Proposition 5.7 (pullback squares in `IHSpMat R` over an arbitrary PID)**:
given matrices `A : z × m`, `B : z × n`, `C : m × r`, `D : n × r` forming a pullback square
in `MatAddPROP R` (`A * C = B * D` with the universal property), we have
`gMat A ≫ cMat B = cMat C ≫ gMat D` in `IHSpMat R`. -/
theorem pullback_eq {z m n r : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R)
    (C : Matrix (Fin m) (Fin r) R) (D : Matrix (Fin n) (Fin r) R)
    (hcomm : A * C = B * D)
    (huniv : ∀ {k : ℕ} (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin n) (Fin k) R),
      A * P = B * Q → ∃! H : Matrix (Fin r) (Fin k) R, C * H = P ∧ D * H = Q) :
    (IHSpMat R).comp (gMat A) (cMat B) = (IHSpMat R).comp (cMat C) (gMat D) := by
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
  have hW_cancel_R : (IHSpMat R).comp (gMat W) (cMat W) = (IHSpMat R).id (r + s) := by
    have hinv : (↑U⁻¹ : Matrix (Fin (m + n)) (Fin (m + n)) R) * U_mat = 1 := hU_inv_mul
    rw [hW_eq, gMat_mul, cMat_mul, (IHSpMat R).assoc, ← (IHSpMat R).assoc (gMat U_mat),
      isUnit_cograph_eq_inv U, ← gMat_mul, hinv, gMat_one, (IHSpMat R).id_comp,
      cMat_permMatrix, ← gMat_mul, permMatrix_mul, Equiv.self_trans_symm, permMatrix_refl, gMat_one]
  have hW_cancel_L : (IHSpMat R).comp (cMat W) (gMat W) = (IHSpMat R).id (m + n) := by
    have hmul : U_mat * (↑U⁻¹ : Matrix (Fin (m + n)) (Fin (m + n)) R) = 1 := hU_mul_inv
    rw [hW_eq, gMat_mul, cMat_mul, (IHSpMat R).assoc,
      ← (IHSpMat R).assoc (cMat (permMatrix R e_rs)),
      cMat_permMatrix, ← gMat_mul, permMatrix_mul, Equiv.symm_trans_self, permMatrix_refl, gMat_one,
      (IHSpMat R).id_comp, isUnit_cograph_eq_inv U, ← gMat_mul, hmul, gMat_one]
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
      (IHSpMat R).comp (gMat W) ((IHSpMat R).comp (gMat M) (cMat (addUnitN R z))) =
        (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
          (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
    have hperm0 :
        gMat (permMatrix R (finCongr (Nat.zero_add z))) =
          cMat (permMatrix R (finCongr (Nat.zero_add z)).symm) := by
      rw [cMat_permMatrix, Equiv.symm_symm]
    calc
      (IHSpMat R).comp (gMat W) ((IHSpMat R).comp (gMat M) (cMat (addUnitN R z)))
        = (IHSpMat R).comp (gMat (M * W)) (cMat (addUnitN R z)) := by
          rw [← (IHSpMat R).assoc, ← gMat_mul]
      _ = (IHSpMat R).comp (gMat (addTensor (addCounitN R r) E))
            ((IHSpMat R).comp (gMat (permMatrix R (finCongr (Nat.zero_add z))))
              (cMat (addUnitN R z))) := by
          rw [hMW, gMat_mul, (IHSpMat R).assoc]
      _ = (IHSpMat R).comp (gMat (addTensor (addCounitN R r) E))
            (cMat (addUnitN R (0 + z))) := by
          rw [hperm0, ← cMat_mul, mul_addUnitN]
      _ = (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            ((IHSpMat R).comp (gMat (addCounitN R r)) (cMat (addUnitN R 0)))
            ((IHSpMat R).comp (gMat E) (cMat (addUnitN R z))) := by
          rw [addUnitN_add 0 z, gMat_addTensor, cMat_addTensor, (IHSpMat R).tensor_comp]
      _ = (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
          rw [addUnitN_zero, cMat_one, (IHSpMat R).comp_id, injective_counit E hE_inj]
  have hRHS_W :
      (IHSpMat R).comp (gMat W) ((IHSpMat R).comp (cMat CD) (gMat (addCounitN R r))) =
        (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
          (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
    have hzr : (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := 0) (n₂ := 0)
        (gMat (addCounitN R r)) ((IHSpMat R).id 0) = gMat (addCounitN R r) := by
      simpa [homCast_rfl] using (IHSpMat R).tensor_zero_right (gMat (addCounitN R r))
    calc
      (IHSpMat R).comp (gMat W) ((IHSpMat R).comp (cMat CD) (gMat (addCounitN R r)))
        = (IHSpMat R).comp
            ((IHSpMat R).comp (gMat W) (cMat W))
            ((IHSpMat R).comp
              (cMat (addTensor (1 : Matrix (Fin r) (Fin r) R) (addUnitN R s)))
              (gMat (addCounitN R r))) := by
          rw [← hWCD, cMat_mul, (IHSpMat R).assoc, ← (IHSpMat R).assoc (gMat W)]
      _ = (IHSpMat R).comp
            ((IHSpMat R).tensor (m₁ := r) (n₁ := r) (m₂ := s) (n₂ := 0)
              ((IHSpMat R).id r) (cMat (addUnitN R s)))
            ((IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := 0) (n₂ := 0)
              (gMat (addCounitN R r)) ((IHSpMat R).id 0)) := by
          rw [hW_cancel_R, (IHSpMat R).id_comp, cMat_addTensor, cMat_one, hzr]
      _ = (IHSpMat R).tensor (m₁ := r) (n₁ := 0) (m₂ := s) (n₂ := 0)
            (gMat (addCounitN R r)) (cMat (addUnitN R s)) := by
          rw [(IHSpMat R).tensor_comp, (IHSpMat R).id_comp, (IHSpMat R).comp_id]
  have hbent :
      (IHSpMat R).comp (gMat M) (cMat (addUnitN R z)) =
        (IHSpMat R).comp (cMat CD) (gMat (addCounitN R r)) := by
    have h := congrArg (fun f => (IHSpMat R).comp (cMat W) f) (hLHS_W.trans hRHS_W.symm)
    simpa only [← (IHSpMat R).assoc, hW_cancel_L, (IHSpMat R).id_comp] using h
  -- 6. Apply `eq_of_comp_capN` to deduce `gMat A ≫ cMat B = cMat C ≫ gMat D`.
  apply eq_of_comp_capN
  have hcapL :
      (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).comp (gMat A) (cMat B)) ((IHSpMat R).id n))
          (SelfDualPROP.capN (IHSpMat R).toPROP n) =
        (IHSpMat R).comp (gMat M) (cMat (addUnitN R z)) := by
    have hslideB :
        (IHSpMat R).comp ((IHSpMat R).tensor (cMat B) ((IHSpMat R).id n))
            (SelfDualPROP.capN (IHSpMat R).toPROP n) =
          (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id z) (gMat B))
            (SelfDualPROP.capN (IHSpMat R).toPROP z) := by
      have h := SelfDualPROP.capN_slide (P := (IHSpMat R).toPROP) (gMat B)
      rw [← c_eq_transpose_g] at h
      exact h.symm
    calc
      (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).comp (gMat A) (cMat B)) ((IHSpMat R).id n))
          (SelfDualPROP.capN (IHSpMat R).toPROP n)
        = (IHSpMat R).comp ((IHSpMat R).tensor (gMat A) ((IHSpMat R).id n))
            ((IHSpMat R).comp ((IHSpMat R).tensor (cMat B) ((IHSpMat R).id n))
              (SelfDualPROP.capN (IHSpMat R).toPROP n)) := by
          rw [← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
      _ = (IHSpMat R).comp ((IHSpMat R).tensor (gMat A) (gMat B))
            (SelfDualPROP.capN (IHSpMat R).toPROP z) := by
          rw [hslideB, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).comp_id,
            (IHSpMat R).id_comp]
      _ = (IHSpMat R).comp (gMat M) (cMat (addUnitN R z)) := by
          rw [capN_eq_sub_counit z, ← gMat_addTensor, ← (IHSpMat R).assoc, ← gMat_mul]
  have hcapR :
      (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).comp (cMat C) (gMat D)) ((IHSpMat R).id n))
          (SelfDualPROP.capN (IHSpMat R).toPROP n) =
        (IHSpMat R).comp (cMat CD) (gMat (addCounitN R r)) := by
    have hslideD :
        (IHSpMat R).comp ((IHSpMat R).tensor (gMat D) ((IHSpMat R).id n))
            (SelfDualPROP.capN (IHSpMat R).toPROP n) =
          (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).id r) (cMat D))
            (SelfDualPROP.capN (IHSpMat R).toPROP r) := by
      have h := SelfDualPROP.capN_slide (P := (IHSpMat R).toPROP) (cMat D)
      rw [← g_eq_transpose_c] at h
      exact h.symm
    calc
      (IHSpMat R).comp ((IHSpMat R).tensor ((IHSpMat R).comp (cMat C) (gMat D)) ((IHSpMat R).id n))
          (SelfDualPROP.capN (IHSpMat R).toPROP n)
        = (IHSpMat R).comp ((IHSpMat R).tensor (cMat C) ((IHSpMat R).id n))
            ((IHSpMat R).comp ((IHSpMat R).tensor (gMat D) ((IHSpMat R).id n))
              (SelfDualPROP.capN (IHSpMat R).toPROP n)) := by
          rw [← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).id_comp]
      _ = (IHSpMat R).comp ((IHSpMat R).tensor (cMat C) (cMat D))
            (SelfDualPROP.capN (IHSpMat R).toPROP r) := by
          rw [hslideD, ← (IHSpMat R).assoc, (IHSpMat R).tensor_comp, (IHSpMat R).comp_id,
            (IHSpMat R).id_comp]
      _ = (IHSpMat R).comp (cMat CD) (gMat (addCounitN R r)) := by
          rw [capN_eq_split_counit r, ← cMat_addTensor, ← (IHSpMat R).assoc, ← cMat_mul]
  rw [hcapL, hcapR]
  exact hbent

end PIDResults

end IHSpMat

end CoherenceTheorems.InteractingHopf

/-! ### 5. Universal-Property Dagger Isomorphism `Syntax.IHSp R ≅ IHSpMat R` -/

namespace CoherenceTheorems

open InteractingHopf

namespace Syntax.IHSp

section MatrixPresentationIso

variable (R : Type u) [CommRing R]

/-- Forward dagger PROP functor `Syntax.IHSp R ⟶ IHSpMat R`, induced by
`Syntax.HAPROP.toMatAdd R` and `IHSpMat.g R`. -/
def toIHSpMat : DaggerPROPFunctor (Syntax.IHSp R) (IHSpMat R) :=
  Syntax.IHSp.lift ((Syntax.HAPROP.toMatAdd R).comp (IHSpMat.g R))
    (fun l hl => IHSpMat.w1 l hl)
    (IHSpMat.w2 (R := R))
    (IHSpMat.w3 (R := R))
    (IHSpMat.w4 (R := R))
    (IHSpMat.w5 (R := R))
    (fun k => IHSpMat.w7 k)

@[simp]
theorem toIHSpMat_g {m n : ℕ} (f : (Syntax.HAPROP R).Hom m n) :
    (toIHSpMat R).map ((Syntax.IHSp.g R).map f) =
      IHSpMat.gMat ((Syntax.HAPROP.toMatAdd R).map f) :=
  rfl

@[simp]
theorem toIHSpMat_c {m n : ℕ} (f : (Syntax.HAPROP R).Hom n m) :
    (toIHSpMat R).map ((Syntax.IHSp.c R).map f) =
      IHSpMat.cMat ((Syntax.HAPROP.toMatAdd R).map f) :=
  rfl

@[simp]
theorem toIHSpMat_bone :
    (toIHSpMat R).map (Syntax.IHSp.bone R) =
      (IHSpMat R).comp (IHSpMat.cMat (addCounit R)) (IHSpMat.gMat (addCounit R)) :=
  rfl

end MatrixPresentationIso

end Syntax.IHSp

namespace InteractingHopf.IHSpMat

section ToSyntax

variable (R : Type u) [CommRing R]

/-- Inverse dagger PROP functor `IHSpMat R ⟶ Syntax.IHSp R`, induced by
`MatAddPROP.toHAPROP R` and `Syntax.IHSp.g R`. -/
noncomputable def toSyntaxIHSp : DaggerPROPFunctor (IHSpMat R) (Syntax.IHSp R) :=
  IHSpMat.lift ((MatAddPROP.toHAPROP R).comp (Syntax.IHSp.g R))
    (fun l hl => by
      change (Syntax.IHSp R).comp
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addScale R l)))
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addScale R l))) =
        (Syntax.IHSp R).id 1
      rw [MatAddPROP.toHAPROP_scale]
      exact Syntax.IHSp.w1 l hl)
    (by
      change (Syntax.IHSp R).comp
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addUnit R)))
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addUnit R))) =
        (Syntax.IHSp R).id 0
      rw [MatAddPROP.toHAPROP_η]
      exact Syntax.IHSp.w2 (R := R))
    (by
      change (Syntax.IHSp R).comp
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addMul R)))
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addMul R))) =
        (Syntax.IHSp R).comp (m := 2) (n := 3) (k := 2)
          ((Syntax.IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addMul R)))
            ((Syntax.IHSp R).id 1))
          ((Syntax.IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((Syntax.IHSp R).id 1)
            ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addMul R))))
      rw [MatAddPROP.toHAPROP_μ]
      exact Syntax.IHSp.w3 (R := R))
    (by
      change (Syntax.IHSp R).comp (m := 2) (n := 3) (k := 2)
          ((Syntax.IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
            ((Syntax.IHSp R).id 1))
          ((Syntax.IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((Syntax.IHSp R).id 1)
            ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addComul R)))) =
        (Syntax.IHSp R).comp
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
      rw [MatAddPROP.toHAPROP_δ]
      exact Syntax.IHSp.w4 (R := R))
    (by
      change (Syntax.IHSp R).comp
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addUnit R)))
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addMul R))) =
        (Syntax.IHSp R).comp
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addCounit R)))
          ((Syntax.IHSp R).comp
            ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
            ((Syntax.IHSp R).tensor ((Syntax.IHSp R).id 1)
              ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addScale R (-1))))))
      rw [MatAddPROP.toHAPROP_η, MatAddPROP.toHAPROP_μ, MatAddPROP.toHAPROP_ε,
        MatAddPROP.toHAPROP_δ, MatAddPROP.toHAPROP_scale]
      exact Syntax.IHSp.w5 (R := R))
    (fun k => by
      change (Syntax.IHSp R).comp
          ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
          ((Syntax.IHSp R).tensor
            ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addScale R k)))
            ((Syntax.IHSp R).id 1)) =
        (Syntax.IHSp R).comp
          ((Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map (addScale R k)))
          ((Syntax.IHSp R).comp
            ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addComul R)))
            ((Syntax.IHSp R).tensor ((Syntax.IHSp R).id 1)
              ((Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map (addScale R k)))))
      rw [MatAddPROP.toHAPROP_δ, MatAddPROP.toHAPROP_scale]
      exact Syntax.IHSp.w7 k)

@[simp]
theorem toSyntaxIHSp_g {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (toSyntaxIHSp R).map ((IHSpMat.g R).map A) =
      (Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map A) :=
  rfl

@[simp]
theorem toSyntaxIHSp_c {m n : ℕ} (A : (MatAddPROP R).Hom n m) :
    (toSyntaxIHSp R).map ((IHSpMat.c R).map A) =
      (Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map A) :=
  rfl

end ToSyntax

end InteractingHopf.IHSpMat

namespace Syntax.IHSp

section MatrixTransport

variable {R : Type u} [CommRing R]

/-- Graph of a matrix `A` in syntactic `Syntax.IHSp R` via `MatAddPROP.toHAPROP R`. -/
noncomputable def gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (Syntax.IHSp R).Hom m n :=
  (Syntax.IHSp.g R).map ((MatAddPROP.toHAPROP R).map A)

/-- Cograph of a matrix `A` in syntactic `Syntax.IHSp R` via `MatAddPROP.toHAPROP R`. -/
noncomputable def cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) : (Syntax.IHSp R).Hom n m :=
  (Syntax.IHSp.c R).map ((MatAddPROP.toHAPROP R).map A)

@[simp]
theorem dagger_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (Syntax.IHSp R).dagger (gMat A) = cMat A :=
  rfl

@[simp]
theorem dagger_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (Syntax.IHSp R).dagger (cMat A) = gMat A :=
  rfl

@[simp]
theorem toSyntaxIHSp_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSpMat.toSyntaxIHSp R).map (IHSpMat.gMat A) = gMat A :=
  rfl

@[simp]
theorem toSyntaxIHSp_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (IHSpMat.toSyntaxIHSp R).map (IHSpMat.cMat A) = cMat A :=
  rfl

theorem gMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    gMat (B * A) = (Syntax.IHSp R).comp (gMat A) (gMat B) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.gMat_mul A B)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, toSyntaxIHSp_gMat] using h

theorem cMat_mul {l m n : ℕ} (A : Matrix (Fin m) (Fin l) R) (B : Matrix (Fin n) (Fin m) R) :
    cMat (B * A) = (Syntax.IHSp R).comp (cMat B) (cMat A) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.cMat_mul A B)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, toSyntaxIHSp_cMat] using h

@[simp]
theorem gMat_one (n : ℕ) : gMat (1 : Matrix (Fin n) (Fin n) R) = (Syntax.IHSp R).id n := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.gMat_one (R := R) n)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_id, toSyntaxIHSp_gMat] using h

@[simp]
theorem cMat_one (n : ℕ) : cMat (1 : Matrix (Fin n) (Fin n) R) = (Syntax.IHSp R).id n := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.cMat_one (R := R) n)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_id, toSyntaxIHSp_cMat] using h

theorem gMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    gMat (addTensor A B) = (Syntax.IHSp R).tensor (gMat A) (gMat B) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.gMat_addTensor A B)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_tensor, toSyntaxIHSp_gMat] using h

theorem cMat_addTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    cMat (addTensor A B) = (Syntax.IHSp R).tensor (cMat A) (cMat B) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.cMat_addTensor A B)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_tensor, toSyntaxIHSp_cMat] using h

theorem gMat_braid (m n : ℕ) : gMat (addBraid R m n) = (Syntax.IHSp R).braid m n := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.gMat_braid (R := R) m n)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_braid, toSyntaxIHSp_gMat] using h

theorem cMat_braid (m n : ℕ) : cMat (addBraid R m n) = (Syntax.IHSp R).braid n m := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.cMat_braid (R := R) m n)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_braid, toSyntaxIHSp_cMat] using h

@[simp]
theorem toIHSpMat_gMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toIHSpMat R).map (gMat A) = IHSpMat.gMat A := by
  let A' : (MatAddPROP R).Hom m n := A
  exact congrArg (IHSpMat.g R).map (Syntax.HAPROP.toMatAdd_comp_toHAPROP R A')

@[simp]
theorem toIHSpMat_cMat {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toIHSpMat R).map (cMat A) = IHSpMat.cMat A := by
  let A' : (MatAddPROP R).Hom m n := A
  exact congrArg (IHSpMat.c R).map (Syntax.HAPROP.toMatAdd_comp_toHAPROP R A')

variable (R)

/-- Left inverse: `toSyntaxIHSp ∘ toIHSpMat = id` on `Syntax.IHSp R`. -/
@[simp]
theorem toSyntaxIHSp_comp_toIHSpMat {m n : ℕ} (f : (Syntax.IHSp R).Hom m n) :
    (IHSpMat.toSyntaxIHSp R).map ((toIHSpMat R).map f) = f := by
  have hEq : (toIHSpMat R).comp (IHSpMat.toSyntaxIHSp R) =
      DaggerPROPFunctor.id (Syntax.IHSp R) := by
    have h1 := Syntax.IHSp.lift_unique (Syntax.IHSp.g R)
      (Syntax.IHSp.w1 (R := R)) (Syntax.IHSp.w2 (R := R)) (Syntax.IHSp.w3 (R := R))
      (Syntax.IHSp.w4 (R := R)) (Syntax.IHSp.w5 (R := R)) (Syntax.IHSp.w7 (R := R))
      ((toIHSpMat R).comp (IHSpMat.toSyntaxIHSp R))
      (PROPFunctor.ext fun a => by
        change (Syntax.IHSp.g R).map
            ((MatAddPROP.toHAPROP R).map ((Syntax.HAPROP.toMatAdd R).map a)) =
          (Syntax.IHSp.g R).map a
        rw [Syntax.HAPROP.toHAPROP_comp_toMatAdd])
    have h2 := Syntax.IHSp.lift_unique (Syntax.IHSp.g R)
      (Syntax.IHSp.w1 (R := R)) (Syntax.IHSp.w2 (R := R)) (Syntax.IHSp.w3 (R := R))
      (Syntax.IHSp.w4 (R := R)) (Syntax.IHSp.w5 (R := R)) (Syntax.IHSp.w7 (R := R))
      (DaggerPROPFunctor.id (Syntax.IHSp R)) rfl
    exact h1.trans h2.symm
  exact congrArg (fun F : DaggerPROPFunctor (Syntax.IHSp R) (Syntax.IHSp R) => F.map f) hEq

/-- Right inverse: `toIHSpMat ∘ toSyntaxIHSp = id` on `IHSpMat R`. -/
@[simp]
theorem toIHSpMat_comp_toSyntaxIHSp {m n : ℕ} (f : (IHSpMat R).Hom m n) :
    (toIHSpMat R).map ((IHSpMat.toSyntaxIHSp R).map f) = f := by
  have hEq : (IHSpMat.toSyntaxIHSp R).comp (toIHSpMat R) = DaggerPROPFunctor.id (IHSpMat R) := by
    have h1 := IHSpMat.lift_unique (IHSpMat.g R)
      (IHSpMat.w1 (R := R)) (IHSpMat.w2 (R := R)) (IHSpMat.w3 (R := R))
      (IHSpMat.w4 (R := R)) (IHSpMat.w5 (R := R)) (IHSpMat.w7 (R := R))
      ((IHSpMat.toSyntaxIHSp R).comp (toIHSpMat R))
      (PROPFunctor.ext fun A => by
        change IHSpMat.gMat ((Syntax.HAPROP.toMatAdd R).map ((MatAddPROP.toHAPROP R).map A)) =
          IHSpMat.gMat A
        rw [Syntax.HAPROP.toMatAdd_comp_toHAPROP])
    have h2 := IHSpMat.lift_unique (IHSpMat.g R)
      (IHSpMat.w1 (R := R)) (IHSpMat.w2 (R := R)) (IHSpMat.w3 (R := R))
      (IHSpMat.w4 (R := R)) (IHSpMat.w5 (R := R)) (IHSpMat.w7 (R := R))
      (DaggerPROPFunctor.id (IHSpMat R)) rfl
    exact h1.trans h2.symm
  exact congrArg (fun F : DaggerPROPFunctor (IHSpMat R) (IHSpMat R) => F.map f) hEq

/-- Strict PROP isomorphism `Syntax.IHSp R ≅ IHSpMat R` over any commutative ring `R`. -/
noncomputable def equivIHSpMat : PROPEquiv (Syntax.IHSp R).toPROP (IHSpMat R).toPROP where
  toFun := (toIHSpMat R).toPROPFunctor
  invFun := (IHSpMat.toSyntaxIHSp R).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => toSyntaxIHSp_comp_toIHSpMat R f
  right_inv := PROPFunctor.ext fun f => toIHSpMat_comp_toSyntaxIHSp R f

variable {R}

/-- Arbitrary-domain determinant cancellation transported to syntactic `Syntax.IHSp R`. -/
theorem det_ne_zero_cancel [IsDomain R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hdet : M.det ≠ 0) :
    (Syntax.IHSp R).comp (gMat M) (cMat M) = (Syntax.IHSp R).id n := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.det_ne_zero_cancel M hdet)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, (IHSpMat.toSyntaxIHSp R).map_id,
    toSyntaxIHSp_gMat, toSyntaxIHSp_cMat] using h

/-- BSZ Lemma 5.8 transported to syntactic `Syntax.IHSp R`: `cMat U = gMat U⁻¹`. -/
theorem isUnit_cograph_eq_inv [IsDomain R] {n : ℕ} (U : (Matrix (Fin n) (Fin n) R)ˣ) :
    cMat (U : Matrix (Fin n) (Fin n) R) = gMat (↑U⁻¹ : Matrix (Fin n) (Fin n) R) :=
  congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.isUnit_cograph_eq_inv U)

/-- BSZ Lemma 5.9 (span isomorphism invariance) transported to syntactic `Syntax.IHSp R`. -/
theorem span_iso_eq [IsDomain R] {m n k : ℕ}
    (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R)
    (U : (Matrix (Fin k) (Fin k) R)ˣ) :
    (Syntax.IHSp R).comp (cMat (A * (U : Matrix (Fin k) (Fin k) R)))
        (gMat (B * (U : Matrix (Fin k) (Fin k) R))) =
      (Syntax.IHSp R).comp (cMat A) (gMat B) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.span_iso_eq A B U)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, toSyntaxIHSp_gMat, toSyntaxIHSp_cMat] using h

/-- BSZ Lemma 5.14 (injective counit absorption) transported to syntactic `Syntax.IHSp R`. -/
theorem injective_counit [IsDomain R] {m s : ℕ} (B : Matrix (Fin m) (Fin s) R)
    (hB : Function.Injective B.mulVec) :
    (Syntax.IHSp R).comp (gMat B) (cMat (IHSpMat.addUnitN R m)) =
      cMat (IHSpMat.addUnitN R s) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.injective_counit B hB)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, toSyntaxIHSp_gMat, toSyntaxIHSp_cMat] using h

/-- BSZ Proposition 5.7 (pullback squares over a PID `R`) transported to syntactic `Syntax.IHSp R`.
-/
theorem pullback_eq [IsDomain R] [IsPrincipalIdealRing R] {z m n r : ℕ}
    (A : Matrix (Fin z) (Fin m) R) (B : Matrix (Fin z) (Fin n) R)
    (C : Matrix (Fin m) (Fin r) R) (D : Matrix (Fin n) (Fin r) R)
    (hcomm : A * C = B * D)
    (huniv : ∀ {k : ℕ} (P : Matrix (Fin m) (Fin k) R) (Q : Matrix (Fin n) (Fin k) R),
      A * P = B * Q → ∃! H : Matrix (Fin r) (Fin k) R, C * H = P ∧ D * H = Q) :
    (Syntax.IHSp R).comp (gMat A) (cMat B) = (Syntax.IHSp R).comp (cMat C) (gMat D) := by
  have h := congrArg (IHSpMat.toSyntaxIHSp R).map (IHSpMat.pullback_eq A B C D hcomm huniv)
  simpa only [(IHSpMat.toSyntaxIHSp R).map_comp, toSyntaxIHSp_gMat, toSyntaxIHSp_cMat] using h

end MatrixTransport

end Syntax.IHSp

end CoherenceTheorems
