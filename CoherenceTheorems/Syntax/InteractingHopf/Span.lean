/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Combinators
public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.Syntax.RingBialgebra
public import CoherenceTheorems.Tactics.DaggerSimp
public import CoherenceTheorems.Tactics.SmcWire

/-!
# Syntactic Theory $\mathbf{IH}_R^{\mathrm{Sp}}$ of Interacting Hopf Algebras (Spans)

This file defines the purely syntactic dagger PROP `IHSp R` ($\mathbf{IH}_R^{\mathrm{Sp}}$,
Bonchi–Sobociński–Zanasi Section 5) over an arbitrary commutative ring `R`, purely by generators
and relations from `HAPROP R` with zero dependence on matrices or semantic models:

* **Pre-theory `IHPre R`**: `CoprodPROP (HAPROP R) (HAPROP R).op` equipped with the canonical
  dagger involution `IHPre.rev` swapping `inl ↔ inr`, with universal property `IHPre.elim`.
* **Syntactic theory `IHSp R`**: `DaggerQuotPROP (IHPre R) (IHSpRel R)` quotienting by the six
  generator equations `(W1)–(W5), (W7)` (closure under dagger supplies `(W3)†`, `(W4)†`, `(W5)†`,
  and `(W8) = (W7)†`), with embeddings `IHSp.g`, `IHSp.c`, scalar `IHSp.bone`, and universal
  properties `IHSp.lift`, `IHSp.liftPROP`, `IHSp.lift_unique`.
* **Self-dual dagger compact closed structure (`toSelfDualPROP`, `toSelfDualDaggerPROP`)** with
  `blackCup` and `blackCap`, and **BSZ Proposition 5.4** (`c_eq_transpose_g`, `dagger_eq_transpose`)
  reusing `SelfDualPROP.transpose` and `SelfDualPROP.transposeFunctor` via `HAPROP.elim_unique`.
* **Purely syntactic derived laws**: `g_scale_neg_one_eq_c`, `c_wμ_eq`, `g_wη_eq_cup_c`,
  `IHSp.shear`, `IHSp.shear_cancel` (`(D9)`), `IHSp.black_special` (`(D11)`),
  `IHSp.zero_copy_absorb`, and `IHSp.white_special_eq_id_tensor_bone` (proved directly from
  `c_wμ_eq` and the Hopf law over any `CommRing R`).
-/

@[expose] public section

universe u v

namespace CoherenceTheorems.Syntax

/-! ### 1. The Pre-Theory `IHPre R` -/

/-- Underlying PROP of the pre-theory: coproduct of `HAPROP R` and `(HAPROP R).op`. -/
abbrev IHPreBase (R : Type u) [CommRing R] : PROP.{u} :=
  CoprodPROP (HAPROP R) (HAPROP R).op

namespace IHPre

/-- Embedding `HAPROP R ⟶ (IHPreBase R).op` sending `f` to `inr f`. -/
def toInrOp (R : Type u) [CommRing R] : PROPFunctor (HAPROP R) (IHPreBase R).op where
  map f := (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map f
  map_id n := (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map_id n
  map_comp f g := (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map_comp g f
  map_tensor f g := (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map_tensor f g
  map_braid m n := (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map_braid n m

/-- Embedding `(HAPROP R).op ⟶ (IHPreBase R).op` sending `f` to `inl f`. -/
def toInlOp (R : Type u) [CommRing R] : PROPFunctor (HAPROP R).op (IHPreBase R).op :=
  (CoprodPROP.inl (HAPROP R) (HAPROP R).op).op

/-- Contravariant involution on `IHPreBase R` swapping `inl f ↔ inr f`. -/
def rev (R : Type u) [CommRing R] : PROPFunctor (IHPreBase R) (IHPreBase R).op :=
  CoprodPROP.elim (toInrOp R) (toInlOp R)

@[simp]
theorem rev_inl (R : Type u) [CommRing R] {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (rev R).map ((CoprodPROP.inl (HAPROP R) (HAPROP R).op).map f) =
      (CoprodPROP.inr (HAPROP R) (HAPROP R).op).map f :=
  rfl

@[simp]
theorem rev_inr (R : Type u) [CommRing R] {m n : ℕ} (f : (HAPROP R).op.Hom m n) :
    (rev R).map ((CoprodPROP.inr (HAPROP R) (HAPROP R).op).map f) =
      (CoprodPROP.inl (HAPROP R) (HAPROP R).op).map f :=
  rfl

theorem rev_rev (R : Type u) [CommRing R] {m n : ℕ} (f : (IHPreBase R).Hom m n) :
    (rev R).map ((rev R).map f : (IHPreBase R).Hom n m) = f := by
  refine CoprodPROP.inductionOn
    (motive := fun f => (rev R).map ((rev R).map f : (IHPreBase R).Hom _ _) = f)
    (fun _ => rfl)
    (fun _ => rfl)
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

/-- The pre-theory `IHPre R`: the coproduct `HAPROP R + (HAPROP R).op` equipped with the
canonical dagger involution swapping graphs (`inl f`) and cographs (`inr f`). -/
def IHPre (R : Type u) [CommRing R] : DaggerPROP.{u} where
  toPROP := IHPreBase R
  dagger f := (IHPre.rev R).map f
  dagger_id n := (IHPre.rev R).map_id n
  dagger_comp f g := (IHPre.rev R).map_comp f g
  dagger_dagger f := IHPre.rev_rev R f
  dagger_tensor f g := (IHPre.rev R).map_tensor f g
  dagger_braid m n := (IHPre.rev R).map_braid m n

namespace IHPre

/-- Graph embedding `HAPROP R ⟶ (IHPre R).toPROP`. -/
def inl (R : Type u) [CommRing R] : PROPFunctor (HAPROP R) (IHPre R).toPROP :=
  CoprodPROP.inl (HAPROP R) (HAPROP R).op

/-- Cograph embedding `(HAPROP R).op ⟶ (IHPre R).toPROP`. -/
def inr (R : Type u) [CommRing R] : PROPFunctor (HAPROP R).op (IHPre R).toPROP :=
  CoprodPROP.inr (HAPROP R) (HAPROP R).op

@[simp]
theorem dagger_inl (R : Type u) [CommRing R] {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (IHPre R).dagger ((inl R).map f) = (inr R).map f :=
  rfl

@[simp]
theorem dagger_inr (R : Type u) [CommRing R] {m n : ℕ} (f : (HAPROP R).op.Hom m n) :
    (IHPre R).dagger ((inr R).map f) = (inl R).map f :=
  rfl

/-- Contravariant dagger-composite of a PROP functor `F : HAPROP R ⟶ Q.toPROP`. -/
def daggerFun {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (HAPROP R) Q.toPROP) :
    PROPFunctor (HAPROP R).op Q.toPROP where
  map f := Q.dagger (F.map f)
  map_id n := by
    change Q.dagger (F.map ((HAPROP R).id n)) = Q.id n
    rw [F.map_id, Q.dagger_id]
  map_comp {m n k} f g := by
    let f' : (HAPROP R).Hom n m := f
    let g' : (HAPROP R).Hom k n := g
    change Q.dagger (F.map ((HAPROP R).comp g' f')) =
      Q.comp (Q.dagger (F.map f')) (Q.dagger (F.map g'))
    rw [F.map_comp, Q.dagger_comp]
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    let f' : (HAPROP R).Hom n₁ m₁ := f
    let g' : (HAPROP R).Hom n₂ m₂ := g
    change Q.dagger (F.map ((HAPROP R).tensor f' g')) =
      Q.tensor (Q.dagger (F.map f')) (Q.dagger (F.map g'))
    rw [F.map_tensor, Q.dagger_tensor]
  map_braid m n := by
    change Q.dagger (F.map ((HAPROP R).braid n m)) = Q.braid m n
    rw [F.map_braid, Q.dagger_braid]

/-- Universal eliminator for `IHPre R` into any `DaggerPROP Q`: any PROP functor
`F : HAPROP R ⟶ Q.toPROP` extends uniquely to a `DaggerPROPFunctor (IHPre R) Q`. -/
def elim {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (HAPROP R) Q.toPROP) : DaggerPROPFunctor (IHPre R) Q where
  toPROPFunctor := CoprodPROP.elim F (daggerFun F)
  map_dagger {m n} f := by
    let E : PROPFunctor (IHPreBase R) Q.toPROP := CoprodPROP.elim F (daggerFun F)
    change E.map ((rev R).map f : (IHPreBase R).Hom n m) = Q.dagger (E.map f)
    refine CoprodPROP.inductionOn
      (motive := fun f => E.map ((rev R).map f : (IHPreBase R).Hom _ _) = Q.dagger (E.map f))
      (fun _ => rfl)
      (fun a => by
        let a' : (HAPROP R).Hom _ _ := a
        change F.map a' = Q.dagger (Q.dagger (F.map a'))
        exact (Q.dagger_dagger (F.map a')).symm)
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
    (F : PROPFunctor (HAPROP R) Q.toPROP) {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (elim F).map ((inl R).map f) = F.map f :=
  rfl

@[simp]
theorem elim_inr {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (HAPROP R) Q.toPROP) {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (elim F).map ((inr R).map f) = Q.dagger (F.map f) :=
  rfl

theorem elim_unique {R : Type u} [CommRing R] {Q : DaggerPROP.{v}}
    (F : PROPFunctor (HAPROP R) Q.toPROP) (H : DaggerPROPFunctor (IHPre R) Q)
    (hF : (inl R).comp H.toPROPFunctor = F) :
    H = elim F := by
  apply DaggerPROPFunctor.ext
  intro m n f
  have hinr : (inr R).comp H.toPROPFunctor = daggerFun F := by
    ext a b g
    let g' : (HAPROP R).Hom b a := g
    change H.map ((inr R).map g') = Q.dagger (F.map g')
    rw [← dagger_inl R g', H.map_dagger]
    exact congrArg Q.dagger (congrArg (fun K : PROPFunctor (HAPROP R) Q.toPROP => K.map g') hF)
  have hprop : H.toPROPFunctor = (elim F).toPROPFunctor :=
    CoprodPROP.elim_unique F (daggerFun F) H.toPROPFunctor hF hinr
  exact congrArg (fun K : PROPFunctor (IHPre R).toPROP Q.toPROP => K.map f) hprop

end IHPre

/-! ### 2. Equations `(W1)–(W5), (W7)` and the Syntactic Theory `IHSp R` -/

/-- The six generating equations `(W1)–(W5), (W7)` of $\mathbf{IH}_R^{\mathrm{Sp}}$ on `IHPre R`.
Because `IHSp R` is constructed via `DaggerQuotPROP`, the daggers `(W3)†`, `(W4)†`, `(W5)†`, and
`(W8) = (W7)†` hold automatically. -/
inductive IHSpRel (R : Type u) [CommRing R] :
    ∀ {m n : ℕ}, (IHPre R).Hom m n → (IHPre R).Hom m n → Prop
  | w1 (l : R) (hl : l ≠ 0) :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map (HAPROP.sc l)) ((IHPre.inr R).map (HAPROP.sc l)))
        ((IHPre R).id 1)
  | w2 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map HAPROP.wη) ((IHPre.inr R).map HAPROP.wη))
        ((IHPre R).id 0)
  | w3 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map HAPROP.wμ) ((IHPre.inr R).map HAPROP.wμ))
        ((IHPre R).comp (m := 2) (n := 3) (k := 2)
          ((IHPre R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPre.inr R).map HAPROP.wμ) ((IHPre R).id 1))
          ((IHPre R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPre R).id 1) ((IHPre.inl R).map HAPROP.wμ)))
  | w4 :
      IHSpRel R
        ((IHPre R).comp (m := 2) (n := 3) (k := 2)
          ((IHPre R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHPre.inl R).map HAPROP.bδ) ((IHPre R).id 1))
          ((IHPre R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHPre R).id 1) ((IHPre.inr R).map HAPROP.bδ)))
        ((IHPre R).comp ((IHPre.inr R).map HAPROP.bδ) ((IHPre.inl R).map HAPROP.bδ))
  | w5 :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map HAPROP.wη) ((IHPre.inr R).map HAPROP.wμ))
        ((IHPre R).comp ((IHPre.inr R).map HAPROP.bε)
          ((IHPre R).comp ((IHPre.inl R).map HAPROP.bδ)
            ((IHPre R).tensor ((IHPre R).id 1) ((IHPre.inl R).map (HAPROP.sc (-1))))))
  | w7 (k : R) :
      IHSpRel R
        ((IHPre R).comp ((IHPre.inl R).map HAPROP.bδ)
          ((IHPre R).tensor ((IHPre.inr R).map (HAPROP.sc k)) ((IHPre R).id 1)))
        ((IHPre R).comp ((IHPre.inr R).map (HAPROP.sc k))
          ((IHPre R).comp ((IHPre.inl R).map HAPROP.bδ)
            ((IHPre R).tensor ((IHPre R).id 1) ((IHPre.inl R).map (HAPROP.sc k)))))

/-- The syntactic dagger PROP $\mathbf{IH}_R^{\mathrm{Sp}}$ of interacting Hopf algebras (spans).
-/
def IHSp (R : Type u) [CommRing R] : DaggerPROP.{u} :=
  DaggerQuotPROP (IHPre R) (IHSpRel R)

namespace IHSp

variable {R : Type u} [CommRing R]

/-- Canonical quotient projection `IHPre R ⟶ IHSp R`. -/
def proj (R : Type u) [CommRing R] : DaggerPROPFunctor (IHPre R) (IHSp R) :=
  DaggerQuotPROP.proj (IHPre R) (IHSpRel R)

/-- Graph embedding `HAPROP R ⟶ (IHSp R).toPROP`. -/
def g (R : Type u) [CommRing R] : PROPFunctor (HAPROP R) (IHSp R).toPROP :=
  (IHPre.inl R).comp (proj R).toPROPFunctor

/-- Cograph embedding `(HAPROP R).op ⟶ (IHSp R).toPROP`. -/
def c (R : Type u) [CommRing R] : PROPFunctor (HAPROP R).op (IHSp R).toPROP :=
  (IHPre.inr R).comp (proj R).toPROPFunctor

/-- The disconnected bone scalar `c bε ≫ g bε : 0 ⟶ 0` in `IHSp R`. -/
def bone (R : Type u) [CommRing R] : (IHSp R).Hom 0 0 :=
  (IHSp R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bε)

@[simp]
theorem dagger_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (IHSp R).dagger ((g R).map f) = (c R).map f :=
  rfl

@[simp]
theorem dagger_c {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (IHSp R).dagger ((c R).map f) = (g R).map f :=
  rfl

@[simp]
theorem dagger_bone : (IHSp R).dagger (bone R) = bone R := by
  unfold bone
  dagger_simp [dagger_g, dagger_c]

/-! #### Axioms in `IHSp R` and Their Daggers -/

theorem w1 (l : R) (hl : l ≠ 0) :
    (IHSp R).comp ((g R).map (HAPROP.sc l)) ((c R).map (HAPROP.sc l)) = (IHSp R).id 1 :=
  DaggerQuotPROP.sound (.w1 l hl)

theorem w2 :
    (IHSp R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wη) = (IHSp R).id 0 :=
  DaggerQuotPROP.sound .w2

theorem w3 :
    (IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wμ) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.wμ) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((g R).map HAPROP.wμ)) :=
  DaggerQuotPROP.sound .w3

theorem w3_dagger :
    (IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wμ) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) ((c R).map HAPROP.wμ))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.wμ) ((IHSp R).id 1)) := by
  have h := congrArg (IHSp R).dagger (w3 (R := R))
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_comp, (IHSp R).dagger_tensor,
    (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g, dagger_c] at h
  exact h

theorem w4 :
    (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bδ) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((c R).map HAPROP.bδ)) =
      (IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bδ) :=
  DaggerQuotPROP.sound .w4

theorem w4_dagger :
    (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) ((g R).map HAPROP.bδ))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1)) =
      (IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bδ) := by
  have h := congrArg (IHSp R).dagger (w4 (R := R))
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_comp, (IHSp R).dagger_tensor,
    (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g, dagger_c] at h
  exact h

theorem w5 :
    (IHSp R).comp ((g R).map HAPROP.wη) ((c R).map HAPROP.wμ) =
      (IHSp R).comp ((c R).map HAPROP.bε)
        ((IHSp R).comp ((g R).map HAPROP.bδ)
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1))))) :=
  DaggerQuotPROP.sound .w5

theorem w5_dagger :
    (IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη) =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc (-1))))
        ((IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bε)) := by
  have h := congrArg (IHSp R).dagger (w5 (R := R))
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_comp, (IHSp R).dagger_comp,
    (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g, dagger_g, dagger_g,
    dagger_c, dagger_c, (IHSp R).assoc] at h
  exact h

theorem w7 (k : R) :
    (IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor ((c R).map (HAPROP.sc k)) ((IHSp R).id 1)) =
      (IHSp R).comp ((c R).map (HAPROP.sc k))
        ((IHSp R).comp ((g R).map HAPROP.bδ)
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc k)))) :=
  DaggerQuotPROP.sound (.w7 k)

theorem w8 (k : R) :
    (IHSp R).comp
        ((IHSp R).tensor ((g R).map (HAPROP.sc k)) ((IHSp R).id 1))
        ((c R).map HAPROP.bδ) =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc k)))
        ((IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map (HAPROP.sc k))) := by
  have h := congrArg (IHSp R).dagger (w7 (R := R) k)
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_comp, (IHSp R).dagger_comp,
    (IHSp R).dagger_tensor, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_g, dagger_g, dagger_c, (IHSp R).assoc] at h
  exact h

/-! #### Universal Properties of `IHSp R` -/

/-- Dagger universal property of `IHSp R`: any `PROPFunctor (HAPROP R) Q.toPROP` into a
`DaggerPROP Q` validating `(W1)–(W5)` and `(W7)` extends uniquely to a
`DaggerPROPFunctor (IHSp R) Q`. -/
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
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc k))))) :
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
theorem lift_g {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7).map ((g R).map f) = F.map f :=
  rfl

@[simp]
theorem lift_c {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (lift F hw1 hw2 hw3 hw4 hw5 hw7).map ((c R).map f) = Q.dagger (F.map f) :=
  rfl

theorem lift_unique {Q : DaggerPROP.{v}} (F : PROPFunctor (HAPROP R) Q.toPROP)
    (hw1 hw2 hw3 hw4 hw5 hw7) (H : DaggerPROPFunctor (IHSp R) Q)
    (hF : (g R).comp H.toPROPFunctor = F) :
    H = lift F hw1 hw2 hw3 hw4 hw5 hw7 :=
  DaggerQuotPROP.hom_ext (IHPre.elim_unique F ((proj R).comp H) hF)

/-- Non-dagger universal property of `IHSp R`: any pair of PROP functors
`F : HAPROP R ⟶ Q` and `G : (HAPROP R).op ⟶ Q` validating `(W1)–(W5), (W7)` together with
`(W3)†, (W4)†, (W5)†, (W8)` extends uniquely to a `PROPFunctor (IHSp R).toPROP Q`. -/
def liftPROP {Q : PROP.{v}}
    (F : PROPFunctor (HAPROP R) Q) (G : PROPFunctor (HAPROP R).op Q)
    (hw1 : ∀ l : R, l ≠ 0 →
      Q.comp (F.map (HAPROP.sc l)) (G.map (HAPROP.sc l)) = Q.id 1)
    (hw2 : Q.comp (F.map HAPROP.wη) (G.map HAPROP.wη) = Q.id 0)
    (hw3 : Q.comp (F.map HAPROP.wμ) (G.map HAPROP.wμ) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (G.map HAPROP.wμ) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) (Q.id 1) (F.map HAPROP.wμ)))
    (hw3_dag : Q.comp (F.map HAPROP.wμ) (G.map HAPROP.wμ) =
      Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2) (Q.id 1) (G.map HAPROP.wμ))
        (Q.tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1) (F.map HAPROP.wμ) (Q.id 1)))
    (hw4 : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (F.map HAPROP.bδ) (Q.id 1))
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) (Q.id 1) (G.map HAPROP.bδ)) =
      Q.comp (G.map HAPROP.bδ) (F.map HAPROP.bδ))
    (hw4_dag : Q.comp (m := 2) (n := 3) (k := 2)
        (Q.tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2) (Q.id 1) (F.map HAPROP.bδ))
        (Q.tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1) (G.map HAPROP.bδ) (Q.id 1)) =
      Q.comp (G.map HAPROP.bδ) (F.map HAPROP.bδ))
    (hw5 : Q.comp (F.map HAPROP.wη) (G.map HAPROP.wμ) =
      Q.comp (G.map HAPROP.bε)
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc (-1))))))
    (hw5_dag : Q.comp (F.map HAPROP.wμ) (G.map HAPROP.wη) =
      Q.comp (Q.tensor (Q.id 1) (G.map (HAPROP.sc (-1))))
        (Q.comp (G.map HAPROP.bδ) (F.map HAPROP.bε)))
    (hw7 : ∀ k : R,
      Q.comp (F.map HAPROP.bδ) (Q.tensor (G.map (HAPROP.sc k)) (Q.id 1)) =
      Q.comp (G.map (HAPROP.sc k))
        (Q.comp (F.map HAPROP.bδ)
          (Q.tensor (Q.id 1) (F.map (HAPROP.sc k)))))
    (hw8 : ∀ k : R,
      Q.comp (Q.tensor (F.map (HAPROP.sc k)) (Q.id 1)) (G.map HAPROP.bδ) =
      Q.comp (Q.tensor (Q.id 1) (G.map (HAPROP.sc k)))
        (Q.comp (G.map HAPROP.bδ) (F.map (HAPROP.sc k)))) :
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
    (F : PROPFunctor (HAPROP R) Q) (G : PROPFunctor (HAPROP R).op Q)
    (hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8)
    {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map ((g R).map f) =
      F.map f :=
  rfl

@[simp]
theorem liftPROP_c {Q : PROP.{v}}
    (F : PROPFunctor (HAPROP R) Q) (G : PROPFunctor (HAPROP R).op Q)
    (hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8)
    {m n : ℕ} (f : (HAPROP R).Hom n m) :
    (liftPROP F G hw1 hw2 hw3 hw3_dag hw4 hw4_dag hw5 hw5_dag hw7 hw8).map ((c R).map f) =
      G.map f :=
  rfl

theorem liftPROP_unique {Q : PROP.{v}}
    (F : PROPFunctor (HAPROP R) Q) (G : PROPFunctor (HAPROP R).op Q)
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

/-! #### Basic `HAPROP` Laws Lifted to `g` and `c` -/

private theorem g_wμ_unit_left :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.wη) ((IHSp R).id 1))
        ((g R).map HAPROP.wμ) = (IHSp R).id 1 := by
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id] using
    congrArg (g R).map (HAPROP.wμ_unit_left (R := R))

private theorem c_wμ_unit_right :
    (IHSp R).comp ((c R).map HAPROP.wμ)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((c R).map HAPROP.wη)) = (IHSp R).id 1 := by
  have h := congrArg (IHSp R).dagger (congrArg (g R).map (HAPROP.wμ_unit_right (R := R)))
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id, (IHSp R).dagger_comp,
    (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g] using h

private theorem g_wμ_assoc :
    (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.wμ) ((IHSp R).id 1))
        ((g R).map HAPROP.wμ) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((g R).map HAPROP.wμ))
        ((g R).map HAPROP.wμ) := by
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id] using
    congrArg (g R).map (HAPROP.wμ_assoc (R := R))

private theorem g_wμ_comm :
    (IHSp R).comp ((IHSp R).braid 1 1) ((g R).map HAPROP.wμ) = (g R).map HAPROP.wμ := by
  simpa only [(g R).map_comp, (g R).map_braid] using
    congrArg (g R).map (HAPROP.wμ_comm (R := R))

private theorem g_bδ_counit_left :
    (IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bε) ((IHSp R).id 1)) = (IHSp R).id 1 := by
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id] using
    congrArg (g R).map (HAPROP.bδ_counit_left (R := R))

private theorem g_bδ_counit_right :
    (IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((g R).map HAPROP.bε)) = (IHSp R).id 1 := by
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id] using
    congrArg (g R).map (HAPROP.bδ_counit_right (R := R))

private theorem c_bδ_counit_left :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bε) ((IHSp R).id 1))
        ((c R).map HAPROP.bδ) = (IHSp R).id 1 := by
  have h := congrArg (IHSp R).dagger (g_bδ_counit_left (R := R))
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_g, dagger_g] at h
  exact h

private theorem c_bδ_counit_right :
    (IHSp R).comp
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 1) ((c R).map HAPROP.bε))
        ((c R).map HAPROP.bδ) = (IHSp R).id 1 := by
  have h := congrArg (IHSp R).dagger (g_bδ_counit_right (R := R))
  rw [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id,
    dagger_g, dagger_g] at h
  exact h

private theorem g_bδ_comm :
    (IHSp R).comp ((g R).map HAPROP.bδ) ((IHSp R).braid 1 1) = (g R).map HAPROP.bδ := by
  simpa only [(g R).map_comp, (g R).map_braid] using
    congrArg (g R).map (HAPROP.bδ_comm (R := R))

private theorem c_bδ_assoc :
    (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1))
        ((c R).map HAPROP.bδ) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((c R).map HAPROP.bδ))
        ((c R).map HAPROP.bδ) := by
  have h := congrArg (IHSp R).dagger (congrArg (g R).map (HAPROP.bδ_assoc (R := R)))
  simpa only [(g R).map_comp, (g R).map_tensor, (g R).map_id, (IHSp R).dagger_comp,
    (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g] using h

private theorem g_sc_wμ (k : R) :
    (IHSp R).comp ((IHSp R).tensor ((g R).map (HAPROP.sc k)) ((g R).map (HAPROP.sc k)))
        ((g R).map HAPROP.wμ) =
      (IHSp R).comp ((g R).map HAPROP.wμ) ((g R).map (HAPROP.sc k)) := by
  simpa only [(g R).map_comp, (g R).map_tensor] using
    congrArg (g R).map (HAPROP.sc_wμ k)

private theorem c_sc_wη (k : R) :
    (IHSp R).comp ((c R).map (HAPROP.sc k)) ((c R).map HAPROP.wη) = (c R).map HAPROP.wη := by
  have h := congrArg (IHSp R).dagger (congrArg (g R).map (HAPROP.sc_wη k))
  simpa only [(g R).map_comp, (IHSp R).dagger_comp, dagger_g] using h

private theorem c_sc_bε (k : R) :
    (IHSp R).comp ((c R).map HAPROP.bε) ((c R).map (HAPROP.sc k)) = (c R).map HAPROP.bε := by
  have h := congrArg (IHSp R).dagger (congrArg (g R).map (HAPROP.sc_bε k))
  simpa only [(g R).map_comp, (IHSp R).dagger_comp, dagger_g] using h

/-! ### 3. Self-Dual Dagger Compact Closed Structure & BSZ Proposition 5.4 -/

/-- The black cup `c bε ≫ g bδ : 0 ⟶ 2` in `IHSp R`. -/
def blackCup (R : Type u) [CommRing R] : (IHSp R).Hom 0 2 :=
  (IHSp R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bδ)

/-- The black cap `c bδ ≫ g bε : 2 ⟶ 0` in `IHSp R`. -/
def blackCap (R : Type u) [CommRing R] : (IHSp R).Hom 2 0 :=
  (IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bε)

@[simp]
theorem dagger_blackCup : (IHSp R).dagger (blackCup R) = blackCap R := by
  unfold blackCup blackCap
  dagger_simp [dagger_g, dagger_c]

@[simp]
theorem dagger_blackCap : (IHSp R).dagger (blackCap R) = blackCup R := by
  unfold blackCup blackCap
  dagger_simp [dagger_g, dagger_c]

/-- `IHSp R` is a self-dual compact closed PROP with the black cup and cap. -/
instance toSelfDualPROP (R : Type u) [CommRing R] : SelfDualPROP (IHSp R).toPROP where
  cup := blackCup R
  cap := blackCap R
  cup_cap := by
    unfold blackCup blackCap
    have h1 : ((IHSp R).tensor ((IHSp R).id 1)
        ((IHSp R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bδ)) : (IHSp R).Hom 1 3) =
        (IHSp R).comp (m := 1) (n := 2) (k := 3)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
            ((IHSp R).id 1) ((c R).map HAPROP.bε))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
            ((IHSp R).id 1) ((g R).map HAPROP.bδ)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    have h2 : ((IHSp R).tensor
        ((IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bε)) ((IHSp R).id 1) :
          (IHSp R).Hom 3 1) =
        (IHSp R).comp (m := 3) (n := 2) (k := 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bδ) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            ((g R).map HAPROP.bε) ((IHSp R).id 1)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
    rw [h1, h2]
    calc
      (IHSp R).comp
          ((IHSp R).comp (m := 1) (n := 2) (k := 3)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) ((c R).map HAPROP.bε))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
              ((IHSp R).id 1) ((g R).map HAPROP.bδ)))
          ((IHSp R).comp (m := 3) (n := 2) (k := 1)
            ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.bδ) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              ((g R).map HAPROP.bε) ((IHSp R).id 1)))
        = (IHSp R).comp
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) ((c R).map HAPROP.bε))
            ((IHSp R).comp
              ((IHSp R).comp (m := 2) (n := 3) (k := 2)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
                  ((IHSp R).id 1) ((g R).map HAPROP.bδ))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                  ((c R).map HAPROP.bδ) ((IHSp R).id 1)))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                ((g R).map HAPROP.bε) ((IHSp R).id 1))) := by
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
                ((IHSp R).id 1) ((c R).map HAPROP.bε))
              ((c R).map HAPROP.bδ))
            ((IHSp R).comp ((g R).map HAPROP.bδ)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                ((g R).map HAPROP.bε) ((IHSp R).id 1))) := by
          rw [w4_dagger]; simp only [(IHSp R).assoc]
      _ = (IHSp R).id 1 := by
          rw [c_bδ_counit_right, g_bδ_counit_left, (IHSp R).id_comp]
  cap_cup := by
    unfold blackCup blackCap
    have h1 : ((IHSp R).tensor
        ((IHSp R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bδ)) ((IHSp R).id 1) :
          (IHSp R).Hom 1 3) =
        (IHSp R).comp (m := 1) (n := 2) (k := 3)
          ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bε) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((g R).map HAPROP.bδ) ((IHSp R).id 1)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    have h2 : ((IHSp R).tensor ((IHSp R).id 1)
        ((IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bε)) : (IHSp R).Hom 3 1) =
        (IHSp R).comp (m := 3) (n := 2) (k := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((c R).map HAPROP.bδ))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
            ((IHSp R).id 1) ((g R).map HAPROP.bε)) := by
      rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
    rw [h1, h2]
    calc
      (IHSp R).comp
          ((IHSp R).comp (m := 1) (n := 2) (k := 3)
            ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.bε) ((IHSp R).id 1))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
              ((g R).map HAPROP.bδ) ((IHSp R).id 1)))
          ((IHSp R).comp (m := 3) (n := 2) (k := 1)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
              ((IHSp R).id 1) ((c R).map HAPROP.bδ))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSp R).id 1) ((g R).map HAPROP.bε)))
        = (IHSp R).comp
            ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.bε) ((IHSp R).id 1))
            ((IHSp R).comp
              ((IHSp R).comp (m := 2) (n := 3) (k := 2)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((g R).map HAPROP.bδ) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 1) ((c R).map HAPROP.bδ)))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSp R).id 1) ((g R).map HAPROP.bε))) := by
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp
            ((IHSp R).comp
              ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
                ((c R).map HAPROP.bε) ((IHSp R).id 1))
              ((c R).map HAPROP.bδ))
            ((IHSp R).comp ((g R).map HAPROP.bδ)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
                ((IHSp R).id 1) ((g R).map HAPROP.bε))) := by
          rw [w4]; simp only [(IHSp R).assoc]
      _ = (IHSp R).id 1 := by
          rw [c_bδ_counit_left, g_bδ_counit_right, (IHSp R).id_comp]
  cup_symm := by
    unfold blackCup
    rw [(IHSp R).assoc, g_bδ_comm]

/-- `IHSp R` is a self-dual dagger compact closed PROP (`blackCup† = blackCap`). -/
instance toSelfDualDaggerPROP (R : Type u) [CommRing R] : SelfDualDaggerPROP (IHSp R) where
  dagger_cup := dagger_blackCup

/-! #### Generator-Level Derived Identities -/

/-- The antipode `[-1]` is self-dagger (`g [-1] = c [-1]`) over every commutative ring `R`. -/
theorem g_scale_neg_one_eq_c :
    (g R).map (HAPROP.sc (-1 : R)) = (c R).map (HAPROP.sc (-1 : R)) := by
  by_cases h : (-1 : R) = 0
  · have h1 : (-1 : R) = 1 := by
      have h0 : (1 : R) = 0 := by
        have := congrArg Neg.neg h
        simpa using this
      rw [h, h0]
    rw [h1, HAPROP.sc_one, (g R).map_id]
    exact ((c R).map_id 1).symm
  · have hw := w1 (-1 : R) h
    have hsq : (IHSp R).comp ((g R).map (HAPROP.sc (-1 : R))) ((g R).map (HAPROP.sc (-1 : R))) =
        (IHSp R).id 1 := by
      rw [← (g R).map_comp, HAPROP.sc_neg_one_comp_neg_one, (g R).map_id]
    calc
      (g R).map (HAPROP.sc (-1 : R))
        = (IHSp R).comp ((g R).map (HAPROP.sc (-1 : R))) ((IHSp R).id 1) :=
          ((IHSp R).comp_id _).symm
      _ = (IHSp R).comp ((g R).map (HAPROP.sc (-1 : R)))
            ((IHSp R).comp ((g R).map (HAPROP.sc (-1 : R))) ((c R).map (HAPROP.sc (-1 : R)))) := by
          rw [hw]
      _ = (IHSp R).comp
            ((IHSp R).comp ((g R).map (HAPROP.sc (-1 : R))) ((g R).map (HAPROP.sc (-1 : R))))
            ((c R).map (HAPROP.sc (-1 : R))) := ((IHSp R).assoc _ _ _).symm
      _ = (c R).map (HAPROP.sc (-1 : R)) := by rw [hsq, (IHSp R).id_comp]

/-- `blackCap = (id 1 ⊗ g [-1]) ≫ g wμ ≫ c wη`. -/
theorem blackCap_eq_sub_counit :
    blackCap R =
      (IHSp R).comp
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
        ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη)) := by
  have h := w5_dagger (R := R)
  rw [← g_scale_neg_one_eq_c] at h
  have hinv : (IHSp R).comp
      ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
      ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R)))) = (IHSp R).id 2 := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp, ← (g R).map_comp,
      HAPROP.sc_neg_one_comp_neg_one, (g R).map_id, (IHSp R).tensor_id]
  calc
    blackCap R
      = (IHSp R).comp ((IHSp R).id 2) (blackCap R) := ((IHSp R).id_comp _).symm
    _ = (IHSp R).comp
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
          ((IHSp R).comp
            ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R)))) (blackCap R)) := by
        rw [← (IHSp R).assoc, hinv]
    _ = (IHSp R).comp
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
          ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη)) := by
        unfold blackCap
        rw [← h]

/-- Explicit formula for `c wμ` in terms of `blackCup`, `g [-1]`, and `g wμ`. -/
theorem c_wμ_eq :
    (c R).map HAPROP.wμ =
      (IHSp R).comp (m := 1) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (blackCup R) ((IHSp R).id 1))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
            ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ))) := by
  have hL : (IHSp R).comp
      ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((g R).map HAPROP.wη) ((IHSp R).id 1))
      ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wμ)) = (c R).map HAPROP.wμ := by
    rw [← (IHSp R).assoc, g_wμ_unit_left, (IHSp R).id_comp]
  rw [← hL, w3, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, w5]
  have hcup : (IHSp R).comp ((c R).map HAPROP.bε)
      ((IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))) =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R)))) := by
    unfold blackCup
    rw [(IHSp R).assoc]
  rw [hcup]
  have hten : ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
      ((IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R)))))
      ((IHSp R).id 1)) =
      (IHSp R).comp (m := 1) (n := 3) (k := 3)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1) (blackCup R) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
          ((IHSp R).id 1)) := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [hten, (IHSp R).assoc]

/-- Bending the white unit via the black cup: `g wη = blackCup ≫ (id 1 ⊗ c wη)`. -/
theorem g_wη_eq_cup_c :
    (g R).map HAPROP.wη =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((c R).map HAPROP.wη)) := by
  have hsc : (IHSp R).comp ((g R).map (HAPROP.sc (-1 : R))) ((c R).map HAPROP.wη) =
      (c R).map HAPROP.wη := by
    rw [g_scale_neg_one_eq_c]
    exact c_sc_wη (-1)
  have h5 := congrArg (fun f =>
    (IHSp R).comp f
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSp R).id 1) ((c R).map HAPROP.wη)))
    (w5 (R := R))
  rw [(IHSp R).assoc, c_wμ_unit_right, (IHSp R).comp_id] at h5
  rw [h5]
  unfold blackCup
  simp only [(IHSp R).assoc]
  rw [(IHSp R).tensor_comp, (IHSp R).id_comp, hsc]

/-- Bending a black dot with a black cap gives `c bδ`:
`(g bδ ⊗ id 1) ≫ (id 1 ⊗ blackCap) = c bδ`. -/
theorem g_bδ_cap_eq_c :
    (IHSp R).comp (m := 2) (n := 3) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bδ) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
          ((IHSp R).id 1) (blackCap R)) =
      (c R).map HAPROP.bδ := by
  unfold blackCap
  have h2 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0) ((IHSp R).id 1)
      ((IHSp R).comp ((c R).map HAPROP.bδ) ((g R).map HAPROP.bε))) =
      (IHSp R).comp (m := 3) (n := 2) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((c R).map HAPROP.bδ))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((g R).map HAPROP.bε)) := by
    rw [(IHSp R).tensor_comp, (IHSp R).comp_id]
  rw [h2, ← (IHSp R).assoc, w4, (IHSp R).assoc, g_bδ_counit_right, (IHSp R).comp_id]

/-- Sliding a scalar across `blackCup`: `blackCup ≫ (c [k] ⊗ id 1) = blackCup ≫ (id 1 ⊗ g [k])`. -/
theorem blackCup_slide_scale (k : R) :
    (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((c R).map (HAPROP.sc k)) ((IHSp R).id 1)) =
      (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc k))) := by
  unfold blackCup
  rw [(IHSp R).assoc, w7 k, ← (IHSp R).assoc, c_sc_bε k, (IHSp R).assoc]

/-! #### BSZ Proposition 5.4 (`c f = transpose (g f)` and `f† = transpose f`) -/

private theorem capN_two_eq (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualPROP.capN P 2 =
      P.comp (midSwap P 1 1 1 1)
        (P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.cap (P := P))) := by
  have h := SelfDualPROP.capN_add P 1 1
  rw [SelfDualPROP.capN_one] at h
  simpa only [homCast_rfl] using h

private theorem transpose_g_bε :
    SelfDualPROP.transpose ((g R).map HAPROP.bε) = (c R).map HAPROP.bε := by
  apply SelfDualPROP.transpose_eq_of_cupN_slide
  rw [SelfDualPROP.cupN_one, SelfDualPROP.cupN_zero, (IHSp R).id_comp]
  have hzl : ((IHSp R).tensor ((IHSp R).id 0) ((c R).map HAPROP.bε) : (IHSp R).Hom 0 1) =
      (c R).map HAPROP.bε := by
    simpa [homCast_rfl] using (IHSp R).tensor_zero_left ((c R).map HAPROP.bε)
  rw [hzl]
  change (IHSp R).comp (blackCup R)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        ((g R).map HAPROP.bε) ((IHSp R).id 1)) = (c R).map HAPROP.bε
  unfold blackCup
  rw [(IHSp R).assoc, g_bδ_counit_left, (IHSp R).comp_id]

private theorem transpose_g_bδ :
    SelfDualPROP.transpose ((g R).map HAPROP.bδ) = (c R).map HAPROP.bδ := by
  have hc : SelfDualPROP.transpose ((c R).map HAPROP.bδ) = (g R).map HAPROP.bδ := by
    apply SelfDualPROP.transpose_eq_of_capN_slide
    rw [SelfDualPROP.capN_one, capN_two_eq]
    change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map HAPROP.bδ)) (blackCap R) =
      (IHSp R).comp ((IHSp R).tensor ((g R).map HAPROP.bδ) ((IHSp R).id 2))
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
            have hbr10 : (IHSp R).braid 1 0 = (IHSp R).id 1 := by smc_wire
            rw [hbr10, (IHSp R).comp_id] at hnat'
            exact hnat'.symm
          have hhex : (IHSp R).braid 1 2 =
              (IHSp R).comp (m := 3) (n := 3) (k := 3)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).braid 1 1) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).braid 1 1)) := by smc_wire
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
          smc_wire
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
          have ha2 := (IHSp R).tensor_assoc (blackCap R) ((IHSp R).id 1) ((IHSp R).id 1)
          simp only [homCast_rfl, (IHSp R).tensor_id] at ha2
          rw [ha2]
          congr 1
          unfold midSwap
          smc_wire
        rw [hLten, hRten] at hten
        exact hten.symm
      rw [h1, ← (IHSp R).assoc, hmid, (IHSp R).assoc]
    rw [hcap2, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, g_bδ_comm,
      ← (IHSp R).assoc]
    have hass : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 2) (n₂ := 2)
        ((g R).map HAPROP.bδ) ((IHSp R).id 2)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((g R).map HAPROP.bδ) ((IHSp R).id 1))
          ((IHSp R).id 1) := by
      have h := (IHSp R).tensor_assoc ((g R).map HAPROP.bδ) ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    rw [hass, (IHSp R).tensor_comp, g_bδ_cap_eq_c, (IHSp R).id_comp]
    unfold blackCap
    rw [← (IHSp R).assoc, ← (IHSp R).assoc]
    congr 1
    exact c_bδ_assoc.symm
  have hinv := congrArg SelfDualPROP.transpose hc
  rw [SelfDualPROP.transpose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_sc (k : R) :
    SelfDualPROP.transpose ((g R).map (HAPROP.sc k)) = (c R).map (HAPROP.sc k) := by
  have hc : SelfDualPROP.transpose ((c R).map (HAPROP.sc k)) = (g R).map (HAPROP.sc k) := by
    apply SelfDualPROP.transpose_eq_of_cupN_slide
    rw [SelfDualPROP.cupN_one]
    exact blackCup_slide_scale k
  have hinv := congrArg SelfDualPROP.transpose hc
  rw [SelfDualPROP.transpose_transpose] at hinv
  exact hinv.symm

private theorem transpose_g_wη :
    SelfDualPROP.transpose ((g R).map HAPROP.wη) = (c R).map HAPROP.wη := by
  apply SelfDualPROP.transpose_eq_of_cupN_slide
  rw [SelfDualPROP.cupN_zero, SelfDualPROP.cupN_one, (IHSp R).id_comp]
  have hzr : ((IHSp R).tensor ((g R).map HAPROP.wη) ((IHSp R).id 0) : (IHSp R).Hom 0 1) =
      (g R).map HAPROP.wη := by
    simpa [homCast_rfl] using (IHSp R).tensor_zero_right ((g R).map HAPROP.wη)
  rw [hzr]
  exact g_wη_eq_cup_c

private theorem transpose_g_wμ :
    SelfDualPROP.transpose ((g R).map HAPROP.wμ) = (c R).map HAPROP.wμ := by
  apply SelfDualPROP.transpose_eq_of_capN_slide
  rw [SelfDualPROP.capN_one, capN_two_eq]
  change (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((g R).map HAPROP.wμ)) (blackCap R) =
    (IHSp R).comp ((IHSp R).tensor ((c R).map HAPROP.wμ) ((IHSp R).id 2))
      ((IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
        ((IHSp R).tensor (blackCap R) (blackCap R)))
  let S : (IHSp R).Hom 1 1 := (g R).map (HAPROP.sc (-1 : R))
  have hstep1 : (IHSp R).comp (m := 2) (n := 3) (k := 1)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((c R).map HAPROP.wμ) ((IHSp R).id 1))
      ((IHSp R).comp (m := 3) (n := 3) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).braid 1 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          (blackCap R) ((IHSp R).id 1))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) ((g R).map HAPROP.wμ) := by
    rw [c_wμ_eq]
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
              ((IHSp R).id 1) ((g R).map HAPROP.wμ))))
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
                ((g R).map HAPROP.wμ) ((IHSp R).id 1)))) := by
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
        · have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((g R).map HAPROP.wμ) ((IHSp R).id 1)
          simpa [homCast_rfl] using h
    rw [hsplit]
    have hnat_mul : (IHSp R).comp
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.wμ) ((IHSp R).id 1))
        ((IHSp R).braid 1 1) =
        (IHSp R).comp ((IHSp R).braid 2 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ)) :=
      (IHSp R).braid_natural ((g R).map HAPROP.wμ) ((IHSp R).id 1)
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
              ((IHSp R).braid 1 1) ((IHSp R).id 1)) := by smc_wire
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
            have hbr10 : (IHSp R).braid 1 0 = (IHSp R).id 1 := by smc_wire
            rw [hbr10, (IHSp R).comp_id] at hnat'
            exact hnat'.symm
          have hhex' : (IHSp R).braid 1 2 =
              (IHSp R).comp (m := 3) (n := 3) (k := 3)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).braid 1 1) ((IHSp R).id 1))
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                  ((IHSp R).id 1) ((IHSp R).braid 1 1)) := by smc_wire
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
              ((IHSp R).id 1)) := by smc_wire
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
            (IHSp R).braid 1 1 := by smc_wire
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
                  ((g R).map HAPROP.wμ) ((IHSp R).id 1)))))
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
                      ((IHSp R).id 1) ((g R).map HAPROP.wμ))))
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
                  ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                  (blackCap R) ((IHSp R).id 1)))) := by
          congr 1
          have h1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 2) ((IHSp R).id 1)
              ((IHSp R).comp ((IHSp R).braid 2 1)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 1) ((g R).map HAPROP.wμ)))) =
              (IHSp R).comp (m := 4) (n := 4) (k := 3)
                ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 3) (n₂ := 3)
                  ((IHSp R).id 1) ((IHSp R).braid 2 1))
                ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                  ((IHSp R).id 2) ((g R).map HAPROP.wμ)) := by
            rw [← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp]
            congr 1
            have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) ((g R).map HAPROP.wμ)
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
            ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)) := by
          have hswap : (IHSp R).comp (m := 4) (n := 3) (k := 1)
              ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
                ((IHSp R).id 2)
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)))
              ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1)
                (blackCap R) ((IHSp R).id 1)) =
              (IHSp R).comp (m := 4) (n := 2) (k := 1)
                ((IHSp R).tensor (m₁ := 2) (n₁ := 0) (m₂ := 2) (n₂ := 2)
                  (blackCap R) ((IHSp R).id 2))
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)) := by
            rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
            have hzl : ((IHSp R).tensor ((IHSp R).id 0)
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)) :
                (IHSp R).Hom 2 1) =
                (IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ) := by
              simpa [homCast_rfl] using (IHSp R).tensor_zero_left
                ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ))
            conv_rhs => rw [← hzl]
            rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
          rw [hswap]
          simp only [(IHSp R).assoc]
      _ = (IHSp R).comp ((IHSp R).braid 1 1)
            ((IHSp R).comp ((IHSp R).tensor S ((IHSp R).id 1)) ((g R).map HAPROP.wμ)) := by
          rw [hsnake]
      _ = (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) ((g R).map HAPROP.wμ) := by
          rw [← (IHSp R).assoc, ← (IHSp R).braid_natural, (IHSp R).assoc, g_wμ_comm]
  have hRHS : (IHSp R).comp ((IHSp R).tensor ((c R).map HAPROP.wμ) ((IHSp R).id 2))
      ((IHSp R).comp (midSwap (IHSp R).toPROP 1 1 1 1)
        ((IHSp R).tensor (blackCap R) (blackCap R))) =
      (IHSp R).comp (m := 3) (n := 2) (k := 0)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) ((g R).map HAPROP.wμ))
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
        ((c R).map HAPROP.wμ) ((IHSp R).id 2)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.wμ) ((IHSp R).id 1))
          ((IHSp R).id 1) := by
      have h := (IHSp R).tensor_assoc ((c R).map HAPROP.wμ) ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    have h3 : (midSwap (IHSp R).toPROP 1 1 1 1 : (IHSp R).Hom 4 4) =
        (IHSp R).tensor (m₁ := 3) (n₁ := 3) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).braid 1 1))
          ((IHSp R).id 1) := by
      unfold midSwap
      smc_wire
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
        ((c R).map HAPROP.wμ) ((IHSp R).id 1)), hstep1]
  rw [hRHS, blackCap_eq_sub_counit]
  have hSμ : (IHSp R).comp ((IHSp R).tensor S S) ((g R).map HAPROP.wμ) =
      (IHSp R).comp ((g R).map HAPROP.wμ) S := g_sc_wμ (-1)
  have hL : (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((g R).map HAPROP.wμ))
      ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S)
        ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((IHSp R).tensor S S) : (IHSp R).Hom 3 3)
        ((IHSp R).comp (m := 3) (n := 2) (k := 0)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ))
          ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη))) := by
    rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, ← hSμ,
      ← (IHSp R).id_comp ((IHSp R).id 1), ← (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).assoc]
  have hR : (IHSp R).comp (m := 3) (n := 2) (k := 0)
      ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S) ((g R).map HAPROP.wμ))
        ((IHSp R).id 1))
      ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) S)
        ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη))) =
      (IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((IHSp R).tensor S S) : (IHSp R).Hom 3 3)
        ((IHSp R).comp (m := 3) (n := 2) (k := 0)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((g R).map HAPROP.wμ) ((IHSp R).id 1))
          ((IHSp R).comp ((g R).map HAPROP.wμ) ((c R).map HAPROP.wη))) := by
    have ha := (IHSp R).tensor_assoc ((IHSp R).id 1) S S
    simp only [homCast_rfl] at ha
    rw [← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp,
      ← (IHSp R).comp_id S, ← (IHSp R).tensor_comp, (IHSp R).comp_id, ha, (IHSp R).assoc]
  rw [hL, hR]
  simp only [← (IHSp R).assoc]
  rw [(IHSp R).assoc _ ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
      ((IHSp R).id 1) ((g R).map HAPROP.wμ)),
    (IHSp R).assoc _ ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
      ((g R).map HAPROP.wμ) ((IHSp R).id 1)),
    g_wμ_assoc]

/-- **BSZ Proposition 5.4 (generators/morphisms of `HAPROP R`)**: for every morphism `f` in
`HAPROP R`, its cograph equals the compact-closed transpose of its graph:
`c f = SelfDualPROP.transpose (g f)`. -/
theorem c_eq_transpose_g {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (c R).map f = SelfDualPROP.transpose ((g R).map f) := by
  let Fop : PROPFunctor (HAPROP R) (IHSp R).toPROP.op := (c R).op
  let Gop : PROPFunctor (HAPROP R) (IHSp R).toPROP.op :=
    ((g R).op.comp (SelfDualPROP.transposeFunctor (IHSp R).toPROP)).op
  let B : RingBialgInPROP R (IHSp R).toPROP.op := (HAPROP.ringBialg R).map Fop
  have hF : Fop = HAPROP.elim B :=
    HAPROP.elim_unique B Fop rfl rfl rfl rfl (fun _ => rfl)
  have hG : Gop = HAPROP.elim B :=
    HAPROP.elim_unique B Gop
      transpose_g_wμ transpose_g_wη transpose_g_bδ transpose_g_bε transpose_g_sc
  have hFG : Fop = Gop := hF.trans hG.symm
  exact congrArg (fun K : PROPFunctor (HAPROP R) (IHSp R).toPROP.op => K.map f) hFG

/-- Dual form of BSZ Proposition 5.4: `g f = SelfDualPROP.transpose (c f)`. -/
theorem g_eq_transpose_c {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (g R).map f = SelfDualPROP.transpose ((c R).map f) := by
  rw [c_eq_transpose_g, SelfDualPROP.transpose_transpose]

/-- **BSZ Proposition 5.4 (all morphisms)**: on every morphism of `IHSp R`, the dagger coincides
with the compact-closed transpose (`f† = SelfDualPROP.transpose f`). -/
theorem dagger_eq_transpose {m n : ℕ} (f : (IHSp R).Hom m n) :
    (IHSp R).dagger f = SelfDualPROP.transpose f := by
  refine DaggerQuotPROP.inductionOn (motive := fun (q : (IHSp R).Hom m n) =>
    (IHSp R).dagger q = SelfDualPROP.transpose q) (fun t => ?_) f
  refine CoprodPROP.inductionOn
    (motive := fun t =>
      (IHSp R).dagger ((proj R).map t) = SelfDualPROP.transpose ((proj R).map t))
    (fun a => c_eq_transpose_g a)
    (fun a => g_eq_transpose_c a)
    (fun k => by
      have h1 : (proj R).map ((IHPreBase R).id k) = (IHSp R).id k := (proj R).map_id k
      rw [h1, (IHSp R).dagger_id, SelfDualPROP.transpose_id])
    (fun {a b c f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreBase R).comp f₁ f₂) =
          (IHSp R).comp ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_comp f₁ f₂
      rw [h1, (IHSp R).dagger_comp, ih₁, ih₂, SelfDualPROP.transpose_comp])
    (fun {a₁ b₁ a₂ b₂ f₁ f₂} ih₁ ih₂ => by
      have h1 : (proj R).map ((IHPreBase R).tensor f₁ f₂) =
          (IHSp R).tensor ((proj R).map f₁) ((proj R).map f₂) := (proj R).map_tensor f₁ f₂
      rw [h1, (IHSp R).dagger_tensor, ih₁, ih₂, SelfDualPROP.transpose_tensor])
    (fun a b => by
      have h1 : (proj R).map ((IHPreBase R).braid a b) = (IHSp R).braid a b :=
        (proj R).map_braid a b
      rw [h1, (IHSp R).dagger_braid, SelfDualPROP.transpose_braid]) t

/-! ### 4. Elementary Shear `(D9)`, Black Special `(D11)`, `zero_copy_absorb`, and White Special -/

/-- Purely syntactic elementary shear `g (HAPROP.shear r) : 2 ⟶ 2` in `IHSp R`. -/
def shear (r : R) : (IHSp R).Hom 2 2 :=
  (g R).map (HAPROP.shear r)

private theorem blackCup_c_bδ_eq_g :
    (IHSp R).comp (m := 1) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2)
          ((IHSp R).id 1) (blackCup R))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1)) =
      (g R).map HAPROP.bδ := by
  unfold blackCup
  have h1 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1)
      ((IHSp R).comp ((c R).map HAPROP.bε) ((g R).map HAPROP.bδ))) =
      (IHSp R).comp (m := 1) (n := 2) (k := 3)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 1) ((c R).map HAPROP.bε))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) ((g R).map HAPROP.bδ)) := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [h1, (IHSp R).assoc, w4_dagger, ← (IHSp R).assoc, c_bδ_counit_right, (IHSp R).id_comp]

/-- Cograph of an elementary shear equals the graph of its inverse shear:
`c (HAPROP.shear r) = shear (-r)`. -/
theorem c_shear_eq_g_neg (r : R) :
    (c R).map (HAPROP.shear r) = shear (-r) := by
  have hL : (c R).map (HAPROP.shear r) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 2)
          ((IHSp R).id 1) ((c R).map HAPROP.wμ))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor ((c R).map (HAPROP.sc r)) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bδ) ((IHSp R).id 1))) := by
    rw [← dagger_g]
    unfold HAPROP.shear
    rw [(g R).map_comp, (g R).map_comp, (g R).map_tensor, (g R).map_tensor, (g R).map_tensor,
      (g R).map_tensor, (g R).map_id]
    dagger_simp [dagger_g]
  have hR : shear (-r) =
      (IHSp R).comp (m := 2) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.bδ) ((IHSp R).id 1))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor ((g R).map (HAPROP.sc (-r))) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ))) := by
    unfold shear HAPROP.shear
    rw [(g R).map_comp, (g R).map_comp, (g R).map_tensor, (g R).map_tensor, (g R).map_tensor,
      (g R).map_tensor, (g R).map_id]
  rw [hL, hR, c_wμ_eq]
  let S : (IHSp R).Hom 1 1 := (g R).map (HAPROP.sc (-1 : R))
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
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
        ((IHSp R).id 1) ((g R).map HAPROP.wμ))) =
      (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSp R).id 2) ((g R).map HAPROP.wμ) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) ((g R).map HAPROP.wμ)
    simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
  have ha4 : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) ((IHSp R).id 1)
      ((IHSp R).tensor ((c R).map (HAPROP.sc r)) ((IHSp R).id 1))) =
      (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r))) ((IHSp R).id 1) := by
    have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((c R).map (HAPROP.sc r)) ((IHSp R).id 1)
    simpa [homCast_rfl] using h.symm
  have hpush : (IHSp R).comp (m := 4) (n := 3) (k := 2)
      ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 2) (n₂ := 1)
        ((IHSp R).id 2) ((g R).map HAPROP.wμ))
      ((IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r))) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1))) =
      (IHSp R).comp (m := 4) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
              ((c R).map HAPROP.bδ))
            ((IHSp R).id 1))
          ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((IHSp R).id 1) ((g R).map HAPROP.wμ)) := by
    have hcomp_left : (IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r))) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1)) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
            ((c R).map HAPROP.bδ))
          ((IHSp R).id 1) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
    rw [hcomp_left, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
    have hL2 : (IHSp R).tensor (m₁ := 3) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
            ((c R).map HAPROP.bδ))
          ((IHSp R).id 1))
        ((IHSp R).id 1) =
        (IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
            ((c R).map HAPROP.bδ))
          ((IHSp R).id 2) := by
      have h := (IHSp R).tensor_assoc
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
          ((c R).map HAPROP.bδ))
        ((IHSp R).id 1) ((IHSp R).id 1)
      simpa [homCast_rfl, (IHSp R).tensor_id] using h
    rw [hL2, (IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
  have hcore : (IHSp R).comp (m := 1) (n := 3) (k := 2)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
      ((IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
            ((c R).map HAPROP.bδ))
          ((IHSp R).id 1))) =
      (IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))) := by
    have hsplit_c : ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
          ((c R).map HAPROP.bδ))
        ((IHSp R).id 1)) =
        (IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            ((IHSp R).id 1) ((IHSp R).tensor ((c R).map (HAPROP.sc r)) ((IHSp R).id 1)))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bδ) ((IHSp R).id 1)) := by
      rw [ha4, (IHSp R).tensor_comp, (IHSp R).id_comp]
    have hslide : (IHSp R).comp (blackCup R)
        ((IHSp R).tensor ((c R).map (HAPROP.sc r)) S) =
        (IHSp R).comp (blackCup R)
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))) := by
      have hfac : ((IHSp R).tensor ((c R).map (HAPROP.sc r)) S) =
          (IHSp R).comp ((IHSp R).tensor ((c R).map (HAPROP.sc r)) ((IHSp R).id 1))
            ((IHSp R).tensor ((IHSp R).id 1) S) := by
        rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
      have hmul : (HAPROP R).comp (HAPROP.sc r) (HAPROP.sc (-1 : R)) = HAPROP.sc (-r) := by
        rw [← HAPROP.sc_mul (-1 : R) r, neg_one_mul]
      rw [hfac, ← (IHSp R).assoc, blackCup_slide_scale r, (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).id_comp, ← (g R).map_comp, hmul]
    have hmid : (IHSp R).comp (m := 3) (n := 3) (k := 3)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((IHSp R).id 1) S))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((c R).map (HAPROP.sc r)) ((IHSp R).id 1))) =
        (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
          ((IHSp R).id 1) ((IHSp R).tensor ((c R).map (HAPROP.sc r)) S) := by
      rw [(IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).tensor_comp,
        (IHSp R).id_comp, (IHSp R).comp_id]
    rw [hsplit_c, ← (IHSp R).assoc ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2) _ _),
      hmid, ← (IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).id_comp, hslide]
    have hpull : ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1)
        ((IHSp R).comp (blackCup R)
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))))) =
        (IHSp R).comp (m := 1) (n := 3) (k := 3)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) ((IHSp R).id 1) (blackCup R))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).id 2) ((g R).map (HAPROP.sc (-r)))) := by
      rw [htenL]
      congr 1
      have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))
      simpa [homCast_rfl, (IHSp R).tensor_id] using h.symm
    rw [hpull, (IHSp R).assoc]
    have hcomm : (IHSp R).comp (m := 3) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp R).id 2) ((g R).map (HAPROP.sc (-r))))
        ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.bδ) ((IHSp R).id 1)) =
        (IHSp R).comp (m := 3) (n := 2) (k := 2)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bδ) ((IHSp R).id 1))
          ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))) := by
      rw [(IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id,
        (IHSp R).comp_id, (IHSp R).id_comp]
    rw [hcomm, ← (IHSp R).assoc, blackCup_c_bδ_eq_g]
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
              ((IHSp R).id 2) ((g R).map HAPROP.wμ))))
        ((IHSp R).comp
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r))) ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 2) (n₁ := 1) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.bδ) ((IHSp R).id 1)))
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
                  ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((c R).map (HAPROP.sc r)))
                    ((c R).map HAPROP.bδ))
                  ((IHSp R).id 1))
                ((IHSp R).id 1))))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ)) := by
        rw [(IHSp R).assoc, (IHSp R).assoc, hpush, ← (IHSp R).assoc, ← (IHSp R).assoc,
          ← (IHSp R).assoc]
    _ = (IHSp R).comp
          ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp ((g R).map HAPROP.bδ)
              ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))))
            ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((g R).map HAPROP.wμ)) := by
        rw [(IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).id_comp, hcore]
    _ = _ := by
        have htenR : ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).comp ((g R).map HAPROP.bδ)
              ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))))
            ((IHSp R).id 1)) =
            (IHSp R).comp (m := 2) (n := 3) (k := 3)
              ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                ((g R).map HAPROP.bδ) ((IHSp R).id 1))
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1)
                ((IHSp R).tensor ((g R).map (HAPROP.sc (-r))) ((IHSp R).id 1))) := by
          have hassoc :
              ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
                ((IHSp R).id 1) ((IHSp R).tensor ((g R).map (HAPROP.sc (-r))) ((IHSp R).id 1))) =
                (IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
                  ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))) ((IHSp R).id 1) :=
            by
            have h := (IHSp R).tensor_assoc ((IHSp R).id 1) ((g R).map (HAPROP.sc (-r)))
              ((IHSp R).id 1)
            simpa [homCast_rfl] using h.symm
          rw [hassoc, (IHSp R).tensor_comp, (IHSp R).id_comp]
        rw [htenR, (IHSp R).assoc]

/-- Dagger of an elementary shear is the inverse shear: `(shear r)† = shear (-r)`. -/
theorem dagger_shear (r : R) : (IHSp R).dagger (shear r) = shear (-r) :=
  c_shear_eq_g_neg r

/-- **(D9) Elementary shear cancellation**: `shear r ≫ (shear r)† = id 2`. -/
theorem shear_cancel (r : R) :
    (IHSp R).comp (shear r) ((IHSp R).dagger (shear r)) = (IHSp R).id 2 := by
  rw [dagger_shear]
  unfold shear
  rw [← (g R).map_comp, HAPROP.shear_comp_neg, (g R).map_id]

/-- **(D11) Black special law**: `g bδ ≫ c bδ = id 1`. -/
theorem black_special :
    (IHSp R).comp ((g R).map HAPROP.bδ) ((c R).map HAPROP.bδ) = (IHSp R).id 1 := by
  have hg : (g R).map HAPROP.bδ =
      (IHSp R).comp
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 1) ((g R).map HAPROP.wη))
        (shear (1 : R)) := by
    unfold shear
    rw [← (g R).map_id, ← (g R).map_tensor, ← (g R).map_comp, HAPROP.bδ_eq_unit_comp_shear_one]
  have hc : (c R).map HAPROP.bδ =
      (IHSp R).comp ((IHSp R).dagger (shear (1 : R)))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((c R).map HAPROP.wη)) := by
    have h := congrArg (IHSp R).dagger hg
    rw [(IHSp R).dagger_comp, (IHSp R).dagger_tensor, (IHSp R).dagger_id, dagger_g, dagger_g] at h
    exact h
  rw [hg, hc, (IHSp R).assoc, ← (IHSp R).assoc (shear (1 : R)), shear_cancel (1 : R),
    (IHSp R).id_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, w2]
  simpa [homCast_rfl] using (IHSp R).tensor_zero_right ((IHSp R).id 1)

/-- Zero-copy absorption: `g bδ ≫ (id 1 ⊗ c wη) = c wη ≫ g wη`. -/
theorem zero_copy_absorb :
    (IHSp R).comp ((g R).map HAPROP.bδ)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((c R).map HAPROP.wη)) =
      (IHSp R).comp ((c R).map HAPROP.wη) ((g R).map HAPROP.wη) := by
  have hleft :
      (IHSp R).comp ((g R).map HAPROP.bδ)
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
            ((c R).map HAPROP.wη) ((IHSp R).id 1)) =
        (IHSp R).comp ((c R).map HAPROP.wη) ((g R).map HAPROP.wη) := by
    have hεη : (IHSp R).comp ((c R).map HAPROP.bε) ((c R).map HAPROP.wη) = (IHSp R).id 0 := by
      have h := congrArg (IHSp R).dagger (congrArg (g R).map (HAPROP.wη_bε (R := R)))
      simpa only [(g R).map_comp, (g R).map_id, (IHSp R).dagger_comp, (IHSp R).dagger_id,
        dagger_g] using h
    have h7 := w7 (R := R) 0
    have hg0 : (g R).map (HAPROP.sc (0 : R)) =
        (IHSp R).comp ((g R).map HAPROP.bε) ((g R).map HAPROP.wη) := by
      rw [HAPROP.sc_zero, (g R).map_comp]
    have hc0 : (c R).map (HAPROP.sc (0 : R)) =
        (IHSp R).comp ((c R).map HAPROP.wη) ((c R).map HAPROP.bε) := by
      have h := congrArg (IHSp R).dagger hg0
      rw [(IHSp R).dagger_comp, dagger_g, dagger_g, dagger_g] at h
      exact h
    rw [hg0, hc0] at h7
    have hpost := congrArg (fun f =>
      (IHSp R).comp f
        ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
          ((c R).map HAPROP.wη) ((IHSp R).id 1))) h7
    have hLHS :
        (IHSp R).comp
            ((IHSp R).comp ((g R).map HAPROP.bδ)
              ((IHSp R).tensor ((IHSp R).comp ((c R).map HAPROP.wη) ((c R).map HAPROP.bε))
                ((IHSp R).id 1)))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.wη) ((IHSp R).id 1)) =
          (IHSp R).comp ((g R).map HAPROP.bδ)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.wη) ((IHSp R).id 1)) := by
      rw [(IHSp R).assoc, (IHSp R).tensor_comp, (IHSp R).assoc, hεη, (IHSp R).comp_id,
        (IHSp R).id_comp]
    have hRHS :
        (IHSp R).comp
            ((IHSp R).comp ((IHSp R).comp ((c R).map HAPROP.wη) ((c R).map HAPROP.bε))
              ((IHSp R).comp ((g R).map HAPROP.bδ)
                ((IHSp R).tensor ((IHSp R).id 1)
                  ((IHSp R).comp ((g R).map HAPROP.bε) ((g R).map HAPROP.wη)))))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
              ((c R).map HAPROP.wη) ((IHSp R).id 1)) =
          (IHSp R).comp ((c R).map HAPROP.wη) ((g R).map HAPROP.wη) := by
      have htenR : ((IHSp R).tensor ((IHSp R).id 1)
          ((IHSp R).comp ((g R).map HAPROP.bε) ((g R).map HAPROP.wη)) : (IHSp R).Hom 2 2) =
          (IHSp R).comp (m := 2) (n := 1) (k := 2)
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
              ((IHSp R).id 1) ((g R).map HAPROP.bε))
            ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 1)
              ((IHSp R).id 1) ((g R).map HAPROP.wη)) := by
        rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
      rw [htenR, ← (IHSp R).assoc ((g R).map HAPROP.bδ), g_bδ_counit_right,
        (IHSp R).id_comp, (IHSp R).assoc, (IHSp R).assoc,
        (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).comp_id]
      have hzl : ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          ((IHSp R).id 0) ((g R).map HAPROP.wη)) = (g R).map HAPROP.wη := by
        simpa [homCast_rfl] using (IHSp R).tensor_zero_left ((g R).map HAPROP.wη)
      have hsplit : ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
          ((c R).map HAPROP.wη) ((g R).map HAPROP.wη)) =
          (IHSp R).comp ((c R).map HAPROP.wη) ((g R).map HAPROP.wη) := by
        calc
          ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 1)
              ((c R).map HAPROP.wη) ((g R).map HAPROP.wη))
            = (IHSp R).comp
                ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  ((c R).map HAPROP.wη) ((IHSp R).id 0))
                ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 0) (n₂ := 1)
                  ((IHSp R).id 0) ((g R).map HAPROP.wη)) := by
              rw [(IHSp R).tensor_comp, (IHSp R).comp_id, (IHSp R).id_comp]
          _ = (IHSp R).comp ((c R).map HAPROP.wη) ((g R).map HAPROP.wη) := by
              have hzr : ((IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 0) (n₂ := 0)
                  ((c R).map HAPROP.wη) ((IHSp R).id 0)) = (c R).map HAPROP.wη := by
                simpa [homCast_rfl] using (IHSp R).tensor_zero_right ((c R).map HAPROP.wη)
              rw [hzr, hzl]
      rw [hsplit, ← (IHSp R).assoc ((c R).map HAPROP.bε), hεη, (IHSp R).id_comp]
    rw [hLHS, hRHS] at hpost
    exact hpost
  have hbraid : (IHSp R).comp ((IHSp R).braid 1 1)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSp R).id 1) ((c R).map HAPROP.wη)) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 0) (m₂ := 1) (n₂ := 1)
        ((c R).map HAPROP.wη) ((IHSp R).id 1) := by
    have hnat := (IHSp R).braid_natural ((c R).map HAPROP.wη) ((IHSp R).id 1)
    have hb01 : (IHSp R).braid 0 1 = (IHSp R).id 1 := by smc_wire
    rw [hb01, (IHSp R).comp_id] at hnat
    exact hnat.symm
  rw [← g_bδ_comm, (IHSp R).assoc, hbraid]
  exact hleft

/-- Purely syntactic white Frobenius separability up to the bone scalar in `IHSp R` over any
`CommRing R`: `c wμ ≫ g wμ = id 1 ⊗ bone`. -/
theorem white_special_eq_id_tensor_bone :
    (IHSp R).comp ((c R).map HAPROP.wμ) ((g R).map HAPROP.wμ) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) ((IHSp R).id 1) (bone R) := by
  have hhopf : (IHSp R).comp (blackCup R)
      ((IHSp R).comp ((IHSp R).tensor ((IHSp R).id 1) ((g R).map (HAPROP.sc (-1 : R))))
        ((g R).map HAPROP.wμ)) =
      (IHSp R).comp (bone R) ((g R).map HAPROP.wη) := by
    unfold blackCup bone
    have hhr := congrArg (g R).map (HAPROP.hopfAlg R).hopf_right
    simp only [HAPROP.hopfAlg, RingBialgInPROP.toHopfAlg, HAPROP.ringBialg,
      (g R).map_comp, (g R).map_tensor, (g R).map_id] at hhr
    rw [(IHSp R).assoc, hhr, ← (IHSp R).assoc]
  have hcomm : (IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 1) (n₂ := 1) (bone R) ((IHSp R).id 1) =
      (IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 0) ((IHSp R).id 1) (bone R) := by
    have hnat := (IHSp R).braid_natural (bone R) ((IHSp R).id 1)
    have hb01 : (IHSp R).braid 0 1 = (IHSp R).id 1 := by smc_wire
    rw [hb01, (IHSp R).comp_id, (IHSp R).id_comp] at hnat
    exact hnat
  have hten : (IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
      ((IHSp R).comp (bone R) ((g R).map HAPROP.wη)) ((IHSp R).id 1) =
      (IHSp R).comp (m := 1) (n := 1) (k := 2)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 0) (m₂ := 1) (n₂ := 1) (bone R) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
          ((g R).map HAPROP.wη) ((IHSp R).id 1)) := by
    rw [(IHSp R).tensor_comp, (IHSp R).id_comp]
  rw [c_wμ_eq, (IHSp R).assoc, (IHSp R).assoc, ← g_wμ_assoc, ← (IHSp R).assoc, ← (IHSp R).assoc,
    (IHSp R).tensor_comp, (IHSp R).tensor_comp, (IHSp R).id_comp, (IHSp R).id_comp,
    (IHSp R).assoc (blackCup R), hhopf, hten, (IHSp R).assoc, g_wμ_unit_left,
    (IHSp R).comp_id, hcomm]

end IHSp

end CoherenceTheorems.Syntax
