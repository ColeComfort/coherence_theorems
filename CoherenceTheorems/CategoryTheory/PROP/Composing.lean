/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Perm

/-!
# Lack's *Composing PROPs* via Distributive Laws

This file formalizes Stephen Lack's construction of the composite PROP `ComposePROP P Q λ`
from two PROPs `P`, `Q` and a distributive law `λ : DistributiveLaw P Q`.

## Overview
* `ComposeHom P Q m n`: quotient of pairs `(k, f : P.Hom m k, g : Q.Hom k n)` by the middle
  action of `PermPROP` (`(f ≫ perm e, g) ~ (f, perm e ≫ g)`). Because bijections form a
  groupoid, this relation is directly an equivalence relation (`composeSetoid`).
* `DistributiveLaw P Q`: a law `swap : Q.Hom m k → P.Hom k n → ComposeHom P Q m n` satisfying
  unitality, permutation equivariance, left/right composition compatibility, and monoidality.
* `ComposePROP P Q λ : PROP`: the composite PROP `P ; Q`, equipped with canonical PROP functors
  `ComposePROP.inl : PROPFunctor P (ComposePROP P Q λ)` and
  `ComposePROP.inr : PROPFunctor Q (ComposePROP P Q λ)`.
* `ComposePROP.lift` (+ `lift_inl`, `lift_inr`, `lift_unique`): universal property sealing the
  quotient — compatible pairs of PROP functors `(F : P → R, G : Q → R)` lift uniquely to
  `PROPFunctor (ComposePROP P Q λ) R`.
* Closure lemmas for `DistributiveLaw.Compatible`: reduce checking compatibility on arbitrary
  morphisms to checking only on generators of `P` and `Q`.
-/

@[expose] public section

universe u u₃

namespace CoherenceTheorems

/-! ### Quotient Hom-Sets `ComposeHom P Q` -/

/-- A raw composable pair `(f : P.Hom m mid, g : Q.Hom mid n)` representing a morphism `m ⟶ n`
in the composite PROP `P ; Q`. -/
structure ComposePair (P Q : PROP.{u}) (m n : ℕ) where
  mid : ℕ
  left : P.Hom m mid
  right : Q.Hom mid n

/-- Middle `PermPROP`-action equivalence relation on `ComposePair P Q m n`:
`(f₁, g₁) ~ (f₂, g₂)` iff there is a bijection `e : Fin k₁ ≃ Fin k₂` with
`f₁ ≫ permP e = f₂` and `permQ e ≫ g₂ = g₁`. -/
def ComposeRel (P Q : PROP.{u}) {m n : ℕ} (x y : ComposePair P Q m n) : Prop :=
  ∃ e : Fin x.mid ≃ Fin y.mid,
    P.comp x.left ((PermPROP.elim P).map e) = y.left ∧
    Q.comp ((PermPROP.elim Q).map e) y.right = x.right

theorem permElimMap_refl (P : PROP.{u}) (n : ℕ) :
    PermPROP.elimMap P (Equiv.refl (Fin n)) = P.id n :=
  (PermPROP.elim P).map_id n

theorem permElimMap_trans (P : PROP.{u}) {m n k : ℕ} (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin k) :
    PermPROP.elimMap P (e₁.trans e₂) = P.comp (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) :=
  (PermPROP.elim P).map_comp e₁ e₂

theorem permElimMap_tensor (P : PROP.{u}) {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    PermPROP.elimMap P (finEquivTensor e₁ e₂) =
      P.tensor (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) :=
  (PermPROP.elim P).map_tensor e₁ e₂

theorem permElimMap_braid (P : PROP.{u}) (m n : ℕ) :
    PermPROP.elimMap P (finEquivBraid m n) = P.braid m n :=
  (PermPROP.elim P).map_braid m n

theorem composeRel_refl (P Q : PROP.{u}) {m n : ℕ} (x : ComposePair P Q m n) :
    ComposeRel P Q x x :=
  ⟨Equiv.refl (Fin x.mid),
    by change P.comp x.left (PermPROP.elimMap P (Equiv.refl (Fin x.mid))) = x.left
       rw [permElimMap_refl, P.comp_id],
    by change Q.comp (PermPROP.elimMap Q (Equiv.refl (Fin x.mid))) x.right = x.right
       rw [permElimMap_refl, Q.id_comp]⟩

theorem composeRel_symm (P Q : PROP.{u}) {m n : ℕ} {x y : ComposePair P Q m n}
    (h : ComposeRel P Q x y) : ComposeRel P Q y x := by
  obtain ⟨e, hf, hg⟩ := h
  refine ⟨e.symm, ?_, ?_⟩
  · change P.comp y.left (PermPROP.elimMap P e.symm) = x.left
    rw [← hf, P.assoc]
    change P.comp x.left (P.comp (PermPROP.elimMap P e) (PermPROP.elimMap P e.symm)) = x.left
    rw [← permElimMap_trans, Equiv.self_trans_symm, permElimMap_refl, P.comp_id]
  · change Q.comp (PermPROP.elimMap Q e.symm) x.right = y.right
    rw [← hg, ← Q.assoc]
    change Q.comp (Q.comp (PermPROP.elimMap Q e.symm) (PermPROP.elimMap Q e)) y.right = y.right
    rw [← permElimMap_trans, Equiv.symm_trans_self, permElimMap_refl, Q.id_comp]

theorem composeRel_trans (P Q : PROP.{u}) {m n : ℕ} {x y z : ComposePair P Q m n}
    (h₁ : ComposeRel P Q x y) (h₂ : ComposeRel P Q y z) : ComposeRel P Q x z := by
  obtain ⟨e₁, hf₁, hg₁⟩ := h₁
  obtain ⟨e₂, hf₂, hg₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_, ?_⟩
  · change P.comp x.left (PermPROP.elimMap P (e₁.trans e₂)) = z.left
    rw [permElimMap_trans, ← P.assoc]
    change P.comp (P.comp x.left ((PermPROP.elim P).map e₁)) ((PermPROP.elim P).map e₂) = z.left
    rw [hf₁, hf₂]
  · change Q.comp (PermPROP.elimMap Q (e₁.trans e₂)) z.right = x.right
    rw [permElimMap_trans, Q.assoc]
    change Q.comp ((PermPROP.elim Q).map e₁) (Q.comp ((PermPROP.elim Q).map e₂) z.right) = x.right
    rw [hg₂, hg₁]

/-- Setoid on `ComposePair P Q m n` given by `ComposeRel P Q`. -/
def composeSetoid (P Q : PROP.{u}) (m n : ℕ) : Setoid (ComposePair P Q m n) where
  r := ComposeRel P Q
  iseqv := ⟨composeRel_refl P Q, composeRel_symm P Q, composeRel_trans P Q⟩

/-- Morphisms `m ⟶ n` in the composite PROP `P ; Q`: pairs `(f : P.Hom m k, g : Q.Hom k n)`
quotiented by middle permutations. -/
def ComposeHom (P Q : PROP.{u}) (m n : ℕ) : Type u :=
  Quotient (composeSetoid P Q m n)

namespace ComposeHom

variable {P Q : PROP.{u}}

/-- Construct a morphism in `ComposeHom P Q m n` from `f : P.Hom m k` and `g : Q.Hom k n`. -/
def mk {m k n : ℕ} (f : P.Hom m k) (g : Q.Hom k n) : ComposeHom P Q m n :=
  Quotient.mk (composeSetoid P Q m n) ⟨k, f, g⟩

/-- Equality criterion in `ComposeHom P Q m n` via a middle bijection `e : Fin k₁ ≃ Fin k₂`. -/
theorem sound {m k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {f₁ : P.Hom m k₁} {f₂ : P.Hom m k₂} {g₁ : Q.Hom k₁ n} {g₂ : Q.Hom k₂ n}
    (hf : P.comp f₁ ((PermPROP.elim P).map e) = f₂)
    (hg : Q.comp ((PermPROP.elim Q).map e) g₂ = g₁) :
    mk f₁ g₁ = mk f₂ g₂ :=
  Quotient.sound ⟨e, hf, hg⟩

/-- Exactness of `ComposeHom.mk`: equal quotient classes are witnessed by a middle bijection. -/
theorem exact {m k₁ k₂ n : ℕ}
    {f₁ : P.Hom m k₁} {f₂ : P.Hom m k₂} {g₁ : Q.Hom k₁ n} {g₂ : Q.Hom k₂ n}
    (h : mk f₁ g₁ = mk f₂ g₂) :
    ∃ e : Fin k₁ ≃ Fin k₂,
      P.comp f₁ ((PermPROP.elim P).map e) = f₂ ∧
      Q.comp ((PermPROP.elim Q).map e) g₂ = g₁ :=
  Quotient.exact h

/-- Induction principle for `ComposeHom P Q m n`. -/
@[elab_as_elim]
theorem ind {m n : ℕ} {motive : ComposeHom P Q m n → Prop}
    (h : ∀ {k : ℕ} (f : P.Hom m k) (g : Q.Hom k n), motive (mk f g))
    (c : ComposeHom P Q m n) : motive c :=
  Quotient.ind (fun ⟨_, f, g⟩ => h f g) c

/-- Canonical inclusion of `P` into `ComposeHom P Q`. -/
def inl {m n : ℕ} (f : P.Hom m n) : ComposeHom P Q m n :=
  mk f (Q.id n)

/-- Canonical inclusion of `Q` into `ComposeHom P Q`. -/
def inr {m n : ℕ} (g : Q.Hom m n) : ComposeHom P Q m n :=
  mk (P.id m) g

/-- Permutations agree whether embedded via `inl` or `inr`. -/
theorem inl_perm_eq_inr_perm {m n : ℕ} (e : Fin m ≃ Fin n) :
    inl (Q := Q) ((PermPROP.elim P).map e) = inr (P := P) ((PermPROP.elim Q).map e) :=
  (sound e (P.id_comp _) (Q.comp_id _)).symm

/-- Pre-composition on the left with a morphism in `P`. -/
def preCompP {m m' n : ℕ} (f : P.Hom m m') : ComposeHom P Q m' n → ComposeHom P Q m n :=
  Quotient.lift (fun x => mk (P.comp f x.left) x.right) (by
    intro x y ⟨e, hf, hg⟩
    exact sound e (by rw [P.assoc, hf]) hg)

@[simp]
theorem preCompP_mk {m m' k n : ℕ} (f : P.Hom m m') (f' : P.Hom m' k) (g' : Q.Hom k n) :
    preCompP f (mk f' g') = mk (P.comp f f') g' := rfl

theorem preCompP_id {m n : ℕ} (c : ComposeHom P Q m n) :
    preCompP (P.id m) c = c := by
  induction c using ind with
  | h f g => simp [P.id_comp]

theorem preCompP_comp {m₁ m₂ m₃ n : ℕ} (f₁ : P.Hom m₁ m₂) (f₂ : P.Hom m₂ m₃)
    (c : ComposeHom P Q m₃ n) :
    preCompP (P.comp f₁ f₂) c = preCompP f₁ (preCompP f₂ c) := by
  induction c using ind with
  | h f g => simp [P.assoc]

/-- Post-composition on the right with a morphism in `Q`. -/
def postCompQ {m n n' : ℕ} (g : Q.Hom n n') : ComposeHom P Q m n → ComposeHom P Q m n' :=
  Quotient.lift (fun x => mk x.left (Q.comp x.right g)) (by
    intro x y ⟨e, hf, hg⟩
    exact sound e hf (by rw [← Q.assoc, hg]))

@[simp]
theorem postCompQ_mk {m k n n' : ℕ} (f' : P.Hom m k) (g' : Q.Hom k n) (g : Q.Hom n n') :
    postCompQ g (mk f' g') = mk f' (Q.comp g' g) := rfl

theorem postCompQ_id {m n : ℕ} (c : ComposeHom P Q m n) :
    postCompQ (Q.id n) c = c := by
  induction c using ind with
  | h f g => simp [Q.comp_id]

theorem postCompQ_comp {m n₁ n₂ n₃ : ℕ} (g₁ : Q.Hom n₁ n₂) (g₂ : Q.Hom n₂ n₃)
    (c : ComposeHom P Q m n₁) :
    postCompQ (Q.comp g₁ g₂) c = postCompQ g₂ (postCompQ g₁ c) := by
  induction c using ind with
  | h f g => simp [Q.assoc]

theorem preCompP_postCompQ {m m' n n' : ℕ} (f : P.Hom m m') (g : Q.Hom n n')
    (c : ComposeHom P Q m' n) :
    preCompP f (postCompQ g c) = postCompQ g (preCompP f c) := by
  induction c using ind with
  | h f' g' => rfl

/-- Parallel tensor product on `ComposeHom P Q`. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} :
    ComposeHom P Q m₁ n₁ → ComposeHom P Q m₂ n₂ → ComposeHom P Q (m₁ + m₂) (n₁ + n₂) :=
  Quotient.lift₂
    (fun x y => mk (P.tensor x.left y.left) (Q.tensor x.right y.right))
    (by
      intro x₁ y₁ x₂ y₂ ⟨e₁, hf₁, hg₁⟩ ⟨e₂, hf₂, hg₂⟩
      let e₁' : PermPROP.Hom x₁.mid x₂.mid := e₁
      let e₂' : PermPROP.Hom y₁.mid y₂.mid := e₂
      refine sound (finEquivTensor e₁ e₂) ?_ ?_
      · change P.comp (P.tensor x₁.left y₁.left)
            ((PermPROP.elim P).map (PermPROP.tensor e₁' e₂')) = P.tensor x₂.left y₂.left
        rw [(PermPROP.elim P).map_tensor, P.tensor_comp, hf₁, hf₂]
      · change Q.comp ((PermPROP.elim Q).map (PermPROP.tensor e₁' e₂'))
            (Q.tensor x₂.right y₂.right) = Q.tensor x₁.right y₁.right
        rw [(PermPROP.elim Q).map_tensor, Q.tensor_comp, hg₁, hg₂])

@[simp]
theorem tensor_mk {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (f₁ : P.Hom m₁ k₁) (g₁ : Q.Hom k₁ n₁) (f₂ : P.Hom m₂ k₂) (g₂ : Q.Hom k₂ n₂) :
    tensor (mk f₁ g₁) (mk f₂ g₂) = mk (P.tensor f₁ f₂) (Q.tensor g₁ g₂) := rfl

theorem tensor_preCompP {m₁ m₁' n₁ m₂ m₂' n₂ : ℕ}
    (f₁ : P.Hom m₁ m₁') (f₂ : P.Hom m₂ m₂')
    (c₁ : ComposeHom P Q m₁' n₁) (c₂ : ComposeHom P Q m₂' n₂) :
    tensor (preCompP f₁ c₁) (preCompP f₂ c₂) = preCompP (P.tensor f₁ f₂) (tensor c₁ c₂) := by
  induction c₁ using ind with
  | h f₁' g₁' =>
    induction c₂ using ind with
    | h f₂' g₂' =>
      simp [P.tensor_comp]

theorem tensor_postCompQ {m₁ n₁ n₁' m₂ n₂ n₂' : ℕ}
    (g₁ : Q.Hom n₁ n₁') (g₂ : Q.Hom n₂ n₂')
    (c₁ : ComposeHom P Q m₁ n₁) (c₂ : ComposeHom P Q m₂ n₂) :
    tensor (postCompQ g₁ c₁) (postCompQ g₂ c₂) = postCompQ (Q.tensor g₁ g₂) (tensor c₁ c₂) := by
  induction c₁ using ind with
  | h f₁' g₁' =>
    induction c₂ using ind with
    | h f₂' g₂' =>
      simp [Q.tensor_comp]

theorem homCast_mk {m₁ m₂ k n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : P.Hom m₁ k) (g : Q.Hom k n₁) :
    homCast (Hom := ComposeHom P Q) hm hn (mk f g) =
      mk (homCast hm rfl f) (homCast rfl hn g) := by
  subst hm; subst hn; rfl

theorem homCast_inl {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : P.Hom m₁ n₁) :
    homCast (Hom := ComposeHom P Q) hm hn (inl f) = inl (homCast hm hn f) := by
  subst hm; subst hn; rfl

theorem mk_cast_mid {m k₁ k₂ n : ℕ} (h : k₁ = k₂) (f : P.Hom m k₁) (g : Q.Hom k₁ n) :
    mk f g = mk (homCast rfl h f) (homCast h rfl g) := by
  subst h; rfl

/-- Evaluate a `ComposeHom P Q m n` in any target PROP `R` along functors `F : P → R` and
`G : Q → R`. -/
def evalPair {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R) {m n : ℕ} :
    ComposeHom P Q m n → R.Hom m n :=
  Quotient.lift (fun x => R.comp (F.map x.left) (G.map x.right)) (by
    intro x y ⟨e, hf, hg⟩
    have hFP : F.map ((PermPROP.elim P).map e) = (PermPROP.elim R).map e := by
      have h := PermPROP.elim_unique R ((PermPROP.elim P).comp F)
      exact congrArg (fun H : PROPFunctor PermPROP R => H.map e) h
    have hGQ : G.map ((PermPROP.elim Q).map e) = (PermPROP.elim R).map e := by
      have h := PermPROP.elim_unique R ((PermPROP.elim Q).comp G)
      exact congrArg (fun H : PROPFunctor PermPROP R => H.map e) h
    rw [← hf, ← hg, F.map_comp, G.map_comp, hFP, hGQ, R.assoc])

@[simp]
theorem evalPair_mk {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k n : ℕ} (f : P.Hom m k) (g : Q.Hom k n) :
    evalPair F G (mk f g) = R.comp (F.map f) (G.map g) := rfl

@[simp]
theorem evalPair_inl {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m n : ℕ} (f : P.Hom m n) :
    evalPair F G (inl f) = F.map f := by
  simp [inl, G.map_id, R.comp_id]

@[simp]
theorem evalPair_inr {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m n : ℕ} (g : Q.Hom m n) :
    evalPair F G (inr g) = G.map g := by
  simp [inr, F.map_id, R.id_comp]

theorem evalPair_preCompP {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m m' n : ℕ} (f : P.Hom m m') (c : ComposeHom P Q m' n) :
    evalPair F G (preCompP f c) = R.comp (F.map f) (evalPair F G c) := by
  induction c using ind with
  | h f' g' => simp [F.map_comp, R.assoc]

theorem evalPair_postCompQ {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m n n' : ℕ} (g : Q.Hom n n') (c : ComposeHom P Q m n) :
    evalPair F G (postCompQ g c) = R.comp (evalPair F G c) (G.map g) := by
  induction c using ind with
  | h f' g' => simp [G.map_comp, R.assoc]

theorem evalPair_tensor {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m₁ n₁ m₂ n₂ : ℕ} (c₁ : ComposeHom P Q m₁ n₁) (c₂ : ComposeHom P Q m₂ n₂) :
    evalPair F G (tensor c₁ c₂) = R.tensor (evalPair F G c₁) (evalPair F G c₂) := by
  induction c₁ using ind with
  | h f₁ g₁ =>
    induction c₂ using ind with
    | h f₂ g₂ =>
      simp [F.map_tensor, G.map_tensor, R.tensor_comp]

end ComposeHom

/-! ### Distributive Laws Between PROPs -/

/-- A distributive law `λ` of PROP `Q` over PROP `P` in the sense of Lack's *Composing PROPs*,
rewriting `Q ; P` composites into `P ; Q` morphisms in `ComposeHom P Q`. -/
structure DistributiveLaw (P Q : PROP.{u}) where
  /-- Rewrite `g : Q.Hom m k` followed by `f : P.Hom k n` into `ComposeHom P Q m n`. -/
  swap : ∀ {m k n : ℕ}, Q.Hom m k → P.Hom k n → ComposeHom P Q m n
  /-- Swapping `Q.id` past `f` yields `inl f`. -/
  swap_id_left : ∀ {m n : ℕ} (f : P.Hom m n), swap (Q.id m) f = ComposeHom.inl f
  /-- Swapping `g` past `P.id` yields `inr g`. -/
  swap_id_right : ∀ {m n : ℕ} (g : Q.Hom m n), swap g (P.id n) = ComposeHom.inr g
  /-- Left equivariance with respect to `PermPROP`. -/
  swap_perm_left : ∀ {m m' k n : ℕ} (e : Fin m ≃ Fin m') (g : Q.Hom m' k) (f : P.Hom k n),
    swap (Q.comp ((PermPROP.elim Q).map e) g) f =
      ComposeHom.preCompP ((PermPROP.elim P).map e) (swap g f)
  /-- Right equivariance with respect to `PermPROP`. -/
  swap_perm_right : ∀ {m k n n' : ℕ} (g : Q.Hom m k) (f : P.Hom k n) (e : Fin n ≃ Fin n'),
    swap g (P.comp f ((PermPROP.elim P).map e)) =
      ComposeHom.postCompQ ((PermPROP.elim Q).map e) (swap g f)
  /-- Compatibility with composition in `Q` on the left. -/
  swap_comp_left : ∀ {m k l n r : ℕ} (g₁ : Q.Hom m k) (g₂ : Q.Hom k l) (f : P.Hom l n)
    (f' : P.Hom k r) (g' : Q.Hom r n),
    swap g₂ f = ComposeHom.mk f' g' →
    swap (Q.comp g₁ g₂) f = ComposeHom.postCompQ g' (swap g₁ f')
  /-- Compatibility with composition in `P` on the right. -/
  swap_comp_right : ∀ {m k l n r : ℕ} (g : Q.Hom m k) (f₁ : P.Hom k l) (f₂ : P.Hom l n)
    (f' : P.Hom m r) (g' : Q.Hom r l),
    swap g f₁ = ComposeHom.mk f' g' →
    swap g (P.comp f₁ f₂) = ComposeHom.preCompP f' (swap g' f₂)
  /-- Monoidality: `swap` preserves tensor products. -/
  swap_tensor : ∀ {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (g₁ : Q.Hom m₁ k₁) (g₂ : Q.Hom m₂ k₂) (f₁ : P.Hom k₁ n₁) (f₂ : P.Hom k₂ n₂),
    swap (Q.tensor g₁ g₂) (P.tensor f₁ f₂) = ComposeHom.tensor (swap g₁ f₁) (swap g₂ f₂)

namespace DistributiveLaw

variable {P Q : PROP.{u}} (L : DistributiveLaw P Q)

/-- Composition of morphisms in `ComposeHom P Q` induced by a distributive law `L`. -/
def compHom {m n l : ℕ} : ComposeHom P Q m n → ComposeHom P Q n l → ComposeHom P Q m l :=
  Quotient.lift₂
    (fun x y => ComposeHom.preCompP x.left (ComposeHom.postCompQ y.right (L.swap x.right y.left)))
    (by
      intro x₁ y₁ x₂ y₂ ⟨e₁, hf₁, hg₁⟩ ⟨e₂, hf₂, hg₂⟩
      rw [← hf₁, ← hg₁, ← hf₂, ← hg₂]
      rw [L.swap_perm_left e₁ x₂.right y₁.left, L.swap_perm_right x₂.right y₁.left e₂]
      rw [ComposeHom.preCompP_comp, ComposeHom.postCompQ_comp]
      simp only [ComposeHom.preCompP_postCompQ])

@[simp]
theorem compHom_mk {m k₁ n k₂ l : ℕ}
    (f₁ : P.Hom m k₁) (g₁ : Q.Hom k₁ n) (f₂ : P.Hom n k₂) (g₂ : Q.Hom k₂ l) :
    L.compHom (ComposeHom.mk f₁ g₁) (ComposeHom.mk f₂ g₂) =
      ComposeHom.preCompP f₁ (ComposeHom.postCompQ g₂ (L.swap g₁ f₂)) := rfl

theorem compHom_inl_left {m n l : ℕ} (f : P.Hom m n) (c : ComposeHom P Q n l) :
    L.compHom (ComposeHom.inl f) c = ComposeHom.preCompP f c := by
  induction c using ComposeHom.ind with
  | h f' g' =>
    change ComposeHom.preCompP f (ComposeHom.postCompQ g' (L.swap (Q.id n) f')) =
      ComposeHom.mk (P.comp f f') g'
    rw [L.swap_id_left]
    simp [ComposeHom.inl, Q.id_comp]

theorem compHom_inr_right {m n l : ℕ} (c : ComposeHom P Q m n) (g : Q.Hom n l) :
    L.compHom c (ComposeHom.inr g) = ComposeHom.postCompQ g c := by
  induction c using ComposeHom.ind with
  | h f' g' =>
    change ComposeHom.preCompP f' (ComposeHom.postCompQ g (L.swap g' (P.id n))) =
      ComposeHom.mk f' (Q.comp g' g)
    rw [L.swap_id_right]
    simp [ComposeHom.inr, P.comp_id]

theorem compHom_assoc {m n l p : ℕ}
    (c₁ : ComposeHom P Q m n) (c₂ : ComposeHom P Q n l) (c₃ : ComposeHom P Q l p) :
    L.compHom (L.compHom c₁ c₂) c₃ = L.compHom c₁ (L.compHom c₂ c₃) := by
  induction c₁ using ComposeHom.ind with
  | h f₁ g₁ =>
    induction c₂ using ComposeHom.ind with
    | h f₂ g₂ =>
      induction c₃ using ComposeHom.ind with
      | h f₃ g₃ =>
        obtain ⟨⟨r₁₂, f₁₂, g₁₂⟩, h₁₂⟩ := Quotient.exists_rep (L.swap g₁ f₂)
        obtain ⟨⟨r₂₃, f₂₃, g₂₃⟩, h₂₃⟩ := Quotient.exists_rep (L.swap g₂ f₃)
        have h₁₂' : L.swap g₁ f₂ = ComposeHom.mk f₁₂ g₁₂ := h₁₂.symm
        have h₂₃' : L.swap g₂ f₃ = ComposeHom.mk f₂₃ g₂₃ := h₂₃.symm
        simp only [compHom_mk, h₁₂', h₂₃', ComposeHom.postCompQ_mk, ComposeHom.preCompP_mk]
        rw [L.swap_comp_left g₁₂ g₂ f₃ f₂₃ g₂₃ h₂₃',
          L.swap_comp_right g₁ f₂ f₂₃ f₁₂ g₁₂ h₁₂']
        rw [ComposeHom.preCompP_comp, ComposeHom.postCompQ_comp]
        simp only [ComposeHom.preCompP_postCompQ]

theorem compHom_tensor {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (c₁ : ComposeHom P Q m₁ n₁) (d₁ : ComposeHom P Q n₁ k₁)
    (c₂ : ComposeHom P Q m₂ n₂) (d₂ : ComposeHom P Q n₂ k₂) :
    L.compHom (ComposeHom.tensor c₁ c₂) (ComposeHom.tensor d₁ d₂) =
      ComposeHom.tensor (L.compHom c₁ d₁) (L.compHom c₂ d₂) := by
  induction c₁ using ComposeHom.ind with
  | h f₁ g₁ =>
    induction d₁ using ComposeHom.ind with
    | h f₁' g₁' =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        induction d₂ using ComposeHom.ind with
        | h f₂' g₂' =>
          rw [ComposeHom.tensor_mk, ComposeHom.tensor_mk, compHom_mk, compHom_mk, compHom_mk,
            L.swap_tensor, ← ComposeHom.tensor_postCompQ, ← ComposeHom.tensor_preCompP]

end DistributiveLaw

/-! ### The Composite PROP `ComposePROP P Q L` -/

/-- **Lack's Composite PROP `P ; Q`**: constructed from PROPs `P`, `Q` and a distributive law
`L : DistributiveLaw P Q`. -/
def ComposePROP (P Q : PROP.{u}) (L : DistributiveLaw P Q) : PROP.{u} where
  Hom := ComposeHom P Q
  id n := ComposeHom.inl (P.id n)
  comp c₁ c₂ := L.compHom c₁ c₂
  tensor c₁ c₂ := ComposeHom.tensor c₁ c₂
  braid m n := ComposeHom.inl (P.braid m n)
  id_comp c := by
    rw [L.compHom_inl_left, ComposeHom.preCompP_id]
  comp_id {m n} c := by
    change L.compHom c (ComposeHom.inr (Q.id n)) = c
    rw [L.compHom_inr_right, ComposeHom.postCompQ_id]
  assoc c₁ c₂ c₃ := L.compHom_assoc c₁ c₂ c₃
  tensor_id m n := by
    change ComposeHom.mk (P.tensor (P.id m) (P.id n)) (Q.tensor (Q.id m) (Q.id n)) =
      ComposeHom.mk (P.id (m + n)) (Q.id (m + n))
    rw [P.tensor_id, Q.tensor_id]
  tensor_comp c₁ d₁ c₂ d₂ := L.compHom_tensor c₁ d₁ c₂ d₂
  tensor_assoc c₁ c₂ c₃ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        induction c₃ using ComposeHom.ind with
        | h f₃ g₃ =>
          simp only [ComposeHom.tensor_mk, ComposeHom.homCast_mk]
          rw [ComposeHom.mk_cast_mid (Nat.add_assoc _ _ _), homCast_trans, homCast_trans,
            P.tensor_assoc, Q.tensor_assoc]
  tensor_zero_left c := by
    induction c using ComposeHom.ind with
    | h f g =>
      change homCast (Hom := ComposeHom P Q) (Nat.zero_add _) (Nat.zero_add _)
          (ComposeHom.mk (P.tensor (P.id 0) f) (Q.tensor (Q.id 0) g)) =
        ComposeHom.mk f g
      rw [ComposeHom.homCast_mk, ComposeHom.mk_cast_mid (Nat.zero_add _), homCast_trans,
        homCast_trans, P.tensor_zero_left, Q.tensor_zero_left]
  tensor_zero_right c := by
    induction c using ComposeHom.ind with
    | h f g =>
      change homCast (Hom := ComposeHom P Q) (Nat.add_zero _) (Nat.add_zero _)
          (ComposeHom.mk (P.tensor f (P.id 0)) (Q.tensor g (Q.id 0))) =
        ComposeHom.mk f g
      rw [ComposeHom.homCast_mk, ComposeHom.mk_cast_mid (Nat.add_zero _), homCast_trans,
        homCast_trans, P.tensor_zero_right, Q.tensor_zero_right]
  braid_natural {m₁ n₁ m₂ n₂} c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        have hbr : ComposeHom.inl (Q := Q) (P.braid n₁ n₂) =
            ComposeHom.inr (P := P) (Q.braid n₁ n₂) := by
          rw [← (PermPROP.elim P).map_braid, ← (PermPROP.elim Q).map_braid]
          exact ComposeHom.inl_perm_eq_inr_perm (PermPROP.braid n₁ n₂)
        change L.compHom (ComposeHom.mk (P.tensor f₁ f₂) (Q.tensor g₁ g₂))
            (ComposeHom.inl (P.braid n₁ n₂)) =
          L.compHom (ComposeHom.inl (P.braid m₁ m₂))
            (ComposeHom.mk (P.tensor f₂ f₁) (Q.tensor g₂ g₁))
        rw [hbr, L.compHom_inr_right, L.compHom_inl_left,
          ComposeHom.postCompQ_mk, ComposeHom.preCompP_mk]
        rw [Q.braid_natural, ← P.braid_natural]
        refine ComposeHom.sound (PermPROP.braid _ _) ?_ ?_
        · rw [(PermPROP.elim P).map_braid]
        · rw [(PermPROP.elim Q).map_braid]
  braid_symm m n := by
    rw [L.compHom_inl_left]
    change ComposeHom.mk (P.comp (P.braid m n) (P.braid n m)) (Q.id (m + n)) = _
    rw [P.braid_symm]; rfl
  braid_hexagon m n k := by
    have hR1 : ComposeHom.tensor (ComposeHom.inl (Q := Q) (P.braid m n))
        (ComposeHom.inl (Q := Q) (P.id k)) =
        ComposeHom.inl (P.tensor (P.braid m n) (P.id k)) := by
      simp [ComposeHom.inl, Q.tensor_id]
    have hR2 : ComposeHom.tensor (ComposeHom.inl (Q := Q) (P.id n))
        (ComposeHom.inl (Q := Q) (P.braid m k)) =
        ComposeHom.inl (P.tensor (P.id n) (P.braid m k)) := by
      simp [ComposeHom.inl, Q.tensor_id]
    rw [ComposeHom.homCast_inl, hR1, hR2, ComposeHom.homCast_inl, L.compHom_inl_left]
    change ComposeHom.inl (homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m)
        (P.braid m (n + k))) =
      ComposeHom.inl (P.comp (P.tensor (P.braid m n) (P.id k))
        (homCast (Nat.add_assoc n m k).symm rfl (P.tensor (P.id n) (P.braid m k))))
    rw [P.braid_hexagon]

/-! ### Canonical Inclusions and Universal Property (`ComposePROP.lift`) -/

namespace ComposePROP

variable {P Q : PROP.{u}} (L : DistributiveLaw P Q)

/-- Canonical PROP functor `P ⟶ ComposePROP P Q L`. -/
def inl : PROPFunctor P (ComposePROP P Q L) where
  map f := ComposeHom.inl f
  map_id _ := rfl
  map_comp f g := by
    change ComposeHom.inl (P.comp f g) = L.compHom (ComposeHom.inl f) (ComposeHom.inl g)
    rw [L.compHom_inl_left]; rfl
  map_tensor f g := by
    change ComposeHom.inl (P.tensor f g) = ComposeHom.tensor (ComposeHom.inl f) (ComposeHom.inl g)
    simp [ComposeHom.inl, Q.tensor_id]
  map_braid _ _ := rfl

/-- Canonical PROP functor `Q ⟶ ComposePROP P Q L`. -/
def inr : PROPFunctor Q (ComposePROP P Q L) where
  map g := ComposeHom.inr g
  map_id _ := rfl
  map_comp f g := by
    change ComposeHom.inr (Q.comp f g) = L.compHom (ComposeHom.inr f) (ComposeHom.inr g)
    rw [L.compHom_inr_right]; rfl
  map_tensor f g := by
    change ComposeHom.inr (Q.tensor f g) = ComposeHom.tensor (ComposeHom.inr f) (ComposeHom.inr g)
    simp [ComposeHom.inr, P.tensor_id]
  map_braid m n := by
    change ComposeHom.inr (Q.braid m n) = ComposeHom.inl (P.braid m n)
    rw [← (PermPROP.elim P).map_braid, ← (PermPROP.elim Q).map_braid]
    exact (ComposeHom.inl_perm_eq_inr_perm (PermPROP.braid m n)).symm

/-- Every morphism `ComposeHom.mk f g` in `ComposePROP P Q L` is `inl f ≫ inr g`. -/
theorem mk_eq_comp_inl_inr {m k n : ℕ} (f : P.Hom m k) (g : Q.Hom k n) :
    ComposeHom.mk f g = (ComposePROP P Q L).comp ((inl L).map f) ((inr L).map g) := by
  change ComposeHom.mk f g = L.compHom (ComposeHom.inl f) (ComposeHom.inr g)
  rw [L.compHom_inl_left]
  simp [ComposeHom.inr, P.comp_id]

/-- **Universal Property of `ComposePROP P Q L`**: given `F : P → R` and `G : Q → R`
compatible with the distributive law `L`, there is a canonical `PROPFunctor (ComposePROP P Q L) R`
extending `F` and `G`. -/
def lift {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      R.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f)) :
    PROPFunctor (ComposePROP P Q L) R where
  map c := ComposeHom.evalPair F G c
  map_id n := by
    change ComposeHom.evalPair F G (ComposeHom.inl (P.id n)) = R.id n
    rw [ComposeHom.evalPair_inl, F.map_id]
  map_comp c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        change ComposeHom.evalPair F G
            (L.compHom (ComposeHom.mk f₁ g₁) (ComposeHom.mk f₂ g₂)) =
          R.comp (ComposeHom.evalPair F G (ComposeHom.mk f₁ g₁))
            (ComposeHom.evalPair F G (ComposeHom.mk f₂ g₂))
        rw [DistributiveLaw.compHom_mk, ComposeHom.evalPair_mk, ComposeHom.evalPair_mk,
          ComposeHom.evalPair_preCompP, ComposeHom.evalPair_postCompQ, ← hcompat g₁ f₂]
        simp only [R.assoc]
  map_tensor c₁ c₂ := ComposeHom.evalPair_tensor F G c₁ c₂
  map_braid m n := by
    change ComposeHom.evalPair F G (ComposeHom.inl (P.braid m n)) = R.braid m n
    rw [ComposeHom.evalPair_inl, F.map_braid]

@[simp]
theorem lift_inl {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      R.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f)) :
    (inl L).comp (lift L F G hcompat) = F := by
  ext m n f
  exact ComposeHom.evalPair_inl F G f

@[simp]
theorem lift_inr {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      R.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f)) :
    (inr L).comp (lift L F G hcompat) = G := by
  ext m n g
  exact ComposeHom.evalPair_inr F G g

/-- **Uniqueness** of `ComposePROP.lift`: any `PROPFunctor H : ComposePROP P Q L → R` extending
`F` and `G` must equal `lift L F G hcompat`. -/
theorem lift_unique {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      R.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f))
    (H : PROPFunctor (ComposePROP P Q L) R)
    (hF : (inl L).comp H = F) (hG : (inr L).comp H = G) :
    H = lift L F G hcompat := by
  ext m n c
  induction c using ComposeHom.ind with
  | h f g =>
    conv_lhs => rw [mk_eq_comp_inl_inr L f g, H.map_comp]
    have hf : H.map ((inl L).map f) = F.map f :=
      congrArg (fun K : PROPFunctor P R => K.map f) hF
    have hg : H.map ((inr L).map g) = G.map g :=
      congrArg (fun K : PROPFunctor Q R => K.map g) hG
    rw [hf, hg]
    rfl

end ComposePROP

/-! ### Generator-Reduction Closure Lemmas for Distributive Law Compatibility -/

namespace DistributiveLaw

variable {P Q : PROP.{u}} (L : DistributiveLaw P Q)

/-- Compatibility predicate for a pair of PROP functors `(F : P → R, G : Q → R)` on a single
composable pair `(g : Q.Hom m k, f : P.Hom k n)`. -/
def Compatible {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n) : Prop :=
  R.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f)

theorem compatible_id_left {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m n : ℕ} (f : P.Hom m n) :
    L.Compatible F G (Q.id m) f := by
  unfold Compatible
  rw [L.swap_id_left, ComposeHom.evalPair_inl, G.map_id, R.id_comp]

theorem compatible_id_right {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m n : ℕ} (g : Q.Hom m n) :
    L.Compatible F G g (P.id n) := by
  unfold Compatible
  rw [L.swap_id_right, ComposeHom.evalPair_inr, F.map_id, R.comp_id]

theorem compatible_perm_left {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m m' k n : ℕ} (e : Fin m ≃ Fin m') (g : Q.Hom m' k) (f : P.Hom k n)
    (h : L.Compatible F G g f) :
    L.Compatible F G (Q.comp ((PermPROP.elim Q).map e) g) f := by
  unfold Compatible at h ⊢
  rw [L.swap_perm_left, ComposeHom.evalPair_preCompP, G.map_comp, R.assoc, h]
  have hFP : F.map ((PermPROP.elim P).map e) = (PermPROP.elim R).map e :=
    congrArg (fun H : PROPFunctor PermPROP R => H.map e)
      (PermPROP.elim_unique R ((PermPROP.elim P).comp F))
  have hGQ : G.map ((PermPROP.elim Q).map e) = (PermPROP.elim R).map e :=
    congrArg (fun H : PROPFunctor PermPROP R => H.map e)
      (PermPROP.elim_unique R ((PermPROP.elim Q).comp G))
  rw [hFP, hGQ]

theorem compatible_perm_right {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k n n' : ℕ} (g : Q.Hom m k) (f : P.Hom k n) (e : Fin n ≃ Fin n')
    (h : L.Compatible F G g f) :
    L.Compatible F G g (P.comp f ((PermPROP.elim P).map e)) := by
  unfold Compatible at h ⊢
  rw [L.swap_perm_right, ComposeHom.evalPair_postCompQ, F.map_comp, ← R.assoc, h]
  have hFP : F.map ((PermPROP.elim P).map e) = (PermPROP.elim R).map e :=
    congrArg (fun H : PROPFunctor PermPROP R => H.map e)
      (PermPROP.elim_unique R ((PermPROP.elim P).comp F))
  have hGQ : G.map ((PermPROP.elim Q).map e) = (PermPROP.elim R).map e :=
    congrArg (fun H : PROPFunctor PermPROP R => H.map e)
      (PermPROP.elim_unique R ((PermPROP.elim Q).comp G))
  rw [hFP, hGQ]

theorem compatible_comp_left {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k l n : ℕ} (g₁ : Q.Hom m k) (g₂ : Q.Hom k l) (f : P.Hom l n)
    (h₁ : ∀ {r : ℕ} (f' : P.Hom k r), L.Compatible F G g₁ f')
    (h₂ : L.Compatible F G g₂ f) :
    L.Compatible F G (Q.comp g₁ g₂) f := by
  unfold Compatible at h₁ h₂ ⊢
  obtain ⟨⟨r, f', g'⟩, hrep⟩ := Quotient.exists_rep (L.swap g₂ f)
  have hrep' : L.swap g₂ f = ComposeHom.mk f' g' := hrep.symm
  rw [L.swap_comp_left g₁ g₂ f f' g' hrep', ComposeHom.evalPair_postCompQ, ← h₁ f']
  rw [G.map_comp, R.assoc, h₂, hrep', ComposeHom.evalPair_mk, R.assoc]

theorem compatible_comp_right {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k l n : ℕ} (g : Q.Hom m k) (f₁ : P.Hom k l) (f₂ : P.Hom l n)
    (h₁ : L.Compatible F G g f₁)
    (h₂ : ∀ {r : ℕ} (g' : Q.Hom r l), L.Compatible F G g' f₂) :
    L.Compatible F G g (P.comp f₁ f₂) := by
  unfold Compatible at h₁ h₂ ⊢
  obtain ⟨⟨r, f', g'⟩, hrep⟩ := Quotient.exists_rep (L.swap g f₁)
  have hrep' : L.swap g f₁ = ComposeHom.mk f' g' := hrep.symm
  rw [L.swap_comp_right g f₁ f₂ f' g' hrep', ComposeHom.evalPair_preCompP, ← h₂ g']
  rw [F.map_comp, ← R.assoc, h₁, hrep', ComposeHom.evalPair_mk, R.assoc]

theorem compatible_tensor {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (g₁ : Q.Hom m₁ k₁) (g₂ : Q.Hom m₂ k₂) (f₁ : P.Hom k₁ n₁) (f₂ : P.Hom k₂ n₂)
    (h₁ : L.Compatible F G g₁ f₁) (h₂ : L.Compatible F G g₂ f₂) :
    L.Compatible F G (Q.tensor g₁ g₂) (P.tensor f₁ f₂) := by
  unfold Compatible at h₁ h₂ ⊢
  rw [L.swap_tensor, ComposeHom.evalPair_tensor, G.map_tensor, F.map_tensor,
    R.tensor_comp, h₁, h₂]

theorem compatible_homCast {R : PROP.{u₃}} (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
    (g : Q.Hom m₁ k₁) (f : P.Hom k₁ n₁) (h : L.Compatible F G g f) :
    L.Compatible F G (homCast hm hk g) (homCast hk hn f) := by
  subst hm; subst hk; subst hn; exact h

end DistributiveLaw

end CoherenceTheorems
