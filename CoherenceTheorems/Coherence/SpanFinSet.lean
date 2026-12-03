/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import CoherenceTheorems.CategoryTheory.PROP.Composing
public import CoherenceTheorems.CategoryTheory.PROP.Scalable
public import CoherenceTheorems.Coherence.FinSet
public import CoherenceTheorems.Coherence.CospanFinSet

/-!
# `SpanFinSetPROP`, `MatNatPROP`, and Commutative Bialgebra Coherence

This file formalizes:
* `CommBialgInPROP P`: a commutative bialgebra in an arbitrary PROP `P`.
* `SpanFinSetPROP : DaggerPROP.{0}`: isomorphism classes of finite spans `Fin m ← Fin k → Fin n`,
  constructed via Lack's *Composing PROPs* (`ComposePROP FinSetOpPROP FinSetPROP spanDistLaw`)
  using finite pullbacks, with leg-swapping dagger.
* `MatNatPROP : DaggerPROP.{0}`: natural-number matrices `Matrix (Fin n) (Fin m) ℕ` under matrix
  multiplication, block-diagonal direct sum tensor, and matrix transpose dagger.
* Explicit PROP isomorphism `spanToMatNat : SpanFinSetPROP ⟶ MatNatPROP` and
  `matNatToSpan : MatNatPROP ⟶ SpanFinSetPROP` with both round-trip equalities.
* **Commutative Bialgebra Coherence**: `SpanFinSetPROP.elim` and `SpanFinSetPROP.elim_unique`,
  establishing the universal property (initiality) of `SpanFinSetPROP` for commutative bialgebras.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Finite Pullbacks and the Pullback Distributive Law -/

section FinitePullbacks

/-- The finite pullback of a cospan `Fin m —f→ Fin k ←g— Fin n`. -/
def Pullback {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) : Type :=
  { p : Fin m × Fin n // f p.1 = g p.2 }

instance instFintypePullback {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    Fintype (Pullback f g) := by
  unfold Pullback
  infer_instance

/-- Universal predicate characterizing when `(p : Fin r → Fin m, q : Fin r → Fin n)` is a
pullback cone of `Fin m —f→ Fin k ←g— Fin n`. -/
structure IsPullback {m k n r : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k)
    (p : Fin r → Fin m) (q : Fin r → Fin n) : Prop where
  comm : ∀ z : Fin r, f (p z) = g (q z)
  unique_lift : ∀ (x : Fin m) (y : Fin n), f x = g y → ∃! z : Fin r, p z = x ∧ q z = y

/-- Helper: `ComposeHom.sound` specialized to `FinSetOpPROP` and `FinSetPROP` (spans). -/
theorem span_sound {m k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {g₁ : FinSetOpPROP.Hom m k₁} {g₂ : FinSetOpPROP.Hom m k₂}
    {f₁ : FinSetPROP.Hom k₁ n} {f₂ : FinSetPROP.Hom k₂ n}
    (hg : ∀ z : Fin k₂, g₁ (e.symm z) = g₂ z)
    (hf : ∀ z : Fin k₂, f₁ (e.symm z) = f₂ z) :
    ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g₁ f₁ =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g₂ f₂ := by
  refine ComposeHom.sound e ?_ ?_
  · change FinSetOpPROP.comp g₁ (PermPROP.elimMap FinSetOpPROP e) = g₂
    rw [permPROP_elim_finSetOpPROP_map]
    funext z
    exact hg z
  · change FinSetPROP.comp (PermPROP.elimMap FinSetPROP e) f₂ = f₁
    rw [permPROP_elim_finSetPROP_map]
    funext z
    change f₂ (e z) = f₁ z
    rw [← hf (e z), Equiv.symm_apply_apply]

/-- Helper: `ComposeHom.exact` specialized to `FinSetOpPROP` and `FinSetPROP` (spans). -/
theorem span_exact {m k₁ k₂ n : ℕ}
    {g₁ : FinSetOpPROP.Hom m k₁} {g₂ : FinSetOpPROP.Hom m k₂}
    {f₁ : FinSetPROP.Hom k₁ n} {f₂ : FinSetPROP.Hom k₂ n}
    (h : ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g₁ f₁ =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g₂ f₂) :
    ∃ e : Fin k₁ ≃ Fin k₂,
      (∀ z : Fin k₁, g₂ (e z) = g₁ z) ∧ (∀ z : Fin k₁, f₂ (e z) = f₁ z) := by
  obtain ⟨e, hg, hf⟩ := ComposeHom.exact h
  refine ⟨e, ?_, ?_⟩
  · intro z
    change FinSetOpPROP.comp g₁ (PermPROP.elimMap FinSetOpPROP e) = g₂ at hg
    rw [permPROP_elim_finSetOpPROP_map] at hg
    have hz : g₁ (e.symm (e z)) = g₂ (e z) := congrFun hg (e z)
    rw [Equiv.symm_apply_apply] at hz
    exact hz.symm
  · intro z
    change FinSetPROP.comp (PermPROP.elimMap FinSetPROP e) f₂ = f₁ at hf
    rw [permPROP_elim_finSetPROP_map] at hf
    exact congrFun hf z

/-- Any two pullback cones of the same cospan represent the same span in `ComposeHom`. -/
theorem mk_eq_mk_of_isPullback {m k n r₁ r₂ : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k)
    {p₁ : Fin r₁ → Fin m} {q₁ : Fin r₁ → Fin n}
    {p₂ : Fin r₂ → Fin m} {q₂ : Fin r₂ → Fin n}
    (h₁ : IsPullback f g p₁ q₁) (h₂ : IsPullback f g p₂ q₂) :
    ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) p₁ q₁ =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) p₂ q₂ := by
  let e₁ : Fin r₁ ≃ Pullback f g :=
    Equiv.ofBijective (fun z => ⟨(p₁ z, q₁ z), h₁.comm z⟩)
      ⟨fun z₁ z₂ hz => by
          have hp : p₁ z₁ = p₁ z₂ := congrArg (fun u : Pullback f g => u.1.1) hz
          have hq : q₁ z₁ = q₁ z₂ := congrArg (fun u : Pullback f g => u.1.2) hz
          obtain ⟨_, _, huniq⟩ := h₁.unique_lift (p₁ z₂) (q₁ z₂) (h₁.comm z₂)
          exact (huniq z₁ ⟨hp, hq⟩).trans (huniq z₂ ⟨rfl, rfl⟩).symm,
       fun ⟨(x, y), hxy⟩ => by
          obtain ⟨z, ⟨hp, hq⟩, _⟩ := h₁.unique_lift x y hxy
          exact ⟨z, Subtype.ext (Prod.ext hp hq)⟩⟩
  let e₂ : Fin r₂ ≃ Pullback f g :=
    Equiv.ofBijective (fun z => ⟨(p₂ z, q₂ z), h₂.comm z⟩)
      ⟨fun z₁ z₂ hz => by
          have hp : p₂ z₁ = p₂ z₂ := congrArg (fun u : Pullback f g => u.1.1) hz
          have hq : q₂ z₁ = q₂ z₂ := congrArg (fun u : Pullback f g => u.1.2) hz
          obtain ⟨_, _, huniq⟩ := h₂.unique_lift (p₂ z₂) (q₂ z₂) (h₂.comm z₂)
          exact (huniq z₁ ⟨hp, hq⟩).trans (huniq z₂ ⟨rfl, rfl⟩).symm,
       fun ⟨(x, y), hxy⟩ => by
          obtain ⟨z, ⟨hp, hq⟩, _⟩ := h₂.unique_lift x y hxy
          exact ⟨z, Subtype.ext (Prod.ext hp hq)⟩⟩
  let e : Fin r₁ ≃ Fin r₂ := e₁.trans e₂.symm
  refine span_sound e ?_ ?_
  · intro z
    have h := congrArg (fun u : Pullback f g => u.1.1) (e₁.apply_symm_apply (e₂ z))
    exact h
  · intro z
    have h := congrArg (fun u : Pullback f g => u.1.2) (e₁.apply_symm_apply (e₂ z))
    exact h

theorem IsPullback.equiv {m k n r₁ r₂ : ℕ} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {p₁ : Fin r₁ → Fin m} {q₁ : Fin r₁ → Fin n}
    {p₂ : Fin r₂ → Fin m} {q₂ : Fin r₂ → Fin n}
    (h : IsPullback f g p₁ q₁) (e : Fin r₁ ≃ Fin r₂)
    (hp : ∀ z, p₂ (e z) = p₁ z) (hq : ∀ z, q₂ (e z) = q₁ z) :
    IsPullback f g p₂ q₂ where
  comm z := by
    have := h.comm (e.symm z)
    rwa [← hp (e.symm z), ← hq (e.symm z), Equiv.apply_symm_apply] at this
  unique_lift x y hxy := by
    obtain ⟨z, ⟨hzp, hzq⟩, huniq⟩ := h.unique_lift x y hxy
    refine ⟨e z, ⟨by rw [hp, hzp], by rw [hq, hzq]⟩, ?_⟩
    intro z' ⟨hp', hq'⟩
    have := huniq (e.symm z') ⟨by rw [← hp, Equiv.apply_symm_apply, hp'],
      by rw [← hq, Equiv.apply_symm_apply, hq']⟩
    rw [← this, Equiv.apply_symm_apply]

theorem IsPullback.symm {m k n r : ℕ} {f : Fin m → Fin k} {g : Fin n → Fin k}
    {p : Fin r → Fin m} {q : Fin r → Fin n} (h : IsPullback f g p q) :
    IsPullback g f q p where
  comm z := (h.comm z).symm
  unique_lift y x hyx := by
    obtain ⟨z, ⟨hp, hq⟩, huniq⟩ := h.unique_lift x y hyx.symm
    exact ⟨z, ⟨hq, hp⟩, fun z' ⟨hq', hp'⟩ => huniq z' ⟨hp', hq'⟩⟩

/-- Canonical pullback swap `FinSetPROP.Hom m k → FinSetOpPROP.Hom k n → ComposeHom`. -/
noncomputable def spanSwap {m k n : ℕ}
    (f : FinSetPROP.Hom m k) (g : FinSetOpPROP.Hom k n) :
    ComposeHom FinSetOpPROP FinSetPROP m n :=
  let f' : Fin m → Fin k := f
  let g' : Fin n → Fin k := g
  let e : Pullback f' g' ≃ Fin (Fintype.card (Pullback f' g')) := Fintype.equivFin (Pullback f' g')
  ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
    (fun z => (e.symm z).1.1)
    (fun z => (e.symm z).1.2)

theorem isPullback_canonical {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    let e := Fintype.equivFin (Pullback f g)
    IsPullback f g (fun z => (e.symm z).1.1) (fun z => (e.symm z).1.2) := by
  intro e
  refine ⟨fun z => (e.symm z).2, ?_⟩
  intro x y hxy
  let w : Pullback f g := ⟨(x, y), hxy⟩
  refine ⟨e w, ⟨by rw [Equiv.symm_apply_apply], by rw [Equiv.symm_apply_apply]⟩, ?_⟩
  intro z ⟨hx, hy⟩
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext (Prod.ext hx hy)

theorem mk_eq_spanSwap_of_isPullback {m k n r : ℕ}
    (f : FinSetPROP.Hom m k) (g : FinSetOpPROP.Hom k n)
    (p : FinSetOpPROP.Hom m r) (q : FinSetPROP.Hom r n)
    (h : IsPullback f g p q) :
    ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) p q = spanSwap f g :=
  mk_eq_mk_of_isPullback f g h (isPullback_canonical f g)

theorem isPullback_of_spanSwap_eq_mk {m k n r : ℕ}
    (f : FinSetPROP.Hom m k) (g : FinSetOpPROP.Hom k n)
    (p : FinSetOpPROP.Hom m r) (q : FinSetPROP.Hom r n)
    (h : spanSwap f g = ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) p q) :
    IsPullback f g p q := by
  obtain ⟨e, hp, hq⟩ := span_exact h
  exact (isPullback_canonical f g).equiv e hp hq

/-- Pullback pasting lemma (horizontal). -/
theorem isPullback_paste_left {m k l n r t : ℕ}
    (f₁ : Fin m → Fin k) (f₂ : Fin k → Fin l) (g : Fin n → Fin l)
    (p' : Fin r → Fin k) (q' : Fin r → Fin n)
    (p : Fin t → Fin m) (q : Fin t → Fin r)
    (h₂ : IsPullback f₂ g p' q') (h₁ : IsPullback f₁ p' p q) :
    IsPullback (f₂ ∘ f₁) g p (q' ∘ q) where
  comm z := by
    change f₂ (f₁ (p z)) = g (q' (q z))
    rw [h₁.comm z, h₂.comm (q z)]
  unique_lift x y hxy := by
    obtain ⟨w, ⟨hwp, hwq⟩, huniq₂⟩ := h₂.unique_lift (f₁ x) y hxy
    obtain ⟨z, ⟨hzp, hzq⟩, huniq₁⟩ := h₁.unique_lift x w hwp.symm
    refine ⟨z, ⟨hzp, by change q' (q z) = y; rw [hzq, hwq]⟩, ?_⟩
    intro z' ⟨hzp', hzq'⟩
    have hqw : q z' = w := huniq₂ (q z') ⟨by rw [← h₁.comm z', hzp'], hzq'⟩
    exact huniq₁ z' ⟨hzp', hqw⟩

/-- Pullback pasting lemma (vertical). -/
theorem isPullback_paste_right {m k l n r t : ℕ}
    (f : Fin m → Fin k) (g₁ : Fin l → Fin k) (g₂ : Fin n → Fin l)
    (p' : Fin r → Fin m) (q' : Fin r → Fin l)
    (p : Fin t → Fin r) (q : Fin t → Fin n)
    (h₁ : IsPullback f g₁ p' q') (h₂ : IsPullback q' g₂ p q) :
    IsPullback f (g₁ ∘ g₂) (p' ∘ p) q :=
  (isPullback_paste_left g₂ g₁ f q' p' q p h₁.symm h₂.symm).symm

/-- Disjoint union of two pullback squares is a pullback square. -/
theorem isPullback_tensor {m₁ k₁ n₁ r₁ m₂ k₂ n₂ r₂ : ℕ}
    (f₁ : Fin m₁ → Fin k₁) (g₁ : Fin n₁ → Fin k₁) (p₁ : Fin r₁ → Fin m₁) (q₁ : Fin r₁ → Fin n₁)
    (f₂ : Fin m₂ → Fin k₂) (g₂ : Fin n₂ → Fin k₂) (p₂ : Fin r₂ → Fin m₂) (q₂ : Fin r₂ → Fin n₂)
    (h₁ : IsPullback f₁ g₁ p₁ q₁) (h₂ : IsPullback f₂ g₂ p₂ q₂) :
    IsPullback (finFunTensor f₁ f₂) (finFunTensor g₁ g₂)
      (finFunTensor p₁ p₂) (finFunTensor q₁ q₂) where
  comm z := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) z
    · simp only [finFunTensor_apply_castAdd, h₁.comm a]
    · simp only [finFunTensor_apply_natAdd, h₂.comm b]
  unique_lift x y := by
    refine Fin.addCases (fun x₁ => ?_) (fun x₂ => ?_) x <;>
    refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y <;>
    intro hxy
    · simp only [finFunTensor_apply_castAdd] at hxy
      have hxy' : f₁ x₁ = g₁ y₁ := Fin.castAdd_injective k₁ k₂ hxy
      obtain ⟨z₁, ⟨hp₁, hq₁⟩, huniq₁⟩ := h₁.unique_lift x₁ y₁ hxy'
      refine ⟨Fin.castAdd r₂ z₁,
        ⟨by simp [finFunTensor_apply_castAdd, hp₁], by simp [finFunTensor_apply_castAdd, hq₁]⟩,
        ?_⟩
      intro z
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z <;> intro ⟨hp, hq⟩
      · simp only [finFunTensor_apply_castAdd] at hp hq
        congr 1
        exact huniq₁ a ⟨Fin.castAdd_injective m₁ m₂ hp, Fin.castAdd_injective n₁ n₂ hq⟩
      · simp only [finFunTensor_apply_natAdd] at hp
        exfalso
        have := congrArg Fin.val hp
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    · exfalso
      simp only [finFunTensor_apply_castAdd, finFunTensor_apply_natAdd] at hxy
      have := congrArg Fin.val hxy
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      omega
    · exfalso
      simp only [finFunTensor_apply_natAdd, finFunTensor_apply_castAdd] at hxy
      have := congrArg Fin.val hxy
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · simp only [finFunTensor_apply_natAdd] at hxy
      have hxy' : f₂ x₂ = g₂ y₂ := Fin.natAdd_injective k₂ k₁ hxy
      obtain ⟨z₂, ⟨hp₂, hq₂⟩, huniq₂⟩ := h₂.unique_lift x₂ y₂ hxy'
      refine ⟨Fin.natAdd r₁ z₂,
        ⟨by simp [finFunTensor_apply_natAdd, hp₂], by simp [finFunTensor_apply_natAdd, hq₂]⟩,
        ?_⟩
      intro z
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z <;> intro ⟨hp, hq⟩
      · simp only [finFunTensor_apply_castAdd] at hp
        exfalso
        have := congrArg Fin.val hp
        simp only [Fin.val_castAdd, Fin.val_natAdd] at this
        omega
      · simp only [finFunTensor_apply_natAdd] at hp hq
        congr 1
        exact huniq₂ b ⟨Fin.natAdd_injective m₂ m₁ hp, Fin.natAdd_injective n₂ n₁ hq⟩

/-- **Pullback Distributive Law** of `FinSetPROP` over `FinSetOpPROP`. -/
noncomputable def spanDistLaw : DistributiveLaw FinSetOpPROP FinSetPROP where
  swap f g := spanSwap f g
  swap_id_left g := by
    symm
    apply mk_eq_spanSwap_of_isPullback
    exact
      { comm := fun _ => rfl
        unique_lift := fun x y hxy => ⟨y, ⟨hxy.symm, rfl⟩, fun _ ⟨_, hq⟩ => hq⟩ }
  swap_id_right f := by
    symm
    apply mk_eq_spanSwap_of_isPullback
    exact
      { comm := fun _ => rfl
        unique_lift := fun x y hxy => ⟨x, ⟨rfl, hxy⟩, fun _ ⟨hp, _⟩ => hp⟩ }
  swap_perm_left e f g := by
    obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f g)
    have hrep' : spanSwap f g = ComposeHom.mk p q := hrep.symm
    have hpb : IsPullback f g p q := isPullback_of_spanSwap_eq_mk f g p q hrep'
    rw [hrep', ComposeHom.preCompP_mk]
    symm
    apply mk_eq_spanSwap_of_isPullback
    change IsPullback (FinSetPROP.comp (PermPROP.elimMap FinSetPROP e) f) g
      (FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) p) q
    rw [permPROP_elim_finSetPROP_map, permPROP_elim_finSetOpPROP_map]
    exact
      { comm := fun z => by
          change f (e (e.symm (p z))) = g (q z)
          rw [Equiv.apply_symm_apply, hpb.comm z]
        unique_lift := fun x y hxy => by
          obtain ⟨z, ⟨hzp, hzq⟩, huniq⟩ := hpb.unique_lift (e x) y hxy
          refine ⟨z, ⟨by change e.symm (p z) = x; rw [hzp, Equiv.symm_apply_apply], hzq⟩, ?_⟩
          intro z' ⟨hp', hq'⟩
          exact huniq z' ⟨by
            have : e (e.symm (p z')) = e x := congrArg e hp'
            simpa using this, hq'⟩ }
  swap_perm_right f g e := by
    obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f g)
    have hrep' : spanSwap f g = ComposeHom.mk p q := hrep.symm
    have hpb : IsPullback f g p q := isPullback_of_spanSwap_eq_mk f g p q hrep'
    rw [hrep', ComposeHom.postCompQ_mk]
    symm
    apply mk_eq_spanSwap_of_isPullback
    change IsPullback f (FinSetOpPROP.comp g (PermPROP.elimMap FinSetOpPROP e))
      p (FinSetPROP.comp q (PermPROP.elimMap FinSetPROP e))
    rw [permPROP_elim_finSetOpPROP_map, permPROP_elim_finSetPROP_map]
    exact
      { comm := fun z => by
          change f (p z) = g (e.symm (e (q z)))
          rw [Equiv.symm_apply_apply, hpb.comm z]
        unique_lift := fun x y hxy => by
          obtain ⟨z, ⟨hzp, hzq⟩, huniq⟩ := hpb.unique_lift x (e.symm y) hxy
          refine ⟨z, ⟨hzp, by change e (q z) = y; rw [hzq, Equiv.apply_symm_apply]⟩, ?_⟩
          intro z' ⟨hp', hq'⟩
          exact huniq z' ⟨hp', by
            have : e.symm (e (q z')) = e.symm y := congrArg e.symm hq'
            simpa using this⟩ }
  swap_comp_left f₁ f₂ g p' q' hswap := by
    have h₂ : IsPullback f₂ g p' q' := isPullback_of_spanSwap_eq_mk f₂ g p' q' hswap
    obtain ⟨⟨t, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f₁ p')
    have hrep' : spanSwap f₁ p' = ComposeHom.mk p q := hrep.symm
    have h₁ : IsPullback f₁ p' p q := isPullback_of_spanSwap_eq_mk f₁ p' p q hrep'
    rw [hrep', ComposeHom.postCompQ_mk]
    symm
    exact mk_eq_spanSwap_of_isPullback (FinSetPROP.comp f₁ f₂) g p
      (FinSetPROP.comp q q') (isPullback_paste_left f₁ f₂ g p' q' p q h₂ h₁)
  swap_comp_right f g₁ g₂ p' q' hswap := by
    have h₁ : IsPullback f g₁ p' q' := isPullback_of_spanSwap_eq_mk f g₁ p' q' hswap
    obtain ⟨⟨t, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap q' g₂)
    have hrep' : spanSwap q' g₂ = ComposeHom.mk p q := hrep.symm
    have h₂ : IsPullback q' g₂ p q := isPullback_of_spanSwap_eq_mk q' g₂ p q hrep'
    rw [hrep', ComposeHom.preCompP_mk]
    symm
    exact mk_eq_spanSwap_of_isPullback f (FinSetOpPROP.comp g₁ g₂)
      (FinSetOpPROP.comp p' p) q (isPullback_paste_right f g₁ g₂ p' q' p q h₁ h₂)
  swap_tensor f₁ f₂ g₁ g₂ := by
    obtain ⟨⟨r₁, p₁, q₁⟩, hrep₁⟩ := Quotient.exists_rep (spanSwap f₁ g₁)
    obtain ⟨⟨r₂, p₂, q₂⟩, hrep₂⟩ := Quotient.exists_rep (spanSwap f₂ g₂)
    have hrep₁' : spanSwap f₁ g₁ = ComposeHom.mk p₁ q₁ := hrep₁.symm
    have hrep₂' : spanSwap f₂ g₂ = ComposeHom.mk p₂ q₂ := hrep₂.symm
    have h₁ : IsPullback f₁ g₁ p₁ q₁ := isPullback_of_spanSwap_eq_mk f₁ g₁ p₁ q₁ hrep₁'
    have h₂ : IsPullback f₂ g₂ p₂ q₂ := isPullback_of_spanSwap_eq_mk f₂ g₂ p₂ q₂ hrep₂'
    rw [hrep₁', hrep₂', ComposeHom.tensor_mk]
    symm
    exact mk_eq_spanSwap_of_isPullback (FinSetPROP.tensor f₁ f₂) (FinSetOpPROP.tensor g₁ g₂)
      (FinSetOpPROP.tensor p₁ p₂) (FinSetPROP.tensor q₁ q₂)
      (isPullback_tensor f₁ g₁ p₁ q₁ f₂ g₂ p₂ q₂ h₁ h₂)

end FinitePullbacks

/-! ### The Dagger PROP `SpanFinSetPROP` -/

/-- Dagger operation on finite spans: swaps the left and right legs `[(g, f)]† = [(f, g)]`. -/
def spanDagger {m n : ℕ} :
    ComposeHom FinSetOpPROP FinSetPROP m n → ComposeHom FinSetOpPROP FinSetPROP n m :=
  Quotient.lift
    (fun x => ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
      (x.right : FinSetOpPROP.Hom n x.mid) (x.left : FinSetPROP.Hom x.mid m))
    (by
      intro x y hxy
      obtain ⟨e, hg, hf⟩ := span_exact (Quotient.sound hxy)
      exact span_sound e
        (fun z => by simpa using (hf (e.symm z)).symm)
        (fun z => by simpa using (hg (e.symm z)).symm))

@[simp]
theorem spanDagger_mk {m k n : ℕ} (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n) :
    spanDagger (ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g f) =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (f : FinSetOpPROP.Hom n k) (g : FinSetPROP.Hom k m) := rfl

theorem spanDagger_swap {m k n : ℕ}
    (f : FinSetPROP.Hom m k) (g : FinSetOpPROP.Hom k n) :
    spanDagger (spanSwap f g) =
      spanSwap (g : FinSetPROP.Hom n k) (f : FinSetOpPROP.Hom k m) := by
  obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f g)
  have hrep' : spanSwap f g = ComposeHom.mk p q := hrep.symm
  have hpb : IsPullback f g p q := isPullback_of_spanSwap_eq_mk f g p q hrep'
  rw [hrep', spanDagger_mk]
  exact mk_eq_spanSwap_of_isPullback (g : FinSetPROP.Hom n k) (f : FinSetOpPROP.Hom k m)
    (q : FinSetOpPROP.Hom n r) (p : FinSetPROP.Hom r m) hpb.symm

/-- **The dagger PROP `SpanFinSetPROP`** of isomorphism classes of finite spans
`Fin m ← Fin k → Fin n`, composed by finite pullback with leg-swapping dagger. -/
noncomputable def SpanFinSetPROP : DaggerPROP.{0} where
  toPROP := ComposePROP FinSetOpPROP FinSetPROP spanDistLaw
  dagger c := spanDagger c
  dagger_id _ := rfl
  dagger_comp c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h g₁ f₁ =>
      induction c₂ using ComposeHom.ind with
      | h g₂ f₂ =>
        let f₂' : FinSetOpPROP.Hom _ _ := f₂
        let g₂' : FinSetPROP.Hom _ _ := g₂
        let f₁' : FinSetOpPROP.Hom _ _ := f₁
        let g₁' : FinSetPROP.Hom _ _ := g₁
        change spanDagger (spanDistLaw.compHom (ComposeHom.mk g₁ f₁) (ComposeHom.mk g₂ f₂)) =
          spanDistLaw.compHom (ComposeHom.mk f₂' g₂') (ComposeHom.mk f₁' g₁')
        rw [DistributiveLaw.compHom_mk, DistributiveLaw.compHom_mk]
        obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f₁ g₂)
        have hrep' : spanSwap f₁ g₂ = ComposeHom.mk p q := hrep.symm
        let q' : FinSetOpPROP.Hom _ r := q
        let p' : FinSetPROP.Hom r _ := p
        have hdag : spanSwap g₂' f₁' = ComposeHom.mk q' p' := by
          rw [← spanDagger_swap, hrep', spanDagger_mk]
        change spanDagger (ComposeHom.preCompP g₁ (ComposeHom.postCompQ f₂ (spanSwap f₁ g₂))) =
          ComposeHom.preCompP f₂' (ComposeHom.postCompQ g₁' (spanSwap g₂' f₁'))
        rw [hrep', hdag]
        rfl
  dagger_dagger c := by
    induction c using ComposeHom.ind with
    | h g f => rfl
  dagger_tensor c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h g₁ f₁ =>
      induction c₂ using ComposeHom.ind with
      | h g₂ f₂ => rfl
  dagger_braid m n := by
    change spanDagger (ComposeHom.inl (FinSetOpPROP.braid m n)) =
      ComposeHom.inl (FinSetOpPROP.braid n m)
    change ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (FinSetOpPROP.id (n + m)) (finEquivBraid n m : Fin (n + m) → Fin (m + n)) =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (finEquivBraid m n : Fin (m + n) → Fin (n + m)) (FinSetPROP.id (m + n))
    refine span_sound (finEquivBraid n m) ?_ ?_
    · intro z
      change (finEquivBraid n m).symm z = finEquivBraid m n z
      apply (finEquivBraid n m).injective
      rw [Equiv.apply_symm_apply]
      exact (congrFun (FinSetPROP.braid_symm m n) z).symm
    · intro z
      change finEquivBraid n m ((finEquivBraid n m).symm z) = z
      exact Equiv.apply_symm_apply _ z

/-! ### `MatNatPROP` and Explicit PROP Isomorphism `SpanFinSetPROP ≅ MatNatPROP` -/

/-- Block-diagonal tensor of natural-number matrices `Matrix (Fin n₁) (Fin m₁) ℕ` and
`Matrix (Fin n₂) (Fin m₂) ℕ`. -/
def matNatTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ) :
    Matrix (Fin (n₁ + n₂)) (Fin (m₁ + m₂)) ℕ :=
  fun i j =>
    Fin.addCases
      (fun i₁ => Fin.addCases (fun j₁ => A i₁ j₁) (fun _ => 0) j)
      (fun i₂ => Fin.addCases (fun _ => 0) (fun j₂ => B i₂ j₂) j)
      i

/-- Permutation matrix of a bijection `e : Fin m ≃ Fin n`. -/
def matNatPermMatrix {m n : ℕ} (e : Fin m ≃ Fin n) : Matrix (Fin n) (Fin m) ℕ :=
  fun i j => if e j = i then 1 else 0

theorem matNatPermMatrix_apply {m n : ℕ} (e : Fin m ≃ Fin n) (i : Fin n) (j : Fin m) :
    matNatPermMatrix e i j = if e j = i then 1 else 0 := rfl

theorem homCast_matNat {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (i : Fin n₂) (j : Fin m₂) :
    homCast (Hom := fun a b => Matrix (Fin b) (Fin a) ℕ) hm hn A i j =
      A (Fin.cast hn.symm i) (Fin.cast hm.symm j) := by
  subst hm; subst hn; rfl

theorem matNatTensor_apply_castAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ)
    (i : Fin n₁) (j : Fin m₁) :
    matNatTensor A B (Fin.castAdd n₂ i) (Fin.castAdd m₂ j) = A i j := by
  simp [matNatTensor]

theorem matNatTensor_apply_castAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ)
    (i : Fin n₁) (j : Fin m₂) :
    matNatTensor A B (Fin.castAdd n₂ i) (Fin.natAdd m₁ j) = 0 := by
  simp [matNatTensor]

theorem matNatTensor_apply_natAdd_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ)
    (i : Fin n₂) (j : Fin m₁) :
    matNatTensor A B (Fin.natAdd n₁ i) (Fin.castAdd m₂ j) = 0 := by
  simp [matNatTensor]

theorem matNatTensor_apply_natAdd_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ)
    (i : Fin n₂) (j : Fin m₂) :
    matNatTensor A B (Fin.natAdd n₁ i) (Fin.natAdd m₁ j) = B i j := by
  simp [matNatTensor]

theorem matNatTensor_apply_val {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (B : Matrix (Fin n₂) (Fin m₂) ℕ)
    (i : Fin (n₁ + n₂)) (j : Fin (m₁ + m₂)) :
    matNatTensor A B i j =
      if hi : i.val < n₁ then
        if hj : j.val < m₁ then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if hj : j.val < m₁ then 0
        else B ⟨i.val - n₁, by omega⟩ ⟨j.val - m₁, by omega⟩ := by
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
  · simp [matNatTensor_apply_castAdd_castAdd, i₁.isLt, j₁.isLt]
  · simp [matNatTensor_apply_castAdd_natAdd, i₁.isLt]
  · simp [matNatTensor_apply_natAdd_castAdd, j₁.isLt]
  · simp [matNatTensor_apply_natAdd_natAdd]

/-- **The dagger PROP `MatNatPROP`** of natural-number matrices `Matrix (Fin n) (Fin m) ℕ`
under matrix multiplication (`comp A B := B * A`), block-diagonal direct sum tensor, and
matrix transpose dagger. -/
def MatNatPROP : DaggerPROP.{0} where
  Hom m n := Matrix (Fin n) (Fin m) ℕ
  id n := (1 : Matrix (Fin n) (Fin n) ℕ)
  comp A B := B * A
  tensor A B := matNatTensor A B
  braid m n := matNatPermMatrix (finEquivBraid m n)
  id_comp A := Matrix.mul_one A
  comp_id A := Matrix.one_mul A
  assoc A B C := (Matrix.mul_assoc C B A).symm
  tensor_id m n := by
    ext i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp only [matNatTensor_apply_castAdd_castAdd, Matrix.one_apply, Fin.castAdd_inj]
    · simp only [matNatTensor_apply_castAdd_natAdd, Matrix.one_apply]
      have hne : Fin.castAdd n i₁ ≠ Fin.natAdd m j₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp only [matNatTensor_apply_natAdd_castAdd, Matrix.one_apply]
      have hne : Fin.natAdd m i₂ ≠ Fin.castAdd n j₁ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · simp only [matNatTensor_apply_natAdd_natAdd, Matrix.one_apply, Fin.natAdd_inj]
  tensor_comp A₁ B₁ A₂ B₂ := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_add]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · simp [matNatTensor_apply_castAdd_castAdd, matNatTensor_apply_castAdd_natAdd,
        matNatTensor_apply_natAdd_castAdd, Matrix.mul_apply]
    · simp [matNatTensor_apply_castAdd_castAdd, matNatTensor_apply_castAdd_natAdd,
        matNatTensor_apply_natAdd_natAdd]
    · simp [matNatTensor_apply_natAdd_castAdd, matNatTensor_apply_natAdd_natAdd,
        matNatTensor_apply_castAdd_castAdd]
    · simp [matNatTensor_apply_natAdd_castAdd, matNatTensor_apply_natAdd_natAdd,
        matNatTensor_apply_castAdd_natAdd, Matrix.mul_apply]
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} A B C := by
    ext i j
    rw [homCast_matNat]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂₃ => ?_) i
    · refine Fin.addCases (fun j₁ => ?_) (fun j₂₃ => ?_) j
      · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i₁) =
            Fin.castAdd n₃ (Fin.castAdd n₂ i₁) := by apply Fin.ext; simp
        have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.castAdd (m₂ + m₃) j₁) =
            Fin.castAdd m₃ (Fin.castAdd m₂ j₁) := by apply Fin.ext; simp
        rw [hi, hj]; simp [matNatTensor_apply_castAdd_castAdd]
      · refine Fin.addCases (fun j₂ => ?_) (fun j₃ => ?_) j₂₃
        · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i₁) =
              Fin.castAdd n₃ (Fin.castAdd n₂ i₁) := by apply Fin.ext; simp
          have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.castAdd m₃ j₂)) =
              Fin.castAdd m₃ (Fin.natAdd m₁ j₂) := by apply Fin.ext; simp
          rw [hi, hj]; simp [matNatTensor_apply_castAdd_castAdd, matNatTensor_apply_castAdd_natAdd]
        · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) i₁) =
              Fin.castAdd n₃ (Fin.castAdd n₂ i₁) := by apply Fin.ext; simp
          have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.natAdd m₂ j₃)) =
              Fin.natAdd (m₁ + m₂) j₃ := by apply Fin.ext; simp [Nat.add_assoc]
          rw [hi, hj]; simp [matNatTensor_apply_castAdd_natAdd]
    · refine Fin.addCases (fun i₂ => ?_) (fun i₃ => ?_) i₂₃
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂₃ => ?_) j
        · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ i₂)) =
              Fin.castAdd n₃ (Fin.natAdd n₁ i₂) := by apply Fin.ext; simp
          have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.castAdd (m₂ + m₃) j₁) =
              Fin.castAdd m₃ (Fin.castAdd m₂ j₁) := by apply Fin.ext; simp
          rw [hi, hj]; simp [matNatTensor_apply_castAdd_castAdd, matNatTensor_apply_natAdd_castAdd]
        · refine Fin.addCases (fun j₂ => ?_) (fun j₃ => ?_) j₂₃
          · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ i₂)) =
                Fin.castAdd n₃ (Fin.natAdd n₁ i₂) := by apply Fin.ext; simp
            have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.castAdd m₃ j₂)) =
                Fin.castAdd m₃ (Fin.natAdd m₁ j₂) := by apply Fin.ext; simp
            rw [hi, hj]
            simp [matNatTensor_apply_castAdd_castAdd, matNatTensor_apply_natAdd_natAdd]
          · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ i₂)) =
                Fin.castAdd n₃ (Fin.natAdd n₁ i₂) := by apply Fin.ext; simp
            have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.natAdd m₂ j₃)) =
                Fin.natAdd (m₁ + m₂) j₃ := by apply Fin.ext; simp [Nat.add_assoc]
            rw [hi, hj]; simp [matNatTensor_apply_castAdd_natAdd, matNatTensor_apply_natAdd_natAdd]
      · refine Fin.addCases (fun j₁ => ?_) (fun j₂₃ => ?_) j
        · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ i₃)) =
              Fin.natAdd (n₁ + n₂) i₃ := by apply Fin.ext; simp [Nat.add_assoc]
          have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.castAdd (m₂ + m₃) j₁) =
              Fin.castAdd m₃ (Fin.castAdd m₂ j₁) := by apply Fin.ext; simp
          rw [hi, hj]; simp [matNatTensor_apply_natAdd_castAdd]
        · refine Fin.addCases (fun j₂ => ?_) (fun j₃ => ?_) j₂₃
          · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ i₃)) =
                Fin.natAdd (n₁ + n₂) i₃ := by apply Fin.ext; simp [Nat.add_assoc]
            have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.castAdd m₃ j₂)) =
                Fin.castAdd m₃ (Fin.natAdd m₁ j₂) := by apply Fin.ext; simp
            rw [hi, hj]; simp [matNatTensor_apply_natAdd_castAdd, matNatTensor_apply_natAdd_natAdd]
          · have hi : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ i₃)) =
                Fin.natAdd (n₁ + n₂) i₃ := by apply Fin.ext; simp [Nat.add_assoc]
            have hj : Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm (Fin.natAdd m₁ (Fin.natAdd m₂ j₃)) =
                Fin.natAdd (m₁ + m₂) j₃ := by apply Fin.ext; simp [Nat.add_assoc]
            rw [hi, hj]; simp [matNatTensor_apply_natAdd_natAdd]
  tensor_zero_left A := by
    ext i j
    rw [homCast_matNat]
    have hi : Fin.cast (Nat.zero_add _).symm i = Fin.natAdd 0 i := by apply Fin.ext; simp
    have hj : Fin.cast (Nat.zero_add _).symm j = Fin.natAdd 0 j := by apply Fin.ext; simp
    rw [hi, hj, matNatTensor_apply_natAdd_natAdd]
  tensor_zero_right A := by
    ext i j
    rw [homCast_matNat]
    have hi : Fin.cast (Nat.add_zero _).symm i = Fin.castAdd 0 i := by apply Fin.ext; simp
    have hj : Fin.cast (Nat.add_zero _).symm j = Fin.castAdd 0 j := by apply Fin.ext; simp
    rw [hi, hj, matNatTensor_apply_castAdd_castAdd]
  braid_natural {m₁ n₁ m₂ n₂} A B := by
    ext i j
    simp only [Matrix.mul_apply, matNatPermMatrix, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul]
    have hLHS : (∑ k, if finEquivBraid n₁ n₂ k = i then matNatTensor A B k j else 0) =
        matNatTensor A B ((finEquivBraid n₁ n₂).symm i) j := by
      rw [Finset.sum_eq_single ((finEquivBraid n₁ n₂).symm i)]
      · simp
      · intro k _ hk
        have hne : finEquivBraid n₁ n₂ k ≠ i :=
          fun h => hk ((finEquivBraid n₁ n₂).injective (by simpa using h))
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hRHS : (∑ k, if finEquivBraid m₁ m₂ j = k then matNatTensor B A i k else 0) =
        matNatTensor B A i (finEquivBraid m₁ m₂ j) := by
      rw [Finset.sum_eq_single (finEquivBraid m₁ m₂ j)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS, hRHS]
    refine Fin.addCases (fun i₂ => ?_) (fun i₁ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · have hi : (finEquivBraid n₁ n₂).symm (Fin.castAdd n₁ i₂) = Fin.natAdd n₁ i₂ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_natAdd]
      simp [hi, finEquivBraid_apply_castAdd, matNatTensor_apply_natAdd_castAdd,
        matNatTensor_apply_castAdd_natAdd]
    · have hi : (finEquivBraid n₁ n₂).symm (Fin.castAdd n₁ i₂) = Fin.natAdd n₁ i₂ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_natAdd]
      simp [hi, finEquivBraid_apply_natAdd, matNatTensor_apply_natAdd_natAdd,
        matNatTensor_apply_castAdd_castAdd]
    · have hi : (finEquivBraid n₁ n₂).symm (Fin.natAdd n₂ i₁) = Fin.castAdd n₂ i₁ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_castAdd]
      simp [hi, finEquivBraid_apply_castAdd, matNatTensor_apply_castAdd_castAdd,
        matNatTensor_apply_natAdd_natAdd]
    · have hi : (finEquivBraid n₁ n₂).symm (Fin.natAdd n₂ i₁) = Fin.castAdd n₂ i₁ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_castAdd]
      simp [hi, finEquivBraid_apply_natAdd, matNatTensor_apply_castAdd_natAdd,
        matNatTensor_apply_natAdd_castAdd]
  braid_symm m n := by
    ext i j
    simp only [Matrix.mul_apply, matNatPermMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (finEquivBraid m n j)]
    · have h : finEquivBraid n m (finEquivBraid m n j) = j :=
        congrFun (FinSetPROP.braid_symm m n) j
      simp only [↓reduceIte, h]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  braid_hexagon m n k := by
    ext i j
    rw [homCast_matNat]
    change matNatPermMatrix (finEquivBraid m (n + k)) (Fin.cast (Nat.add_assoc n k m).symm i)
        (Fin.cast (Nat.add_assoc m n k) j) =
      (homCast (Hom := fun a b => Matrix (Fin b) (Fin a) ℕ) (Nat.add_assoc n m k).symm rfl
          (matNatTensor (1 : Matrix (Fin n) (Fin n) ℕ) (matNatPermMatrix (finEquivBraid m k))) *
        matNatTensor (matNatPermMatrix (finEquivBraid m n)) (1 : Matrix (Fin k) (Fin k) ℕ)) i j
    simp only [Matrix.mul_apply, homCast_matNat, Fin.cast_refl, id_eq]
    have hhex : ∀ x : Fin ((m + n) + k),
        Fin.cast (Nat.add_assoc n k m)
          (finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) x)) =
        finFunTensor id (finEquivBraid m k)
          (Fin.cast (Nat.add_assoc n m k) (finFunTensor (finEquivBraid m n) id x)) := by
      intro x
      apply Fin.ext
      simp only [Fin.val_cast, finEquivBraid_apply_val, finFunTensor_apply_val, id_eq]
      split_ifs <;> omega
    have hR : ∀ y : Fin ((n + m) + k),
        matNatTensor (matNatPermMatrix (finEquivBraid m n)) (1 : Matrix (Fin k) (Fin k) ℕ) y j =
          if finFunTensor (finEquivBraid m n) id j = y then 1 else 0 := by
      intro y
      refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
      · simp [matNatTensor_apply_castAdd_castAdd, matNatPermMatrix, finFunTensor_apply_castAdd]
      · simp only [matNatTensor_apply_castAdd_natAdd, finFunTensor_apply_natAdd, id_eq]
        have hne : Fin.natAdd (n + m) j₂ ≠ Fin.castAdd k y₁ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp only [matNatTensor_apply_natAdd_castAdd, finFunTensor_apply_castAdd]
        have hne : Fin.castAdd k (finEquivBraid m n j₁) ≠ Fin.natAdd (n + m) y₂ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp [matNatTensor_apply_natAdd_natAdd, Matrix.one_apply, finFunTensor_apply_natAdd,
          eq_comm]
    have hL : ∀ y : Fin ((n + m) + k),
        matNatTensor (1 : Matrix (Fin n) (Fin n) ℕ) (matNatPermMatrix (finEquivBraid m k))
          i (Fin.cast (Nat.add_assoc n m k) y) =
          if finFunTensor id (finEquivBraid m k) (Fin.cast (Nat.add_assoc n m k) y) = i
          then 1 else 0 := by
      intro y
      generalize Fin.cast (Nat.add_assoc n m k) y = y'
      refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y'
      · simp [matNatTensor_apply_castAdd_castAdd, Matrix.one_apply, finFunTensor_apply_castAdd,
          eq_comm]
      · simp only [matNatTensor_apply_castAdd_natAdd, finFunTensor_apply_natAdd]
        have hne : Fin.natAdd n (finEquivBraid m k y₂) ≠ Fin.castAdd (k + m) i₁ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp only [matNatTensor_apply_natAdd_castAdd, finFunTensor_apply_castAdd, id_eq]
        have hne : Fin.castAdd (k + m) y₁ ≠ Fin.natAdd n i₂ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]
      · simp [matNatTensor_apply_natAdd_natAdd, matNatPermMatrix, finFunTensor_apply_natAdd]
    rw [Finset.sum_eq_single (finFunTensor (finEquivBraid m n) id j)]
    · rw [hR (finFunTensor (finEquivBraid m n) id j)]
      simp only [↓reduceIte, mul_one]
      rw [hL, ← hhex j]
      dsimp only [matNatPermMatrix]
      have hiff : (finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) j) =
          Fin.cast (Nat.add_assoc n k m).symm i) ↔
          (Fin.cast (Nat.add_assoc n k m)
            (finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) j)) = i) := by
        constructor <;> intro h
        · rw [h]; apply Fin.ext; simp
        · rw [← h]; apply Fin.ext; simp
      by_cases hc : Fin.cast (Nat.add_assoc n k m)
          (finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) j)) = i
      · simp [hiff.mpr hc]
      · have hne : finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) j) ≠
            Fin.cast (Nat.add_assoc n k m).symm i := fun h => hc (hiff.mp h)
        simp [hne, hc]
    · intro y _ hy
      rw [hR y]; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  dagger A := A.transpose
  dagger_id _ := Matrix.transpose_one
  dagger_comp A B := Matrix.transpose_mul B A
  dagger_dagger A := Matrix.transpose_transpose A
  dagger_tensor A B := by
    ext i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
    simp [Matrix.transpose_apply, matNatTensor_apply_castAdd_castAdd,
      matNatTensor_apply_castAdd_natAdd, matNatTensor_apply_natAdd_castAdd,
      matNatTensor_apply_natAdd_natAdd]
  dagger_braid m n := by
    ext i j
    simp only [Matrix.transpose_apply, matNatPermMatrix]
    have hiff : (finEquivBraid m n i = j) ↔ (finEquivBraid n m j = i) := by
      constructor <;> intro h
      · rw [← h]; exact congrFun (FinSetPROP.braid_symm m n) i
      · rw [← h]; exact congrFun (FinSetPROP.braid_symm n m) j
    by_cases hc : finEquivBraid n m j = i
    · simp [hiff.mpr hc, hc]
    · have hne : finEquivBraid m n i ≠ j := fun h => hc (hiff.mp h)
      simp [hne, hc]

/-- Count the number of elements in the fiber `{(x : Fin k) | f x = i ∧ g x = j}` of a span. -/
def spanFiberCard {m k n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) :
    Matrix (Fin n) (Fin m) ℕ :=
  fun i j => Fintype.card { x : Fin k // f x = i ∧ g x = j }

/-- **Explicit PROP functor `SpanFinSetPROP ⟶ MatNatPROP`** sending a span `(k, g, f)` to its
fiber-cardinality matrix `A i j = |{x : Fin k | f x = i ∧ g x = j}|`. -/
noncomputable def spanToMatNat : PROPFunctor SpanFinSetPROP.toPROP MatNatPROP.toPROP where
  map {m n} c :=
    Quotient.lift (fun x => (spanFiberCard x.left x.right : MatNatPROP.Hom m n)) (by
      intro x y hxy
      obtain ⟨e, hg, hf⟩ := span_exact (Quotient.sound hxy)
      let gx : Fin x.mid → Fin m := x.left
      let fx : Fin x.mid → Fin n := x.right
      let gy : Fin y.mid → Fin m := y.left
      let fy : Fin y.mid → Fin n := y.right
      change spanFiberCard gx fx = spanFiberCard gy fy
      ext i j
      dsimp only [spanFiberCard]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨z, hzf, hzg⟩ => ⟨e z, (hf z).trans hzf, (hg z).trans hzg⟩
          invFun := fun ⟨w, hwf, hwg⟩ =>
            ⟨e.symm w,
              (hf (e.symm w)).symm.trans (by rw [Equiv.apply_symm_apply]; exact hwf),
              (hg (e.symm w)).symm.trans (by rw [Equiv.apply_symm_apply]; exact hwg)⟩
          left_inv := fun ⟨z, _⟩ => Subtype.ext (e.symm_apply_apply z)
          right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }) c
  map_id n := by
    apply Matrix.ext; intro i j
    change Fintype.card { x : Fin n // x = i ∧ x = j } = (1 : Matrix (Fin n) (Fin n) ℕ) i j
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      exact Fintype.card_eq_one_iff.mpr ⟨⟨i, rfl, rfl⟩, fun ⟨x, hx, _⟩ => Subtype.ext hx⟩
    · simp only [hij, ↓reduceIte]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx1, hx2⟩ => hij (hx1.symm.trans hx2)⟩
  map_comp {m n l} c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | @h k₁ g₁ f₁ =>
      induction c₂ using ComposeHom.ind with
      | @h k₂ g₂ f₂ =>
        obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (spanSwap f₁ g₂)
        have hrep' : spanSwap f₁ g₂ = ComposeHom.mk p q := hrep.symm
        have hpb : IsPullback f₁ g₂ p q := isPullback_of_spanSwap_eq_mk f₁ g₂ p q hrep'
        have hcomp : SpanFinSetPROP.comp (ComposeHom.mk g₁ f₁) (ComposeHom.mk g₂ f₂) =
            ComposeHom.mk (FinSetOpPROP.comp g₁ p) (FinSetPROP.comp q f₂) := by
          change spanDistLaw.compHom (ComposeHom.mk g₁ f₁) (ComposeHom.mk g₂ f₂) = _
          rw [DistributiveLaw.compHom_mk]
          change ComposeHom.preCompP g₁ (ComposeHom.postCompQ f₂ (spanSwap f₁ g₂)) = _
          rw [hrep', ComposeHom.postCompQ_mk, ComposeHom.preCompP_mk]
        rw [hcomp]
        let g₁' : Fin k₁ → Fin m := g₁
        let f₁' : Fin k₁ → Fin n := f₁
        let g₂' : Fin k₂ → Fin n := g₂
        let f₂' : Fin k₂ → Fin l := f₂
        let p' : Fin r → Fin k₁ := p
        let q' : Fin r → Fin k₂ := q
        apply Matrix.ext; intro i j
        change Fintype.card { z : Fin r // f₂' (q' z) = i ∧ g₁' (p' z) = j } =
          ∑ t : Fin n, Fintype.card { y : Fin k₂ // f₂' y = i ∧ g₂' y = t } *
            Fintype.card { x : Fin k₁ // f₁' x = t ∧ g₁' x = j }
        have hmul : ∀ t : Fin n,
            Fintype.card { y : Fin k₂ // f₂' y = i ∧ g₂' y = t } *
              Fintype.card { x : Fin k₁ // f₁' x = t ∧ g₁' x = j } =
            Fintype.card ({ y : Fin k₂ // f₂' y = i ∧ g₂' y = t } ×
              { x : Fin k₁ // f₁' x = t ∧ g₁' x = j }) :=
          fun t => (Fintype.card_prod _ _).symm
        simp_rw [hmul, ← Fintype.card_sigma]
        apply Fintype.card_congr
        refine Equiv.ofBijective
          (fun ⟨z, hzf, hzg⟩ => ⟨f₁' (p' z), ⟨⟨q' z, hzf, (hpb.comm z).symm⟩, ⟨p' z, rfl, hzg⟩⟩⟩)
          ⟨?_, ?_⟩
        · rintro ⟨z₁, _, _⟩ ⟨z₂, _, _⟩ h
          have hp : p' z₁ = p' z₂ := congrArg (fun u => u.2.2.1) h
          have hq : q' z₁ = q' z₂ := congrArg (fun u => u.2.1.1) h
          obtain ⟨_, _, huniq⟩ := hpb.unique_lift (p' z₂) (q' z₂) (hpb.comm z₂)
          exact Subtype.ext ((huniq z₁ ⟨hp, hq⟩).trans (huniq z₂ ⟨rfl, rfl⟩).symm)
        · rintro ⟨t, ⟨⟨y, hyf, hyg⟩, ⟨x, hxf, hxg⟩⟩⟩
          obtain ⟨z, ⟨hzp, hzq⟩, _⟩ := hpb.unique_lift x y (hxf.trans hyg.symm)
          have hzp' : p' z = x := hzp
          have hzq' : q' z = y := hzq
          refine ⟨⟨z, by rw [hzq', hyf], by rw [hzp', hxg]⟩, ?_⟩
          have ht : f₁' (p' z) = t := by rw [hzp', hxf]
          subst ht
          dsimp only
          congr 1
          exact Prod.ext (Subtype.ext hzq') (Subtype.ext hzp')
  map_tensor {m₁ n₁ m₂ n₂} c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | @h k₁ g₁ f₁ =>
      induction c₂ using ComposeHom.ind with
      | @h k₂ g₂ f₂ =>
        let g₁' : Fin k₁ → Fin m₁ := g₁
        let f₁' : Fin k₁ → Fin n₁ := f₁
        let g₂' : Fin k₂ → Fin m₂ := g₂
        let f₂' : Fin k₂ → Fin n₂ := f₂
        apply Matrix.ext; intro i j
        change Fintype.card
            { x : Fin (k₁ + k₂) // finFunTensor f₁' f₂' x = i ∧ finFunTensor g₁' g₂' x = j } =
          matNatTensor (spanFiberCard g₁' f₁') (spanFiberCard g₂' f₂') i j
        refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
        refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
        · rw [matNatTensor_apply_castAdd_castAdd]
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨x, hxf, hxg⟩ =>
                have hxlt : x.val < k₁ := by
                  by_contra hge
                  have hx : x = Fin.natAdd k₁ ⟨x.val - k₁, by omega⟩ := by
                    apply Fin.ext; simp; omega
                  rw [hx, finFunTensor_apply_natAdd] at hxf
                  have := congrArg Fin.val hxf; simp at this; omega
                let a : Fin k₁ := ⟨x.val, hxlt⟩
                have hxa : x = Fin.castAdd k₂ a := by apply Fin.ext; simp [a]
                ⟨a,
                  by rw [hxa, finFunTensor_apply_castAdd] at hxf
                     exact Fin.castAdd_injective n₁ n₂ hxf,
                  by rw [hxa, finFunTensor_apply_castAdd] at hxg
                     exact Fin.castAdd_injective m₁ m₂ hxg⟩
              invFun := fun ⟨a, haf, hag⟩ =>
                ⟨Fin.castAdd k₂ a, by simp [finFunTensor_apply_castAdd, haf],
                  by simp [finFunTensor_apply_castAdd, hag]⟩
              left_inv := fun ⟨x, _, _⟩ => by apply Subtype.ext; apply Fin.ext; simp
              right_inv := fun ⟨a, _, _⟩ => by apply Subtype.ext; apply Fin.ext; simp }
        · rw [matNatTensor_apply_castAdd_natAdd]
          exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hxf, hxg⟩ => by
            revert hxf hxg
            refine Fin.addCases (fun a _ hxg => ?_) (fun b hxf _ => ?_) x
            · simp only [finFunTensor_apply_castAdd] at hxg
              have := congrArg Fin.val hxg; simp at this; omega
            · simp only [finFunTensor_apply_natAdd] at hxf
              have := congrArg Fin.val hxf; simp at this; omega⟩
        · rw [matNatTensor_apply_natAdd_castAdd]
          exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hxf, hxg⟩ => by
            revert hxf hxg
            refine Fin.addCases (fun a hxf _ => ?_) (fun b _ hxg => ?_) x
            · simp only [finFunTensor_apply_castAdd] at hxf
              have := congrArg Fin.val hxf; simp at this; omega
            · simp only [finFunTensor_apply_natAdd] at hxg
              have := congrArg Fin.val hxg; simp at this; omega⟩
        · rw [matNatTensor_apply_natAdd_natAdd]
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨x, hxf, hxg⟩ =>
                have hxge : k₁ ≤ x.val := by
                  by_contra hlt
                  have hx : x = Fin.castAdd k₂ ⟨x.val, by omega⟩ := by apply Fin.ext; simp
                  rw [hx, finFunTensor_apply_castAdd] at hxf
                  have := congrArg Fin.val hxf; simp at this; omega
                let b : Fin k₂ := ⟨x.val - k₁, by omega⟩
                have hxb : x = Fin.natAdd k₁ b := by apply Fin.ext; simp [b]; omega
                ⟨b,
                  by rw [hxb, finFunTensor_apply_natAdd] at hxf
                     exact Fin.natAdd_injective n₂ n₁ hxf,
                  by rw [hxb, finFunTensor_apply_natAdd] at hxg
                     exact Fin.natAdd_injective m₂ m₁ hxg⟩
              invFun := fun ⟨b, hbf, hbg⟩ =>
                ⟨Fin.natAdd k₁ b, by simp [finFunTensor_apply_natAdd, hbf],
                  by simp [finFunTensor_apply_natAdd, hbg]⟩
              left_inv := fun ⟨x, hxf, _⟩ => by
                have hxge : k₁ ≤ x.val := by
                  by_contra hlt
                  have hx : x = Fin.castAdd k₂ ⟨x.val, by omega⟩ := by apply Fin.ext; simp
                  rw [hx, finFunTensor_apply_castAdd] at hxf
                  have := congrArg Fin.val hxf; simp at this; omega
                apply Subtype.ext; apply Fin.ext; simp; omega
              right_inv := fun ⟨b, _, _⟩ => by apply Subtype.ext; apply Fin.ext; simp }
  map_braid m n := by
    apply Matrix.ext; intro i j
    change Fintype.card { x : Fin (n + m) // x = i ∧ finEquivBraid n m x = j } =
      matNatPermMatrix (finEquivBraid m n) i j
    dsimp only [matNatPermMatrix]
    by_cases hij : finEquivBraid m n j = i
    · simp only [hij, ↓reduceIte]
      exact Fintype.card_eq_one_iff.mpr
        ⟨⟨i, rfl, by rw [← hij]; exact congrFun (FinSetPROP.braid_symm m n) j⟩,
          fun ⟨x, hx, _⟩ => Subtype.ext hx⟩
    · simp only [hij, ↓reduceIte]
      exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨x, hx1, hx2⟩ => by
        subst hx1
        exact hij (by rw [← hx2]; exact congrFun (FinSetPROP.braid_symm n m) x)⟩

/-- Inverse map `MatNatPROP.Hom m n → SpanFinSetPROP.Hom m n` constructing the finite span whose
fiber over `(i, j)` has cardinality `A i j`. -/
noncomputable def matNatToSpanMap {m n : ℕ} (A : MatNatPROP.Hom m n) :
    SpanFinSetPROP.Hom m n :=
  let A' : Matrix (Fin n) (Fin m) ℕ := A
  let S := Σ p : Fin n × Fin m, Fin (A' p.1 p.2)
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
    (fun z => (e.symm z).1.2)
    (fun z => (e.symm z).1.1)

/-- Round-trip `spanToMatNat (matNatToSpanMap A) = A`. -/
theorem spanToMatNat_matNatToSpanMap {m n : ℕ} (A : MatNatPROP.Hom m n) :
    spanToMatNat.map (matNatToSpanMap A) = A := by
  let A' : Matrix (Fin n) (Fin m) ℕ := A
  apply Matrix.ext; intro i j
  let S := Σ p : Fin n × Fin m, Fin (A' p.1 p.2)
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  change Fintype.card { z : Fin (Fintype.card S) // (e.symm z).1.1 = i ∧ (e.symm z).1.2 = j } =
    A' i j
  rw [← Fintype.card_fin (A' i j)]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨z, hzi, hzj⟩ =>
        have hp : (e.symm z).1 = (i, j) := Prod.ext hzi hzj
        Fin.cast (by rw [hp]) (e.symm z).2
      invFun := fun t => ⟨e ⟨(i, j), t⟩, by simp, by simp⟩
      left_inv := fun ⟨z, hzi, hzj⟩ => by
        apply Subtype.ext
        apply e.symm.injective
        dsimp only
        rw [Equiv.symm_apply_apply]
        have hp : (e.symm z).1 = (i, j) := Prod.ext hzi hzj
        have hq : A' i j = A' (e.symm z).1.1 (e.symm z).1.2 := by rw [hzi, hzj]
        exact Sigma.ext hp.symm ((Fin.heq_ext_iff hq).mpr rfl)
      right_inv := fun t => by
        apply Fin.ext
        dsimp only
        simp only [Fin.val_cast]
        exact congrArg (fun u : S => u.2.val) (e.symm_apply_apply ⟨(i, j), t⟩) }

/-- Round-trip `matNatToSpanMap (spanToMatNat c) = c`. -/
theorem matNatToSpanMap_spanToMatNat {m n : ℕ} (c : SpanFinSetPROP.Hom m n) :
    matNatToSpanMap (spanToMatNat.map c) = c := by
  induction c using ComposeHom.ind with
  | @h k g f =>
    let g' : Fin k → Fin m := g
    let f' : Fin k → Fin n := f
    let A : Matrix (Fin n) (Fin m) ℕ := spanFiberCard g' f'
    have hA : spanToMatNat.map (ComposeHom.mk g f) = A := rfl
    rw [hA]
    let S := Σ p : Fin n × Fin m, Fin (A p.1 p.2)
    let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let eFib : Fin k ≃ S :=
      (Equiv.ofBijective
        (fun x => (⟨(f' x, g' x), ⟨x, rfl, rfl⟩⟩ :
          Σ p : Fin n × Fin m, { x : Fin k // f' x = p.1 ∧ g' x = p.2 }))
        ⟨fun x₁ x₂ h => congrArg (fun u => u.2.1) h,
         fun ⟨p, ⟨x, hxf, hxg⟩⟩ => by
           rcases p with ⟨i, j⟩
           dsimp only at hxf hxg
           exact ⟨x, by subst hxf; subst hxg; rfl⟩⟩).trans
        (Equiv.sigmaCongrRight (fun p => Fintype.equivFin { x : Fin k // f' x = p.1 ∧ g' x = p.2 }))
    let e : Fin (Fintype.card S) ≃ Fin k := eS.symm.trans eFib.symm
    change ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (fun z => (eS.symm z).1.2) (fun z => (eS.symm z).1.1) =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP) g' f'
    refine span_sound e ?_ ?_
    · intro x
      dsimp only [e, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [Equiv.symm_apply_apply]
      rfl
    · intro x
      dsimp only [e, Equiv.symm_trans_apply, Equiv.symm_symm]
      rw [Equiv.symm_apply_apply]
      rfl

theorem spanToMatNat_injective {m n : ℕ} {c₁ c₂ : SpanFinSetPROP.Hom m n}
    (h : spanToMatNat.map c₁ = spanToMatNat.map c₂) : c₁ = c₂ := by
  rw [← matNatToSpanMap_spanToMatNat c₁, ← matNatToSpanMap_spanToMatNat c₂, h]

/-- **Inverse PROP functor `MatNatPROP ⟶ SpanFinSetPROP`** completing the explicit PROP
isomorphism `SpanFinSetPROP ≅ MatNatPROP`. -/
noncomputable def matNatToSpan : PROPFunctor MatNatPROP.toPROP SpanFinSetPROP.toPROP where
  map A := matNatToSpanMap A
  map_id n := spanToMatNat_injective (by
    rw [spanToMatNat_matNatToSpanMap, spanToMatNat.map_id])
  map_comp A B := spanToMatNat_injective (by
    rw [spanToMatNat_matNatToSpanMap, spanToMatNat.map_comp,
      spanToMatNat_matNatToSpanMap, spanToMatNat_matNatToSpanMap])
  map_tensor A B := spanToMatNat_injective (by
    rw [spanToMatNat_matNatToSpanMap, spanToMatNat.map_tensor,
      spanToMatNat_matNatToSpanMap, spanToMatNat_matNatToSpanMap])
  map_braid m n := spanToMatNat_injective (by
    rw [spanToMatNat_matNatToSpanMap, spanToMatNat.map_braid])

theorem spanToMatNat_comp_matNatToSpan :
    spanToMatNat.comp matNatToSpan = PROPFunctor.id SpanFinSetPROP.toPROP := by
  ext m n c
  exact matNatToSpanMap_spanToMatNat c

theorem matNatToSpan_comp_spanToMatNat :
    matNatToSpan.comp spanToMatNat = PROPFunctor.id MatNatPROP.toPROP := by
  ext m n A
  exact spanToMatNat_matNatToSpanMap A

/-! ### Commutative Bialgebra Coherence (`SpanFinSetPROP.elim` and `elim_unique`) -/

namespace SpanFinSetPROP

/-- Canonical inclusion `FinSetOpPROP ⟶ SpanFinSetPROP`. -/
noncomputable def inl : PROPFunctor FinSetOpPROP SpanFinSetPROP.toPROP :=
  ComposePROP.inl spanDistLaw

/-- Canonical inclusion `FinSetPROP ⟶ SpanFinSetPROP`. -/
noncomputable def inr : PROPFunctor FinSetPROP SpanFinSetPROP.toPROP :=
  ComposePROP.inr spanDistLaw

/-- Canonical binary merge `2 ⟶ 1` in `SpanFinSetPROP`. -/
def merge2 : SpanFinSetPROP.Hom 2 1 := ComposeHom.inr FinSetPROP.merge2

/-- Canonical unit `0 ⟶ 1` in `SpanFinSetPROP`. -/
def unit0 : SpanFinSetPROP.Hom 0 1 := ComposeHom.inr FinSetPROP.unit0

/-- Canonical binary split `1 ⟶ 2` in `SpanFinSetPROP`. -/
def split2 : SpanFinSetPROP.Hom 1 2 := ComposeHom.inl FinSetOpPROP.split2

/-- Canonical counit `1 ⟶ 0` in `SpanFinSetPROP`. -/
def counit0 : SpanFinSetPROP.Hom 1 0 := ComposeHom.inl FinSetOpPROP.counit0

/-- Pullback of `(merge2, split2)`: the bialgebra square. -/
theorem swap_merge2_split2 :
    spanSwap FinSetPROP.merge2 FinSetOpPROP.split2 =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (FinSetOpPROP.comp (FinSetOpPROP.tensor FinSetOpPROP.split2 FinSetOpPROP.split2 :
            FinSetOpPROP.Hom 2 4)
          (FinSetOpPROP.tensor (FinSetOpPROP.id 1)
            (FinSetOpPROP.tensor (FinSetOpPROP.braid 1 1) (FinSetOpPROP.id 1) :
              FinSetOpPROP.Hom 3 3) : FinSetOpPROP.Hom 4 4))
        (FinSetPROP.tensor FinSetPROP.merge2 FinSetPROP.merge2 : FinSetPROP.Hom 4 2) := by
  symm
  apply mk_eq_spanSwap_of_isPullback
  refine ⟨fun _ => rfl, ?_⟩
  intro x y _
  fin_cases x <;> fin_cases y
  · refine ⟨0, ⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ => by
      fin_cases z <;> revert hz1 hz2 <;> decide⟩
  · refine ⟨2, ⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ => by
      fin_cases z <;> revert hz1 hz2 <;> decide⟩
  · refine ⟨1, ⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ => by
      fin_cases z <;> revert hz1 hz2 <;> decide⟩
  · refine ⟨3, ⟨by decide, by decide⟩, fun z ⟨hz1, hz2⟩ => by
      fin_cases z <;> revert hz1 hz2 <;> decide⟩

/-- Pullback of `(merge2, counit0)` is empty (`ε ⊗ ε`). -/
theorem swap_merge2_counit0 :
    spanSwap FinSetPROP.merge2 FinSetOpPROP.counit0 =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (FinSetOpPROP.tensor FinSetOpPROP.counit0 FinSetOpPROP.counit0)
        (FinSetPROP.id 0) := by
  symm
  apply mk_eq_spanSwap_of_isPullback
  exact ⟨fun z => z.elim0, fun _ y _ => y.elim0⟩

/-- Pullback of `(unit0, split2)` is empty (`η ⊗ η`). -/
theorem swap_unit0_split2 :
    spanSwap FinSetPROP.unit0 FinSetOpPROP.split2 =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (FinSetOpPROP.id 0)
        (FinSetPROP.tensor FinSetPROP.unit0 FinSetPROP.unit0) := by
  symm
  apply mk_eq_spanSwap_of_isPullback
  exact ⟨fun z => z.elim0, fun x _ _ => x.elim0⟩

/-- Pullback of `(unit0, counit0)` is `id 0`. -/
theorem swap_unit0_counit0 :
    spanSwap FinSetPROP.unit0 FinSetOpPROP.counit0 =
      ComposeHom.mk (P := FinSetOpPROP) (Q := FinSetPROP)
        (FinSetOpPROP.id 0) (FinSetPROP.id 0) := by
  symm
  apply mk_eq_spanSwap_of_isPullback
  exact ⟨fun z => z.elim0, fun x _ _ => x.elim0⟩

/-- Helper: any `f : FinSetOpPROP.Hom (1 + a) n` (`Fin n → Fin (1 + a)`) factors up to a right
permutation as `(fun _ : Fin c => 0) ⊗ fPos` where `c` is the fiber size of `0`. -/
private theorem factor_finSetOp_one_add {a n : ℕ} (f : FinSetOpPROP.Hom (1 + a) n) :
    ∃ (c d : ℕ) (fPos : FinSetOpPROP.Hom a d) (e : Fin (c + d) ≃ Fin n),
      f = FinSetOpPROP.comp
        (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) fPos)
        ((PermPROP.elim FinSetOpPROP).map e) := by
  let f' : Fin n → Fin (1 + a) := f
  let S0 := { j : Fin n // f' j = 0 }
  let S1 := { j : Fin n // f' j ≠ 0 }
  let c := Fintype.card S0
  let d := Fintype.card S1
  let e0 : Fin c ≃ S0 := (Fintype.equivFin S0).symm
  let e1 : Fin d ≃ S1 := (Fintype.equivFin S1).symm
  let eSum : Fin (c + d) ≃ S0 ⊕ S1 :=
    (finSumFinEquiv.symm).trans (Equiv.sumCongr e0 e1)
  let eSplit : S0 ⊕ S1 ≃ Fin n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun j => if h : f' j = 0 then Sum.inl ⟨j, h⟩ else Sum.inr ⟨j, h⟩
      left_inv := fun s => by cases s with
        | inl a => simp [a.2]
        | inr b => simp [b.2]
      right_inv := fun j => by by_cases h : f' j = 0 <;> simp [h] }
  let e : Fin (c + d) ≃ Fin n := eSum.trans eSplit
  let fPos : Fin d → Fin a := fun i =>
    let y := f' (e1 i).1
    have hy : y ≠ 0 := (e1 i).2
    ⟨y.val - 1, by have := y.isLt; have : y.val ≠ 0 := fun hv => hy (Fin.ext hv); omega⟩
  refine ⟨c, d, fPos, e, ?_⟩
  change f = FinSetOpPROP.comp
    (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) fPos)
    (PermPROP.elimMap FinSetOpPROP e)
  rw [permPROP_elim_finSetOpPROP_map]
  funext j
  change f' j = finFunTensor (fun _ : Fin c => (0 : Fin 1)) fPos (e.symm j)
  by_cases hj : f' j = 0
  · have hes : e.symm j = Fin.castAdd d (e0.symm ⟨j, hj⟩) := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [e, eSum, eSplit, Equiv.trans_apply]
      simp [finSumFinEquiv_symm_apply_castAdd]
    rw [hes, finFunTensor_apply_castAdd, hj]
    rfl
  · have hes : e.symm j = Fin.natAdd c (e1.symm ⟨j, hj⟩) := by
      apply e.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [e, eSum, eSplit, Equiv.trans_apply]
      simp [finSumFinEquiv_symm_apply_natAdd]
    rw [hes, finFunTensor_apply_natAdd]
    apply Fin.ext
    simp only [Fin.val_natAdd, fPos, Equiv.apply_symm_apply]
    have hne : (f' j).val ≠ 0 := fun hv => hj (Fin.ext hv)
    omega

/-- Compatibility of `merge2` with `n`-ary split `fun _ : Fin c => (0 : Fin 1)`. -/
private theorem compatible_merge2_constZero {P : PROP.{u}} (B : CommBialgInPROP P) (c : ℕ) :
    spanDistLaw.Compatible
      (FinSetOpPROP.elim B.toCommComonInPROP) (FinSetPROP.elim B.toCommMonInPROP)
      FinSetPROP.merge2 (fun _ : Fin c => (0 : Fin 1)) := by
  set FC := FinSetOpPROP.elim B.toCommComonInPROP
  set FM := FinSetPROP.elim B.toCommMonInPROP
  have hbialg : spanDistLaw.Compatible FC FM FinSetPROP.merge2 FinSetOpPROP.split2 := by
    unfold DistributiveLaw.Compatible
    change P.comp (FM.map FinSetPROP.merge2) (FC.map FinSetOpPROP.split2) =
      ComposeHom.evalPair FC FM (spanSwap FinSetPROP.merge2 FinSetOpPROP.split2)
    rw [swap_merge2_split2, ComposeHom.evalPair_mk, FC.map_comp, FC.map_tensor, FC.map_tensor,
      FC.map_tensor, FC.map_id, FC.map_braid, FM.map_tensor,
      FinSetPROP.elim_map_merge2, FinSetOpPROP.elim_map_split2, P.assoc]
    exact B.bialg
  induction c with
  | zero =>
    have h0 : (fun _ : Fin 0 => (0 : Fin 1)) = FinSetOpPROP.counit0 := funext fun x => x.elim0
    rw [h0]
    unfold DistributiveLaw.Compatible
    change P.comp (FM.map FinSetPROP.merge2) (FC.map FinSetOpPROP.counit0) =
      ComposeHom.evalPair FC FM (spanSwap FinSetPROP.merge2 FinSetOpPROP.counit0)
    rw [swap_merge2_counit0, ComposeHom.evalPair_mk, FC.map_tensor, FM.map_id, P.comp_id,
      FinSetPROP.elim_map_merge2, FinSetOpPROP.elim_map_counit0]
    exact B.mul_counit
  | succ c ih =>
    have hfac : (fun _ : Fin (c + 1) => (0 : Fin 1)) =
        FinSetOpPROP.comp FinSetOpPROP.split2
          (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)) := by
      funext x; exact (Fin.eq_zero _).symm
    rw [hfac]
    have hcomp_mid : spanDistLaw.Compatible FC FM
        (FinSetPROP.tensor FinSetPROP.merge2 FinSetPROP.merge2 : FinSetPROP.Hom 4 2)
        (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)) :=
      spanDistLaw.compatible_tensor FC FM FinSetPROP.merge2 FinSetPROP.merge2
        (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)
        ih (spanDistLaw.compatible_id_right FC FM FinSetPROP.merge2)
    exact CospanFinSetPROP.compatible_comp_right_rep spanDistLaw FC FM
      FinSetPROP.merge2 FinSetOpPROP.split2 _ _ _ swap_merge2_split2 hbialg hcomp_mid

/-- Compatibility of `unit0` with `n`-ary split `fun _ : Fin c => (0 : Fin 1)`. -/
private theorem compatible_unit0_constZero {P : PROP.{u}} (B : CommBialgInPROP P) (c : ℕ) :
    spanDistLaw.Compatible
      (FinSetOpPROP.elim B.toCommComonInPROP) (FinSetPROP.elim B.toCommMonInPROP)
      FinSetPROP.unit0 (fun _ : Fin c => (0 : Fin 1)) := by
  set FC := FinSetOpPROP.elim B.toCommComonInPROP
  set FM := FinSetPROP.elim B.toCommMonInPROP
  have huc : spanDistLaw.Compatible FC FM FinSetPROP.unit0 FinSetOpPROP.split2 := by
    unfold DistributiveLaw.Compatible
    change P.comp (FM.map FinSetPROP.unit0) (FC.map FinSetOpPROP.split2) =
      ComposeHom.evalPair FC FM (spanSwap FinSetPROP.unit0 FinSetOpPROP.split2)
    rw [swap_unit0_split2, ComposeHom.evalPair_mk, FC.map_id, FM.map_tensor, P.id_comp,
      FinSetPROP.elim_map_unit0, FinSetOpPROP.elim_map_split2]
    exact B.unit_comul
  induction c with
  | zero =>
    have h0 : (fun _ : Fin 0 => (0 : Fin 1)) = FinSetOpPROP.counit0 := funext fun x => x.elim0
    rw [h0]
    unfold DistributiveLaw.Compatible
    change P.comp (FM.map FinSetPROP.unit0) (FC.map FinSetOpPROP.counit0) =
      ComposeHom.evalPair FC FM (spanSwap FinSetPROP.unit0 FinSetOpPROP.counit0)
    rw [swap_unit0_counit0, ComposeHom.evalPair_mk, FC.map_id, FM.map_id, P.id_comp,
      FinSetPROP.elim_map_unit0, FinSetOpPROP.elim_map_counit0]
    exact B.unit_counit
  | succ c ih =>
    have hfac : (fun _ : Fin (c + 1) => (0 : Fin 1)) =
        FinSetOpPROP.comp FinSetOpPROP.split2
          (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)) := by
      funext x; exact (Fin.eq_zero _).symm
    rw [hfac]
    have hcomp_mid : spanDistLaw.Compatible FC FM
        (FinSetPROP.tensor FinSetPROP.unit0 FinSetPROP.unit0)
        (FinSetOpPROP.tensor (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)) :=
      spanDistLaw.compatible_tensor FC FM FinSetPROP.unit0 FinSetPROP.unit0
        (fun _ : Fin c => (0 : Fin 1)) (FinSetOpPROP.id 1)
        ih (spanDistLaw.compatible_id_right FC FM FinSetPROP.unit0)
    exact CospanFinSetPROP.compatible_comp_right_rep spanDistLaw FC FM
      FinSetPROP.unit0 FinSetOpPROP.split2 _ _ _ swap_unit0_split2 huc hcomp_mid

/-- Full distributive law compatibility for any `CommBialgInPROP P`. -/
theorem compatible_of_commBialg {P : PROP.{u}} (B : CommBialgInPROP P)
    {m k n : ℕ} (g : FinSetPROP.Hom m k) (f : FinSetOpPROP.Hom k n) :
    spanDistLaw.Compatible
      (FinSetOpPROP.elim B.toCommComonInPROP) (FinSetPROP.elim B.toCommMonInPROP) g f := by
  set FC := FinSetOpPROP.elim B.toCommComonInPROP
  set FM := FinSetPROP.elim B.toCommMonInPROP
  revert n f
  refine FinSetPROP.induction_layer
    (fun {a b} g' => ∀ {n} (f' : FinSetOpPROP.Hom b n), spanDistLaw.Compatible FC FM g' f')
    (fun e n f' => by
      have h : (e : Fin _ → Fin _) =
          FinSetPROP.comp ((PermPROP.elim FinSetPROP).map e) (FinSetPROP.id _) := by
        rw [FinSetPROP.comp_id]
        exact (permPROP_elim_finSetPROP_map e).symm
      rw [h]
      exact spanDistLaw.compatible_perm_left FC FM e _ f'
        (spanDistLaw.compatible_id_left FC FM f'))
    (fun ih₁ ih₂ n f' => spanDistLaw.compatible_comp_left FC FM _ _ f' ih₁ (ih₂ f'))
    (fun a n f' => by
      obtain ⟨c, d, fPos, e, rfl⟩ := factor_finSetOp_one_add f'
      exact spanDistLaw.compatible_perm_right FC FM _ _ e
        (spanDistLaw.compatible_tensor FC FM _ _ _ _
          (compatible_merge2_constZero B c) (spanDistLaw.compatible_id_left FC FM fPos)))
    (fun a n f' => by
      obtain ⟨c, d, fPos, e, rfl⟩ := factor_finSetOp_one_add f'
      exact spanDistLaw.compatible_perm_right FC FM _ _ e
        (spanDistLaw.compatible_tensor FC FM _ _ _ _
          (compatible_unit0_constZero B c) (spanDistLaw.compatible_id_left FC FM fPos)))
    g

/-- **Commutative Bialgebra Coherence (Existence)**: for any commutative bialgebra `B` in a
PROP `P`, there is a canonical `PROPFunctor SpanFinSetPROP.toPROP P` sending the four generators
to `B.μ`, `B.η`, `B.δ`, `B.ε`. -/
noncomputable def elim {P : PROP.{u}} (B : CommBialgInPROP P) :
    PROPFunctor SpanFinSetPROP.toPROP P :=
  ComposePROP.lift spanDistLaw
    (FinSetOpPROP.elim B.toCommComonInPROP)
    (FinSetPROP.elim B.toCommMonInPROP)
    (fun g f => compatible_of_commBialg B g f)

@[simp]
theorem elim_map_merge2 {P : PROP.{u}} (B : CommBialgInPROP P) :
    (elim B).map merge2 = B.μ := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetPROP.merge2) = B.μ
  rw [ComposeHom.evalPair_inr, FinSetPROP.elim_map_merge2]

@[simp]
theorem elim_map_unit0 {P : PROP.{u}} (B : CommBialgInPROP P) :
    (elim B).map unit0 = B.η := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetPROP.unit0) = B.η
  rw [ComposeHom.evalPair_inr, FinSetPROP.elim_map_unit0]

@[simp]
theorem elim_map_split2 {P : PROP.{u}} (B : CommBialgInPROP P) :
    (elim B).map split2 = B.δ := by
  change ComposeHom.evalPair _ _ (ComposeHom.inl FinSetOpPROP.split2) = B.δ
  rw [ComposeHom.evalPair_inl, FinSetOpPROP.elim_map_split2]

@[simp]
theorem elim_map_counit0 {P : PROP.{u}} (B : CommBialgInPROP P) :
    (elim B).map counit0 = B.ε := by
  change ComposeHom.evalPair _ _ (ComposeHom.inl FinSetOpPROP.counit0) = B.ε
  rw [ComposeHom.evalPair_inl, FinSetOpPROP.elim_map_counit0]

/-- **Commutative Bialgebra Coherence (Uniqueness)**: `SpanFinSetPROP.elim B` is the unique
`PROPFunctor SpanFinSetPROP.toPROP P` sending `merge2 ↦ B.μ`, `unit0 ↦ B.η`, `split2 ↦ B.δ`,
`counit0 ↦ B.ε`. -/
theorem elim_unique {P : PROP.{u}} (B : CommBialgInPROP P)
    (H : PROPFunctor SpanFinSetPROP.toPROP P)
    (hμ : H.map merge2 = B.μ) (hη : H.map unit0 = B.η)
    (hδ : H.map split2 = B.δ) (hε : H.map counit0 = B.ε) :
    H = elim B := by
  apply ComposePROP.lift_unique
  · exact FinSetOpPROP.elim_unique B.toCommComonInPROP (inl.comp H) hδ hε
  · exact FinSetPROP.elim_unique B.toCommMonInPROP (inr.comp H) hμ hη

end SpanFinSetPROP

/-! ### Scalable Thick-Wire `ℕ`-Matrix Arrows (`Scalable.matArrow`) -/

namespace Scalable

open CategoryTheory MonoidalCategory BraidedCategory

/-- Canonical `PROPFunctor MatNatPROP.toPROP P` induced by any commutative bialgebra
`B : CommBialgInPROP P`, factoring through `matNatToSpan` and `SpanFinSetPROP.elim B`. -/
noncomputable def matElim {P : PROP.{u}} (B : CommBialgInPROP P) :
    PROPFunctor MatNatPROP.toPROP P :=
  matNatToSpan.comp (SpanFinSetPROP.elim B)

/-- Thick-wire matrix arrow associated to an `n × m` natural-number matrix `A`. -/
noncomputable def matArrow {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) :
    (⟨[m]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  homCast (sum_singleton' m).symm (sum_singleton' n).symm ((matElim B).map A)

@[simp]
theorem matArrow_id {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    matArrow B (1 : Matrix (Fin n) (Fin n) ℕ) = 𝟙 (⟨[n]⟩ : ScalableObj P) := by
  unfold matArrow
  change homCast (sum_singleton' n).symm (sum_singleton' n).symm
      ((matElim B).map (MatNatPROP.id n)) = P.id ([n] : List ℕ).sum
  rw [(matElim B).map_id, PermPROP.homCast_id]

/-- Composition of thick-wire matrix arrows is matrix multiplication. -/
@[simp]
theorem matArrow_comp {P : PROP.{u}} (B : CommBialgInPROP P) {m n k : ℕ}
    (A : Matrix (Fin n) (Fin m) ℕ) (C : Matrix (Fin k) (Fin n) ℕ) :
    matArrow B A ≫ matArrow B C = matArrow B (C * A) := by
  change P.comp
      (homCast (sum_singleton' m).symm (sum_singleton' n).symm ((matElim B).map A))
      (homCast (sum_singleton' n).symm (sum_singleton' k).symm ((matElim B).map C)) =
    homCast (sum_singleton' m).symm (sum_singleton' k).symm
      ((matElim B).map (MatNatPROP.comp A C))
  rw [PermPROP.homCast_comp]
  exact congrArg (homCast (sum_singleton' m).symm (sum_singleton' k).symm)
    ((matElim B).map_comp A C).symm

/-- Block-diagonal matrix arrow decomposes via divider and gatherer. -/
theorem matArrow_block {P : PROP.{u}} (B : CommBialgInPROP P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matArrow B (matNatTensor A C) =
      (divide P m₁ m₂).hom ≫ (matArrow B A ⊗ₘ matArrow B C) ≫ (gather P n₁ n₂).hom := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_gather, toObjHom_tensorHom]
  unfold matArrow
  rw [toObjHom_homCast, toObjHom_homCast, toObjHom_homCast, eqToHom_tensorHom_both]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have hten : (((matElim B).map A : (⟨m₁⟩ : P.Obj) ⟶ ⟨n₁⟩) ⊗ₘ
      ((matElim B).map C : (⟨m₂⟩ : P.Obj) ⟶ ⟨n₂⟩)) =
      eqToHom (PROP.obj_ext P rfl : ((⟨m₁⟩ : P.Obj) ⊗ ⟨m₂⟩) = ⟨m₁ + m₂⟩) ≫
        ((matElim B).map (matNatTensor A C) : (⟨m₁ + m₂⟩ : P.Obj) ⟶ ⟨n₁ + n₂⟩) ≫
        eqToHom (PROP.obj_ext P rfl : (⟨n₁ + n₂⟩ : P.Obj) = ⟨n₁⟩ ⊗ ⟨n₂⟩) := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact ((matElim B).map_tensor A C).symm
  have hten' := congrArg (fun k =>
    eqToHom (PROP.obj_ext P (sum_singleton' (m₁ + m₂)) :
      (⟨([m₁ + m₂] : List ℕ).sum⟩ : P.Obj) = (⟨m₁⟩ : P.Obj) ⊗ ⟨m₂⟩) ≫
    k ≫
    eqToHom (PROP.obj_ext P (sum_singleton' (n₁ + n₂)).symm :
      ((⟨n₁⟩ : P.Obj) ⊗ ⟨n₂⟩) = ⟨([n₁ + n₂] : List ℕ).sum⟩)) hten.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using hten'

/-- Equality between `matNatTensor A C` and Mathlib's reindexed `Matrix.fromBlocks A 0 0 C`. -/
theorem matNatTensor_eq_fromBlocks {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matNatTensor A C =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C) := by
  ext i j
  refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
  refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j <;>
  simp [matNatTensor, Matrix.reindex_apply, Matrix.submatrix_apply]

/-- Block-diagonal matrix arrow expressed with `Matrix.fromBlocks A 0 0 C`. -/
theorem matArrow_fromBlocks_diag {P : PROP.{u}} (B : CommBialgInPROP P) {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) ℕ) (C : Matrix (Fin n₂) (Fin m₂) ℕ) :
    matArrow B (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 C)) =
      (divide P m₁ m₂).hom ≫ (matArrow B A ⊗ₘ matArrow B C) ≫ (gather P n₁ n₂).hom := by
  rw [← matNatTensor_eq_fromBlocks]
  exact matArrow_block B A C

/-- Block swap permutation matrix arrow equals divider, braiding, and gatherer. -/
theorem matArrow_braid {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    matArrow B (matNatPermMatrix (finEquivBraid m n)) =
      (divide P m n).hom ≫ (β_ (⟨[m]⟩ : ScalableObj P) ⟨[n]⟩).hom ≫ (gather P n m).hom := by
  rw [divide_symm]
  unfold matArrow
  change homCast (sum_singleton' (m + n)).symm (sum_singleton' (n + m)).symm
      ((matElim B).map (MatNatPROP.braid m n)) = _
  rw [(matElim B).map_braid]

end Scalable

end CoherenceTheorems
