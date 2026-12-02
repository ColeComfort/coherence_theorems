/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.FinSetPROP
public import CoherenceTheorems.Coherence.ComposingPROPs

/-!
# `CospanFinSetPROP` and the Spider Theorem (Special Commutative Frobenius Algebras)

This file formalizes the dagger PROP `CospanFinSetPROP` of isomorphism classes of finite cospans
`Fin m → Fin k ← Fin n`, constructed via Lack's *Composing PROPs* (`ComposePROP FinSetPROP
FinSetOpPROP cospanDistLaw`), and proves the **Spider Theorem**:

* `SpecialCommFrobInPROP P`: a special commutative Frobenius algebra in a PROP `P`.
* `SpecialCommDaggerFrobInPROP D`: a special commutative dagger Frobenius algebra in a dagger
  PROP `D`.
* `CospanFinSetPROP : DaggerPROP.{0}`: finite cospans composed by finite pushout (preserving
  disconnected internal vertices / "bones") with leg-swapping dagger.
* `CospanFinSetPROP.elim` and `CospanFinSetPROP.elim_unique`: universal property (initiality) of
  `CospanFinSetPROP` for special commutative Frobenius algebras in any PROP `P`.
* `CospanFinSetPROP.elimDagger` and `CospanFinSetPROP.elimDagger_unique`: dagger PROP functor
  version for `SpecialCommDaggerFrobInPROP D`.
* Concrete **spider fusion** (`spider_fusion`) and disconnected **bone** preservation.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Special Commutative Frobenius Algebras in a PROP -/

/-- A special commutative Frobenius algebra in an arbitrary PROP `P`. -/
structure SpecialCommFrobInPROP (P : PROP.{u}) extends CommMonInPROP P, CommComonInPROP P where
  /-- Left Frobenius law: `(δ ⊗ id 1) ≫ (id 1 ⊗ μ) = μ ≫ δ`. -/
  frob_left : P.comp (P.tensor δ (P.id 1) : P.Hom 2 3) (P.tensor (P.id 1) μ : P.Hom 3 2) =
    P.comp μ δ
  /-- Specialness: `δ ≫ μ = id 1`. -/
  special : P.comp δ μ = P.id 1

namespace SpecialCommFrobInPROP

/-- `n`-ary comultiplication `1 ⟶ n` obtained by viewing `C` in `P.op`. -/
def splitN {P : PROP.{u}} (C : CommComonInPROP P) (n : ℕ) : P.Hom 1 n :=
  FinSetPROP.mergeN C.toOp n

@[simp]
theorem splitN_zero {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 0 = C.ε := rfl

theorem splitN_one {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 1 = P.id 1 :=
  FinSetPROP.mergeN_one C.toOp

theorem splitN_two {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 2 = C.δ :=
  FinSetPROP.mergeN_two C.toOp

/-- Derived right Frobenius law: `(id 1 ⊗ δ) ≫ (μ ⊗ id 1) = μ ≫ δ`. -/
theorem frob_right {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2) =
      P.comp F.μ F.δ := by
  have hbr : P.comp (P.braid 1 2) (P.braid 1 2) =
      P.comp (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3)
        (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3) := by
    rw [← permElimMap_braid P 1 2, ← permElimMap_braid P 1 1, ← permElimMap_refl P 1,
      ← permElimMap_tensor, ← permElimMap_tensor, ← permElimMap_trans, ← permElimMap_trans]
    congr 1
    apply Equiv.ext
    intro x
    fin_cases x <;> decide
  have h1 : P.comp (P.braid 1 1) (P.comp (P.comp F.μ F.δ) (P.braid 1 1)) = P.comp F.μ F.δ := by
    rw [← P.assoc, ← P.assoc, F.mul_comm, P.assoc, F.comul_comm]
  rw [← h1, ← F.frob_left]
  calc
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2)
      = P.comp (P.tensor (P.id 1) (P.comp F.δ (P.braid 1 1)) : P.Hom 2 3)
          (P.tensor (P.comp (P.braid 1 1) F.μ) (P.id 1) : P.Hom 3 2) := by
        rw [F.comul_comm, F.mul_comm]
    _ = P.comp (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
            (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3))
          (P.comp (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3)
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        rw [P.tensor_comp, P.tensor_comp, P.id_comp]
    _ = P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
          (P.comp (P.comp (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3)
              (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3))
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        simp only [P.assoc]
    _ = P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
          (P.comp (P.comp (P.braid 1 2) (P.braid 1 2))
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        rw [← hbr]
    _ = P.comp (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.braid 1 2))
          (P.comp (P.braid 1 2) (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        simp only [P.assoc]
    _ = P.comp (P.comp (P.braid 1 1) (P.tensor F.δ (P.id 1) : P.Hom 2 3))
          (P.comp (P.tensor (P.id 1) F.μ : P.Hom 3 2) (P.braid 1 1)) := by
        rw [P.braid_natural (P.id 1) F.δ, ← P.braid_natural (P.id 1) F.μ]
    _ = P.comp (P.braid 1 1)
          (P.comp (P.comp (P.tensor F.δ (P.id 1) : P.Hom 2 3)
            (P.tensor (P.id 1) F.μ : P.Hom 3 2)) (P.braid 1 1)) := by
        simp only [P.assoc]

/-- The `(m, n)` spider `m ⟶ n`: merge `m` inputs into one wire, then split into `n` outputs. -/
def spider {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (m n : ℕ) : P.Hom m n :=
  P.comp (FinSetPROP.mergeN F.toCommMonInPROP m) (splitN F.toCommComonInPROP n)

/-- The closed disconnected "bone" scalar `0 ⟶ 0`: `η ≫ ε`. -/
def bone {P : PROP.{u}} (F : SpecialCommFrobInPROP P) : P.Hom 0 0 :=
  P.comp F.η F.ε

theorem spider_zero_zero {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 0 0 = F.bone := rfl

theorem spider_one_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 1 = P.id 1 := by
  unfold spider
  rw [FinSetPROP.mergeN_one, splitN_one, P.id_comp]

theorem spider_two_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 2 1 = F.μ := by
  unfold spider
  rw [FinSetPROP.mergeN_two, splitN_one, P.comp_id]

theorem spider_one_two {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 2 = F.δ := by
  unfold spider
  rw [FinSetPROP.mergeN_one, splitN_two, P.id_comp]

end SpecialCommFrobInPROP

/-- A special commutative dagger Frobenius algebra in a dagger PROP `D`. -/
structure SpecialCommDaggerFrobInPROP (D : DaggerPROP.{u})
    extends SpecialCommFrobInPROP D.toPROP where
  /-- The comultiplication is the dagger of multiplication: `μ† = δ`. -/
  dagger_μ : D.dagger μ = δ
  /-- The counit is the dagger of the unit: `η† = ε`. -/
  dagger_η : D.dagger η = ε

namespace SpecialCommDaggerFrobInPROP

/-- Build a `SpecialCommDaggerFrobInPROP D` from a commutative monoid `M` satisfying the
dagger Frobenius and specialness axioms (setting `δ := M.μ†` and `ε := M.η†`). -/
def ofCommMon {D : DaggerPROP.{u}} (M : CommMonInPROP D.toPROP)
    (hfrob : D.comp (D.tensor (D.dagger M.μ) (D.id 1) : D.Hom 2 3)
        (D.tensor (D.id 1) M.μ : D.Hom 3 2) =
      D.comp M.μ (D.dagger M.μ))
    (hspec : D.comp (D.dagger M.μ) M.μ = D.id 1) :
    SpecialCommDaggerFrobInPROP D where
  toCommMonInPROP := M
  δ := D.dagger M.μ
  ε := D.dagger M.η
  comul_assoc := by
    have h := congrArg D.dagger M.mul_assoc
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  counit_left := by
    have h := congrArg D.dagger M.unit_left
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  counit_right := by
    have h := congrArg D.dagger M.unit_right
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  comul_comm := by
    have h := congrArg D.dagger M.mul_comm
    simpa only [D.dagger_comp, D.dagger_braid] using h
  frob_left := hfrob
  special := hspec
  dagger_μ := rfl
  dagger_η := rfl

end SpecialCommDaggerFrobInPROP

/-! ### Finite Pushouts and the Pushout Distributive Law -/

section FinitePushouts

/-- Equivalence relation on `Fin m ⊕ Fin n` generated by `Sum.inl (g x) ~ Sum.inr (f x)`. -/
inductive PushoutRel {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) :
    (Fin m ⊕ Fin n) → (Fin m ⊕ Fin n) → Prop
  | step (x : Fin k) : PushoutRel g f (Sum.inl (g x)) (Sum.inr (f x))
  | refl (a : Fin m ⊕ Fin n) : PushoutRel g f a a
  | symm {a b : Fin m ⊕ Fin n} : PushoutRel g f a b → PushoutRel g f b a
  | trans {a b c : Fin m ⊕ Fin n} : PushoutRel g f a b → PushoutRel g f b c → PushoutRel g f a c

/-- Setoid on `Fin m ⊕ Fin n` generated by `PushoutRel g f`. -/
def pushoutSetoid {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) :
    Setoid (Fin m ⊕ Fin n) where
  r := PushoutRel g f
  iseqv := ⟨PushoutRel.refl, PushoutRel.symm, PushoutRel.trans⟩

/-- The finite pushout of a span `Fin m ←g— Fin k —f→ Fin n`. -/
def Pushout {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) : Type :=
  Quotient (pushoutSetoid g f)

noncomputable instance instFintypePushout {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) :
    Fintype (Pushout g f) := by
  classical
  unfold Pushout
  exact Quotient.fintype (pushoutSetoid g f)

/-- Left coprojection `Fin m → Pushout g f`. -/
def pushoutInl {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) (i : Fin m) : Pushout g f :=
  Quotient.mk (pushoutSetoid g f) (Sum.inl i)

/-- Right coprojection `Fin n → Pushout g f`. -/
def pushoutInr {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) (j : Fin n) : Pushout g f :=
  Quotient.mk (pushoutSetoid g f) (Sum.inr j)

theorem pushout_comm {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) (x : Fin k) :
    pushoutInl g f (g x) = pushoutInr g f (f x) :=
  Quotient.sound (PushoutRel.step x)

/-- Universal map out of `Pushout g f`. -/
def pushoutLift {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) {α : Type*}
    (u : Fin m → α) (v : Fin n → α) (h : ∀ x : Fin k, u (g x) = v (f x)) :
    Pushout g f → α :=
  Quotient.lift (Sum.elim u v) (by
    intro a b hab
    induction hab with
    | step x => exact h x
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂)

@[simp]
theorem pushoutLift_inl {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) {α : Type*}
    (u : Fin m → α) (v : Fin n → α) (h : ∀ x : Fin k, u (g x) = v (f x)) (i : Fin m) :
    pushoutLift g f u v h (pushoutInl g f i) = u i := rfl

@[simp]
theorem pushoutLift_inr {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) {α : Type*}
    (u : Fin m → α) (v : Fin n → α) (h : ∀ x : Fin k, u (g x) = v (f x)) (j : Fin n) :
    pushoutLift g f u v h (pushoutInr g f j) = v j := rfl

theorem pushoutLift_unique {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) {α : Type*}
    (h₁ h₂ : Pushout g f → α)
    (hl : ∀ i, h₁ (pushoutInl g f i) = h₂ (pushoutInl g f i))
    (hr : ∀ j, h₁ (pushoutInr g f j) = h₂ (pushoutInr g f j)) :
    h₁ = h₂ := by
  funext q
  induction q using Quotient.ind with
  | _ s => cases s with
    | inl i => exact hl i
    | inr j => exact hr j

/-- Universal property predicate characterizing when `(p : Fin m → Fin r, q : Fin n → Fin r)`
is a pushout cocone of the span `Fin m ←g— Fin k —f→ Fin n`. -/
structure IsPushout {k m n r : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n)
    (p : Fin m → Fin r) (q : Fin n → Fin r) : Prop where
  comm : ∀ x : Fin k, p (g x) = q (f x)
  universal : ∀ {s : ℕ} (u : Fin m → Fin s) (v : Fin n → Fin s),
    (∀ x : Fin k, u (g x) = v (f x)) →
    ∃! h : Fin r → Fin s, (∀ i, h (p i) = u i) ∧ (∀ j, h (q j) = v j)

/-- Helper: `ComposeHom.sound` specialized to `FinSetPROP` and `FinSetOpPROP`. -/
theorem cospan_sound {m k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {f₁ : FinSetPROP.Hom m k₁} {f₂ : FinSetPROP.Hom m k₂}
    {g₁ : FinSetOpPROP.Hom k₁ n} {g₂ : FinSetOpPROP.Hom k₂ n}
    (hf : ∀ i : Fin m, e (f₁ i) = f₂ i)
    (hg : ∀ j : Fin n, e (g₁ j) = g₂ j) :
    ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f₁ g₁ =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f₂ g₂ := by
  refine ComposeHom.sound e ?_ ?_
  · change FinSetPROP.comp f₁ (PermPROP.elimMap FinSetPROP e) = f₂
    rw [permPROP_elim_finSetPROP_map]
    funext i
    exact hf i
  · change FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) g₂ = g₁
    rw [permPROP_elim_finSetOpPROP_map]
    funext j
    change e.symm (g₂ j) = g₁ j
    rw [← hg j, Equiv.symm_apply_apply]

/-- Helper: `ComposeHom.exact` specialized to `FinSetPROP` and `FinSetOpPROP`. -/
theorem cospan_exact {m k₁ k₂ n : ℕ}
    {f₁ : FinSetPROP.Hom m k₁} {f₂ : FinSetPROP.Hom m k₂}
    {g₁ : FinSetOpPROP.Hom k₁ n} {g₂ : FinSetOpPROP.Hom k₂ n}
    (h : ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f₁ g₁ =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f₂ g₂) :
    ∃ e : Fin k₁ ≃ Fin k₂, (∀ i : Fin m, e (f₁ i) = f₂ i) ∧ (∀ j : Fin n, e (g₁ j) = g₂ j) := by
  obtain ⟨e, hf, hg⟩ := ComposeHom.exact h
  refine ⟨e, ?_, ?_⟩
  · intro i
    change FinSetPROP.comp f₁ (PermPROP.elimMap FinSetPROP e) = f₂ at hf
    rw [permPROP_elim_finSetPROP_map] at hf
    exact congrFun hf i
  · intro j
    change FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) g₂ = g₁ at hg
    rw [permPROP_elim_finSetOpPROP_map] at hg
    have hj : e.symm (g₂ j) = g₁ j := congrFun hg j
    rw [← hj, Equiv.apply_symm_apply]

/-- Two pushout cocones for the same span represent the same cospan in `ComposeHom`. -/
theorem mk_eq_mk_of_isPushout {k m n r₁ r₂ : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n)
    {p₁ : Fin m → Fin r₁} {q₁ : Fin n → Fin r₁}
    {p₂ : Fin m → Fin r₂} {q₂ : Fin n → Fin r₂}
    (h₁ : IsPushout g f p₁ q₁) (h₂ : IsPushout g f p₂ q₂) :
    ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) p₁ q₁ =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) p₂ q₂ := by
  obtain ⟨φ, ⟨hφp, hφq⟩, _⟩ := h₁.universal p₂ q₂ h₂.comm
  obtain ⟨ψ, ⟨hψp, hψq⟩, _⟩ := h₂.universal p₁ q₁ h₁.comm
  obtain ⟨_, _, huniq₁⟩ := h₁.universal p₁ q₁ h₁.comm
  obtain ⟨_, _, huniq₂⟩ := h₂.universal p₂ q₂ h₂.comm
  have hψφ : ψ ∘ φ = id := by
    have hid : (∀ i, id (p₁ i) = p₁ i) ∧ (∀ j, id (q₁ j) = q₁ j) := ⟨fun _ => rfl, fun _ => rfl⟩
    have hcomp : (∀ i, (ψ ∘ φ) (p₁ i) = p₁ i) ∧ (∀ j, (ψ ∘ φ) (q₁ j) = q₁ j) :=
      ⟨fun i => by simp [hφp, hψp], fun j => by simp [hφq, hψq]⟩
    exact (huniq₁ (ψ ∘ φ) hcomp).trans (huniq₁ id hid).symm
  have hφψ : φ ∘ ψ = id := by
    have hid : (∀ i, id (p₂ i) = p₂ i) ∧ (∀ j, id (q₂ j) = q₂ j) := ⟨fun _ => rfl, fun _ => rfl⟩
    have hcomp : (∀ i, (φ ∘ ψ) (p₂ i) = p₂ i) ∧ (∀ j, (φ ∘ ψ) (q₂ j) = q₂ j) :=
      ⟨fun i => by simp [hψp, hφp], fun j => by simp [hψq, hφq]⟩
    exact (huniq₂ (φ ∘ ψ) hcomp).trans (huniq₂ id hid).symm
  let e : Fin r₁ ≃ Fin r₂ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x => congrFun hψφ x
      right_inv := fun x => congrFun hφψ x }
  exact cospan_sound e hφp hφq

/-- Pushout cocone transport along an apex bijection. -/
theorem IsPushout.equiv {k m n r₁ r₂ : ℕ} {g : Fin k → Fin m} {f : Fin k → Fin n}
    {p₁ : Fin m → Fin r₁} {q₁ : Fin n → Fin r₁}
    {p₂ : Fin m → Fin r₂} {q₂ : Fin n → Fin r₂}
    (h : IsPushout g f p₁ q₁) (e : Fin r₁ ≃ Fin r₂)
    (hp : ∀ i, e (p₁ i) = p₂ i) (hq : ∀ j, e (q₁ j) = q₂ j) :
    IsPushout g f p₂ q₂ where
  comm x := by rw [← hp, ← hq, h.comm x]
  universal u v huv := by
    obtain ⟨φ, ⟨hφp, hφq⟩, huniq⟩ := h.universal u v huv
    refine ⟨φ ∘ e.symm, ⟨fun i => by simp [← hp i, hφp], fun j => by simp [← hq j, hφq]⟩, ?_⟩
    intro ψ ⟨hψp, hψq⟩
    have hψe : ψ ∘ e = φ := huniq (ψ ∘ e)
      ⟨fun i => by simp [hp i, hψp], fun j => by simp [hq j, hψq]⟩
    funext x
    have := congrFun hψe (e.symm x)
    simpa using this

/-- Symmetry of pushout cocones: swapping the two legs of a pushout yields a pushout of the
swapped span. -/
theorem IsPushout.symm {k m n r : ℕ} {g : Fin k → Fin m} {f : Fin k → Fin n}
    {p : Fin m → Fin r} {q : Fin n → Fin r} (h : IsPushout g f p q) :
    IsPushout f g q p where
  comm x := (h.comm x).symm
  universal u v huv := by
    obtain ⟨φ, ⟨hφp, hφq⟩, huniq⟩ := h.universal v u (fun x => (huv x).symm)
    exact ⟨φ, ⟨hφq, hφp⟩, fun ψ ⟨hψq, hψp⟩ => huniq ψ ⟨hψp, hψq⟩⟩

/-- The canonical pushout swap `FinSetOpPROP.Hom m k → FinSetPROP.Hom k n → ComposeHom`. -/
noncomputable def cospanSwap {m k n : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n) :
    ComposeHom FinSetPROP FinSetOpPROP m n :=
  let g' : Fin k → Fin m := g
  let f' : Fin k → Fin n := f
  let e : Pushout g' f' ≃ Fin (Fintype.card (Pushout g' f')) := Fintype.equivFin (Pushout g' f')
  ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP)
    (fun i => e (pushoutInl g' f' i))
    (fun j => e (pushoutInr g' f' j))

theorem isPushout_canonical {k m n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n) :
    let e := Fintype.equivFin (Pushout g f)
    IsPushout g f (fun i => e (pushoutInl g f i)) (fun j => e (pushoutInr g f j)) := by
  intro e
  refine ⟨fun x => congrArg e (pushout_comm g f x), ?_⟩
  intro s u v huv
  refine ⟨pushoutLift g f u v huv ∘ e.symm,
    ⟨fun i => by simp, fun j => by simp⟩, ?_⟩
  intro h ⟨hl, hr⟩
  have heq : h ∘ e = pushoutLift g f u v huv := by
    apply pushoutLift_unique g f
    · intro i; exact hl i
    · intro j; exact hr j
  funext x
  have := congrFun heq (e.symm x)
  simpa using this

/-- Any pushout cocone `(p, q)` of `(g, f)` equals `cospanSwap g f`. -/
theorem mk_eq_cospanSwap_of_isPushout {m k n r : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n)
    (p : FinSetPROP.Hom m r) (q : FinSetOpPROP.Hom r n)
    (h : IsPushout g f p q) :
    ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) p q = cospanSwap g f :=
  mk_eq_mk_of_isPushout g f h (isPushout_canonical g f)

/-- If `cospanSwap g f = ComposeHom.mk p q`, then `(p, q)` is a pushout cocone of `(g, f)`. -/
theorem isPushout_of_cospanSwap_eq_mk {m k n r : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n)
    (p : FinSetPROP.Hom m r) (q : FinSetOpPROP.Hom r n)
    (h : cospanSwap g f = ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) p q) :
    IsPushout g f p q := by
  obtain ⟨e, hp, hq⟩ := cospan_exact h
  exact (isPushout_canonical g f).equiv e hp hq

/-- Pushout pasting lemma (horizontal): pasting two pushout squares yields a pushout square. -/
theorem isPushout_paste_left {m k l n r t : ℕ}
    (g₁ : Fin k → Fin m) (g₂ : Fin l → Fin k) (f : Fin l → Fin n)
    (f' : Fin k → Fin r) (g' : Fin n → Fin r)
    (p : Fin m → Fin t) (q : Fin r → Fin t)
    (h₂ : IsPushout g₂ f f' g') (h₁ : IsPushout g₁ f' p q) :
    IsPushout (g₁ ∘ g₂) f p (q ∘ g') where
  comm x := by
    change p (g₁ (g₂ x)) = q (g' (f x))
    rw [h₁.comm (g₂ x), h₂.comm x]
  universal u v huv := by
    obtain ⟨h₂', ⟨hh₂l, hh₂r⟩, huniq₂⟩ := h₂.universal (u ∘ g₁) v (fun x => huv x)
    obtain ⟨h₁', ⟨hh₁l, hh₁r⟩, huniq₁⟩ := h₁.universal u h₂' (fun y => (hh₂l y).symm)
    refine ⟨h₁', ⟨hh₁l, fun j => by change h₁' (q (g' j)) = v j; rw [hh₁r, hh₂r]⟩, ?_⟩
    intro φ ⟨hφl, hφr⟩
    have hφq : φ ∘ q = h₂' := huniq₂ (φ ∘ q)
      ⟨fun y => by change φ (q (f' y)) = u (g₁ y); rw [← h₁.comm y, hφl], hφr⟩
    exact huniq₁ φ ⟨hφl, fun z => congrFun hφq z⟩

/-- Pushout pasting lemma (vertical): dual of `isPushout_paste_left`. -/
theorem isPushout_paste_right {m k l n r t : ℕ}
    (g : Fin k → Fin m) (f₁ : Fin k → Fin l) (f₂ : Fin l → Fin n)
    (f' : Fin m → Fin r) (g' : Fin l → Fin r)
    (p : Fin r → Fin t) (q : Fin n → Fin t)
    (h₁ : IsPushout g f₁ f' g') (h₂ : IsPushout g' f₂ p q) :
    IsPushout g (f₂ ∘ f₁) (p ∘ f') q :=
  (isPushout_paste_left f₂ f₁ g g' f' q p h₁.symm h₂.symm).symm

/-- Disjoint union (coproduct) of two pushout squares is a pushout square. -/
theorem isPushout_tensor {m₁ k₁ n₁ r₁ m₂ k₂ n₂ r₂ : ℕ}
    (g₁ : Fin k₁ → Fin m₁) (f₁ : Fin k₁ → Fin n₁) (p₁ : Fin m₁ → Fin r₁) (q₁ : Fin n₁ → Fin r₁)
    (g₂ : Fin k₂ → Fin m₂) (f₂ : Fin k₂ → Fin n₂) (p₂ : Fin m₂ → Fin r₂) (q₂ : Fin n₂ → Fin r₂)
    (h₁ : IsPushout g₁ f₁ p₁ q₁) (h₂ : IsPushout g₂ f₂ p₂ q₂) :
    IsPushout (finFunTensor g₁ g₂) (finFunTensor f₁ f₂)
      (finFunTensor p₁ p₂) (finFunTensor q₁ q₂) where
  comm x := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [finFunTensor_apply_castAdd, h₁.comm i]
    · simp only [finFunTensor_apply_natAdd, h₂.comm j]
  universal {s} u v huv := by
    have huv₁ : ∀ x : Fin k₁, u (Fin.castAdd m₂ (g₁ x)) = v (Fin.castAdd n₂ (f₁ x)) := by
      intro x
      have hx := huv (Fin.castAdd k₂ x)
      simpa only [finFunTensor_apply_castAdd] using hx
    have huv₂ : ∀ x : Fin k₂, u (Fin.natAdd m₁ (g₂ x)) = v (Fin.natAdd n₁ (f₂ x)) := by
      intro x
      have hx := huv (Fin.natAdd k₁ x)
      simpa only [finFunTensor_apply_natAdd] using hx
    obtain ⟨φ₁, ⟨hφ₁p, hφ₁q⟩, huniq₁⟩ := h₁.universal
      (fun i => u (Fin.castAdd m₂ i)) (fun j => v (Fin.castAdd n₂ j)) huv₁
    obtain ⟨φ₂, ⟨hφ₂p, hφ₂q⟩, huniq₂⟩ := h₂.universal
      (fun i => u (Fin.natAdd m₁ i)) (fun j => v (Fin.natAdd n₁ j)) huv₂
    refine ⟨Fin.addCases φ₁ φ₂, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.addCases (fun a => ?_) (fun b => ?_) i
      · simp only [finFunTensor_apply_castAdd, Fin.addCases_left, hφ₁p]
      · simp only [finFunTensor_apply_natAdd, Fin.addCases_right, hφ₂p]
    · intro j
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp only [finFunTensor_apply_castAdd, Fin.addCases_left, hφ₁q]
      · simp only [finFunTensor_apply_natAdd, Fin.addCases_right, hφ₂q]
    · intro ψ ⟨hψp, hψq⟩
      have hψ₁ : (fun a => ψ (Fin.castAdd r₂ a)) = φ₁ := huniq₁ _
        ⟨fun a => by simpa only [finFunTensor_apply_castAdd] using hψp (Fin.castAdd m₂ a),
         fun a => by simpa only [finFunTensor_apply_castAdd] using hψq (Fin.castAdd n₂ a)⟩
      have hψ₂ : (fun b => ψ (Fin.natAdd r₁ b)) = φ₂ := huniq₂ _
        ⟨fun b => by simpa only [finFunTensor_apply_natAdd] using hψp (Fin.natAdd m₁ b),
         fun b => by simpa only [finFunTensor_apply_natAdd] using hψq (Fin.natAdd n₁ b)⟩
      funext x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · simpa only [Fin.addCases_left] using congrFun hψ₁ a
      · simpa only [Fin.addCases_right] using congrFun hψ₂ b

/-- **Pushout Distributive Law** of `FinSetOpPROP` over `FinSetPROP`. -/
noncomputable def cospanDistLaw : DistributiveLaw FinSetPROP FinSetOpPROP where
  swap g f := cospanSwap g f
  swap_id_left f := by
    symm
    apply mk_eq_cospanSwap_of_isPushout
    exact
      { comm := fun _ => rfl
        universal := fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
          fun h ⟨_, hr⟩ => funext hr⟩ }
  swap_id_right g := by
    symm
    apply mk_eq_cospanSwap_of_isPushout
    exact
      { comm := fun _ => rfl
        universal := fun u v huv => ⟨u, ⟨fun _ => rfl, huv⟩,
          fun h ⟨hl, _⟩ => funext hl⟩ }
  swap_perm_left e g f := by
    obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g f)
    have hrep' : cospanSwap g f = ComposeHom.mk p q := hrep.symm
    have hpo : IsPushout g f p q := isPushout_of_cospanSwap_eq_mk g f p q hrep'
    rw [hrep', ComposeHom.preCompP_mk]
    symm
    apply mk_eq_cospanSwap_of_isPushout
    change IsPushout (FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) g) f
      (FinSetPROP.comp (PermPROP.elimMap FinSetPROP e) p) q
    rw [permPROP_elim_finSetOpPROP_map, permPROP_elim_finSetPROP_map]
    exact
      { comm := fun x => by
          change p (e (e.symm (g x))) = q (f x)
          rw [Equiv.apply_symm_apply, hpo.comm x]
        universal := fun u v huv => by
          have huv' : ∀ x, u (e.symm (g x)) = v (f x) := huv
          obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal (u ∘ e.symm) v huv'
          refine ⟨h, ⟨fun i => by change h (p (e i)) = u i; rw [hl (e i)]; simp, hr⟩, ?_⟩
          intro φ ⟨hφl, hφr⟩
          exact huniq φ ⟨fun i => by
            have := hφl (e.symm i)
            change φ (p (e (e.symm i))) = u (e.symm i) at this
            simpa using this, hφr⟩ }
  swap_perm_right g f e := by
    obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g f)
    have hrep' : cospanSwap g f = ComposeHom.mk p q := hrep.symm
    have hpo : IsPushout g f p q := isPushout_of_cospanSwap_eq_mk g f p q hrep'
    rw [hrep', ComposeHom.postCompQ_mk]
    symm
    apply mk_eq_cospanSwap_of_isPushout
    change IsPushout g (FinSetPROP.comp f (PermPROP.elimMap FinSetPROP e))
      p (FinSetOpPROP.comp q (PermPROP.elimMap FinSetOpPROP e))
    rw [permPROP_elim_finSetOpPROP_map, permPROP_elim_finSetPROP_map]
    exact
      { comm := fun x => by
          change p (g x) = q (e.symm (e (f x)))
          rw [Equiv.symm_apply_apply, hpo.comm x]
        universal := fun u v huv => by
          obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal u (v ∘ e) huv
          refine ⟨h, ⟨hl, fun j => by change h (q (e.symm j)) = v j; rw [hr (e.symm j)]; simp⟩, ?_⟩
          intro φ ⟨hφl, hφr⟩
          exact huniq φ ⟨hφl, fun j => by
            have := hφr (e j)
            change φ (q (e.symm (e j))) = v (e j) at this
            simpa using this⟩ }
  swap_comp_left g₁ g₂ f f' g' hswap := by
    have h₂ : IsPushout g₂ f f' g' := isPushout_of_cospanSwap_eq_mk g₂ f f' g' hswap
    obtain ⟨⟨t, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g₁ f')
    have hrep' : cospanSwap g₁ f' = ComposeHom.mk p q := hrep.symm
    have h₁ : IsPushout g₁ f' p q := isPushout_of_cospanSwap_eq_mk g₁ f' p q hrep'
    rw [hrep', ComposeHom.postCompQ_mk]
    symm
    exact mk_eq_cospanSwap_of_isPushout (FinSetOpPROP.comp g₁ g₂) f p
      (FinSetOpPROP.comp q g') (isPushout_paste_left g₁ g₂ f f' g' p q h₂ h₁)
  swap_comp_right g f₁ f₂ f' g' hswap := by
    have h₁ : IsPushout g f₁ f' g' := isPushout_of_cospanSwap_eq_mk g f₁ f' g' hswap
    obtain ⟨⟨t, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g' f₂)
    have hrep' : cospanSwap g' f₂ = ComposeHom.mk p q := hrep.symm
    have h₂ : IsPushout g' f₂ p q := isPushout_of_cospanSwap_eq_mk g' f₂ p q hrep'
    rw [hrep', ComposeHom.preCompP_mk]
    symm
    exact mk_eq_cospanSwap_of_isPushout g (FinSetPROP.comp f₁ f₂)
      (FinSetPROP.comp f' p) q (isPushout_paste_right g f₁ f₂ f' g' p q h₁ h₂)
  swap_tensor g₁ g₂ f₁ f₂ := by
    obtain ⟨⟨r₁, p₁, q₁⟩, hrep₁⟩ := Quotient.exists_rep (cospanSwap g₁ f₁)
    obtain ⟨⟨r₂, p₂, q₂⟩, hrep₂⟩ := Quotient.exists_rep (cospanSwap g₂ f₂)
    have hrep₁' : cospanSwap g₁ f₁ = ComposeHom.mk p₁ q₁ := hrep₁.symm
    have hrep₂' : cospanSwap g₂ f₂ = ComposeHom.mk p₂ q₂ := hrep₂.symm
    have h₁ : IsPushout g₁ f₁ p₁ q₁ := isPushout_of_cospanSwap_eq_mk g₁ f₁ p₁ q₁ hrep₁'
    have h₂ : IsPushout g₂ f₂ p₂ q₂ := isPushout_of_cospanSwap_eq_mk g₂ f₂ p₂ q₂ hrep₂'
    rw [hrep₁', hrep₂', ComposeHom.tensor_mk]
    symm
    exact mk_eq_cospanSwap_of_isPushout (FinSetOpPROP.tensor g₁ g₂) (FinSetPROP.tensor f₁ f₂)
      (FinSetPROP.tensor p₁ p₂) (FinSetOpPROP.tensor q₁ q₂)
      (isPushout_tensor g₁ f₁ p₁ q₁ g₂ f₂ p₂ q₂ h₁ h₂)

end FinitePushouts

/-! ### The Dagger PROP `CospanFinSetPROP` -/

/-- Dagger operation on finite cospans: swaps the left and right legs `[(f, g)]† = [(g, f)]`. -/
def cospanDagger {m n : ℕ} :
    ComposeHom FinSetPROP FinSetOpPROP m n → ComposeHom FinSetPROP FinSetOpPROP n m :=
  Quotient.lift
    (fun x => ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP)
      (x.right : FinSetPROP.Hom n x.mid) (x.left : FinSetOpPROP.Hom x.mid m))
    (by
      intro x y hxy
      obtain ⟨e, hf, hg⟩ := cospan_exact (Quotient.sound hxy)
      exact cospan_sound e hg hf)

@[simp]
theorem cospanDagger_mk {m k n : ℕ} (f : FinSetPROP.Hom m k) (g : FinSetOpPROP.Hom k n) :
    cospanDagger (ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f g) =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP)
        (g : FinSetPROP.Hom n k) (f : FinSetOpPROP.Hom k m) := rfl

theorem cospanDagger_swap {m k n : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n) :
    cospanDagger (cospanSwap g f) =
      cospanSwap (f : FinSetOpPROP.Hom n k) (g : FinSetPROP.Hom k m) := by
  obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g f)
  have hrep' : cospanSwap g f = ComposeHom.mk p q := hrep.symm
  have hpo : IsPushout g f p q := isPushout_of_cospanSwap_eq_mk g f p q hrep'
  rw [hrep', cospanDagger_mk]
  exact mk_eq_cospanSwap_of_isPushout (f : FinSetOpPROP.Hom n k) (g : FinSetPROP.Hom k m)
    (q : FinSetPROP.Hom n r) (p : FinSetOpPROP.Hom r m) hpo.symm

/-- **The dagger PROP `CospanFinSetPROP`** of isomorphism classes of finite cospans
`Fin m → Fin k ← Fin n`, composed by finite pushout (preserving disconnected internal vertices /
"bones") with leg-swapping dagger. -/
noncomputable def CospanFinSetPROP : DaggerPROP.{0} where
  toPROP := ComposePROP FinSetPROP FinSetOpPROP cospanDistLaw
  dagger c := cospanDagger c
  dagger_id _ := rfl
  dagger_comp c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        let g₂' : FinSetPROP.Hom _ _ := g₂
        let f₂' : FinSetOpPROP.Hom _ _ := f₂
        let g₁' : FinSetPROP.Hom _ _ := g₁
        let f₁' : FinSetOpPROP.Hom _ _ := f₁
        change cospanDagger (cospanDistLaw.compHom (ComposeHom.mk f₁ g₁) (ComposeHom.mk f₂ g₂)) =
          cospanDistLaw.compHom (ComposeHom.mk g₂' f₂') (ComposeHom.mk g₁' f₁')
        rw [DistributiveLaw.compHom_mk, DistributiveLaw.compHom_mk]
        obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g₁ f₂)
        have hrep' : cospanSwap g₁ f₂ = ComposeHom.mk p q := hrep.symm
        let q' : FinSetPROP.Hom _ r := q
        let p' : FinSetOpPROP.Hom r _ := p
        have hdag : cospanSwap f₂' g₁' = ComposeHom.mk q' p' := by
          rw [← cospanDagger_swap, hrep', cospanDagger_mk]
        change cospanDagger (ComposeHom.preCompP f₁ (ComposeHom.postCompQ g₂ (cospanSwap g₁ f₂))) =
          ComposeHom.preCompP g₂' (ComposeHom.postCompQ f₁' (cospanSwap f₂' g₁'))
        rw [hrep', hdag]
        rfl
  dagger_dagger c := by
    induction c using ComposeHom.ind with
    | h f g => rfl
  dagger_tensor c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ => rfl
  dagger_braid m n := by
    change cospanDagger (ComposeHom.inl (FinSetPROP.braid m n)) =
      ComposeHom.inl (FinSetPROP.braid n m)
    change ComposeHom.mk (FinSetPROP.id (n + m)) (FinSetPROP.braid m n) =
      ComposeHom.mk (FinSetPROP.braid n m) (FinSetOpPROP.id (m + n))
    refine cospan_sound (finEquivBraid n m) (fun _ => rfl) ?_
    intro j
    change finEquivBraid n m (finEquivBraid m n j) = j
    exact congrFun (FinSetPROP.braid_symm m n) j

namespace CospanFinSetPROP

/-- Canonical inclusion `FinSetPROP ⟶ CospanFinSetPROP`. -/
noncomputable def inl : PROPFunctor FinSetPROP CospanFinSetPROP.toPROP :=
  ComposePROP.inl cospanDistLaw

/-- Canonical inclusion `FinSetOpPROP ⟶ CospanFinSetPROP`. -/
noncomputable def inr : PROPFunctor FinSetOpPROP CospanFinSetPROP.toPROP :=
  ComposePROP.inr cospanDistLaw

/-- Convenience constructor building a cospan morphism from `f : Fin m → Fin k` and
`g : Fin n → Fin k`. -/
def ofCospan {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    CospanFinSetPROP.Hom m n :=
  ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) f g

/-- The canonical binary merge `2 ⟶ 1` in `CospanFinSetPROP`. -/
def merge2 : CospanFinSetPROP.Hom 2 1 :=
  ComposeHom.inl FinSetPROP.merge2

/-- The canonical unit `0 ⟶ 1` in `CospanFinSetPROP`. -/
def unit0 : CospanFinSetPROP.Hom 0 1 :=
  ComposeHom.inl FinSetPROP.unit0

/-- The canonical binary split `1 ⟶ 2` in `CospanFinSetPROP`. -/
def split2 : CospanFinSetPROP.Hom 1 2 :=
  ComposeHom.inr FinSetOpPROP.split2

/-- The canonical counit `1 ⟶ 0` in `CospanFinSetPROP`. -/
def counit0 : CospanFinSetPROP.Hom 1 0 :=
  ComposeHom.inr FinSetOpPROP.counit0

/-- The canonical pushout of `(split2, merge2)` is the identity `id 1`. -/
theorem swap_split2_merge2 :
    cospanSwap FinSetOpPROP.split2 FinSetPROP.merge2 =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP)
        (FinSetPROP.id 1) (FinSetOpPROP.id 1) := by
  symm
  apply mk_eq_cospanSwap_of_isPushout
  refine ⟨fun _ => rfl, ?_⟩
  intro s u v huv
  refine ⟨u, ⟨fun _ => rfl, fun j => by
    have hj : j = 0 := Fin.eq_zero j; subst hj
    exact huv 0⟩, fun h ⟨hl, _⟩ => funext hl⟩

/-- The canonical pushout of `(split2 ⊗ id 1, id 1 ⊗ merge2)` is `(merge2, split2)`. -/
theorem swap_frob_left :
    cospanSwap (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
        (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2) =
      ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP)
        FinSetPROP.merge2 FinSetOpPROP.split2 := by
  symm
  apply mk_eq_cospanSwap_of_isPushout
  refine ⟨fun _ => rfl, ?_⟩
  intro s u v huv
  have h01 : u 0 = v 0 := huv 0
  have h02 : u 0 = v 1 := huv 1
  have h12 : u 1 = v 1 := huv 2
  refine ⟨fun _ => u 0, ⟨?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · rfl
    · exact h02.trans h12.symm
  · intro j; fin_cases j
    · exact h01
    · exact h02
  · intro h ⟨hl, _⟩
    funext x
    have hx : x = 0 := Fin.eq_zero x; subst hx
    exact hl 0

/-- The canonical special commutative dagger Frobenius algebra in `CospanFinSetPROP`. -/
noncomputable def commDaggerFrob : SpecialCommDaggerFrobInPROP CospanFinSetPROP where
  μ := merge2
  η := unit0
  δ := split2
  ε := counit0
  mul_assoc := by
    have h := congrArg (inl.map) FinSetPROP.commMon.mul_assoc
    rw [inl.map_comp, inl.map_tensor, inl.map_id, inl.map_comp, inl.map_tensor] at h
    exact h
  unit_left := by
    have h := congrArg (inl.map) FinSetPROP.commMon.unit_left
    rw [inl.map_comp, inl.map_tensor, inl.map_id] at h
    exact h
  unit_right := by
    have h := congrArg (inl.map) FinSetPROP.commMon.unit_right
    rw [inl.map_comp, inl.map_tensor, inl.map_id] at h
    exact h
  mul_comm := by
    have h := congrArg (inl.map) FinSetPROP.commMon.mul_comm
    rw [inl.map_comp, inl.map_braid] at h
    exact h
  comul_assoc := by
    have h := congrArg (inr.map) FinSetOpPROP.commComon.comul_assoc
    rw [inr.map_comp, inr.map_tensor, inr.map_id, inr.map_comp, inr.map_tensor] at h
    exact h
  counit_left := by
    have h := congrArg (inr.map) FinSetOpPROP.commComon.counit_left
    rw [inr.map_comp, inr.map_tensor, inr.map_id] at h
    exact h
  counit_right := by
    have h := congrArg (inr.map) FinSetOpPROP.commComon.counit_right
    rw [inr.map_comp, inr.map_tensor, inr.map_id] at h
    exact h
  comul_comm := by
    have h := congrArg (inr.map) FinSetOpPROP.commComon.comul_comm
    rw [inr.map_comp, inr.map_braid] at h
    exact h
  frob_left := by
    have hL : (ComposeHom.tensor (ComposeHom.inr (P := FinSetPROP) FinSetOpPROP.split2)
        (ComposeHom.inl (Q := FinSetOpPROP) (FinSetPROP.id 1)) :
          ComposeHom FinSetPROP FinSetOpPROP 2 3) =
        ComposeHom.inr (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) :
          FinSetOpPROP.Hom 2 3) := by
      simp [ComposeHom.inl, ComposeHom.inr, FinSetPROP.tensor_id]
    have hR : (ComposeHom.tensor (ComposeHom.inl (Q := FinSetOpPROP) (FinSetPROP.id 1))
        (ComposeHom.inl (Q := FinSetOpPROP) FinSetPROP.merge2) :
          ComposeHom FinSetPROP FinSetOpPROP 3 2) =
        ComposeHom.inl (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 :
          FinSetPROP.Hom 3 2) := by
      simp [ComposeHom.inl, FinSetOpPROP.tensor_id]
    change cospanDistLaw.compHom
        (ComposeHom.tensor (ComposeHom.inr FinSetOpPROP.split2)
          (ComposeHom.inl (FinSetPROP.id 1)) : ComposeHom FinSetPROP FinSetOpPROP 2 3)
        (ComposeHom.tensor (ComposeHom.inl (FinSetPROP.id 1))
          (ComposeHom.inl FinSetPROP.merge2) : ComposeHom FinSetPROP FinSetOpPROP 3 2) =
      cospanDistLaw.compHom (ComposeHom.inl FinSetPROP.merge2) (ComposeHom.inr FinSetOpPROP.split2)
    rw [hL, hR]
    change ComposeHom.preCompP (FinSetPROP.id 2) (ComposeHom.postCompQ (FinSetOpPROP.id 2)
        (cospanSwap (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) :
            FinSetOpPROP.Hom 2 3)
          (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2))) =
      cospanDistLaw.compHom (ComposeHom.inl FinSetPROP.merge2) (ComposeHom.inr FinSetOpPROP.split2)
    rw [swap_frob_left, cospanDistLaw.compHom_inl_left]
    simp [ComposeHom.inr, FinSetPROP.id_comp, FinSetOpPROP.comp_id, FinSetPROP.comp_id]
  special := by
    change ComposeHom.preCompP (FinSetPROP.id 1) (ComposeHom.postCompQ (FinSetOpPROP.id 1)
        (cospanSwap FinSetOpPROP.split2 FinSetPROP.merge2)) =
      ComposeHom.inl (FinSetPROP.id 1)
    rw [swap_split2_merge2]
    simp [ComposeHom.inl, FinSetPROP.id_comp, FinSetOpPROP.comp_id]
  dagger_μ := rfl
  dagger_η := rfl

end CospanFinSetPROP

/-! ### Layer Induction Principle for `FinSetPROP` and `FinSetOpPROP` -/

/-- **Layer induction for `FinSetPROP`**: a property closed under permutations, composition,
`merge2 ⊗ id a`, and `unit0 ⊗ id a` holds for all morphisms in `FinSetPROP`. -/
theorem FinSetPROP.induction_layer (Q : ∀ {m n : ℕ}, FinSetPROP.Hom m n → Prop)
    (hperm : ∀ {m n : ℕ} (e : Fin m ≃ Fin n), Q (e : Fin m → Fin n))
    (hcomp : ∀ {l m n : ℕ} {f : FinSetPROP.Hom l m} {g : FinSetPROP.Hom m n},
      Q f → Q g → Q (FinSetPROP.comp f g))
    (hmerge : ∀ a : ℕ, Q (FinSetPROP.tensor FinSetPROP.merge2 (FinSetPROP.id a)))
    (hunit : ∀ a : ℕ, Q (FinSetPROP.tensor FinSetPROP.unit0 (FinSetPROP.id a))) :
    ∀ {m n : ℕ} (f : FinSetPROP.Hom m n), Q f := by
  have hQ : ∀ {m n : ℕ} (f : FinSetPROP.Hom m n) (a : ℕ),
      Q (FinSetPROP.tensor f (FinSetPROP.id a)) := by
    intro m n f
    refine FinSetPROP.induction_gen
      (fun {x y} g => ∀ a : ℕ, Q (FinSetPROP.tensor g (FinSetPROP.id a)))
      (fun e a => by
        have h : FinSetPROP.tensor (e : Fin _ → Fin _) (FinSetPROP.id a) =
            (finEquivTensor e (Equiv.refl (Fin a)) : Fin _ → Fin _) := by
          funext x
          change finFunTensor (e : Fin _ → Fin _) id x = finEquivTensor e (Equiv.refl (Fin a)) x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [finFunTensor_apply_castAdd, finEquivTensor_apply_castAdd]
          · simp [finFunTensor_apply_natAdd, finEquivTensor_apply_natAdd]
        rw [h]
        exact hperm _)
      hmerge
      hunit
      (fun {l k r} {f₁ f₂} hf₁ hf₂ a => by
        have h : FinSetPROP.tensor (FinSetPROP.comp f₁ f₂) (FinSetPROP.id a) =
            FinSetPROP.comp (FinSetPROP.tensor f₁ (FinSetPROP.id a))
              (FinSetPROP.tensor f₂ (FinSetPROP.id a)) := by
          rw [FinSetPROP.tensor_comp, FinSetPROP.id_comp]
        rw [h]
        exact hcomp (hf₁ a) (hf₂ a))
      (fun {m₁ n₁ m₂ n₂} {f₁ f₂} hf₁ hf₂ a => by
        let mkCast : ∀ {u v : ℕ}, u = v → Fin u ≃ Fin v := fun h =>
          { toFun := Fin.cast h, invFun := Fin.cast h.symm
            left_inv := fun _ => by apply Fin.ext; simp
            right_inv := fun _ => by apply Fin.ext; simp }
        let eL₁ : Fin ((m₁ + m₂) + a) ≃ Fin (m₁ + (m₂ + a)) := mkCast (Nat.add_assoc m₁ m₂ a)
        let eR₁ : Fin (n₁ + (m₂ + a)) ≃ Fin ((n₁ + m₂) + a) := mkCast (Nat.add_assoc n₁ m₂ a).symm
        let eL₂ : Fin ((n₁ + m₂) + a) ≃ Fin (m₂ + (n₁ + a)) :=
          (finEquivTensor (finEquivBraid n₁ m₂) (Equiv.refl (Fin a))).trans
            (mkCast (Nat.add_assoc m₂ n₁ a))
        let eR₂ : Fin (n₂ + (n₁ + a)) ≃ Fin ((n₁ + n₂) + a) :=
          (mkCast (Nat.add_assoc n₂ n₁ a).symm).trans
            (finEquivTensor (finEquivBraid n₂ n₁) (Equiv.refl (Fin a)))
        let p₁ : FinSetPROP.Hom ((m₁ + m₂) + a) ((n₁ + m₂) + a) :=
          FinSetPROP.comp (eL₁ : Fin _ → Fin _)
            (FinSetPROP.comp (FinSetPROP.tensor f₁ (FinSetPROP.id (m₂ + a)))
              (eR₁ : Fin _ → Fin _))
        let p₂ : FinSetPROP.Hom ((n₁ + m₂) + a) ((n₁ + n₂) + a) :=
          FinSetPROP.comp (eL₂ : Fin _ → Fin _)
            (FinSetPROP.comp (FinSetPROP.tensor f₂ (FinSetPROP.id (n₁ + a)))
              (eR₂ : Fin _ → Fin _))
        have hfac : FinSetPROP.tensor (FinSetPROP.tensor f₁ f₂) (FinSetPROP.id a) =
            FinSetPROP.comp p₁ p₂ := by
          let g₁ : Fin m₁ → Fin n₁ := f₁
          let g₂ : Fin m₂ → Fin n₂ := f₂
          funext x
          change finFunTensor (finFunTensor g₁ g₂) id x =
            eR₂ (finFunTensor g₂ id (eL₂ (eR₁ (finFunTensor g₁ id (eL₁ x)))))
          refine Fin.addCases (fun i₁₂ => ?_) (fun i₃ => ?_) x
          · refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i₁₂
            · have h1 : eL₁ (Fin.castAdd a (Fin.castAdd m₂ i₁)) = Fin.castAdd (m₂ + a) i₁ := by
                apply Fin.ext; simp [eL₁, mkCast]
              have h2 : eR₁ (Fin.castAdd (m₂ + a) (g₁ i₁)) =
                  Fin.castAdd a (Fin.castAdd m₂ (g₁ i₁)) := by
                apply Fin.ext; simp [eR₁, mkCast]
              have h3 : eL₂ (Fin.castAdd a (Fin.castAdd m₂ (g₁ i₁))) =
                  Fin.natAdd m₂ (Fin.castAdd a (g₁ i₁)) := by
                dsimp only [eL₂, Equiv.trans_apply]
                rw [finEquivTensor_apply_castAdd, finEquivBraid_apply_castAdd]
                apply Fin.ext; simp [mkCast]
              have h4 : eR₂ (Fin.natAdd n₂ (Fin.castAdd a (g₁ i₁))) =
                  Fin.castAdd a (Fin.castAdd n₂ (g₁ i₁)) := by
                dsimp only [eR₂, Equiv.trans_apply]
                have hc : mkCast (Nat.add_assoc n₂ n₁ a).symm
                    (Fin.natAdd n₂ (Fin.castAdd a (g₁ i₁))) =
                    Fin.castAdd a (Fin.natAdd n₂ (g₁ i₁)) := by
                  apply Fin.ext; simp [mkCast]
                rw [hc, finEquivTensor_apply_castAdd, finEquivBraid_apply_natAdd]
              rw [finFunTensor_apply_castAdd, finFunTensor_apply_castAdd,
                h1, finFunTensor_apply_castAdd, h2, h3, finFunTensor_apply_natAdd, id_eq, h4]
            · have h1 : eL₁ (Fin.castAdd a (Fin.natAdd m₁ i₂)) =
                  Fin.natAdd m₁ (Fin.castAdd a i₂) := by
                apply Fin.ext; simp [eL₁, mkCast]
              have h2 : eR₁ (Fin.natAdd n₁ (Fin.castAdd a i₂)) =
                  Fin.castAdd a (Fin.natAdd n₁ i₂) := by
                apply Fin.ext; simp [eR₁, mkCast]
              have h3 : eL₂ (Fin.castAdd a (Fin.natAdd n₁ i₂)) =
                  Fin.castAdd (n₁ + a) i₂ := by
                dsimp only [eL₂, Equiv.trans_apply]
                rw [finEquivTensor_apply_castAdd, finEquivBraid_apply_natAdd]
                apply Fin.ext; simp [mkCast]
              have h4 : eR₂ (Fin.castAdd (n₁ + a) (g₂ i₂)) =
                  Fin.castAdd a (Fin.natAdd n₁ (g₂ i₂)) := by
                dsimp only [eR₂, Equiv.trans_apply]
                have hc : mkCast (Nat.add_assoc n₂ n₁ a).symm (Fin.castAdd (n₁ + a) (g₂ i₂)) =
                    Fin.castAdd a (Fin.castAdd n₁ (g₂ i₂)) := by
                  apply Fin.ext; simp [mkCast]
                rw [hc, finEquivTensor_apply_castAdd, finEquivBraid_apply_castAdd]
              rw [finFunTensor_apply_castAdd, finFunTensor_apply_natAdd,
                h1, finFunTensor_apply_natAdd, id_eq, h2, h3, finFunTensor_apply_castAdd, h4]
          · have h1 : eL₁ (Fin.natAdd (m₁ + m₂) i₃) = Fin.natAdd m₁ (Fin.natAdd m₂ i₃) := by
              apply Fin.ext; simp [eL₁, mkCast, Nat.add_assoc]
            have h2 : eR₁ (Fin.natAdd n₁ (Fin.natAdd m₂ i₃)) = Fin.natAdd (n₁ + m₂) i₃ := by
              apply Fin.ext; simp [eR₁, mkCast, Nat.add_assoc]
            have h3 : eL₂ (Fin.natAdd (n₁ + m₂) i₃) = Fin.natAdd m₂ (Fin.natAdd n₁ i₃) := by
              dsimp only [eL₂, Equiv.trans_apply]
              rw [finEquivTensor_apply_natAdd, Equiv.refl_apply]
              apply Fin.ext; simp [mkCast, Nat.add_assoc]
            have h4 : eR₂ (Fin.natAdd n₂ (Fin.natAdd n₁ i₃)) = Fin.natAdd (n₁ + n₂) i₃ := by
              dsimp only [eR₂, Equiv.trans_apply]
              have hc : mkCast (Nat.add_assoc n₂ n₁ a).symm (Fin.natAdd n₂ (Fin.natAdd n₁ i₃)) =
                  Fin.natAdd (n₂ + n₁) i₃ := by
                apply Fin.ext; simp [mkCast, Nat.add_assoc]
              rw [hc, finEquivTensor_apply_natAdd, Equiv.refl_apply]
            rw [finFunTensor_apply_natAdd, id_eq, h1, finFunTensor_apply_natAdd, id_eq, h2, h3,
              finFunTensor_apply_natAdd, id_eq, h4]
        rw [hfac]
        exact hcomp (hcomp (hperm eL₁) (hcomp (hf₁ (m₂ + a)) (hperm eR₁)))
          (hcomp (hperm eL₂) (hcomp (hf₂ (n₁ + a)) (hperm eR₂))))
      f
  intro m n f
  have h0 : f = FinSetPROP.tensor f (FinSetPROP.id 0) := by
    let f' : Fin m → Fin n := f
    funext x
    apply Fin.ext
    change (f' x).val = (finFunTensor f' (id : Fin 0 → Fin 0) x).val
    simp [finFunTensor_apply_val, x.isLt]
  rw [h0]
  exact hQ f 0

/-- **Layer induction for `FinSetOpPROP`**: dual of `FinSetPROP.induction_layer`. -/
theorem FinSetOpPROP.induction_layer (Q : ∀ {m n : ℕ}, FinSetOpPROP.Hom m n → Prop)
    (hperm : ∀ {m n : ℕ} (e : Fin m ≃ Fin n), Q (e.symm : Fin n → Fin m))
    (hcomp : ∀ {l m n : ℕ} {f : FinSetOpPROP.Hom l m} {g : FinSetOpPROP.Hom m n},
      Q f → Q g → Q (FinSetOpPROP.comp f g))
    (hsplit : ∀ a : ℕ, Q (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id a)))
    (hcounit : ∀ a : ℕ, Q (FinSetOpPROP.tensor FinSetOpPROP.counit0 (FinSetOpPROP.id a))) :
    ∀ {m n : ℕ} (f : FinSetOpPROP.Hom m n), Q f := by
  intro m n f
  exact FinSetPROP.induction_layer (fun {a b} g => Q (g : FinSetOpPROP.Hom b a))
    (fun e => hperm e.symm)
    (fun hf hg => hcomp hg hf)
    hsplit
    hcounit f

/-! ### The Spider Theorem (Universal Property of `CospanFinSetPROP`) -/

namespace CospanFinSetPROP

/-- Representative-level right composition compatibility helper. -/
theorem compatible_comp_right_rep {P Q : PROP.{0}} {R : PROP.{u}} (L : DistributiveLaw P Q)
    (F : PROPFunctor P R) (G : PROPFunctor Q R)
    {m k l n r : ℕ} (g : Q.Hom m k) (f₁ : P.Hom k l) (f₂ : P.Hom l n)
    (f' : P.Hom m r) (g' : Q.Hom r l)
    (hswap : L.swap g f₁ = ComposeHom.mk f' g')
    (h₁ : L.Compatible F G g f₁)
    (h₂ : L.Compatible F G g' f₂) :
    L.Compatible F G g (P.comp f₁ f₂) := by
  unfold DistributiveLaw.Compatible at h₁ h₂ ⊢
  rw [L.swap_comp_right g f₁ f₂ f' g' hswap, ComposeHom.evalPair_preCompP, ← h₂]
  rw [F.map_comp, ← R.assoc, h₁, hswap, ComposeHom.evalPair_mk, R.assoc]

private theorem homCast_finSet_apply {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : FinSetPROP.Hom a₁ b₁) (x : Fin a₂) :
    (homCast (Hom := FinSetPROP.Hom) ha hb f : Fin a₂ → Fin b₂) x =
      Fin.cast hb ((f : Fin a₁ → Fin b₁) (Fin.cast ha.symm x)) := by
  subst ha; subst hb; rfl

private theorem homCast_finSetOp_apply {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (f : FinSetOpPROP.Hom a₁ b₁) (x : Fin b₂) :
    (homCast (Hom := FinSetOpPROP.Hom) ha hb f : Fin b₂ → Fin a₂) x =
      Fin.cast ha ((f : Fin b₁ → Fin a₁) (Fin.cast hb.symm x)) := by
  subst ha; subst hb; rfl

/-- Left-layer `split2 ⊗ id a` is compatible with ANY `f : Fin (2 + a) → Fin n`. -/
private theorem compatible_split2_tensor_id {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (a : ℕ) {n : ℕ} (f : FinSetPROP.Hom (2 + a) n) :
    cospanDistLaw.Compatible
      (FinSetPROP.elim F.toCommMonInPROP) (FinSetOpPROP.elim F.toCommComonInPROP)
      (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id a)) f := by
  set FM := FinSetPROP.elim F.toCommMonInPROP
  set FC := FinSetOpPROP.elim F.toCommComonInPROP
  have hspec : cospanDistLaw.Compatible FM FC FinSetOpPROP.split2 FinSetPROP.merge2 := by
    unfold DistributiveLaw.Compatible
    change P.comp (FC.map FinSetOpPROP.split2) (FM.map FinSetPROP.merge2) =
      ComposeHom.evalPair FM FC (cospanSwap FinSetOpPROP.split2 FinSetPROP.merge2)
    rw [swap_split2_merge2, ComposeHom.evalPair_mk, FinSetOpPROP.elim_map_split2,
      FinSetPROP.elim_map_merge2, FM.map_id, FC.map_id, P.id_comp, F.special]
  have hfrob : cospanDistLaw.Compatible FM FC
      (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
      (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2) := by
    unfold DistributiveLaw.Compatible
    change P.comp (FC.map (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) :
          FinSetOpPROP.Hom 2 3))
        (FM.map (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 :
          FinSetPROP.Hom 3 2)) =
      ComposeHom.evalPair FM FC
        (cospanSwap (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) :
            FinSetOpPROP.Hom 2 3)
          (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2))
    rw [swap_frob_left, ComposeHom.evalPair_mk, FC.map_tensor, FM.map_tensor,
      FC.map_id, FM.map_id, FinSetOpPROP.elim_map_split2, FinSetPROP.elim_map_merge2, F.frob_left]
  by_cases h01 : f 0 = f 1
  · -- Case 1: `f 0 = f 1`, so `f` factors through `merge2 ⊗ id a` (uses `F.special`).
    let f' : FinSetPROP.Hom (1 + a) n :=
      Fin.addCases (fun _ => f 0) (fun i => f (Fin.natAdd 2 i))
    have hfac : f = FinSetPROP.comp (FinSetPROP.tensor FinSetPROP.merge2 (FinSetPROP.id a)) f' := by
      let mg : Fin 2 → Fin 1 := fun _ => 0
      funext x
      change f x = f' (finFunTensor mg (id : Fin a → Fin a) x)
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [finFunTensor_apply_castAdd]
        fin_cases i
        · simp only [f', mg, Fin.addCases_left]
          congr 1
        · simp only [f', mg, Fin.addCases_left, h01]
          congr 1
          apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + a)]
      · rw [finFunTensor_apply_natAdd]
        simp [f']
    rw [hfac]
    have hswap : cospanDistLaw.swap
        (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id a))
        (FinSetPROP.tensor FinSetPROP.merge2 (FinSetPROP.id a)) =
        ComposeHom.mk (FinSetPROP.id (1 + a)) (FinSetOpPROP.id (1 + a)) := by
      rw [cospanDistLaw.swap_tensor]
      change ComposeHom.tensor (cospanSwap FinSetOpPROP.split2 FinSetPROP.merge2)
          (cospanSwap (FinSetOpPROP.id a) (FinSetPROP.id a)) = _
      have hidA : cospanSwap (FinSetOpPROP.id a) (FinSetPROP.id a) =
          ComposeHom.inl (FinSetPROP.id a) := cospanDistLaw.swap_id_left (FinSetPROP.id a)
      rw [swap_split2_merge2, hidA]
      simp [ComposeHom.inl, FinSetPROP.tensor_id, FinSetOpPROP.tensor_id]
    exact compatible_comp_right_rep cospanDistLaw FM FC _ _ f' _ _ hswap
      (cospanDistLaw.compatible_tensor FM FC _ _ _ _ hspec
        (cospanDistLaw.compatible_id_left FM FC _))
      (cospanDistLaw.compatible_id_left FM FC f')
  · -- Case 2: `f 0 ≠ f 1`, so `n ≥ 2` and `f` factors via two `frob_left` steps.
    have hn2 : 2 ≤ n := by
      by_contra hlt
      push Not at hlt
      have : f 0 = f 1 := by omega
      exact h01 this
    obtain ⟨b, rfl⟩ : ∃ b, n = 2 + b := ⟨n - 2, by omega⟩
    -- Build a bijection `e : Fin (2 + b) ≃ Fin (2 + b)` with `e (f 1) = 0` and `e (f 0) = 1`.
    let e₁ : Equiv.Perm (Fin (2 + b)) := Equiv.swap (f 1) 0
    let y₀ : Fin (2 + b) := e₁ (f 0)
    have hy₀ : y₀ ≠ 0 := by
      intro h
      have : f 0 = f 1 := e₁.injective (by simpa [y₀, e₁] using h)
      exact h01 this
    let e : Equiv.Perm (Fin (2 + b)) := e₁.trans (Equiv.swap y₀ 1)
    have h01_ne : (0 : Fin (2 + b)) ≠ 1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + b)] at hv
    have he1 : e (f 1) = 0 := by
      dsimp only [e, Equiv.trans_apply]
      have h1 : e₁ (f 1) = 0 := Equiv.swap_apply_left (f 1) 0
      rw [h1, Equiv.swap_apply_of_ne_of_ne hy₀.symm h01_ne]
    have he0 : e (f 0) = 1 := by
      dsimp only [e, Equiv.trans_apply]
      exact Equiv.swap_apply_left y₀ 1
    let g_f : FinSetPROP.Hom (2 + a) (2 + b) := FinSetPROP.comp f (e : Fin (2 + b) → Fin (2 + b))
    have hf_eq : f = FinSetPROP.comp g_f ((PermPROP.elim FinSetPROP).map e.symm) := by
      change f = FinSetPROP.comp g_f (PermPROP.elimMap FinSetPROP e.symm)
      rw [permPROP_elim_finSetPROP_map]
      funext x
      change f x = e.symm (e (f x))
      rw [Equiv.symm_apply_apply]
    rw [hf_eq]
    apply cospanDistLaw.compatible_perm_right FM FC _ g_f e.symm
    -- Now `g_f 0 = 1` and `g_f 1 = 0`. Factor `g_f = (id 2 ⊗ f_rest) ≫ step1 ≫ step2`.
    let f_rest : FinSetPROP.Hom a (2 + b) := fun i => g_f (Fin.natAdd 2 i)
    let step1 : FinSetPROP.Hom (2 + (2 + b)) (2 + (1 + b)) :=
      homCast (by omega) (by omega)
        (FinSetPROP.tensor
          (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2)
          (FinSetPROP.id (1 + b)))
    let step2 : FinSetPROP.Hom (2 + (1 + b)) (2 + b) :=
      homCast (by omega) (by omega)
        (FinSetPROP.tensor
          (FinSetPROP.comp
            (FinSetPROP.tensor (FinSetPROP.braid 1 1) (FinSetPROP.id 1) : FinSetPROP.Hom 3 3)
            (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2))
          (FinSetPROP.id b))
    have hg_fac : g_f = FinSetPROP.comp (FinSetPROP.tensor (FinSetPROP.id 2) f_rest)
        (FinSetPROP.comp step1 step2) := by
      let g_fn : Fin (2 + a) → Fin (2 + b) := g_f
      let f_r : Fin a → Fin (2 + b) := f_rest
      let mg : Fin 2 → Fin 1 := fun _ => 0
      have hstep1 : ∀ y : Fin (2 + (2 + b)), ((step1 : Fin _ → Fin _) y).val =
          if y.val = 0 then 0 else if y.val ≤ 2 then 1 else y.val - 1 := by
        intro y
        dsimp only [step1]
        rw [homCast_finSet_apply]
        change (Fin.cast _ (finFunTensor (finFunTensor id mg) id (Fin.cast _ y))).val = _
        simp only [Fin.val_cast, finFunTensor_apply_val, id_eq, mg]
        split_ifs <;> omega
      have hstep2 : ∀ z : Fin (2 + (1 + b)), ((step2 : Fin _ → Fin _) z).val =
          if z.val = 0 then 1 else if z.val = 1 then 0 else if z.val = 2 then 1 else z.val - 1 := by
        intro z
        dsimp only [step2]
        rw [homCast_finSet_apply]
        let br1 : Fin 2 → Fin 2 := finEquivBraid 1 1
        let inner : Fin 3 → Fin 2 :=
          fun w => finFunTensor (id : Fin 1 → Fin 1) mg
            (finFunTensor br1 (id : Fin 1 → Fin 1) w : Fin 3)
        have hinner : ∀ w : Fin 3, (inner w).val = if w.val = 1 then 0 else 1 := by
          intro w; fin_cases w <;> decide
        change (Fin.cast _ (finFunTensor inner id (Fin.cast _ z))).val = _
        simp only [Fin.val_cast, finFunTensor_apply_val, id_eq]
        by_cases hz : z.val < 3
        · simp only [hz, ↓reduceDIte, hinner]; split_ifs <;> omega
        · simp only [hz, ↓reduceDIte]; split_ifs <;> omega
      funext x
      apply Fin.ext
      change (g_fn x).val = ((step2 : Fin _ → Fin _) ((step1 : Fin _ → Fin _)
        (finFunTensor id f_r x))).val
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [finFunTensor_apply_castAdd, id_eq, hstep2, hstep1]
        fin_cases i
        · have hc0 : Fin.castAdd a (0 : Fin 2) = (0 : Fin (2 + a)) := Fin.ext rfl
          have hg0 : g_fn (Fin.castAdd a (0 : Fin 2)) = 1 := by rw [hc0]; exact he0
          change (g_fn (Fin.castAdd a (0 : Fin 2))).val = _
          rw [hg0]
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + b)]
        · have hc1 : Fin.castAdd a (1 : Fin 2) = (1 : Fin (2 + a)) := by
            apply Fin.ext; simp [Nat.mod_eq_of_lt (by omega : 1 < 2 + a)]
          have hg1 : g_fn (Fin.castAdd a (1 : Fin 2)) = 0 := by rw [hc1]; exact he1
          change (g_fn (Fin.castAdd a (1 : Fin 2))).val = _
          rw [hg1]
          simp
      · rw [finFunTensor_apply_natAdd, hstep2, hstep1]
        have hvn : (Fin.natAdd 2 (f_r j)).val = 2 + (f_r j).val := Fin.val_natAdd 2 (f_r j)
        rw [hvn]
        change (f_r j).val = _
        rcases (f_r j).val with _ | _ | v
        · rfl
        · rfl
        · simp [Nat.add_comm]; omega
    rw [hg_fac]
    -- Step A: `split2 ⊗ id a` past `id 2 ⊗ f_rest`.
    have hswapA : cospanDistLaw.swap
        (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id a))
        (FinSetPROP.tensor (FinSetPROP.id 2) f_rest) =
        ComposeHom.mk (FinSetPROP.tensor (FinSetPROP.id 1) f_rest)
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (2 + b))) := by
      rw [cospanDistLaw.swap_tensor, cospanDistLaw.swap_id_right, cospanDistLaw.swap_id_left]
      rfl
    have hcompatA : cospanDistLaw.Compatible FM FC
        (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id a))
        (FinSetPROP.tensor (FinSetPROP.id 2) f_rest) :=
      cospanDistLaw.compatible_tensor FM FC _ _ _ _
        (cospanDistLaw.compatible_id_right FM FC _)
        (cospanDistLaw.compatible_id_left FM FC _)
    refine compatible_comp_right_rep cospanDistLaw FM FC _ _ _ _ _ hswapA hcompatA ?_
    -- Step B: `split2 ⊗ id (2 + b)` past `step1`.
    let sp : Fin 2 → Fin 1 := fun _ => 0
    have hsplitB : FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (2 + b)) =
        homCast (by omega) (by omega)
          (FinSetOpPROP.tensor
            (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
            (FinSetOpPROP.id (1 + b))) := by
      funext x
      apply Fin.ext
      rw [homCast_finSetOp_apply]
      change (finFunTensor sp id x).val =
        (Fin.cast _ (finFunTensor (finFunTensor sp id) id (Fin.cast _ x))).val
      simp only [Fin.val_cast, finFunTensor_apply_val, id_eq, sp]
      split_ifs <;> omega
    have hswapB : cospanDistLaw.swap
        (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (2 + b))) step1 =
        ComposeHom.mk
          (homCast (by omega) (by omega)
            (FinSetPROP.tensor FinSetPROP.merge2 (FinSetPROP.id (1 + b))))
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (1 + b))) := by
      rw [hsplitB]
      dsimp only [step1]
      have hcastS : ∀ {m₁ m₂ k₁ k₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hk : k₁ = k₂) (hn : n₁ = n₂)
          (u : FinSetOpPROP.Hom m₁ k₁) (v : FinSetPROP.Hom k₁ n₁),
          cospanDistLaw.swap (homCast hm hk u) (homCast hk hn v) =
            homCast (Hom := ComposeHom FinSetPROP FinSetOpPROP) hm hn (cospanDistLaw.swap u v) := by
        rintro _ _ _ _ _ _ rfl rfl rfl u v; rfl
      have hidSwap : cospanSwap (FinSetOpPROP.id (1 + b)) (FinSetPROP.id (1 + b)) =
          ComposeHom.inl (FinSetPROP.id (1 + b)) :=
        cospanDistLaw.swap_id_left (FinSetPROP.id (1 + b))
      rw [hcastS, cospanDistLaw.swap_tensor]
      change homCast _ _ (ComposeHom.tensor
          (cospanSwap
            (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
            (FinSetPROP.tensor (FinSetPROP.id 1) FinSetPROP.merge2 : FinSetPROP.Hom 3 2))
          (cospanSwap (FinSetOpPROP.id (1 + b)) (FinSetPROP.id (1 + b)))) = _
      rw [swap_frob_left, hidSwap]
      simp only [ComposeHom.inl, ComposeHom.tensor_mk, ComposeHom.homCast_mk, homCast_rfl]
    have hcompatB : cospanDistLaw.Compatible FM FC
        (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (2 + b))) step1 := by
      rw [hsplitB]
      exact cospanDistLaw.compatible_homCast FM FC (by omega) (by omega) (by omega) _ _
        (cospanDistLaw.compatible_tensor FM FC _ _ _ _ hfrob
          (cospanDistLaw.compatible_id_left FM FC _))
    refine compatible_comp_right_rep cospanDistLaw FM FC _ _ _ _ _ hswapB hcompatB ?_
    -- Step C: `split2 ⊗ id (1 + b)` past `step2`.
    have hsplitC : FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id (1 + b)) =
        homCast (by omega) (by omega)
          (FinSetOpPROP.tensor
            (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
            (FinSetOpPROP.id b)) := by
      funext x
      apply Fin.ext
      rw [homCast_finSetOp_apply]
      change (finFunTensor sp id x).val =
        (Fin.cast _ (finFunTensor (finFunTensor sp id) id (Fin.cast _ x))).val
      simp only [Fin.val_cast, finFunTensor_apply_val, id_eq, sp]
      split_ifs <;> omega
    rw [hsplitC]
    apply cospanDistLaw.compatible_homCast FM FC (by omega) (by omega) (by omega)
    apply cospanDistLaw.compatible_tensor FM FC
    · -- `Compatible (split2 ⊗ id 1) ((braid 1 1 ⊗ id 1) ≫ (id 1 ⊗ merge2))`
      let br3 : Fin 3 ≃ Fin 3 := finEquivTensor (finEquivBraid 1 1) (Equiv.refl (Fin 1))
      have hsp : FinSetOpPROP.comp FinSetOpPROP.split2 (FinSetOpPROP.braid 1 1) =
          FinSetOpPROP.split2 := FinSetOpPROP.commComon.comul_comm
      have hbr_op : FinSetOpPROP.comp
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
          (FinSetOpPROP.tensor (FinSetOpPROP.braid 1 1) (FinSetOpPROP.id 1) :
            FinSetOpPROP.Hom 3 3) =
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3) := by
        rw [FinSetOpPROP.tensor_comp, hsp, FinSetOpPROP.id_comp]
      have hbr_eq : (FinSetPROP.tensor (FinSetPROP.braid 1 1) (FinSetPROP.id 1) :
          FinSetPROP.Hom 3 3) =
          FinSetPROP.comp (FinSetPROP.id 3) ((PermPROP.elim FinSetPROP).map br3) := by
        rw [FinSetPROP.id_comp]
        change FinSetPROP.tensor (FinSetPROP.braid 1 1) (FinSetPROP.id 1) =
          PermPROP.elimMap FinSetPROP br3
        rw [permElimMap_tensor, permElimMap_braid, permElimMap_refl]
      have hswap_br : cospanDistLaw.swap
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
          (FinSetPROP.tensor (FinSetPROP.braid 1 1) (FinSetPROP.id 1) : FinSetPROP.Hom 3 3) =
          ComposeHom.mk (FinSetPROP.id 2)
            (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) :
              FinSetOpPROP.Hom 2 3) := by
        rw [hbr_eq, cospanDistLaw.swap_perm_right, cospanDistLaw.swap_id_right]
        change ComposeHom.mk (FinSetPROP.id 2)
            (FinSetOpPROP.comp
              (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
              (PermPROP.elimMap FinSetOpPROP br3)) = _
        rw [permElimMap_tensor, permElimMap_braid, permElimMap_refl, hbr_op]
      have hcompat_br : cospanDistLaw.Compatible FM FC
          (FinSetOpPROP.tensor FinSetOpPROP.split2 (FinSetOpPROP.id 1) : FinSetOpPROP.Hom 2 3)
          (FinSetPROP.tensor (FinSetPROP.braid 1 1) (FinSetPROP.id 1) : FinSetPROP.Hom 3 3) := by
        rw [hbr_eq]
        exact cospanDistLaw.compatible_perm_right FM FC _ _ br3
          (cospanDistLaw.compatible_id_right FM FC _)
      exact compatible_comp_right_rep cospanDistLaw FM FC _ _ _ _ _ hswap_br hcompat_br hfrob
    · exact cospanDistLaw.compatible_id_left FM FC _

/-- Full distributive law compatibility for any `SpecialCommFrobInPROP P`. -/
theorem compatible_of_specialCommFrob {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {m k n : ℕ} (g : FinSetOpPROP.Hom m k) (f : FinSetPROP.Hom k n) :
    cospanDistLaw.Compatible
      (FinSetPROP.elim F.toCommMonInPROP) (FinSetOpPROP.elim F.toCommComonInPROP) g f := by
  set FM := FinSetPROP.elim F.toCommMonInPROP
  set FC := FinSetOpPROP.elim F.toCommComonInPROP
  revert n f
  refine FinSetOpPROP.induction_layer
    (fun {a b} g' => ∀ {n} (f' : FinSetPROP.Hom b n), cospanDistLaw.Compatible FM FC g' f')
    (fun e n f' => by
      have h : (e.symm : Fin _ → Fin _) =
          FinSetOpPROP.comp ((PermPROP.elim FinSetOpPROP).map e) (FinSetOpPROP.id _) := by
        rw [FinSetOpPROP.comp_id]
        exact (permPROP_elim_finSetOpPROP_map e).symm
      rw [h]
      exact cospanDistLaw.compatible_perm_left FM FC e _ f'
        (cospanDistLaw.compatible_id_left FM FC f'))
    (fun ih₁ ih₂ n f' => cospanDistLaw.compatible_comp_left FM FC _ _ f' ih₁ (ih₂ f'))
    (fun a n f' => compatible_split2_tensor_id F a f')
    (fun a n f' => by
      have hf' : f' = homCast rfl (Nat.zero_add n)
          (FinSetPROP.tensor (FinSetPROP.id 0) (homCast (Nat.zero_add a) rfl f')) := by
        let f0 : Fin (0 + a) → Fin n := f'
        funext x
        apply Fin.ext
        change (f0 x).val =
          (homCast (Hom := fun u v => Fin u → Fin v) rfl (Nat.zero_add n)
            (finFunTensor id (homCast (Hom := fun u v => Fin u → Fin v) (Nat.zero_add a) rfl f0))
            x).val
        rw [homCast_finFun]
        simp [finFunTensor_apply_val, homCast_finFun]
      rw [hf']
      exact cospanDistLaw.compatible_homCast FM FC rfl rfl (Nat.zero_add n)
        _ _ (cospanDistLaw.compatible_tensor FM FC _ _ _ _
          (cospanDistLaw.compatible_id_right FM FC _)
          (cospanDistLaw.compatible_id_left FM FC _)))
    g

/-- **Spider Theorem (Existence)**: for any special commutative Frobenius algebra `F` in a PROP
`P`, there is a canonical `PROPFunctor CospanFinSetPROP.toPROP P` sending `merge2 ↦ F.μ`,
`unit0 ↦ F.η`, `split2 ↦ F.δ`, `counit0 ↦ F.ε`. -/
noncomputable def elim {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    PROPFunctor CospanFinSetPROP.toPROP P :=
  ComposePROP.lift cospanDistLaw
    (FinSetPROP.elim F.toCommMonInPROP)
    (FinSetOpPROP.elim F.toCommComonInPROP)
    (fun g f => compatible_of_specialCommFrob F g f)

@[simp]
theorem elim_map_merge2 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    (elim F).map merge2 = F.μ := by
  change ComposeHom.evalPair _ _ (ComposeHom.inl FinSetPROP.merge2) = F.μ
  rw [ComposeHom.evalPair_inl, FinSetPROP.elim_map_merge2]

@[simp]
theorem elim_map_unit0 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    (elim F).map unit0 = F.η := by
  change ComposeHom.evalPair _ _ (ComposeHom.inl FinSetPROP.unit0) = F.η
  rw [ComposeHom.evalPair_inl, FinSetPROP.elim_map_unit0]

@[simp]
theorem elim_map_split2 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    (elim F).map split2 = F.δ := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetOpPROP.split2) = F.δ
  rw [ComposeHom.evalPair_inr, FinSetOpPROP.elim_map_split2]

@[simp]
theorem elim_map_counit0 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    (elim F).map counit0 = F.ε := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetOpPROP.counit0) = F.ε
  rw [ComposeHom.evalPair_inr, FinSetOpPROP.elim_map_counit0]

/-- **Spider Theorem (Uniqueness)**: `CospanFinSetPROP.elim F` is the unique `PROPFunctor`
from `CospanFinSetPROP` to `P` preserving the four Frobenius generators. -/
theorem elim_unique {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (H : PROPFunctor CospanFinSetPROP.toPROP P)
    (hμ : H.map merge2 = F.μ) (hη : H.map unit0 = F.η)
    (hδ : H.map split2 = F.δ) (hε : H.map counit0 = F.ε) :
    H = elim F := by
  apply ComposePROP.lift_unique
  · exact FinSetPROP.elim_unique F.toCommMonInPROP (inl.comp H) hμ hη
  · exact FinSetOpPROP.elim_unique F.toCommComonInPROP (inr.comp H) hδ hε

/-- **Dagger Spider Theorem (Existence)**: for any `SpecialCommDaggerFrobInPROP D`,
`CospanFinSetPROP.elim` upgrades to a `DaggerPROPFunctor CospanFinSetPROP D`. -/
noncomputable def elimDagger {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D) :
    DaggerPROPFunctor CospanFinSetPROP D where
  toPROPFunctor := elim F.toSpecialCommFrobInPROP
  map_dagger {m n} c := by
    have hMdag : ∀ {a b : ℕ} (f : FinSetPROP.Hom a b),
        D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map f) =
          (FinSetOpPROP.elim F.toCommComonInPROP).map (f : FinSetOpPROP.Hom b a) := by
      let H : PROPFunctor FinSetOpPROP D.toPROP :=
        { map := fun {a b} f =>
            D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map (f : FinSetPROP.Hom b a))
          map_id := fun k => by
            change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id k)) = D.id k
            rw [(FinSetPROP.elim _).map_id, D.dagger_id]
          map_comp := fun {a b c} f g => by
            let f' : FinSetPROP.Hom b a := f
            let g' : FinSetPROP.Hom c b := g
            change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.comp g' f')) =
              D.comp (D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map f'))
                (D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map g'))
            rw [(FinSetPROP.elim _).map_comp, D.dagger_comp]
          map_tensor := fun {a₁ b₁ a₂ b₂} f g => by
            let f' : FinSetPROP.Hom b₁ a₁ := f
            let g' : FinSetPROP.Hom b₂ a₂ := g
            change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.tensor f' g')) =
              D.tensor (D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map f'))
                (D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map g'))
            rw [(FinSetPROP.elim _).map_tensor, D.dagger_tensor]
          map_braid := fun a b => by
            change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.braid b a)) =
              D.braid a b
            rw [(FinSetPROP.elim _).map_braid, D.dagger_braid] }
      have hH : H = FinSetOpPROP.elim F.toCommComonInPROP := by
        apply FinSetOpPROP.elim_unique
        · change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map FinSetPROP.merge2) = F.δ
          rw [FinSetPROP.elim_map_merge2, F.dagger_μ]
        · change D.dagger ((FinSetPROP.elim F.toCommMonInPROP).map FinSetPROP.unit0) = F.ε
          rw [FinSetPROP.elim_map_unit0, F.dagger_η]
      intro a b f
      exact congrArg (fun K : PROPFunctor FinSetOpPROP D.toPROP => K.map f) hH
    induction c using ComposeHom.ind with
    | h f g =>
      let g' : FinSetPROP.Hom n _ := g
      let f' : FinSetOpPROP.Hom _ m := f
      change ComposeHom.evalPair (FinSetPROP.elim F.toCommMonInPROP)
          (FinSetOpPROP.elim F.toCommComonInPROP) (ComposeHom.mk g' f') =
        D.dagger (D.comp ((FinSetPROP.elim F.toCommMonInPROP).map f)
          ((FinSetOpPROP.elim F.toCommComonInPROP).map g))
      rw [ComposeHom.evalPair_mk, D.dagger_comp, hMdag f, ← hMdag g', D.dagger_dagger]

/-- **Dagger Spider Theorem (Uniqueness)**: `elimDagger F` is the unique `DaggerPROPFunctor`
sending `merge2 ↦ F.μ` and `unit0 ↦ F.η`. -/
theorem elimDagger_unique {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (H : DaggerPROPFunctor CospanFinSetPROP D)
    (hμ : H.map merge2 = F.μ) (hη : H.map unit0 = F.η) :
    H = elimDagger F := by
  have hδ : H.map split2 = F.δ := by
    have h : split2 = CospanFinSetPROP.dagger merge2 := rfl
    rw [h, H.map_dagger, hμ, F.dagger_μ]
  have hε : H.map counit0 = F.ε := by
    have h : counit0 = CospanFinSetPROP.dagger unit0 := rfl
    rw [h, H.map_dagger, hη, F.dagger_η]
  have hto : H.toPROPFunctor = (elimDagger F).toPROPFunctor :=
    elim_unique F.toSpecialCommFrobInPROP H.toPROPFunctor hμ hη hδ hε
  cases H
  congr

/-! ### Concrete Spider Fusion and Disconnected Bone Preservation -/

/-- The `(m, n)` spider cospan `Fin m → Fin 1 ← Fin n` in `CospanFinSetPROP`. -/
def spiderCospan (m n : ℕ) : CospanFinSetPROP.Hom m n :=
  ofCospan (fun _ : Fin m => (0 : Fin 1)) (fun _ : Fin n => (0 : Fin 1))

theorem elim_map_spiderCospan {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (m n : ℕ) :
    (elim F).map (spiderCospan m n) = F.spider m n := by
  change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (fun _ : Fin m => (0 : Fin 1)))
      ((FinSetOpPROP.elim F.toCommComonInPROP).map (fun _ : Fin n => (0 : Fin 1))) =
    P.comp (FinSetPROP.mergeN F.toCommMonInPROP m)
      (SpecialCommFrobInPROP.splitN F.toCommComonInPROP n)
  let z : ∀ k : ℕ, FinSetPROP.Hom k 1 := fun _ _ => 0
  have hmerge : ∀ {R : PROP.{u}} (M : CommMonInPROP R) (k : ℕ),
      (FinSetPROP.elim M).map (z k) = FinSetPROP.mergeN M k := by
    intro R M k
    induction k with
    | zero =>
      have h0 : z 0 = FinSetPROP.unit0 := funext fun x => x.elim0
      rw [h0, FinSetPROP.elim_map_unit0]
      rfl
    | succ k ih =>
      have hfac : z (k + 1) =
          FinSetPROP.comp (FinSetPROP.tensor (z k) (FinSetPROP.id 1)) FinSetPROP.merge2 := by
        funext _; rfl
      rw [hfac, (FinSetPROP.elim M).map_comp, (FinSetPROP.elim M).map_tensor, ih,
        (FinSetPROP.elim M).map_id, FinSetPROP.elim_map_merge2]
      rfl
  rw [hmerge F.toCommMonInPROP m]
  exact congrArg (P.comp _) (hmerge F.toCommComonInPROP.toOp n)

/-- **Concrete Spider Fusion**: for any `k ≥ 1`, composing an `(m, k)` spider with a `(k, n)`
spider along `k` wires fuses into a single `(m, n)` spider. -/
theorem spider_fusion {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    {m k n : ℕ} (hk : 0 < k) :
    P.comp (F.spider m k) (F.spider k n) = F.spider m n := by
  rw [← elim_map_spiderCospan F m k, ← elim_map_spiderCospan F k n,
    ← elim_map_spiderCospan F m n, ← (elim F).map_comp]
  congr 1
  change ComposeHom.preCompP (fun _ : Fin m => (0 : Fin 1))
      (ComposeHom.postCompQ (fun _ : Fin n => (0 : Fin 1))
        (cospanSwap (fun _ : Fin k => (0 : Fin 1)) (fun _ : Fin k => (0 : Fin 1)))) =
    spiderCospan m n
  have hpo : IsPushout (fun _ : Fin k => (0 : Fin 1)) (fun _ : Fin k => (0 : Fin 1))
      (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro s u v huv
    refine ⟨u, ⟨fun i => by have hi := Fin.eq_zero i; subst hi; rfl, fun j => by
      have hj : j = 0 := Fin.eq_zero j; subst hj
      exact huv ⟨0, hk⟩⟩, fun h ⟨hl, _⟩ => funext fun x => by
        have hx := Fin.eq_zero x; subst hx; exact hl 0⟩
  rw [← mk_eq_cospanSwap_of_isPushout _ _ _ _ hpo]
  rfl

/-- Disconnected closed bone preservation: composing `spider m 0` with `spider 0 n` along `0`
wires does NOT fuse into a single spider — it yields a cospan with apex of cardinality `2`
(two separate connected components), and for `m = n = 0` it yields `bone ⊗ bone ≠ bone`. -/
theorem spiderCospan_zero_comp (m n : ℕ) :
    CospanFinSetPROP.comp (spiderCospan m 0) (spiderCospan 0 n) =
      ofCospan (fun _ : Fin m => (0 : Fin 2)) (fun _ : Fin n => (1 : Fin 2)) := by
  change ComposeHom.preCompP (fun _ : Fin m => (0 : Fin 1))
      (ComposeHom.postCompQ (fun _ : Fin n => (0 : Fin 1))
        (cospanSwap (fun _ : Fin 0 => (0 : Fin 1)) (fun _ : Fin 0 => (0 : Fin 1)))) = _
  have hpo : IsPushout (fun _ : Fin 0 => (0 : Fin 1)) (fun _ : Fin 0 => (0 : Fin 1))
      (fun _ : Fin 1 => (0 : Fin 2)) (fun _ : Fin 1 => (1 : Fin 2)) := by
    refine ⟨fun x => x.elim0, ?_⟩
    intro s u v _
    refine ⟨fun i => if i = 0 then u 0 else v 0,
      ⟨fun i => by have hi := Fin.eq_zero i; subst hi; rfl,
       fun j => by have hj := Fin.eq_zero j; subst hj; rfl⟩,
      fun h ⟨hl, hr⟩ => by
        funext i
        fin_cases i
        · exact hl 0
        · exact hr 0⟩
  rw [← mk_eq_cospanSwap_of_isPushout _ _ _ _ hpo]
  rfl

theorem commDaggerFrob_bone_eq :
    CospanFinSetPROP.commDaggerFrob.bone = spiderCospan 0 0 := by
  change cospanDistLaw.compHom (ComposeHom.inl FinSetPROP.unit0)
    (ComposeHom.inr FinSetOpPROP.counit0) = spiderCospan 0 0
  rw [cospanDistLaw.compHom_inl_left]
  simp only [ComposeHom.inr, ComposeHom.preCompP_mk, FinSetPROP.comp_id]
  have h1 : FinSetPROP.unit0 = (fun _ : Fin 0 => (0 : Fin 1)) := funext fun x => x.elim0
  have h2 : FinSetOpPROP.counit0 = (fun _ : Fin 0 => (0 : Fin 1)) := funext fun x => x.elim0
  rw [h1, h2]
  rfl

/-- In `CospanFinSetPROP`, the closed bone `bone = η ≫ ε` is strictly distinct from the empty
diagram `id 0` (its apex has cardinality `1 ≠ 0`), and `bone ≫ bone` has apex cardinality `2 ≠ 1`.
-/
theorem bone_ne_id_zero :
    CospanFinSetPROP.commDaggerFrob.bone ≠ CospanFinSetPROP.id 0 := by
  rw [commDaggerFrob_bone_eq]
  intro h
  obtain ⟨e, _, _⟩ := cospan_exact h
  have hcard := Fintype.card_congr e
  simp at hcard

theorem bone_comp_bone_ne_bone :
    CospanFinSetPROP.comp CospanFinSetPROP.commDaggerFrob.bone
        CospanFinSetPROP.commDaggerFrob.bone ≠
      CospanFinSetPROP.commDaggerFrob.bone := by
  rw [commDaggerFrob_bone_eq, spiderCospan_zero_comp]
  intro h
  obtain ⟨e, _, _⟩ := cospan_exact h
  have hcard := Fintype.card_congr e
  simp at hcard

end CospanFinSetPROP

end CoherenceTheorems
