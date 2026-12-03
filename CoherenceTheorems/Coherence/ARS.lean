/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Logic.Relation
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Coherence.Hypergraph.DPO

/-!
# Abstract Rewriting Systems, Newman's Lemma, Hindley–Rosen Lemma, and Completeness Bridges

This file develops the theory of Abstract Rewriting Systems (ARS) and bridges confluence and
termination results to semantic completeness for PROPs and DPOI hypergraph rewriting:

* **Core ARS predicates**: `Joinable`, `Diamond`, `SemiConfluent`, `Confluent`,
  `LocallyConfluent`, `ChurchRosser`, `Terminating`, `NormalForm`, `HasNormalForm`, and `Commute`.
* **Classical rewriting theorems**:
  - Strip lemma (`diamond_strip`, `diamond_imp_semiConfluent`, `semiConfluent_iff_confluent`,
    `diamond_imp_confluent`),
  - Church–Rosser theorem (`confluent_iff_churchRosser`),
  - Subrelation / parallel-step confluence transfer (`confluent_of_subrelation`),
  - Normal-form uniqueness and existence (`normalForm_reflTransGen_eq`,
    `unique_normalForm_of_confluent`, `exists_normalForm_of_terminating`),
  - **Newman's Lemma** (`newman_lemma`) and unique normal forms
    (`existsUnique_normalForm_of_terminating_locallyConfluent`, `normalFormOf`),
  - Termination via well-founded measures (`terminating_of_invImage`, `terminating_of_measure`),
  - **Hindley–Rosen Lemma** (`hindley_rosen_lemma`, `commute_of_step_commute`).
* **Completeness-by-rewriting bridges**:
  - Generic rewriting completeness (`eq_of_rewriting_normalForm`,
    `eq_of_rewriting_normalForm_upTo`, `confluent_of_terminating_sem_inj`),
  - PROP functor faithfulness via rewriting (`prop_faithful_of_rewriting`,
    `prop_faithful_of_rewriting_upTo`),
  - DPOI hypergraph rewriting specialization (`DPOIStepQuot`, `dpoiStepQuot_sound`,
    `dpoi_complete_of_rewriting`, `dpoi_faithful_of_rewriting`,
    `dpoi_raw_complete_of_rewriting`, `dpoiStar_joinable_of_rewriting`).
-/

@[expose] public section

universe u v w u₁ u₂ u₃

namespace CoherenceTheorems

namespace ARS

/-! ### Section 1: Core ARS Definitions -/

section Core

variable {α : Type u}

/-- Two elements `a` and `b` are joinable under `r` if they admit a common `r*`-reduct. -/
def Joinable (r : α → α → Prop) (a b : α) : Prop :=
  ∃ c, Relation.ReflTransGen r a c ∧ Relation.ReflTransGen r b c

/-- A relation `r` has the diamond property if every single-step divergence closes in one step. -/
def Diamond (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → ∃ d, r b d ∧ r c d

/-- A relation `r` is semi-confluent if a single step and a multi-step divergence are joinable. -/
def SemiConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → Relation.ReflTransGen r a c → Joinable r b c

/-- A relation `r` is confluent if every `r*`-divergence is joinable. -/
def Confluent (r : α → α → Prop) : Prop :=
  ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen r a c → Joinable r b c

/-- A relation `r` is locally confluent if every single-step divergence is joinable. -/
def LocallyConfluent (r : α → α → Prop) : Prop :=
  ∀ a b c, r a b → r a c → Joinable r b c

/-- A relation `r` has the Church–Rosser property if `r`-equivalent elements are joinable. -/
def ChurchRosser (r : α → α → Prop) : Prop :=
  ∀ a b, Relation.EqvGen r a b → Joinable r a b

/-- A relation `r` is terminating (strongly normalizing / Noetherian) if its converse is
well-founded, i.e., there are no infinite rewrite sequences `a₀ → a₁ → a₂ → ⋯`. -/
def Terminating (r : α → α → Prop) : Prop :=
  WellFounded (fun b a => r a b)

/-- An element `a` is a normal form for `r` if no `r`-step leaves `a`. -/
def NormalForm (r : α → α → Prop) (a : α) : Prop :=
  ∀ b, ¬ r a b

/-- An element `a` has a normal form if it reduces in zero or more steps to a normal form. -/
def HasNormalForm (r : α → α → Prop) (a : α) : Prop :=
  ∃ b, Relation.ReflTransGen r a b ∧ NormalForm r b

/-- Two rewrite relations `r` and `s` commute if every `(r*, s*)`-divergence closes as an
`(s*, r*)`-convergence. -/
def Commute (r s : α → α → Prop) : Prop :=
  ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen s a c →
    ∃ d, Relation.ReflTransGen s b d ∧ Relation.ReflTransGen r c d

theorem joinable_iff_relation_join {r : α → α → Prop} {a b : α} :
    Joinable r a b ↔ Relation.Join (Relation.ReflTransGen r) a b :=
  Iff.rfl

theorem Joinable.refl {r : α → α → Prop} (a : α) : Joinable r a a :=
  ⟨a, .refl, .refl⟩

theorem Joinable.symm {r : α → α → Prop} {a b : α} (h : Joinable r a b) : Joinable r b a :=
  let ⟨c, hac, hbc⟩ := h
  ⟨c, hbc, hac⟩

theorem joinable_of_reflTransGen {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Joinable r a b :=
  ⟨b, h, .refl⟩

theorem joinable_of_reflTransGen_symm {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r b a) : Joinable r a b :=
  ⟨a, .refl, h⟩

theorem Confluent.semiConfluent {r : α → α → Prop} (hC : Confluent r) : SemiConfluent r :=
  fun a b c hab hac => hC a b c (.single hab) hac

theorem Confluent.locallyConfluent {r : α → α → Prop} (hC : Confluent r) : LocallyConfluent r :=
  fun a b c hab hac => hC a b c (.single hab) (.single hac)

theorem Confluent.commute_self {r : α → α → Prop} (hC : Confluent r) : Commute r r :=
  hC

theorem Commute.symm {r s : α → α → Prop} (h : Commute r s) : Commute s r := by
  intro a b c hab hac
  obtain ⟨d, hcd, hbd⟩ := h a c b hac hab
  exact ⟨d, hbd, hcd⟩

theorem eqvGen_of_reflTransGen {r : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.EqvGen r a b := by
  induction h with
  | refl => exact .refl _
  | tail _ hxy ih => exact .trans _ _ _ ih (.rel _ _ hxy)

/-- If a map `f` is invariant under single `r`-steps, it is invariant under `r*`. -/
theorem reflTransGen_map_eq {β : Type v} {r : α → α → Prop} {f : α → β}
    (hf : ∀ x y, r x y → f x = f y) {a b : α} (h : Relation.ReflTransGen r a b) :
    f a = f b := by
  induction h with
  | refl => rfl
  | tail _ hxy ih => exact ih.trans (hf _ _ hxy)

/-- If a map `f` is invariant under single `r`-steps, it is invariant under `EqvGen r`. -/
theorem eqvGen_map_eq {β : Type v} {r : α → α → Prop} {f : α → β}
    (hf : ∀ x y, r x y → f x = f y) {a b : α} (h : Relation.EqvGen r a b) :
    f a = f b := by
  induction h with
  | rel _ _ hxy => exact hf _ _ hxy
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Section 2: Strip Lemma, Confluence, and Church–Rosser Theorem -/

/-- One-step strip lemma for the diamond property: a single step `a → b` and a multi-step
reduction `a →* c` can be closed by `b →* d` and a single step `c → d`. -/
theorem diamond_strip {r : α → α → Prop} (hD : Diamond r) {a b c : α}
    (hab : r a b) (hac : Relation.ReflTransGen r a c) :
    ∃ d, Relation.ReflTransGen r b d ∧ r c d := by
  induction hac with
  | refl => exact ⟨b, .refl, hab⟩
  | tail _ hxy ih =>
    obtain ⟨d₁, hbd₁, hxd₁⟩ := ih
    obtain ⟨d₂, hd₁d₂, hyd₂⟩ := hD _ _ _ hxd₁ hxy
    exact ⟨d₂, hbd₁.tail hd₁d₂, hyd₂⟩

/-- Every relation with the diamond property is semi-confluent. -/
theorem diamond_imp_semiConfluent {r : α → α → Prop} (hD : Diamond r) : SemiConfluent r := by
  intro a b c hab hac
  obtain ⟨d, hbd, hcd⟩ := diamond_strip hD hab hac
  exact ⟨d, hbd, .single hcd⟩

/-- **Strip Lemma**: semi-confluence is equivalent to confluence. -/
theorem semiConfluent_iff_confluent {r : α → α → Prop} :
    SemiConfluent r ↔ Confluent r := by
  constructor
  · intro hSC a b c hab hac
    induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
    | refl => exact ⟨c, hac, .refl⟩
    | head hax _ ih =>
      obtain ⟨d, hxd, hcd⟩ := hSC _ _ _ hax hac
      obtain ⟨e, hbe, hde⟩ := ih d hxd
      exact ⟨e, hbe, hcd.trans hde⟩
  · exact Confluent.semiConfluent

/-- Every relation with the diamond property is confluent. -/
theorem diamond_imp_confluent {r : α → α → Prop} (hD : Diamond r) : Confluent r :=
  semiConfluent_iff_confluent.mp (diamond_imp_semiConfluent hD)

/-- **Church–Rosser Theorem**: a relation is confluent if and only if it has the Church–Rosser
property. -/
theorem confluent_iff_churchRosser {r : α → α → Prop} :
    Confluent r ↔ ChurchRosser r := by
  constructor
  · intro hC a b hab
    induction hab with
    | rel _ _ hxy => exact ⟨_, .single hxy, .refl⟩
    | refl _ => exact Joinable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ =>
      obtain ⟨u, hxu, hyu⟩ := ih₁
      obtain ⟨v, hyv, hzv⟩ := ih₂
      obtain ⟨w, huw, hvw⟩ := hC _ _ _ hyu hyv
      exact ⟨w, hxu.trans huw, hzv.trans hvw⟩
  · intro hCR a b c hab hac
    exact hCR b c (.trans _ _ _ (.symm _ _ (eqvGen_of_reflTransGen hab))
      (eqvGen_of_reflTransGen hac))

/-- If `r ⊆ s ⊆ r*`, then `r*` and `s*` coincide. -/
theorem reflTransGen_iff_of_subrelation {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b)
    (hsr : ∀ a b, s a b → Relation.ReflTransGen r a b) (a b : α) :
    Relation.ReflTransGen r a b ↔ Relation.ReflTransGen s a b := by
  constructor
  · exact Relation.ReflTransGen.mono hrs a b
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hxy ih => exact ih.trans (hsr _ _ hxy)

/-- Confluence transfer along intermediate relations (`r ⊆ s ⊆ r*`), useful for parallel-step
and Takahashi-style confluence proofs. -/
theorem confluent_of_subrelation {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b)
    (hsr : ∀ a b, s a b → Relation.ReflTransGen r a b)
    (hCs : Confluent s) : Confluent r := by
  intro a b c hab hac
  have hiff := reflTransGen_iff_of_subrelation hrs hsr
  obtain ⟨d, hbd, hcd⟩ := hCs a b c ((hiff a b).mp hab) ((hiff a c).mp hac)
  exact ⟨d, (hiff b d).mpr hbd, (hiff c d).mpr hcd⟩

/-- If `r ⊆ s ⊆ r*`, then `r` is confluent if and only if `s` is confluent. -/
theorem confluent_iff_of_subrelation {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b)
    (hsr : ∀ a b, s a b → Relation.ReflTransGen r a b) :
    Confluent r ↔ Confluent s := by
  refine ⟨fun hCr => ?_, confluent_of_subrelation hrs hsr⟩
  intro a b c hab hac
  have hiff := reflTransGen_iff_of_subrelation hrs hsr
  obtain ⟨d, hbd, hcd⟩ := hCr a b c ((hiff a b).mpr hab) ((hiff a c).mpr hac)
  exact ⟨d, (hiff b d).mp hbd, (hiff c d).mp hcd⟩

/-! ### Section 3: Normal Forms, Termination, and Newman's Lemma -/

/-- A normal form reduces only to itself. -/
theorem normalForm_reflTransGen_eq {r : α → α → Prop} {a b : α}
    (hna : NormalForm r a) (hab : Relation.ReflTransGen r a b) : b = a := by
  rcases Relation.ReflTransGen.cases_head hab with rfl | ⟨c, hac, _⟩
  · rfl
  · exact (hna c hac).elim

/-- In a confluent ARS, equivalent normal forms are equal. -/
theorem unique_normalForm_of_confluent {r : α → α → Prop} (hC : Confluent r)
    {a b : α} (hab : Relation.EqvGen r a b) (hna : NormalForm r a) (hnb : NormalForm r b) :
    a = b := by
  obtain ⟨c, hac, hbc⟩ := confluent_iff_churchRosser.mp hC a b hab
  exact (normalForm_reflTransGen_eq hna hac).symm.trans (normalForm_reflTransGen_eq hnb hbc)

/-- In a confluent ARS, any element reduces to at most one normal form. -/
theorem unique_normalForm_of_reflTransGen {r : α → α → Prop} (hC : Confluent r)
    {a b c : α} (hab : Relation.ReflTransGen r a b) (hac : Relation.ReflTransGen r a c)
    (hnb : NormalForm r b) (hnc : NormalForm r c) : b = c := by
  obtain ⟨d, hbd, hcd⟩ := hC a b c hab hac
  exact (normalForm_reflTransGen_eq hnb hbd).symm.trans (normalForm_reflTransGen_eq hnc hcd)

/-- In a terminating ARS, every element reduces to a normal form (Noetherian induction). -/
theorem exists_normalForm_of_terminating {r : α → α → Prop} (hT : Terminating r) :
    ∀ a, HasNormalForm r a := by
  intro a
  refine WellFounded.induction hT a (fun x ih => ?_)
  by_cases hstep : ∃ y, r x y
  · obtain ⟨y, hxy⟩ := hstep
    obtain ⟨z, hyz, hnz⟩ := ih y hxy
    exact ⟨z, .head hxy hyz, hnz⟩
  · exact ⟨x, .refl, fun y hxy => hstep ⟨y, hxy⟩⟩

/-- **Newman's Lemma**: every terminating, locally confluent ARS is confluent. -/
theorem newman_lemma {r : α → α → Prop} (hT : Terminating r) (hLC : LocallyConfluent r) :
    Confluent r := by
  intro a
  refine WellFounded.induction
    (C := fun x => ∀ b c, Relation.ReflTransGen r x b → Relation.ReflTransGen r x c →
      Joinable r b c) hT a (fun x ih b c hxb hxc => ?_)
  rcases Relation.ReflTransGen.cases_head hxb with rfl | ⟨b₁, hxb₁, hb₁b⟩
  · exact ⟨c, hxc, .refl⟩
  · rcases Relation.ReflTransGen.cases_head hxc with rfl | ⟨c₁, hxc₁, hc₁c⟩
    · exact ⟨b, .refl, .head hxb₁ hb₁b⟩
    · obtain ⟨d, hb₁d, hc₁d⟩ := hLC x b₁ c₁ hxb₁ hxc₁
      obtain ⟨e, hbe, hde⟩ := ih b₁ hxb₁ b d hb₁b hb₁d
      obtain ⟨f, hef, hcf⟩ := ih c₁ hxc₁ e c (hc₁d.trans hde) hc₁c
      exact ⟨f, hbe.trans hef, hcf⟩

/-- In a terminating, locally confluent ARS, every element reduces to a unique normal form. -/
theorem existsUnique_normalForm_of_terminating_locallyConfluent {r : α → α → Prop}
    (hT : Terminating r) (hLC : LocallyConfluent r) (a : α) :
    ∃! b, Relation.ReflTransGen r a b ∧ NormalForm r b := by
  obtain ⟨b, hab, hnb⟩ := exists_normalForm_of_terminating hT a
  refine ⟨b, ⟨hab, hnb⟩, fun c ⟨hac, hnc⟩ => ?_⟩
  exact unique_normalForm_of_reflTransGen (newman_lemma hT hLC) hac hab hnc hnb

/-- Choose a normal form of `a` in a terminating ARS. -/
noncomputable def normalFormOf {r : α → α → Prop} (hT : Terminating r) (a : α) : α :=
  Classical.choose (exists_normalForm_of_terminating hT a)

theorem normalFormOf_reduces {r : α → α → Prop} (hT : Terminating r) (a : α) :
    Relation.ReflTransGen r a (normalFormOf hT a) :=
  (Classical.choose_spec (exists_normalForm_of_terminating hT a)).1

theorem normalFormOf_isNormalForm {r : α → α → Prop} (hT : Terminating r) (a : α) :
    NormalForm r (normalFormOf hT a) :=
  (Classical.choose_spec (exists_normalForm_of_terminating hT a)).2

/-- In a terminating, locally confluent ARS, equivalent elements have the same chosen normal
form. -/
theorem normalFormOf_eq_of_eqvGen {r : α → α → Prop} (hT : Terminating r)
    (hLC : LocallyConfluent r) {a b : α} (hab : Relation.EqvGen r a b) :
    normalFormOf hT a = normalFormOf hT b := by
  have hC := newman_lemma hT hLC
  have heqv : Relation.EqvGen r (normalFormOf hT a) (normalFormOf hT b) :=
    .trans _ _ _
      (.symm _ _ (eqvGen_of_reflTransGen (normalFormOf_reduces hT a)))
      (.trans _ _ _ hab (eqvGen_of_reflTransGen (normalFormOf_reduces hT b)))
  exact unique_normalForm_of_confluent hC heqv
    (normalFormOf_isNormalForm hT a) (normalFormOf_isNormalForm hT b)

/-- In a terminating, locally confluent ARS, `EqvGen r a b` is equivalent to equality of chosen
normal forms. -/
theorem eqvGen_iff_normalFormOf_eq {r : α → α → Prop} (hT : Terminating r)
    (hLC : LocallyConfluent r) {a b : α} :
    Relation.EqvGen r a b ↔ normalFormOf hT a = normalFormOf hT b := by
  constructor
  · exact normalFormOf_eq_of_eqvGen hT hLC
  · intro h
    refine .trans _ _ _ (eqvGen_of_reflTransGen (normalFormOf_reduces hT a)) ?_
    rw [h]
    exact .symm _ _ (eqvGen_of_reflTransGen (normalFormOf_reduces hT b))

/-- A subrelation of a terminating relation is terminating. -/
theorem terminating_of_subrelation {r s : α → α → Prop}
    (hrs : ∀ a b, r a b → s a b) (hT : Terminating s) : Terminating r :=
  Subrelation.wf (fun h => hrs _ _ h) hT

/-- Termination from a strictly decreasing measure into any well-founded relation. -/
theorem terminating_of_invImage {β : Type v} {r : α → α → Prop} {lt : β → β → Prop}
    (hWF : WellFounded lt) (f : α → β) (hdec : ∀ a b, r a b → lt (f b) (f a)) :
    Terminating r :=
  Subrelation.wf (fun h => hdec _ _ h) (InvImage.wf f hWF)

/-- Termination from a strictly decreasing `ℕ`-valued measure. -/
theorem terminating_of_measure {r : α → α → Prop}
    (μ : α → ℕ) (hdec : ∀ a b, r a b → μ b < μ a) : Terminating r :=
  terminating_of_invImage wellFounded_lt μ hdec

/-! ### Section 4: Hindley–Rosen Lemma -/

/-- **Hindley's strong commutation lemma**: if every single-step `(r, s)`-divergence closes
by `s*` on the left and at most one `r`-step on the right, then `r` and `s` commute. -/
theorem commute_of_step_commute {r s : α → α → Prop}
    (hstep : ∀ a b c, r a b → s a c → ∃ d, Relation.ReflTransGen s b d ∧ (c = d ∨ r c d)) :
    Commute r s := by
  have hstrip : ∀ a b c, r a b → Relation.ReflTransGen s a c →
      ∃ d, Relation.ReflTransGen s b d ∧ (c = d ∨ r c d) := by
    intro a b c hab hac
    induction hac with
    | refl => exact ⟨b, .refl, Or.inr hab⟩
    | tail _ hxy ih =>
      obtain ⟨d₁, hbd₁, rfl | hxd₁⟩ := ih
      · exact ⟨_, hbd₁.tail hxy, Or.inl rfl⟩
      · obtain ⟨d₂, hd₁d₂, hyd₂⟩ := hstep _ _ _ hxd₁ hxy
        exact ⟨d₂, hbd₁.trans hd₁d₂, hyd₂⟩
  intro a b c hab hac
  induction hab using Relation.ReflTransGen.head_induction_on generalizing c with
  | refl => exact ⟨c, hac, .refl⟩
  | head hax _ ih =>
    obtain ⟨d, hxd, rfl | hcd⟩ := hstrip _ _ _ hax hac
    · exact ih _ hxd
    · obtain ⟨e, hbe, hde⟩ := ih _ hxd
      exact ⟨e, hbe, .head hcd hde⟩

/-- **Hindley–Rosen Lemma**: if `r` and `s` are confluent and commute, then their union
`fun a b => r a b ∨ s a b` is confluent. -/
theorem hindley_rosen_lemma {r s : α → α → Prop}
    (hCr : Confluent r) (hCs : Confluent s) (hComm : Commute r s) :
    Confluent (fun a b => r a b ∨ s a b) := by
  let u : α → α → Prop := fun a b => r a b ∨ s a b
  let t : α → α → Prop := fun a b => Relation.ReflTransGen r a b ∨ Relation.ReflTransGen s a b
  have hut : ∀ a b, u a b → t a b := fun _ _ h => h.imp .single .single
  have htu : ∀ a b, t a b → Relation.ReflTransGen u a b := fun a b h =>
    h.elim (Relation.ReflTransGen.mono (fun _ _ => Or.inl) a b)
      (Relation.ReflTransGen.mono (fun _ _ => Or.inr) a b)
  have hDt : Diamond t := by
    intro a b c hab hac
    rcases hab with hab | hab <;> rcases hac with hac | hac
    · obtain ⟨d, hbd, hcd⟩ := hCr a b c hab hac
      exact ⟨d, Or.inl hbd, Or.inl hcd⟩
    · obtain ⟨d, hbd, hcd⟩ := hComm a b c hab hac
      exact ⟨d, Or.inr hbd, Or.inl hcd⟩
    · obtain ⟨d, hcd, hbd⟩ := hComm a c b hac hab
      exact ⟨d, Or.inl hbd, Or.inr hcd⟩
    · obtain ⟨d, hbd, hcd⟩ := hCs a b c hab hac
      exact ⟨d, Or.inr hbd, Or.inr hcd⟩
  exact confluent_of_subrelation hut htu (diamond_imp_confluent hDt)

end Core

/-! ### Section 5: Completeness-by-Rewriting Bridges -/

section CompletenessBridges

/-- If `r` is terminating, `sem` is invariant under `r`-steps, and `sem` is injective on
`r`-normal forms, then `r` is automatically confluent. -/
theorem confluent_of_terminating_sem_inj {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b) :
    Confluent r := by
  intro a b c hab hac
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  obtain ⟨c', hcc', hnc'⟩ := exists_normalForm_of_terminating hT c
  have hsb' : sem b' = sem a := (reflTransGen_map_eq hsem (hab.trans hbb')).symm
  have hsc' : sem c' = sem a := (reflTransGen_map_eq hsem (hac.trans hcc')).symm
  have heq : b' = c' := hinj b' c' hnb' hnc' (hsb'.trans hsc'.symm)
  exact ⟨c', heq ▸ hbb', hcc'⟩

/-- If `r` is terminating, `sem` is invariant under `r`-steps, and `sem` is injective on
`r`-normal forms, then semantically equal elements are joinable under `r`. -/
theorem joinable_of_rewriting_normalForm {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} (h : sem a = sem b) :
    Joinable r a b := by
  obtain ⟨a', haa', hna'⟩ := exists_normalForm_of_terminating hT a
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  have hsa : sem a' = sem b' :=
    (reflTransGen_map_eq hsem haa').symm.trans (h.trans (reflTransGen_map_eq hsem hbb'))
  have heq : a' = b' := hinj a' b' hna' hnb' hsa
  exact ⟨b', heq ▸ haa', hbb'⟩

/-- Under termination, soundness of `sem`, and injectivity of `sem` on normal forms, semantic
equality coincides with `r`-convertibility (`Relation.EqvGen r`). -/
theorem eqvGen_iff_sem_eq_of_rewriting {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} :
    sem a = sem b ↔ Relation.EqvGen r a b := by
  constructor
  · intro h
    obtain ⟨c, hac, hbc⟩ := joinable_of_rewriting_normalForm hT hsem hinj h
    exact .trans _ _ _ (eqvGen_of_reflTransGen hac) (.symm _ _ (eqvGen_of_reflTransGen hbc))
  · exact eqvGen_map_eq hsem

/-- **Generic Rewriting Completeness (up to `toSyntax`)**: if `r` is terminating, sound for
both `toSyntax` and `sem`, and `sem` separates normal forms up to `toSyntax`, then semantic
equality implies syntactic equality `toSyntax a = toSyntax b`. -/
theorem eq_of_rewriting_normalForm_upTo {α : Type u} {β : Type v} {γ : Type w}
    {r : α → α → Prop} {toSyntax : α → γ} {sem : α → β}
    (hT : Terminating r)
    (hsyn : ∀ a b, r a b → toSyntax a = toSyntax b)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → toSyntax a = toSyntax b)
    {a b : α} (h : sem a = sem b) :
    toSyntax a = toSyntax b := by
  obtain ⟨a', haa', hna'⟩ := exists_normalForm_of_terminating hT a
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  have hsa : sem a' = sem b' :=
    (reflTransGen_map_eq hsem haa').symm.trans (h.trans (reflTransGen_map_eq hsem hbb'))
  have hsyn' : toSyntax a' = toSyntax b' := hinj a' b' hna' hnb' hsa
  exact (reflTransGen_map_eq hsyn haa').trans (hsyn'.trans (reflTransGen_map_eq hsyn hbb').symm)

/-- **Generic Rewriting Completeness**: if `r` is terminating, sound for both `toSyntax` and
`sem`, and `sem` is injective on `r`-normal forms, then `sem a = sem b → toSyntax a = toSyntax b`.
(Termination and injectivity of `sem` on normal forms already entail confluence via
`confluent_of_terminating_sem_inj`.) -/
theorem eq_of_rewriting_normalForm {α : Type u} {β : Type v} {γ : Type w}
    {r : α → α → Prop} {toSyntax : α → γ} {sem : α → β}
    (hT : Terminating r)
    (hsyn : ∀ a b, r a b → toSyntax a = toSyntax b)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} (h : sem a = sem b) :
    toSyntax a = toSyntax b :=
  eq_of_rewriting_normalForm_upTo hT hsyn hsem
    (fun a b ha hb h' => congrArg toSyntax (hinj a b ha hb h')) h

/-- **PROP Completeness by Rewriting (up to `proj`)**: given a surjective PROP functor
`proj : PROPFunctor F P`, a semantic PROP functor `I : PROPFunctor P S`, and a terminating
rewrite family `r` on `F` that is sound for `proj`, if `I.map ∘ proj.map` separates `r`-normal
forms up to `proj.map`, then `I` is faithful on every hom-set of `P`. -/
theorem prop_faithful_of_rewriting_upTo {F : PROP.{u₁}} {P : PROP.{u₂}} {S : PROP.{u₃}}
    (proj : PROPFunctor F P) (I : PROPFunctor P S)
    (r : ∀ {m n : ℕ}, F.Hom m n → F.Hom m n → Prop)
    (hsurj : ∀ {m n : ℕ} (f : P.Hom m n), ∃ x : F.Hom m n, proj.map x = f)
    (hT : ∀ {m n : ℕ}, Terminating (@r m n))
    (hsound : ∀ {m n : ℕ} (x y : F.Hom m n), r x y → proj.map x = proj.map y)
    (hinj : ∀ {m n : ℕ} (x y : F.Hom m n), NormalForm (@r m n) x → NormalForm (@r m n) y →
      I.map (proj.map x) = I.map (proj.map y) → proj.map x = proj.map y)
    {m n : ℕ} (f g : P.Hom m n) (h : I.map f = I.map g) :
    f = g := by
  obtain ⟨x, rfl⟩ := hsurj f
  obtain ⟨y, rfl⟩ := hsurj g
  exact eq_of_rewriting_normalForm_upTo (r := @r m n) (toSyntax := proj.map)
    (sem := fun z => I.map (proj.map z))
    hT (fun a b hab => hsound a b hab) (fun a b hab => congrArg I.map (hsound a b hab))
    (fun a b ha hb hsem => hinj a b ha hb hsem) h

/-- **PROP Completeness by Rewriting**: given a surjective PROP functor `proj : PROPFunctor F P`,
a semantic PROP functor `I : PROPFunctor P S`, and a terminating rewrite family `r` on `F` that is
sound for `proj`, if `I.map ∘ proj.map` is injective on `r`-normal forms, then `I` is faithful
on every hom-set of `P`. -/
theorem prop_faithful_of_rewriting {F : PROP.{u₁}} {P : PROP.{u₂}} {S : PROP.{u₃}}
    (proj : PROPFunctor F P) (I : PROPFunctor P S)
    (r : ∀ {m n : ℕ}, F.Hom m n → F.Hom m n → Prop)
    (hsurj : ∀ {m n : ℕ} (f : P.Hom m n), ∃ x : F.Hom m n, proj.map x = f)
    (hT : ∀ {m n : ℕ}, Terminating (@r m n))
    (hsound : ∀ {m n : ℕ} (x y : F.Hom m n), r x y → proj.map x = proj.map y)
    (hinj : ∀ {m n : ℕ} (x y : F.Hom m n), NormalForm (@r m n) x → NormalForm (@r m n) y →
      I.map (proj.map x) = I.map (proj.map y) → x = y)
    {m n : ℕ} (f g : P.Hom m n) (h : I.map f = I.map g) :
    f = g :=
  prop_faithful_of_rewriting_upTo proj I (@r) hsurj hT hsound
    (fun x y hx hy hsem => congrArg proj.map (hinj x y hx hy hsem)) f g h

end CompletenessBridges

/-! ### Section 6: DPOI Rewriting Specialization -/

section DPOIBridge

open OpenHypergraphs DPORewriting

/-- Single-step DPOI rewriting lifted to isomorphism classes of open hypergraphs
(`OpenHypergraph S p q`, the hom-sets of `OpenHypergraphPROP S`). -/
def DPOIStepQuot {S : PROPSignature.{0}} (rules : Set (DPORule S))
    {p q : ℕ} (x y : OpenHypergraph S p q) : Prop :=
  ∃ G H : RawOpenHypergraph S p q,
    OpenHypergraph.mk G = x ∧ OpenHypergraph.mk H = y ∧ DPOIStepOnSet rules G H

/-- Soundness of single-step quotiented DPOI rewriting with respect to
`OpenHypergraphPROP.elim F interp`. -/
theorem dpoiStepQuot_sound {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ} {x y : OpenHypergraph S p q} (hstep : DPOIStepQuot rules x y) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y := by
  rcases hstep with ⟨G, H, rfl, rfl, r, hr, ⟨step⟩⟩
  exact dpoi_sound F interp step (hrules r hr)

/-- Soundness of multi-step quotiented DPOI rewriting with respect to
`OpenHypergraphPROP.elim F interp`. -/
theorem dpoiStepQuot_star_sound {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ} {x y : OpenHypergraph S p q}
    (hstar : Relation.ReflTransGen (DPOIStepQuot rules) x y) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  reflTransGen_map_eq (fun _ _ h => dpoiStepQuot_sound F interp rules hrules h) hstar

/-- Newman's Lemma specialized to quotiented DPOI rewriting on `OpenHypergraph S p q`. -/
theorem dpoi_confluent_of_terminating_locallyConfluent {S : PROPSignature.{0}}
    (rules : Set (DPORule S)) {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hLC : LocallyConfluent (@DPOIStepQuot S rules p q)) :
    Confluent (@DPOIStepQuot S rules p q) :=
  newman_lemma hT hLC

/-- Newman's Lemma specialized to raw DPOI rewriting (`DPOIStepOnSet`) on
`RawOpenHypergraph S p q`. -/
theorem dpoi_raw_confluent_of_terminating_locallyConfluent {S : PROPSignature.{0}}
    (rules : Set (DPORule S)) {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hLC : LocallyConfluent (@DPOIStepOnSet S rules p q)) :
    Confluent (@DPOIStepOnSet S rules p q) :=
  newman_lemma hT hLC

/-- **DPOI Rewriting Completeness on `OpenHypergraph S p q` (up to `elim`)**: if a DPOI rule set
`rules` is validated in `(P, F, interp)`, `DPOIStepQuot rules` is terminating at `(p, q)`, and a
semantic PROP functor `I : PROPFunctor P M` separates `DPOIStepQuot`-normal forms up to
`OpenHypergraphPROP.elim F interp`, then `I` is complete on the image of `elim` at `(p, q)`. -/
theorem dpoi_complete_of_rewriting_upTo {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ x y : OpenHypergraph S p q,
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y)
    {x y : OpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map x) =
      I.map ((OpenHypergraphPROP.elim F interp).map y)) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  eq_of_rewriting_normalForm_upTo
    (r := @DPOIStepQuot S rules p q)
    (toSyntax := (OpenHypergraphPROP.elim F interp).map)
    (sem := fun z => I.map ((OpenHypergraphPROP.elim F interp).map z))
    hT
    (fun _ _ hstep => dpoiStepQuot_sound F interp rules hrules hstep)
    (fun _ _ hstep => congrArg I.map (dpoiStepQuot_sound F interp rules hrules hstep))
    hinj h

/-- **DPOI Rewriting Completeness on `OpenHypergraph S p q`**: if a DPOI rule set `rules` is
validated in `(P, F, interp)`, `DPOIStepQuot rules` is terminating at `(p, q)`, and a semantic PROP
functor `I : PROPFunctor P M` is injective on `DPOIStepQuot`-normal forms, then `I` is complete
on the `OpenHypergraphPROP.elim F interp` image at `(p, q)`.
(Termination plus semantic injectivity on normal forms already implies confluence via
`confluent_of_terminating_sem_inj`; see `dpoi_confluent_of_terminating_locallyConfluent` when
establishing confluence independently via Newman's Lemma.) -/
theorem dpoi_complete_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ x y : OpenHypergraph S p q,
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      x = y)
    {x y : OpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map x) =
      I.map ((OpenHypergraphPROP.elim F interp).map y)) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  dpoi_complete_of_rewriting_upTo F interp I rules hrules hT
    (fun x y hx hy hsem => congrArg (OpenHypergraphPROP.elim F interp).map (hinj x y hx hy hsem)) h

/-- **DPOI Faithfulness on `P`**: if `OpenHypergraphPROP.elim F interp` is surjective on hom-sets,
`rules` is sound in `(P, F, interp)`, `DPOIStepQuot rules` is terminating, and `I` is injective on
`DPOIStepQuot`-normal forms, then `I : PROPFunctor P M` is faithful on every hom-set of `P`. -/
theorem dpoi_faithful_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hsurj : ∀ {p q : ℕ} (f : P.Hom p q),
      ∃ x : OpenHypergraph S p q, (OpenHypergraphPROP.elim F interp).map x = f)
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    (hT : ∀ {p q : ℕ}, Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ {p q : ℕ} (x y : OpenHypergraph S p q),
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      x = y)
    {p q : ℕ} (f g : P.Hom p q) (h : I.map f = I.map g) :
    f = g :=
  prop_faithful_of_rewriting (OpenHypergraphPROP.elim F interp) I (@DPOIStepQuot S rules)
    hsurj hT (fun _ _ hstep => dpoiStepQuot_sound F interp rules hrules hstep) hinj f g h

/-- **Raw DPOI Rewriting Completeness**: direct specialization to `DPORewriting.DPOIStepOnSet`
on `RawOpenHypergraph S p q`. If `rules` is sound in `(P, F, interp)`, `DPOIStepOnSet rules` is
terminating, and `I` separates `DPOIStepOnSet`-normal forms up to `elim ∘ mk`, then `I` is
complete on the `elim ∘ mk` image. -/
theorem dpoi_raw_complete_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hinj : ∀ G H : RawOpenHypergraph S p q,
      NormalForm (@DPOIStepOnSet S rules p q) G → NormalForm (@DPOIStepOnSet S rules p q) H →
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
        I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H)) →
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))
    {G H : RawOpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))) :
    (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H) :=
  eq_of_rewriting_normalForm_upTo
    (r := @DPOIStepOnSet S rules p q)
    (toSyntax := fun G => (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G))
    (sem := fun G => I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)))
    hT
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => dpoi_sound F interp step (hrules r hr))
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => congrArg I.map (dpoi_sound F interp step (hrules r hr)))
    hinj h

/-- **`DPOIStar`-Joinability from Semantic Equality**: if `rules` is sound in `(P, F, interp)`,
`DPOIStepOnSet rules` is terminating, and `I.map ∘ elim.map ∘ mk` is injective on
`DPOIStepOnSet`-normal forms, then semantically equal raw open hypergraphs admit a common
`DPOIStar`-reduct. -/
theorem dpoiStar_joinable_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hinj : ∀ G H : RawOpenHypergraph S p q,
      NormalForm (@DPOIStepOnSet S rules p q) G → NormalForm (@DPOIStepOnSet S rules p q) H →
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
        I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H)) →
      G = H)
    {G H : RawOpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))) :
    ∃ K : RawOpenHypergraph S p q, DPOIStar rules G K ∧ DPOIStar rules H K :=
  joinable_of_rewriting_normalForm
    (r := @DPOIStepOnSet S rules p q)
    (sem := fun X => I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk X)))
    hT
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => congrArg I.map (dpoi_sound F interp step (hrules r hr)))
    hinj h

end DPOIBridge

end ARS

end CoherenceTheorems
