/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Relation
public import Mathlib.Order.RelClasses

/-!
# Abstract Rewriting Systems, Newman's Lemma, and the Hindley–Rosen Lemma

This file develops the pure theory of Abstract Rewriting Systems (ARS):

* **Core ARS predicates**: `Joinable`, `Diamond`, `SemiConfluent`, `Confluent`,
  `LocallyConfluent`, `ChurchRosser`, `Terminating`, `NormalForm`, `HasNormalForm`, and `Commute`.
* **Classical rewriting theorems**:
  - Strip lemma (`diamond_strip`, `diamond_imp_semiConfluent`, `semiConfluent_iff_confluent`,
    `diamond_imp_confluent`),
  - Church–Rosser theorem (`confluent_iff_churchRosser`),
  - Subrelation / parallel-step confluence transfer (`confluent_of_subrelation`,
    `confluent_iff_of_subrelation`),
  - Normal-form uniqueness and existence (`normalForm_reflTransGen_eq`,
    `unique_normalForm_of_confluent`, `unique_normalForm_of_reflTransGen`,
    `exists_normalForm_of_terminating`),
  - **Newman's Lemma** (`newman_lemma`) and unique normal forms
    (`existsUnique_normalForm_of_terminating_locallyConfluent`, `normalFormOf`),
  - Termination via well-founded measures (`terminating_of_subrelation`,
    `terminating_of_invImage`, `terminating_of_measure`),
  - **Hindley–Rosen Lemma** (`hindley_rosen_lemma`, `commute_of_step_commute`).
-/

@[expose] public section

universe u v

namespace CoherenceTheorems

namespace ARS

/-! ### Section 1: Core ARS Definitions -/

section Core

variable {α : Type u}

/-- Two elements `a` and `b` are joinable under `r` if they admit a common `r*`-reduct,
matching Mathlib's `Relation.Join (Relation.ReflTransGen r)`. -/
abbrev Joinable (r : α → α → Prop) : α → α → Prop :=
  Relation.Join (Relation.ReflTransGen r)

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

end ARS

end CoherenceTheorems
