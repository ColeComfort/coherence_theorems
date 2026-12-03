/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
public import Mathlib.Data.Multiset.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Perm
public import CoherenceTheorems.CategoryTheory.PROP.Traced

/-!
# The Free Traced Symmetric Monoidal PROP (`FreeTracedBijPROP`)

Formalizes the free traced symmetric monoidal (dagger) PROP on one generating object:
morphisms `m ⟶ n` are pairs `(perm : Fin m ≃ Fin n, loops : ℕ)` consisting of a wire
bijection together with a count of closed scalar loops.

## Main definitions
* `TracedBij m n` — bijection `Fin m ≃ Fin n` paired with `loops : ℕ`
* `LabeledTracedBij X m n` — `X`-labeled generalization with `loops : Multiset X`
* `FreeTracedBij.followAux` / `FreeTracedBij.traceEquiv` — constructive bounded-fuel
  path-following trace (`fuel = u + 1` suffices by pigeonhole) producing a bijection
  `Fin m ≃ Fin n`
* `FreeTracedBij.countCycles` — computable exact count of closed cycles entirely contained
  in the traced `Fin u` block, proved equal to the cardinality of the orbit quotient
  `CycleQuot e`
* `FreeTracedBijPROP : DaggerPROP.{0}` with `TracedPROP` and `DaggerTracedPROP` instances
  verifying all Joyal–Street–Verity axioms and `(trace f)† = trace (f†)`.
-/

@[expose] public section

namespace CoherenceTheorems

/-! ### Morphisms: Bijections with Closed Loop Counts -/

/-- A morphism in the free traced symmetric monoidal PROP: a bijection `Fin m ≃ Fin n`
together with a natural number `loops` counting closed scalar loops. -/
@[ext]
structure TracedBij (m n : ℕ) where
  perm : Fin m ≃ Fin n
  loops : ℕ

/-- `X`-labeled generalization of `TracedBij` recording closed loops as a `Multiset X`. -/
@[ext]
structure LabeledTracedBij (X : Type*) (m n : ℕ) where
  perm : Fin m ≃ Fin n
  loops : Multiset X

namespace FreeTracedBij

/-! ### Constructive Path-Following Trace on `Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u` -/

/-- Bounded-fuel path follower for `e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u`: follows `e`
repeatedly while landing in `Sum.inr _` until exiting into `Sum.inl y`. -/
def followAux {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ℕ → Fin m ⊕ Fin u → Option (Fin n)
  | 0, _ => none
  | k + 1, x =>
    match e x with
    | Sum.inl y => some y
    | Sum.inr v => followAux e k (Sum.inr v)

/-- Bounded-fuel iteration inside the traced block `Fin u`, returning `some w` if `k` steps
of `e` starting from `Sum.inr v` stay inside `Fin u` and land at `w`. -/
def iterU {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : ℕ → Fin u → Option (Fin u)
  | 0, v => some v
  | k + 1, v =>
    match e (Sum.inr v) with
    | Sum.inl _ => none
    | Sum.inr w => iterU e k w

/-- Inductive characterization of a terminating trace path from `x` to `y`. -/
inductive TracePath {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    Fin m ⊕ Fin u → Fin n → Prop
  | stop {x y} : e x = Sum.inl y → TracePath e x y
  | step {x v y} : e x = Sum.inr v → TracePath e (Sum.inr v) y → TracePath e x y

/-- Inductive characterization of a path staying inside `Fin u`. -/
inductive UPath {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : Fin u → Fin u → Prop
  | refl (v : Fin u) : UPath e v v
  | step {v w z : Fin u} : e (Sum.inr v) = Sum.inr w → UPath e w z → UPath e v z

theorem UPath.trans {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u} {a b c : Fin u}
    (h1 : UPath e a b) (h2 : UPath e b c) : UPath e a c := by
  induction h1 with
  | refl _ => exact h2
  | step h _ ih => exact UPath.step h (ih h2)

theorem UPath.symm {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u} {a b : Fin u}
    (h : UPath e a b) : UPath e.symm b a := by
  induction h with
  | refl v => exact UPath.refl v
  | step hstep _ ih =>
    have hback : e.symm (Sum.inr _) = Sum.inr _ := (Equiv.symm_apply_eq e).2 hstep.symm
    exact ih.trans (UPath.step hback (UPath.refl _))

theorem TracePath.unique {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    {x : Fin m ⊕ Fin u} {y₁ y₂ : Fin n}
    (h₁ : TracePath e x y₁) (h₂ : TracePath e x y₂) : y₁ = y₂ := by
  induction h₁ with
  | stop he₁ =>
    cases h₂ with
    | stop he₂ => exact Sum.inl.inj (he₁.symm.trans he₂)
    | step he₂ _ => exact absurd (he₁.symm.trans he₂) (by simp)
  | step he₁ _ ih =>
    cases h₂ with
    | stop he₂ => exact absurd (he₁.symm.trans he₂) (by simp)
    | step he₂ ht₂ =>
      have hv : _ = _ := Sum.inr.inj (he₁.symm.trans he₂)
      subst hv
      exact ih ht₂

theorem tracePath_of_uPath {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    {v w : Fin u} {y : Fin n} (hu : UPath e v w) (ht : TracePath e (Sum.inr w) y) :
    TracePath e (Sum.inr v) y := by
  induction hu with
  | refl _ => exact ht
  | step hstep _ ih => exact TracePath.step hstep (ih ht)

theorem tracePath_iff_uPath {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    {a : Fin m} {y : Fin n} :
    TracePath e (Sum.inl a) y ↔
      e (Sum.inl a) = Sum.inl y ∨
        ∃ v w : Fin u, e (Sum.inl a) = Sum.inr v ∧ UPath e v w ∧ e (Sum.inr w) = Sum.inl y := by
  constructor
  · intro h
    cases h with
    | stop h0 => exact Or.inl h0
    | step hv ht =>
      right
      have haux : ∀ {x : Fin m ⊕ Fin u} {y' : Fin n}, TracePath e x y' →
          ∀ v : Fin u, x = Sum.inr v → ∃ w : Fin u, UPath e v w ∧ e (Sum.inr w) = Sum.inl y' := by
        intro x y' ht'
        induction ht' with
        | stop h0 =>
          intro v hv'
          subst hv'
          exact ⟨v, UPath.refl v, h0⟩
        | step =>
          rename_i _ v₁ _ hstep _ ih
          intro v hv'
          subst hv'
          obtain ⟨w, hu, hew⟩ := ih v₁ rfl
          exact ⟨w, UPath.step hstep hu, hew⟩
      obtain ⟨w, hu, hew⟩ := haux ht _ rfl
      exact ⟨_, w, hv, hu, hew⟩
  · rintro (h0 | ⟨v, w, hv, hu, hew⟩)
    · exact TracePath.stop h0
    · exact TracePath.step hv (tracePath_of_uPath hu (TracePath.stop hew))

theorem tracePath_symm_iff {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (a : Fin m) (y : Fin n) :
    TracePath e (Sum.inl a) y ↔ TracePath e.symm (Sum.inl y) a := by
  rw [tracePath_iff_uPath, tracePath_iff_uPath]
  constructor
  · rintro (h0 | ⟨v, w, hv, hu, hew⟩)
    · exact Or.inl ((Equiv.symm_apply_eq e).2 h0.symm)
    · exact Or.inr ⟨w, v, (Equiv.symm_apply_eq e).2 hew.symm, hu.symm,
        (Equiv.symm_apply_eq e).2 hv.symm⟩
  · rintro (h0 | ⟨w, v, hw, hu, hev⟩)
    · exact Or.inl ((Equiv.symm_apply_eq e).1 h0).symm
    · exact Or.inr ⟨v, w, ((Equiv.symm_apply_eq e).1 hev).symm, by simpa using hu.symm,
        ((Equiv.symm_apply_eq e).1 hw).symm⟩

theorem tracePath_of_followAux {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ∀ {k : ℕ} {x : Fin m ⊕ Fin u} {y : Fin n},
      followAux e k x = some y → TracePath e x y
  | 0, _, _, h => by simp [followAux] at h
  | k + 1, x, y, h => by
    simp only [followAux] at h
    cases hx : e x with
    | inl y' =>
      rw [hx] at h
      have hy : y' = y := Option.some.inj h
      subst hy
      exact TracePath.stop hx
    | inr v =>
      rw [hx] at h
      exact TracePath.step hx (tracePath_of_followAux e h)

/-! ### Termination by Pigeonhole -/

theorem iterU_add {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ∀ (k₁ k₂ : ℕ) (v : Fin u),
      iterU e (k₁ + k₂) v = (iterU e k₁ v).bind (iterU e k₂)
  | 0, k₂, v => by simp [iterU]
  | k₁ + 1, k₂, v => by
    rw [Nat.add_right_comm]
    simp only [iterU]
    cases hx : e (Sum.inr v) with
    | inl _ => rfl
    | inr w => exact iterU_add e k₁ k₂ w

theorem iterU_isSome_of_le {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {v : Fin u} (h : (iterU e k₂ v).isSome) :
    (iterU e k₁ v).isSome := by
  have hk : k₂ = k₁ + (k₂ - k₁) := (Nat.add_sub_cancel' hle).symm
  rw [hk, iterU_add] at h
  cases h1 : iterU e k₁ v with
  | none => rw [h1] at h; simp at h
  | some _ => rfl

theorem iterU_eq_some_of_followAux_none {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ∀ {k : ℕ} {v : Fin u}, followAux e k (Sum.inr v) = none ↔ (iterU e k v).isSome
  | 0, _ => by simp [followAux, iterU]
  | k + 1, v => by
    simp only [followAux, iterU]
    cases e (Sum.inr v) with
    | inl _ => simp
    | inr w => exact iterU_eq_some_of_followAux_none e

/-- `iterU e k` is injective on inputs that stay inside `Fin u` for `k` steps. -/
theorem iterU_injective {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ∀ {k : ℕ} {v₁ v₂ w : Fin u},
      iterU e k v₁ = some w → iterU e k v₂ = some w → v₁ = v₂
  | 0, _, _, _, h1, h2 => Option.some.inj (h1.trans h2.symm)
  | k + 1, v₁, v₂, w, h1, h2 => by
    simp only [iterU] at h1 h2
    cases hx1 : e (Sum.inr v₁) with
    | inl _ => rw [hx1] at h1; simp at h1
    | inr w₁ =>
      cases hx2 : e (Sum.inr v₂) with
      | inl _ => rw [hx2] at h2; simp at h2
      | inr w₂ =>
        rw [hx1] at h1; rw [hx2] at h2
        have hw : w₁ = w₂ := iterU_injective e h1 h2
        subst hw
        exact Sum.inr.inj (e.injective (hx1.trans hx2.symm))

/-- **Pigeonhole termination theorem**: starting from any boundary input `Sum.inl a`,
`followAux e (u + 1) (Sum.inl a)` MUST exit into `Fin n`. -/
theorem followAux_isSome {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : Fin m) :
    (followAux e (u + 1) (Sum.inl a)).isSome := by
  by_contra hnone
  have hfn : followAux e (u + 1) (Sum.inl a) = none := by
    cases hf : followAux e (u + 1) (Sum.inl a) with
    | none => rfl
    | some _ => rw [hf] at hnone; exact absurd rfl hnone
  simp only [followAux] at hfn
  cases ha : e (Sum.inl a) with
  | inl y => rw [ha] at hfn; simp at hfn
  | inr v₀ =>
    rw [ha] at hfn
    have hisSome : (iterU e u v₀).isSome := (iterU_eq_some_of_followAux_none e).1 hfn
    let visit : Fin (u + 1) → Fin u := fun i =>
      (iterU e i.val v₀).get (iterU_isSome_of_le e (Nat.le_of_lt_succ i.isLt) hisSome)
    have hnotinj : ¬ Function.Injective visit := by
      intro hinj
      have hcard := Fintype.card_le_of_injective visit hinj
      simp only [Fintype.card_fin] at hcard
      omega
    have hinj : Function.Injective visit := by
      intro i j hij
      wlog hle : i.val ≤ j.val generalizing i j
      · exact (this hij.symm (by omega)).symm
      by_cases heq : i.val = j.val
      · exact Fin.ext heq
      · have hj : j.val = i.val + (j.val - i.val) := (Nat.add_sub_cancel' hle).symm
        have hget_i : iterU e i.val v₀ = some (visit i) := (Option.some_get _).symm
        have hget_j : iterU e j.val v₀ = some (visit j) := (Option.some_get _).symm
        rw [← hij, hj, Nat.add_comm, iterU_add] at hget_j
        cases hmid : iterU e (j.val - i.val) v₀ with
        | none => rw [hmid] at hget_j; simp at hget_j
        | some vm =>
          rw [hmid] at hget_j
          simp only [Option.bind_some] at hget_j
          have hveq : v₀ = vm := iterU_injective e hget_i hget_j
          subst hveq
          have hd : j.val - i.val = (j.val - i.val - 1) + 1 := by omega
          rw [hd, iterU_add] at hmid
          cases hprev : iterU e (j.val - i.val - 1) v₀ with
          | none => rw [hprev] at hmid; simp at hmid
          | some vp =>
            rw [hprev] at hmid
            simp only [Option.bind_some, iterU] at hmid
            cases hvp : e (Sum.inr vp) with
            | inl _ => rw [hvp] at hmid; simp at hmid
            | inr v' =>
              rw [hvp] at hmid
              have hv' : v' = v₀ := Option.some.inj hmid
              subst hv'
              exact absurd (e.injective (ha.trans hvp.symm)) (by simp)
    exact hnotinj hinj

/-- Computable path-following map `Fin m → Fin n` for `e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u`. -/
def follow {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : Fin m) : Fin n :=
  (followAux e (u + 1) (Sum.inl a)).get (followAux_isSome e a)

theorem tracePath_follow {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : Fin m) :
    TracePath e (Sum.inl a) (follow e a) :=
  tracePath_of_followAux e (Option.some_get _).symm

theorem follow_eq_iff {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : Fin m) (y : Fin n) :
    follow e a = y ↔ TracePath e (Sum.inl a) y :=
  ⟨fun h => h ▸ tracePath_follow e a, fun h => (tracePath_follow e a).unique h⟩

/-- Constructive traced bijection `Fin m ≃ Fin n` obtained by tracing out `Fin u`. -/
def traceEquiv {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : Fin m ≃ Fin n where
  toFun := follow e
  invFun := follow e.symm
  left_inv a := by
    rw [follow_eq_iff, ← tracePath_symm_iff]
    exact tracePath_follow e a
  right_inv y := by
    rw [follow_eq_iff, tracePath_symm_iff]
    exact tracePath_follow e.symm y

theorem traceEquiv_apply {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : Fin m) :
    traceEquiv e a = follow e a := rfl

theorem traceEquiv_symm {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    (traceEquiv e).symm = traceEquiv e.symm := rfl

/-! ### Closed Cycle Detection and Exact Cycle Counting -/

/-- Computable predicate: `v : Fin u` stays in `Fin u` for `u` steps (hence lies on a closed
cycle entirely inside `Fin u`). -/
def isCycleVertex {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (v : Fin u) : Bool :=
  (iterU e u v).isSome

/-- Every vertex staying in `Fin u` for `u` steps returns to itself in `1 ≤ p ≤ u` steps! -/
theorem exists_period_of_isCycleVertex {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    {v : Fin u} (hv : isCycleVertex e v = true) :
    ∃ p : ℕ, 1 ≤ p ∧ p ≤ u ∧ iterU e p v = some v := by
  have hisSome : (iterU e u v).isSome := hv
  let visit : Fin (u + 1) → Fin u := fun i =>
    (iterU e i.val v).get (iterU_isSome_of_le e (Nat.le_of_lt_succ i.isLt) hisSome)
  have hnotinj : ¬ Function.Injective visit := by
    intro hinj
    have hcard := Fintype.card_le_of_injective visit hinj
    simp only [Fintype.card_fin] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hij, hne⟩ := hnotinj
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hne.symm (by omega)
  have hj : j.val = (j.val - i.val) + i.val := by omega
  have hgi : iterU e i.val v = some (visit i) := (Option.some_get _).symm
  have hgj : iterU e j.val v = some (visit j) := (Option.some_get _).symm
  rw [← hij, hj, iterU_add] at hgj
  cases hm : iterU e (j.val - i.val) v with
  | none => rw [hm] at hgj; simp at hgj
  | some vm =>
    rw [hm] at hgj
    simp only [Option.bind_some] at hgj
    have hveq : v = vm := iterU_injective e hgi hgj
    subst hveq
    exact ⟨j.val - i.val, by omega, by omega, hm⟩

theorem iterU_mul_self {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    {p : ℕ} {v : Fin u} (hp : iterU e p v = some v) :
    ∀ k : ℕ, iterU e (k * p) v = some v
  | 0 => by simp [iterU]
  | k + 1 => by
    rw [Nat.succ_mul, iterU_add, iterU_mul_self e hp k]
    simpa using hp

theorem isCycleVertex_iff_exists_period {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (v : Fin u) :
    isCycleVertex e v = true ↔ ∃ p : ℕ, 1 ≤ p ∧ iterU e p v = some v := by
  constructor
  · intro hv
    obtain ⟨p, h1, _, hp⟩ := exists_period_of_isCycleVertex e hv
    exact ⟨p, h1, hp⟩
  · rintro ⟨p, h1, hp⟩
    have hmul : iterU e (u * p) v = some v := iterU_mul_self e hp u
    have hle : u ≤ u * p := Nat.le_mul_of_pos_right u h1
    exact iterU_isSome_of_le e hle (by rw [hmul]; rfl)

theorem isCycleVertex_forall_isSome {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    {v : Fin u} (hv : isCycleVertex e v = true) (k : ℕ) :
    (iterU e k v).isSome := by
  obtain ⟨p, h1, hp⟩ := (isCycleVertex_iff_exists_period e v).1 hv
  have hmul : iterU e (k * p) v = some v := iterU_mul_self e hp k
  exact iterU_isSome_of_le e (Nat.le_mul_of_pos_right k h1) (by rw [hmul]; rfl)

theorem isCycleVertex_step {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    {v : Fin u} (hv : isCycleVertex e v = true) :
    ∃ w : Fin u, e (Sum.inr v) = Sum.inr w ∧ isCycleVertex e w = true := by
  have h1 : (iterU e 1 v).isSome := isCycleVertex_forall_isSome e hv 1
  simp only [iterU] at h1
  cases he : e (Sum.inr v) with
  | inl _ => rw [he] at h1; simp at h1
  | inr w =>
    refine ⟨w, rfl, ?_⟩
    have hu1 : (iterU e (u + 1) v).isSome := isCycleVertex_forall_isSome e hv (u + 1)
    simp only [iterU, he] at hu1
    exact hu1

theorem isCycleVertex_symm_iff {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (v : Fin u) :
    isCycleVertex e.symm v = isCycleVertex e v := by
  have hiter : ∀ (k : ℕ) (a b : Fin u),
      iterU e k a = some b ↔ iterU e.symm k b = some a := by
    intro k
    induction k with
    | zero => intro a b; simp [iterU, eq_comm]
    | succ k ih =>
      intro a b
      constructor
      · intro h
        simp only [iterU] at h
        cases ha : e (Sum.inr a) with
        | inl _ => rw [ha] at h; simp at h
        | inr w =>
          rw [ha] at h
          have hback := (ih w b).1 h
          rw [iterU_add, hback]
          simp only [Option.bind_some, iterU]
          have hsym : e.symm (Sum.inr w) = Sum.inr a := (Equiv.symm_apply_eq e).2 ha.symm
          rw [hsym]
      · intro h
        rw [iterU_add] at h
        cases hb : iterU e.symm k b with
        | none => rw [hb] at h; simp at h
        | some w =>
          rw [hb] at h
          simp only [Option.bind_some, iterU] at h
          cases hw : e.symm (Sum.inr w) with
          | inl _ => rw [hw] at h; simp at h
          | inr a' =>
            rw [hw] at h
            have ha' : a' = a := Option.some.inj h
            rw [ha'] at hw
            have hfwd : e (Sum.inr a) = Sum.inr w := ((Equiv.symm_apply_eq e).1 hw).symm
            simp only [iterU, hfwd]
            exact (ih w b).2 hb
  apply Bool.eq_iff_iff.2
  rw [isCycleVertex_iff_exists_period, isCycleVertex_iff_exists_period]
  constructor
  · rintro ⟨p, h1, hp⟩; exact ⟨p, h1, (hiter p v v).2 hp⟩
  · rintro ⟨p, h1, hp⟩; exact ⟨p, h1, (hiter p v v).1 hp⟩

/-- Subtype of `Fin u` consisting of vertices on closed cycles of `e`. -/
abbrev CycleSet {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :=
  { v : Fin u // isCycleVertex e v = true }

theorem iterU_one_eq_some {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) {v w : Fin u} :
    iterU e 1 v = some w ↔ e (Sum.inr v) = Sum.inr w := by
  simp only [iterU]
  cases e (Sum.inr v) <;> simp

/-- One step along a closed cycle of `e` inside `CycleSet e`. -/
def cycleStep {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (x : CycleSet e) : CycleSet e :=
  let w := (iterU e 1 x.val).get (isCycleVertex_forall_isSome e x.property 1)
  ⟨w, by
    have hw : iterU e 1 x.val = some w := (Option.some_get _).symm
    have hu1 := isCycleVertex_forall_isSome e x.property (1 + u)
    rw [iterU_add, hw] at hu1
    exact hu1⟩

theorem cycleStep_apply_eq {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (x : CycleSet e) :
    e (Sum.inr x.val) = Sum.inr (cycleStep e x).val :=
  (iterU_one_eq_some e).1 (Option.some_get _).symm

/-- The restriction of `e` to `CycleSet e` is a bijection `Equiv.Perm (CycleSet e)`. -/
def cyclePerm {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : Equiv.Perm (CycleSet e) where
  toFun := cycleStep e
  invFun x :=
    let x' : CycleSet e.symm := ⟨x.val, by rw [isCycleVertex_symm_iff]; exact x.property⟩
    let y := cycleStep e.symm x'
    ⟨y.val, by rw [← isCycleVertex_symm_iff]; exact y.property⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    let y := cycleStep e x
    let y' : CycleSet e.symm := ⟨y.val, by rw [isCycleVertex_symm_iff]; exact y.property⟩
    have h1 : e (Sum.inr x.val) = Sum.inr y.val := cycleStep_apply_eq e x
    have h2 : e.symm (Sum.inr y.val) = Sum.inr (cycleStep e.symm y').val :=
      cycleStep_apply_eq e.symm y'
    have h3 := congrArg e.symm h1
    rw [Equiv.symm_apply_apply, h2] at h3
    exact Sum.inr.inj h3.symm
  right_inv x := by
    apply Subtype.ext
    dsimp only
    let x' : CycleSet e.symm := ⟨x.val, by rw [isCycleVertex_symm_iff]; exact x.property⟩
    let y := cycleStep e.symm x'
    let y' : CycleSet e := ⟨y.val, by rw [← isCycleVertex_symm_iff]; exact y.property⟩
    have h1 : e.symm (Sum.inr x.val) = Sum.inr y.val := cycleStep_apply_eq e.symm x'
    have h2 : e (Sum.inr y.val) = Sum.inr (cycleStep e y').val := cycleStep_apply_eq e y'
    have h3 := congrArg e h1
    rw [Equiv.apply_symm_apply, h2] at h3
    exact Sum.inr.inj h3.symm

theorem cyclePerm_apply_eq {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (x : CycleSet e) :
    e (Sum.inr x.val) = Sum.inr (cyclePerm e x).val :=
  cycleStep_apply_eq e x

theorem cyclePerm_iterate_val {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    ∀ (k : ℕ) (x : CycleSet e),
      iterU e k x.val = some (((cyclePerm e)^[k] x).val)
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply]
    simp only [iterU, cyclePerm_apply_eq]
    exact cyclePerm_iterate_val e k (cyclePerm e x)

/-- Two cycle vertices lie on the same closed cycle if one reaches the other under `cyclePerm`. -/
def SameCycle {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a b : CycleSet e) : Prop :=
  ∃ k : ℕ, (cyclePerm e)^[k] a = b

theorem SameCycle.refl {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (a : CycleSet e) :
    SameCycle e a a := ⟨0, rfl⟩

theorem SameCycle.trans {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u} {a b c : CycleSet e}
    (h1 : SameCycle e a b) (h2 : SameCycle e b c) : SameCycle e a c := by
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, rfl⟩ := h2
  exact ⟨k₂ + k₁, Function.iterate_add_apply _ k₂ k₁ a⟩

theorem SameCycle.symm {m n u : ℕ} {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u} {a b : CycleSet e}
    (h : SameCycle e a b) : SameCycle e b a := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨p, h1, _, hp⟩ := exists_period_of_isCycleVertex e a.property
  have hper : (cyclePerm e)^[p] a = a := by
    apply Subtype.ext
    have hiter := cyclePerm_iterate_val e p a
    rw [hp] at hiter
    exact (Option.some.inj hiter).symm
  have hmul : ∀ t : ℕ, (cyclePerm e)^[t * p] a = a := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hper]
  have hle : k ≤ (k + 1) * p := by
    calc k ≤ k + 1 := Nat.le_succ k
    _ ≤ (k + 1) * p := Nat.le_mul_of_pos_right (k + 1) h1
  refine ⟨(k + 1) * p - k, ?_⟩
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, hmul (k + 1)]

/-- `SameCycle e` is an equivalence relation on `CycleSet e`. -/
def sameCycleSetoid {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : Setoid (CycleSet e) where
  r := SameCycle e
  iseqv := ⟨SameCycle.refl e, SameCycle.symm, SameCycle.trans⟩

/-- The finite quotient of closed cycles of `e` inside `Fin u`. -/
abbrev CycleQuot {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :=
  Quotient (sameCycleSetoid e)

theorem sameCycle_iff_bounded {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (a b : CycleSet e) :
    SameCycle e a b ↔ ∃ k : Fin u, (cyclePerm e)^[k.val] a = b := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨p, h1, hpu, hp⟩ := exists_period_of_isCycleVertex e a.property
    have hper : (cyclePerm e)^[p] a = a := by
      apply Subtype.ext
      have hiter := cyclePerm_iterate_val e p a
      rw [hp] at hiter
      exact (Option.some.inj hiter).symm
    have hmod : ∀ t : ℕ, (cyclePerm e)^[t] a = (cyclePerm e)^[t % p] a := by
      intro t
      have hdiv : t = t % p + p * (t / p) := (Nat.mod_add_div t p).symm
      conv_lhs => rw [hdiv, Function.iterate_add_apply]
      have hmul : ∀ q : ℕ, (cyclePerm e)^[p * q] a = a := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
          rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hper]
      rw [hmul]
    refine ⟨⟨k % p, lt_of_lt_of_le (Nat.mod_lt k h1) hpu⟩, (hmod k).symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨k.val, hk⟩

instance decidableSameCycle {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    DecidableRel (sameCycleSetoid e).r := fun a b =>
  decidable_of_iff (∃ k : Fin u, (cyclePerm e)^[k.val] a = b) (sameCycle_iff_bounded e a b).symm

/-- Computable check that `v : Fin u` is the minimum vertex (by `Fin.val`) in its closed cycle. -/
def isCycleMin {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (v : Fin u) : Bool :=
  isCycleVertex e v &&
    (List.finRange u).all fun k =>
      match iterU e k.val v with
      | some w => decide (v.val ≤ w.val)
      | none => false

/-- Computable exact count of closed cycles entirely contained in `Fin u`. -/
def countCycles {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) : ℕ :=
  (Finset.univ.filter (fun v : Fin u => isCycleMin e v = true)).card

theorem isCycleMin_iff {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (v : Fin u) :
    isCycleMin e v = true ↔
      ∃ hv : isCycleVertex e v = true,
        ∀ b : CycleSet e, SameCycle e ⟨v, hv⟩ b → v.val ≤ b.val.val := by
  constructor
  · intro h
    simp only [isCycleMin, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies] at h
    refine ⟨h.1, fun b hsb => ?_⟩
    obtain ⟨k, hk⟩ := (sameCycle_iff_bounded e ⟨v, h.1⟩ b).1 hsb
    have hk' := h.2 k
    have hiter := cyclePerm_iterate_val e k.val ⟨v, h.1⟩
    rw [hk] at hiter
    rw [hiter] at hk'
    simpa using hk'
  · rintro ⟨hv, hmin⟩
    simp only [isCycleMin, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      true_implies]
    refine ⟨hv, fun k => ?_⟩
    have hiter := cyclePerm_iterate_val e k.val ⟨v, hv⟩
    rw [hiter]
    have hle := hmin ((cyclePerm e)^[k.val] ⟨v, hv⟩) ⟨k.val, rfl⟩
    simpa using hle

/-- Canonical bijection between cycle-minimum vertices and closed-cycle orbits `CycleQuot e`. -/
noncomputable def cycleMinEquivQuot {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    { v : Fin u // isCycleMin e v = true } ≃ CycleQuot e := by
  classical
  let toQuot : { v : Fin u // isCycleMin e v = true } → CycleQuot e := fun x =>
    Quotient.mk (sameCycleSetoid e) ⟨x.val, ((isCycleMin_iff e x.val).1 x.property).1⟩
  have hinj : Function.Injective toQuot := by
    intro x y hxy
    have hsc : SameCycle e ⟨x.val, _⟩ ⟨y.val, _⟩ := Quotient.exact hxy
    have hle1 : x.val.val ≤ y.val.val := ((isCycleMin_iff e x.val).1 x.property).2 _ hsc
    have hle2 : y.val.val ≤ x.val.val := ((isCycleMin_iff e y.val).1 y.property).2 _ hsc.symm
    exact Subtype.ext (Fin.ext (Nat.le_antisymm hle1 hle2))
  have hsurj : Function.Surjective toQuot := by
    intro q
    refine Quotient.inductionOn q fun a => ?_
    let S : Finset (CycleSet e) := Finset.univ.filter (fun b => SameCycle e a b)
    have hne : S.Nonempty := ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, SameCycle.refl e a⟩⟩
    obtain ⟨m₀, hm₀, hmin⟩ := S.exists_min_image (fun b : CycleSet e => b.val.val) hne
    have hma : SameCycle e a m₀ := (Finset.mem_filter.1 hm₀).2
    have hm_min : isCycleMin e m₀.val = true := by
      rw [isCycleMin_iff]
      refine ⟨m₀.property, fun b hmb => ?_⟩
      exact hmin b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hma.trans hmb⟩)
    refine ⟨⟨m₀.val, hm_min⟩, ?_⟩
    exact Quotient.sound hma.symm
  exact Equiv.ofBijective toQuot ⟨hinj, hsurj⟩

/-- **Fundamental cycle-counting identity**: the computable `countCycles e` equals the
cardinality of the orbit quotient `CycleQuot e`. -/
theorem countCycles_eq_card_quot {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    countCycles e = Fintype.card (CycleQuot e) := by
  rw [countCycles, ← Fintype.card_subtype]
  exact Fintype.card_congr (cycleMinEquivQuot e)

/-! ### Cycle Quotient Bijections for JSV Axioms and Dagger -/

/-- Replacing `e` with an equivalent map that agrees on `Sum.inr _` preserves `CycleQuot`. -/
theorem countCycles_eq_of_inr_eq {m₁ n₁ m₂ n₂ u : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u ≃ Fin n₁ ⊕ Fin u) (e₂ : Fin m₂ ⊕ Fin u ≃ Fin n₂ ⊕ Fin u)
    (h : ∀ v : Fin u,
      (∀ w, e₁ (Sum.inr v) = Sum.inr w ↔ e₂ (Sum.inr v) = Sum.inr w)) :
    countCycles e₁ = countCycles e₂ := by
  have hiter : ∀ (k : ℕ) (v : Fin u), iterU e₁ k v = iterU e₂ k v := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro v
      simp only [iterU]
      cases h1 : e₁ (Sum.inr v) with
      | inl _ =>
        cases h2 : e₂ (Sum.inr v) with
        | inl _ => rfl
        | inr w =>
          have h1' := (h v w).2 h2
          rw [h1] at h1'
          exact absurd h1' (by simp)
      | inr w =>
        have h2 := (h v w).1 h1
        rw [h2]
        exact ih w
  unfold countCycles isCycleMin isCycleVertex
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiter]

theorem countCycles_zero {m n : ℕ} (e : Fin m ⊕ Fin 0 ≃ Fin n ⊕ Fin 0) :
    countCycles e = 0 := by
  unfold countCycles
  simp

/-- `e.symm` has the exact same closed-cycle count as `e`. -/
theorem countCycles_symm {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) :
    countCycles e.symm = countCycles e := by
  rw [countCycles_eq_card_quot, countCycles_eq_card_quot]
  let f : CycleSet e.symm ≃ CycleSet e :=
    { toFun := fun x => ⟨x.val, by rw [← isCycleVertex_symm_iff]; exact x.property⟩
      invFun := fun x => ⟨x.val, by rw [isCycleVertex_symm_iff]; exact x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hperm : ∀ x : CycleSet e.symm, f (cyclePerm e.symm x) = (cyclePerm e).symm (f x) := by
    intro x
    apply (cyclePerm e).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have h1 : e.symm (Sum.inr x.val) = Sum.inr (cyclePerm e.symm x).val :=
      cyclePerm_apply_eq e.symm x
    have h2 : e (Sum.inr (f (cyclePerm e.symm x)).val) =
        Sum.inr (cyclePerm e (f (cyclePerm e.symm x))).val :=
      cyclePerm_apply_eq e (f (cyclePerm e.symm x))
    have h3 : e (Sum.inr (cyclePerm e.symm x).val) = Sum.inr x.val :=
      ((Equiv.symm_apply_eq e).1 h1).symm
    exact Sum.inr.inj (h2.symm.trans h3)
  have hsame : ∀ a b : CycleSet e.symm, SameCycle e.symm a b ↔ SameCycle e (f a) (f b) := by
    intro a b
    have hfwd : ∀ (k : ℕ) (x : CycleSet e.symm),
        SameCycle e (f ((cyclePerm e.symm)^[k] x)) (f x) := by
      intro k
      induction k with
      | zero => intro x; exact SameCycle.refl e (f x)
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply]
        have hstep : cyclePerm e (f (cyclePerm e.symm x)) = f x := by
          rw [hperm, Equiv.apply_symm_apply]
        exact (ih (cyclePerm e.symm x)).trans ⟨1, hstep⟩
    have hbwd : ∀ (k : ℕ) (x : CycleSet e),
        SameCycle e.symm (f.symm ((cyclePerm e)^[k] x)) (f.symm x) := by
      intro k
      induction k with
      | zero => intro x; exact SameCycle.refl e.symm (f.symm x)
      | succ k ih =>
        intro x
        rw [Function.iterate_succ_apply]
        have hstep : cyclePerm e.symm (f.symm (cyclePerm e x)) = f.symm x := by
          apply f.injective
          rw [hperm, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
        exact (ih (cyclePerm e x)).trans ⟨1, hstep⟩
    constructor
    · rintro ⟨k, rfl⟩
      exact (hfwd k a).symm
    · rintro ⟨k, hk⟩
      have h' : f.symm ((cyclePerm e)^[k] (f a)) = b := by
        rw [hk, Equiv.symm_apply_apply]
      have hsc := hbwd k (f a)
      rw [h', Equiv.symm_apply_apply] at hsc
      exact hsc.symm
  refine Fintype.card_congr ?_
  refine Quotient.congr f fun a b => hsame a b

/-- Sliding preserves closed-cycle counts: `f ≫ (id ⊕ g)` and `(id ⊕ g) ≫ f` have isomorphic
cycle quotients via `g`. -/
theorem countCycles_sliding {m n u v : ℕ}
    (f : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin v) (g : Fin v ≃ Fin u) :
    countCycles (f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)) =
      countCycles ((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f) := by
  let eL := f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)
  let eR := (Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f
  have hiter : ∀ (k : ℕ) (y : Fin v),
      iterU eL k (g y) = (iterU eR k y).map g := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      simp only [iterU, eL, eR, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr]
      cases hf : f (Sum.inr (g y)) with
      | inl _ => simp
      | inr y' => exact ih y'
  have hcyc : ∀ y : Fin v, isCycleVertex eL (g y) = isCycleVertex eR y := by
    intro y
    apply Bool.eq_iff_iff.2
    rw [isCycleVertex_iff_exists_period, isCycleVertex_iff_exists_period]
    constructor
    · rintro ⟨p, h1, hp⟩
      rw [hiter] at hp
      cases hR : iterU eR p y with
      | none => rw [hR] at hp; simp at hp
      | some y' =>
        rw [hR] at hp
        have hy' : y' = y := g.injective (Option.some.inj hp)
        subst hy'
        exact ⟨p, h1, hR⟩
    · rintro ⟨p, h1, hp⟩
      refine ⟨p, h1, ?_⟩
      rw [hiter, hp]
      rfl
  rw [countCycles_eq_card_quot, countCycles_eq_card_quot]
  let φ : CycleSet eR ≃ CycleSet eL :=
    { toFun := fun x => ⟨g x.val, by rw [hcyc]; exact x.property⟩
      invFun := fun x => ⟨g.symm x.val, by rw [← hcyc, Equiv.apply_symm_apply]; exact x.property⟩
      left_inv := fun x => Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (g.apply_symm_apply x.val) }
  have hperm : ∀ x : CycleSet eR, φ (cyclePerm eR x) = cyclePerm eL (φ x) := by
    intro x
    apply Subtype.ext
    have hR := cyclePerm_apply_eq eR x
    have hL := cyclePerm_apply_eq eL (φ x)
    simp only [eR, eL, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, φ,
      Equiv.coe_fn_mk] at hR hL
    rw [hR] at hL
    simpa [φ, eR, eL] using Sum.inr.inj hL
  have hperm_iter : ∀ (k : ℕ) (x : CycleSet eR),
      φ ((cyclePerm eR)^[k] x) = (cyclePerm eL)^[k] (φ x) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hperm]
  refine (Fintype.card_congr ?_).symm
  refine Quotient.congr φ fun a b => ?_
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨k, (hperm_iter k a).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, φ.injective ?_⟩
    rw [hperm_iter, hk]

/-! ### Vanishing II (`Fin (u + v)`) for `traceEquiv` and `countCycles` -/

/-- Canonical reassociation `Fin (m + u) ⊕ Fin v ≃ Fin m ⊕ Fin (u + v)`. -/
def assocSum (m u v : ℕ) : Fin (m + u) ⊕ Fin v ≃ Fin m ⊕ Fin (u + v) :=
  ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin v))).trans
    (Equiv.sumAssoc (Fin m) (Fin u) (Fin v))).trans
    (Equiv.sumCongr (Equiv.refl (Fin m)) finSumFinEquiv)

theorem assocSum_inl_castAdd (m u v : ℕ) (a : Fin m) :
    assocSum m u v (Sum.inl (Fin.castAdd u a)) = Sum.inl a := by
  simp [assocSum]

theorem assocSum_inl_natAdd (m u v : ℕ) (i : Fin u) :
    assocSum m u v (Sum.inl (Fin.natAdd m i)) = Sum.inr (Fin.castAdd v i) := by
  simp [assocSum]

theorem assocSum_inr (m u v : ℕ) (j : Fin v) :
    assocSum m u v (Sum.inr j) = Sum.inr (Fin.natAdd u j) := by
  simp [assocSum]

/-- Convert `e : Fin (m₁ + m₂) ≃ Fin (n₁ + n₂)` into `Fin m₁ ⊕ Fin m₂ ≃ Fin n₁ ⊕ Fin n₂`. -/
def toSumEquiv {m₁ n₁ m₂ n₂ : ℕ} (e : Fin (m₁ + m₂) ≃ Fin (n₁ + n₂)) :
    Fin m₁ ⊕ Fin m₂ ≃ Fin n₁ ⊕ Fin n₂ :=
  (finSumFinEquiv.trans e).trans finSumFinEquiv.symm

/-- Vanishing II on `traceEquiv`: tracing `u + v` wires equals tracing `v` then `u`. -/
theorem traceEquiv_vanishing_tensor {m n u v : ℕ}
    (e : Fin m ⊕ Fin (u + v) ≃ Fin n ⊕ Fin (u + v)) :
    let eAssoc : Fin (m + u) ⊕ Fin v ≃ Fin (n + u) ⊕ Fin v :=
      ((assocSum m u v).trans e).trans (assocSum n u v).symm
    traceEquiv e = traceEquiv (toSumEquiv (traceEquiv eAssoc)) := by
  intro eAssoc
  apply Equiv.ext
  intro a
  rw [traceEquiv_apply, traceEquiv_apply, follow_eq_iff]
  have hlift_v : ∀ {x : Fin (m + u) ⊕ Fin v} {z : Fin (n + u)},
      TracePath eAssoc x z →
      (∀ y : Fin n, z = Fin.castAdd u y → TracePath e (assocSum m u v x) y) ∧
      (∀ i : Fin u, z = Fin.natAdd n i →
        ∀ y : Fin n, TracePath e (Sum.inr (Fin.castAdd v i)) y →
          TracePath e (assocSum m u v x) y) := by
    intro x z h
    induction h with
    | stop =>
      rename_i x' z' h0
      have h0' : e (assocSum m u v x') = assocSum n u v (Sum.inl z') := by
        have := congrArg (assocSum n u v) h0
        simpa [eAssoc] using this
      constructor
      · intro y hy; subst hy
        rw [assocSum_inl_castAdd] at h0'
        exact TracePath.stop h0'
      · intro i hi y hty; subst hi
        rw [assocSum_inl_natAdd] at h0'
        exact TracePath.step h0' hty
    | step =>
      rename_i x' v' _ hstep _ ih
      have hstep' : e (assocSum m u v x') = Sum.inr (Fin.natAdd u v') := by
        have := congrArg (assocSum n u v) hstep
        simpa [eAssoc, assocSum_inr] using this
      constructor
      · intro y hy; exact TracePath.step hstep' (ih.1 y hy)
      · intro i hi y hty; exact TracePath.step hstep' (ih.2 i hi y hty)
  have hlift : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
      TracePath (toSumEquiv (traceEquiv eAssoc)) x y →
      TracePath e (assocSum m u v (Sum.inl (finSumFinEquiv x))) y := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      have h0' : traceEquiv eAssoc (finSumFinEquiv x') = Fin.castAdd u y' := by
        have := congrArg finSumFinEquiv h0
        simpa [toSumEquiv] using this
      have htp : TracePath eAssoc (Sum.inl (finSumFinEquiv x')) (Fin.castAdd u y') :=
        (follow_eq_iff eAssoc _ _).1 h0'
      exact (hlift_v htp).1 y' rfl
    | step =>
      rename_i x' i' y' hstep _ ih
      have hstep' : traceEquiv eAssoc (finSumFinEquiv x') = Fin.natAdd n i' := by
        have := congrArg finSumFinEquiv hstep
        simpa [toSumEquiv] using this
      have htp : TracePath eAssoc (Sum.inl (finSumFinEquiv x')) (Fin.natAdd n i') :=
        (follow_eq_iff eAssoc _ _).1 hstep'
      have ih' : TracePath e (Sum.inr (Fin.castAdd v i')) y' := by
        simpa only [finSumFinEquiv_apply_right, assocSum_inl_natAdd] using ih
      exact (hlift_v htp).2 i' rfl y' ih'
  have hgoal := hlift (tracePath_follow (toSumEquiv (traceEquiv eAssoc)) a)
  simpa only [finSumFinEquiv_apply_left, assocSum_inl_castAdd] using hgoal

/-- Vanishing II on `countCycles`: closed cycles in `Fin (u + v)` partition into closed cycles
staying in `Fin v` and closed cycles visiting `Fin u`. -/
theorem countCycles_vanishing_tensor {m n u v : ℕ}
    (e : Fin m ⊕ Fin (u + v) ≃ Fin n ⊕ Fin (u + v)) :
    let eAssoc : Fin (m + u) ⊕ Fin v ≃ Fin (n + u) ⊕ Fin v :=
      ((assocSum m u v).trans e).trans (assocSum n u v).symm
    countCycles e = countCycles eAssoc + countCycles (toSumEquiv (traceEquiv eAssoc)) := by
  intro eAssoc
  let eU : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u := toSumEquiv (traceEquiv eAssoc)
  change countCycles e = countCycles eAssoc + countCycles eU
  rw [countCycles_eq_card_quot, countCycles_eq_card_quot, countCycles_eq_card_quot,
    ← Fintype.card_sum]
  have heAssoc_inr : ∀ w : Fin v,
      e (Sum.inr (Fin.natAdd u w)) = assocSum n u v (eAssoc (Sum.inr w)) := by
    intro w
    simp [eAssoc, assocSum_inr]
  have heAssoc_u : ∀ i : Fin u,
      e (Sum.inr (Fin.castAdd v i)) = assocSum n u v (eAssoc (Sum.inl (Fin.natAdd m i))) := by
    intro i
    simp [eAssoc, assocSum_inl_natAdd]
  -- 1. Lifting `Fin v`-paths of `eAssoc` to `Fin (u + v)`-paths of `e`.
  have hiter_v : ∀ (k : ℕ) (w w' : Fin v),
      iterU eAssoc k w = some w' → iterU e k (Fin.natAdd u w) = some (Fin.natAdd u w') := by
    intro k
    induction k with
    | zero => intro w w' h; cases h; rfl
    | succ k ih =>
      intro w w' h
      simp only [iterU] at h ⊢
      rw [heAssoc_inr]
      cases hst : eAssoc (Sum.inr w) with
      | inl _ => rw [hst] at h; simp at h
      | inr w₁ =>
        rw [hst] at h
        rw [assocSum_inr]
        exact ih w₁ w' h
  have hv_to_uv : ∀ w : Fin v, isCycleVertex eAssoc w = true →
      isCycleVertex e (Fin.natAdd u w) = true := by
    intro w hw
    obtain ⟨p, h1, hp⟩ := (isCycleVertex_iff_exists_period eAssoc w).1 hw
    exact (isCycleVertex_iff_exists_period e (Fin.natAdd u w)).2 ⟨p, h1, hiter_v p w w hp⟩
  -- 2. Lifting `Fin u`-paths of `eU` to `Fin (u + v)`-paths of `e`.
  have hpath_u_aux : ∀ {x : Fin (m + u) ⊕ Fin v} {y : Fin (n + u)},
      TracePath eAssoc x y → ∀ u₂ : Fin u, y = Fin.natAdd n u₂ →
      (∀ u₁ : Fin u, x = Sum.inl (Fin.natAdd m u₁) →
        ∃ d : ℕ, 1 ≤ d ∧ iterU e d (Fin.castAdd v u₁) = some (Fin.castAdd v u₂)) ∧
      (∀ w : Fin v, x = Sum.inr w →
        ∃ d : ℕ, 1 ≤ d ∧ iterU e d (Fin.natAdd u w) = some (Fin.castAdd v u₂)) := by
    intro x y htp
    induction htp with
    | stop h0 =>
      intro u₂ hy; subst hy
      constructor
      · intro u₁ hu₁; subst hu₁
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [iterU, heAssoc_u, h0, assocSum_inl_natAdd]
      · intro w hw; subst hw
        refine ⟨1, Nat.le_refl 1, ?_⟩
        simp only [iterU, heAssoc_inr, h0, assocSum_inl_natAdd]
    | step =>
      rename_i _ w₁ _ hstep _ ih
      intro u₂ hy
      constructor
      · intro u₁ hu₁; subst hu₁
        obtain ⟨d, _, hi⟩ := (ih u₂ hy).2 w₁ rfl
        refine ⟨d + 1, Nat.le_add_left 1 d, ?_⟩
        simp only [iterU, heAssoc_u, hstep, assocSum_inr]
        exact hi
      · intro w hw; subst hw
        obtain ⟨d, _, hi⟩ := (ih u₂ hy).2 w₁ rfl
        refine ⟨d + 1, Nat.le_add_left 1 d, ?_⟩
        simp only [iterU, heAssoc_inr, hstep, assocSum_inr]
        exact hi
  have hiter_u : ∀ (k : ℕ) (u₁ u₂ : Fin u),
      iterU eU k u₁ = some u₂ →
      ∃ d : ℕ, k ≤ d ∧ iterU e d (Fin.castAdd v u₁) = some (Fin.castAdd v u₂) := by
    intro k
    induction k with
    | zero => intro u₁ u₂ h; cases h; exact ⟨0, Nat.le_refl 0, rfl⟩
    | succ k ih =>
      intro u₁ u₂ h
      simp only [iterU] at h
      cases hst : eU (Sum.inr u₁) with
      | inl _ => rw [hst] at h; simp at h
      | inr u' =>
        rw [hst] at h
        have htr : traceEquiv eAssoc (Fin.natAdd m u₁) = Fin.natAdd n u' := by
          have := congrArg finSumFinEquiv hst
          simpa [eU, toSumEquiv] using this
        have htp : TracePath eAssoc (Sum.inl (Fin.natAdd m u₁)) (Fin.natAdd n u') :=
          (follow_eq_iff eAssoc _ _).1 htr
        obtain ⟨d₁, hd₁, hi₁⟩ := (hpath_u_aux htp u' rfl).1 u₁ rfl
        obtain ⟨d₂, hd₂, hi₂⟩ := ih u' u₂ h
        refine ⟨d₁ + d₂, by omega, ?_⟩
        rw [iterU_add, hi₁]
        exact hi₂
  have hu_to_uv : ∀ u₀ : Fin u, isCycleVertex eU u₀ = true →
      isCycleVertex e (Fin.castAdd v u₀) = true := by
    intro u₀ hu₀
    obtain ⟨p, h1, hp⟩ := (isCycleVertex_iff_exists_period eU u₀).1 hu₀
    obtain ⟨d, hpd, hd⟩ := hiter_u p u₀ u₀ hp
    exact (isCycleVertex_iff_exists_period e (Fin.castAdd v u₀)).2 ⟨d, le_trans h1 hpd, hd⟩
  -- 3. Extracting first-hit `eU` steps from `e`-paths between `Fin.castAdd v` vertices.
  have hfirst_v : ∀ (k : ℕ) (w : Fin v) (u₁ : Fin u),
      iterU e (k + 1) (Fin.natAdd u w) = some (Fin.castAdd v u₁) →
      (∀ t < k, ∀ u' : Fin u, iterU e (t + 1) (Fin.natAdd u w) ≠ some (Fin.castAdd v u')) →
      TracePath eAssoc (Sum.inr w) (Fin.natAdd n u₁) := by
    intro k
    induction k with
    | zero =>
      intro w u₁ h _
      simp only [iterU, heAssoc_inr] at h
      cases hst : eAssoc (Sum.inr w) with
      | inl z =>
        rw [hst] at h
        induction z using Fin.addCases with
        | left y => rw [assocSum_inl_castAdd] at h; simp at h
        | right u' =>
          rw [assocSum_inl_natAdd] at h
          have hu' : Fin.castAdd v u' = Fin.castAdd v u₁ := Option.some.inj h
          have heq : u' = u₁ := Fin.ext (by simpa using congrArg Fin.val hu')
          subst heq
          exact TracePath.stop hst
      | inr w' =>
        rw [hst, assocSum_inr] at h
        have hbad : Fin.natAdd u w' = Fin.castAdd v u₁ := Option.some.inj h
        have hval := congrArg Fin.val hbad
        simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
        omega
    | succ k ih =>
      intro w u₁ h hno
      simp only [iterU, heAssoc_inr] at h
      cases hst : eAssoc (Sum.inr w) with
      | inl z =>
        rw [hst] at h
        induction z using Fin.addCases with
        | left y => rw [assocSum_inl_castAdd] at h; simp at h
        | right u' =>
          have h0 := hno 0 (Nat.zero_lt_succ k) u'
          simp only [iterU, heAssoc_inr, hst, assocSum_inl_natAdd] at h0
          exact absurd rfl h0
      | inr w' =>
        rw [hst, assocSum_inr] at h
        refine TracePath.step hst (ih w' u₁ h fun t ht u' hbad => ?_)
        have hbad' : iterU e (t + 1 + 1) (Fin.natAdd u w) = some (Fin.castAdd v u') := by
          conv_lhs => unfold iterU
          rw [heAssoc_inr, hst, assocSum_inr]
          exact hbad
        exact hno (t + 1) (Nat.succ_lt_succ ht) u' hbad'
  have hfirst_u : ∀ (k : ℕ) (u₀ u₁ : Fin u),
      iterU e (k + 1) (Fin.castAdd v u₀) = some (Fin.castAdd v u₁) →
      (∀ t < k, ∀ u' : Fin u, iterU e (t + 1) (Fin.castAdd v u₀) ≠ some (Fin.castAdd v u')) →
      eU (Sum.inr u₀) = Sum.inr u₁ := by
    intro k u₀ u₁ h hno
    have htp : TracePath eAssoc (Sum.inl (Fin.natAdd m u₀)) (Fin.natAdd n u₁) := by
      cases k with
      | zero =>
        simp only [iterU, heAssoc_u] at h
        cases hst : eAssoc (Sum.inl (Fin.natAdd m u₀)) with
        | inl z =>
          rw [hst] at h
          induction z using Fin.addCases with
          | left y => rw [assocSum_inl_castAdd] at h; simp at h
          | right u' =>
            rw [assocSum_inl_natAdd] at h
            have heq : u' = u₁ := Fin.ext (by simpa using congrArg Fin.val (Option.some.inj h))
            subst heq
            exact TracePath.stop hst
        | inr w' =>
          rw [hst, assocSum_inr] at h
          have hval := congrArg Fin.val (Option.some.inj h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
          omega
      | succ k =>
        simp only [iterU, heAssoc_u] at h
        cases hst : eAssoc (Sum.inl (Fin.natAdd m u₀)) with
        | inl z =>
          rw [hst] at h
          induction z using Fin.addCases with
          | left y => rw [assocSum_inl_castAdd] at h; simp at h
          | right u' =>
            have h0 := hno 0 (Nat.zero_lt_succ k) u'
            simp only [iterU, heAssoc_u, hst, assocSum_inl_natAdd] at h0
            exact absurd rfl h0
        | inr w' =>
          rw [hst, assocSum_inr] at h
          refine TracePath.step hst (hfirst_v k w' u₁ h fun t ht u' hbad => ?_)
          have hbad' : iterU e (t + 1 + 1) (Fin.castAdd v u₀) = some (Fin.castAdd v u') := by
            conv_lhs => unfold iterU
            rw [heAssoc_u, hst, assocSum_inr]
            exact hbad
          exact hno (t + 1) (Nat.succ_lt_succ ht) u' hbad'
    have htr : traceEquiv eAssoc (Fin.natAdd m u₀) = Fin.natAdd n u₁ :=
      (follow_eq_iff eAssoc _ _).2 htp
    simp only [eU, toSumEquiv, Equiv.trans_apply, finSumFinEquiv_apply_right, htr,
      finSumFinEquiv_symm_apply_natAdd]
  -- Strong induction: any `e`-path of length `d` from `castAdd v u₁` to `castAdd v u₂`
  -- lifts to an `eU`-path (and if `d ≥ 1`, then length `r ≥ 1`).
  have h_uv_to_u : ∀ (d : ℕ) (u₁ u₂ : Fin u),
      iterU e d (Fin.castAdd v u₁) = some (Fin.castAdd v u₂) →
      ∃ r : ℕ, (1 ≤ d → 1 ≤ r) ∧ iterU eU r u₁ = some u₂ := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u₁ u₂ hd
      cases d with
      | zero =>
        have heq : u₁ = u₂ := Fin.ext (by simpa using congrArg Fin.val (Option.some.inj hd))
        subst heq
        exact ⟨0, fun h => absurd h (by omega), rfl⟩
      | succ d' =>
        classical
        have hex : ∃ k : ℕ, ∃ u' : Fin u, iterU e (k + 1) (Fin.castAdd v u₁) =
            some (Fin.castAdd v u') := ⟨d', u₂, hd⟩
        let k₀ := Nat.find hex
        have hk₀_spec : ∃ u' : Fin u, iterU e (k₀ + 1) (Fin.castAdd v u₁) =
            some (Fin.castAdd v u') := Nat.find_spec hex
        obtain ⟨u', hu'⟩ := hk₀_spec
        have hk₀_le : k₀ ≤ d' := Nat.find_min' hex ⟨u₂, hd⟩
        have hno : ∀ t < k₀, ∀ u'' : Fin u,
            iterU e (t + 1) (Fin.castAdd v u₁) ≠ some (Fin.castAdd v u'') := by
          intro t ht u'' hbad
          exact Nat.find_min hex ht ⟨u'', hbad⟩
        have hstep : eU (Sum.inr u₁) = Sum.inr u' := hfirst_u k₀ u₁ u' hu' hno
        have hrem : iterU e (d' - k₀) (Fin.castAdd v u') = some (Fin.castAdd v u₂) := by
          have hadd : d' + 1 = (k₀ + 1) + (d' - k₀) := by omega
          rw [hadd, iterU_add, hu'] at hd
          exact hd
        obtain ⟨r', _, hr'⟩ := ih (d' - k₀) (by omega) u' u₂ hrem
        refine ⟨r' + 1, fun _ => Nat.succ_le_succ (Nat.zero_le r'), ?_⟩
        simp only [iterU, hstep]
        exact hr'
  -- 4. Build the bijection `CycleQuot eAssoc ⊕ CycleQuot eU ≃ CycleQuot e`.
  let φL : CycleQuot eAssoc → CycleQuot e :=
    Quotient.lift
      (fun w : CycleSet eAssoc =>
        Quotient.mk (sameCycleSetoid e) ⟨Fin.natAdd u w.val, hv_to_uv w.val w.property⟩)
      (fun w₁ w₂ h => by
        apply Quotient.sound
        obtain ⟨k, rfl⟩ := h
        refine ⟨k, Subtype.ext ?_⟩
        have hi := cyclePerm_iterate_val eAssoc k w₁
        have hi' := cyclePerm_iterate_val e k ⟨Fin.natAdd u w₁.val, hv_to_uv w₁.val w₁.property⟩
        have hv := hiter_v k w₁.val ((cyclePerm eAssoc)^[k] w₁).val hi
        exact (Option.some.inj (hi'.symm.trans hv)))
  let φR : CycleQuot eU → CycleQuot e :=
    Quotient.lift
      (fun x : CycleSet eU =>
        Quotient.mk (sameCycleSetoid e) ⟨Fin.castAdd v x.val, hu_to_uv x.val x.property⟩)
      (fun x₁ x₂ h => by
        apply Quotient.sound
        obtain ⟨k, rfl⟩ := h
        have hi := cyclePerm_iterate_val eU k x₁
        obtain ⟨d, _, hd⟩ := hiter_u k x₁.val ((cyclePerm eU)^[k] x₁).val hi
        refine ⟨d, Subtype.ext ?_⟩
        have hi' := cyclePerm_iterate_val e d ⟨Fin.castAdd v x₁.val, hu_to_uv x₁.val x₁.property⟩
        exact (Option.some.inj (hi'.symm.trans hd)))
  let φ : CycleQuot eAssoc ⊕ CycleQuot eU → CycleQuot e := Sum.elim φL φR
  have hinj : Function.Injective φ := by
    rintro (q₁ | q₁) (q₂ | q₂) h
    · refine congrArg Sum.inl ?_
      refine Quotient.inductionOn₂ q₁ q₂ (fun w₁ w₂ h => ?_) h
      have hsc : SameCycle e ⟨Fin.natAdd u w₁.val, hv_to_uv w₁.val w₁.property⟩
          ⟨Fin.natAdd u w₂.val, hv_to_uv w₂.val w₂.property⟩ := Quotient.exact h
      obtain ⟨k, hk⟩ := hsc
      have hi1 := cyclePerm_iterate_val e k ⟨Fin.natAdd u w₁.val, hv_to_uv w₁.val w₁.property⟩
      rw [hk] at hi1
      have hi2 := cyclePerm_iterate_val eAssoc k w₁
      have hv := hiter_v k w₁.val ((cyclePerm eAssoc)^[k] w₁).val hi2
      have heq : ((cyclePerm eAssoc)^[k] w₁).val = w₂.val :=
        Fin.ext (by
          have := congrArg Fin.val (Option.some.inj (hv.symm.trans hi1))
          simp only [Fin.val_natAdd] at this
          omega)
      exact Quotient.sound ⟨k, Subtype.ext heq⟩
    · refine Quotient.inductionOn₂ q₁ q₂ (fun w x h => ?_) h
      have hsc : SameCycle e ⟨Fin.natAdd u w.val, hv_to_uv w.val w.property⟩
          ⟨Fin.castAdd v x.val, hu_to_uv x.val x.property⟩ := Quotient.exact h
      obtain ⟨k, hk⟩ := hsc
      have hi1 := cyclePerm_iterate_val e k ⟨Fin.natAdd u w.val, hv_to_uv w.val w.property⟩
      rw [hk] at hi1
      have hi2 := cyclePerm_iterate_val eAssoc k w
      have hv := hiter_v k w.val ((cyclePerm eAssoc)^[k] w).val hi2
      have hbad := congrArg Fin.val (Option.some.inj (hv.symm.trans hi1))
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hbad
      omega
    · refine Quotient.inductionOn₂ q₁ q₂ (fun x w h => ?_) h
      have hsc : SameCycle e ⟨Fin.natAdd u w.val, hv_to_uv w.val w.property⟩
          ⟨Fin.castAdd v x.val, hu_to_uv x.val x.property⟩ := (Quotient.exact h).symm
      obtain ⟨k, hk⟩ := hsc
      have hi1 := cyclePerm_iterate_val e k ⟨Fin.natAdd u w.val, hv_to_uv w.val w.property⟩
      rw [hk] at hi1
      have hi2 := cyclePerm_iterate_val eAssoc k w
      have hv := hiter_v k w.val ((cyclePerm eAssoc)^[k] w).val hi2
      have hbad := congrArg Fin.val (Option.some.inj (hv.symm.trans hi1))
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hbad
      omega
    · refine congrArg Sum.inr ?_
      refine Quotient.inductionOn₂ q₁ q₂ (fun x₁ x₂ h => ?_) h
      have hsc : SameCycle e ⟨Fin.castAdd v x₁.val, hu_to_uv x₁.val x₁.property⟩
          ⟨Fin.castAdd v x₂.val, hu_to_uv x₂.val x₂.property⟩ := Quotient.exact h
      obtain ⟨k, hk⟩ := hsc
      have hi1 := cyclePerm_iterate_val e k ⟨Fin.castAdd v x₁.val, hu_to_uv x₁.val x₁.property⟩
      rw [hk] at hi1
      obtain ⟨r, _, hr⟩ := h_uv_to_u k x₁.val x₂.val hi1
      have hi2 := cyclePerm_iterate_val eU r x₁
      have heq : ((cyclePerm eU)^[r] x₁).val = x₂.val := Option.some.inj (hi2.symm.trans hr)
      exact Quotient.sound ⟨r, Subtype.ext heq⟩
  have hsurj : Function.Surjective φ := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    classical
    by_cases hhit : ∃ k : ℕ, ∃ u₀ : Fin u, iterU e k x.val = some (Fin.castAdd v u₀)
    · obtain ⟨k, u₀, hk⟩ := hhit
      have hsc : SameCycle e x ((cyclePerm e)^[k] x) := ⟨k, rfl⟩
      have hval : ((cyclePerm e)^[k] x).val = Fin.castAdd v u₀ := by
        have hi := cyclePerm_iterate_val e k x
        exact Option.some.inj (hi.symm.trans hk)
      have hx_u : isCycleVertex e (Fin.castAdd v u₀) = true := by
        rw [← hval]; exact ((cyclePerm e)^[k] x).property
      obtain ⟨p, h1, hp⟩ := (isCycleVertex_iff_exists_period e (Fin.castAdd v u₀)).1 hx_u
      obtain ⟨r, hr1, hr⟩ := h_uv_to_u p u₀ u₀ hp
      have hu₀ : isCycleVertex eU u₀ = true :=
        (isCycleVertex_iff_exists_period eU u₀).2 ⟨r, hr1 h1, hr⟩
      refine ⟨Sum.inr (Quotient.mk (sameCycleSetoid eU) ⟨u₀, hu₀⟩), ?_⟩
      change Quotient.mk (sameCycleSetoid e) ⟨Fin.castAdd v u₀, _⟩ =
        Quotient.mk (sameCycleSetoid e) x
      apply Quotient.sound
      have heq_sub : (⟨Fin.castAdd v u₀, hu_to_uv u₀ hu₀⟩ : CycleSet e) = (cyclePerm e)^[k] x :=
        Subtype.ext hval.symm
      rw [heq_sub]
      exact hsc.symm
    · push Not at hhit
      have hnat : ∀ k : ℕ, ∃ w : Fin v, iterU e k x.val = some (Fin.natAdd u w) := by
        intro k
        have hs : (iterU e k x.val).isSome := isCycleVertex_forall_isSome e x.property k
        cases hk : iterU e k x.val with
        | none => rw [hk] at hs; simp at hs
        | some z =>
          induction z using Fin.addCases with
          | left u₀ => exact absurd hk (hhit k u₀)
          | right w => exact ⟨w, rfl⟩
      obtain ⟨w₀, hw₀⟩ := hnat 0
      have hxval : x.val = Fin.natAdd u w₀ := Option.some.inj hw₀
      have hv_iter : ∀ k : ℕ, ∀ w : Fin v,
          (∀ t ≤ k, ∃ w' : Fin v, iterU e t (Fin.natAdd u w) = some (Fin.natAdd u w')) →
          (iterU eAssoc k w).isSome := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k ih =>
          intro w hall
          obtain ⟨w₁, hw₁⟩ := hall 1 (Nat.succ_le_succ (Nat.zero_le k))
          simp only [iterU, heAssoc_inr] at hw₁ ⊢
          cases hst : eAssoc (Sum.inr w) with
          | inl z =>
            rw [hst] at hw₁
            induction z using Fin.addCases with
            | left y => rw [assocSum_inl_castAdd] at hw₁; simp at hw₁
            | right u' =>
              rw [assocSum_inl_natAdd] at hw₁
              have hbad := congrArg Fin.val (Option.some.inj hw₁)
              simp only [Fin.val_castAdd, Fin.val_natAdd] at hbad
              omega
          | inr w' =>
            rw [hst, assocSum_inr] at hw₁
            have heqw : w' = w₁ := Fin.ext (by
              have := congrArg Fin.val (Option.some.inj hw₁)
              simp only [Fin.val_natAdd] at this; omega)
            subst heqw
            refine ih w' fun t ht => ?_
            obtain ⟨w'', hw''⟩ := hall (t + 1) (Nat.succ_le_succ ht)
            simp only [iterU, heAssoc_inr, hst, assocSum_inr] at hw''
            exact ⟨w'', hw''⟩
      have hw₀_cyc : isCycleVertex eAssoc w₀ = true := by
        refine hv_iter v w₀ fun t _ => ?_
        obtain ⟨w', hw'⟩ := hnat t
        rw [hxval] at hw'
        exact ⟨w', hw'⟩
      refine ⟨Sum.inl (Quotient.mk (sameCycleSetoid eAssoc) ⟨w₀, hw₀_cyc⟩), ?_⟩
      change Quotient.mk (sameCycleSetoid e) ⟨Fin.natAdd u w₀, _⟩ =
        Quotient.mk (sameCycleSetoid e) x
      have heq_sub : (⟨Fin.natAdd u w₀, hv_to_uv w₀ hw₀_cyc⟩ : CycleSet e) = x :=
        Subtype.ext hxval.symm
      rw [heq_sub]
  exact (Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).symm

/-! ### `FreeTracedBijPROP : DaggerPROP.{0}` and `TracedPROP` / `DaggerTracedPROP` Instances -/

/-- `homCast` on `TracedBij` casts the underlying bijection and preserves `loops`. -/
theorem homCast_tracedBij {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : TracedBij m₁ n₁) :
    homCast (Hom := TracedBij) hm hn f =
      ⟨homCast (Hom := fun a b => Fin a ≃ Fin b) hm hn f.perm, f.loops⟩ := by
  subst hm; subst hn; rfl

/-- The free traced symmetric monoidal dagger PROP: morphisms `m ⟶ n` are `TracedBij m n`. -/
def FreeTracedBijPROP : DaggerPROP.{0} where
  Hom m n := TracedBij m n
  id n := ⟨Equiv.refl (Fin n), 0⟩
  comp f g := ⟨f.perm.trans g.perm, f.loops + g.loops⟩
  tensor f g := ⟨finEquivTensor f.perm g.perm, f.loops + g.loops⟩
  braid m n := ⟨finEquivBraid m n, 0⟩
  id_comp f := by cases f; simp
  comp_id f := by cases f; simp
  assoc f g h := by cases f; cases g; cases h; simp [Equiv.trans_assoc, Nat.add_assoc]
  tensor_id m n := TracedBij.ext (PermPROP.tensor_id m n) rfl
  tensor_comp f₁ g₁ f₂ g₂ :=
    TracedBij.ext (PermPROP.tensor_comp f₁.perm g₁.perm f₂.perm g₂.perm) (by dsimp only; omega)
  tensor_assoc f₁ f₂ f₃ := by
    rw [homCast_tracedBij]
    exact TracedBij.ext (PermPROP.tensor_assoc f₁.perm f₂.perm f₃.perm) (by dsimp only; omega)
  tensor_zero_left f := by
    rw [homCast_tracedBij]
    exact TracedBij.ext (PermPROP.tensor_zero_left f.perm) (by dsimp only; omega)
  tensor_zero_right f := by
    rw [homCast_tracedBij]
    exact TracedBij.ext (PermPROP.tensor_zero_right f.perm) (by dsimp only; omega)
  braid_natural f g :=
    TracedBij.ext (PermPROP.braid_natural f.perm g.perm) (by dsimp only; omega)
  braid_symm m n := TracedBij.ext (PermPROP.braid_symm m n) rfl
  braid_hexagon m n k := by
    rw [homCast_tracedBij, homCast_tracedBij]
    exact TracedBij.ext (PermPROP.braid_hexagon m n k) rfl
  dagger f := ⟨f.perm.symm, f.loops⟩
  dagger_id _ := rfl
  dagger_comp _ _ := TracedBij.ext rfl (by dsimp only; omega)
  dagger_dagger _ := rfl
  dagger_tensor f₁ f₂ := TracedBij.ext (PermDaggerPROP.dagger_tensor f₁.perm f₂.perm) rfl
  dagger_braid m n := TracedBij.ext (PermDaggerPROP.dagger_braid m n) rfl

/-- Constructive trace on `TracedBij`: follows wires through `Fin u` and adds closed `u`-cycles
to `loops`. -/
def traceBij {m n u : ℕ} (f : TracedBij (m + u) (n + u)) : TracedBij m n :=
  let e := toSumEquiv f.perm
  ⟨traceEquiv e, f.loops + countCycles e⟩

/-- Helper: `toSumEquiv` of a composition is composition of `toSumEquiv`. -/
theorem toSumEquiv_trans {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (e₁ : Fin (m₁ + m₂) ≃ Fin (n₁ + n₂)) (e₂ : Fin (n₁ + n₂) ≃ Fin (k₁ + k₂)) :
    toSumEquiv (e₁.trans e₂) = (toSumEquiv e₁).trans (toSumEquiv e₂) := by
  ext x
  simp [toSumEquiv]

/-- Helper: `toSumEquiv` of `finEquivTensor g h` is `Equiv.sumCongr g h`. -/
theorem toSumEquiv_tensor {m₁ n₁ m₂ n₂ : ℕ} (g : Fin m₁ ≃ Fin n₁) (h : Fin m₂ ≃ Fin n₂) :
    toSumEquiv (finEquivTensor g h) = Equiv.sumCongr g h := by
  ext x
  cases x <;> simp [toSumEquiv, finEquivTensor]

/-- Helper: `toSumEquiv` of `finEquivBraid u u` is `Equiv.sumComm`. -/
theorem toSumEquiv_braid (u : ℕ) :
    toSumEquiv (finEquivBraid u u) = Equiv.sumComm (Fin u) (Fin u) := by
  unfold toSumEquiv finEquivBraid
  apply Equiv.ext; intro x
  simp

/-- Helper: `toSumEquiv` commutes with `Equiv.symm`. -/
theorem toSumEquiv_symm {m₁ n₁ m₂ n₂ : ℕ} (e : Fin (m₁ + m₂) ≃ Fin (n₁ + n₂)) :
    toSumEquiv e.symm = (toSumEquiv e).symm := by
  ext x
  simp [toSumEquiv]

/-- Helper: `toSumEquiv` of a `homCast` along `Nat.add_assoc` matches `assocSum` conjugation. -/
theorem toSumEquiv_homCast_assoc {m n u v : ℕ} (e : Fin (m + (u + v)) ≃ Fin (n + (u + v))) :
    toSumEquiv (homCast (Hom := fun a b => Fin a ≃ Fin b)
      (Nat.add_assoc m u v).symm (Nat.add_assoc n u v).symm e) =
      ((assocSum m u v).trans (toSumEquiv e)).trans (assocSum n u v).symm := by
  have hcast : ∀ (a b c : ℕ) (x : Fin (a + b) ⊕ Fin c),
      (finSumFinEquiv (assocSum a b c x)).val =
        (Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv x)).val := by
    intro a b c x
    cases x with
    | inl ab =>
      refine Fin.addCases (fun i => ?_) (fun j => ?_) ab
      · simp [assocSum_inl_castAdd]
      · simp [assocSum_inl_natAdd]
    | inr k =>
      simp [assocSum_inr, Nat.add_assoc]
  apply Equiv.ext; intro x
  apply (finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_assoc n u v)).toEquiv).injective
  apply Fin.ext
  have hL : ∀ y : Fin (n + u) ⊕ Fin v,
      ((finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_assoc n u v)).toEquiv) y).val =
        (finSumFinEquiv (assocSum n u v y)).val := fun y => (hcast n u v y).symm
  rw [hL, hL]
  simp only [toSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  have h1 : finSumFinEquiv (assocSum n u v (finSumFinEquiv.symm
      (homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_assoc m u v).symm
        (Nat.add_assoc n u v).symm e (finSumFinEquiv x)))) =
      Fin.cast (Nat.add_assoc n u v) (homCast (Hom := fun a b => Fin a ≃ Fin b)
        (Nat.add_assoc m u v).symm (Nat.add_assoc n u v).symm e (finSumFinEquiv x)) := by
    apply Fin.ext
    rw [hcast, Equiv.apply_symm_apply]
  rw [h1, homCast_finEquiv]
  simp only [Fin.val_cast]
  congr 2
  apply Fin.ext
  rw [hcast]

/-- **`FreeTracedBijPROP` is a `TracedPROP`** (all 7 Joyal–Street–Verity axioms verified). -/
instance instTracedPROP : TracedPROP FreeTracedBijPROP.toPROP where
  trace {_ _ _} f := traceBij f
  trace_tightening_left {m' m n u} g f := by
    change traceBij ⟨(finEquivTensor g.perm (Equiv.refl (Fin u))).trans f.perm,
        g.loops + 0 + f.loops⟩ =
      ⟨g.perm.trans (traceEquiv (toSumEquiv f.perm)),
        g.loops + (f.loops + countCycles (toSumEquiv f.perm))⟩
    unfold traceBij
    rw [toSumEquiv_trans, toSumEquiv_tensor]
    apply TracedBij.ext
    · apply Equiv.ext; intro a
      rw [traceEquiv_apply, Equiv.trans_apply, follow_eq_iff]
      have htp : TracePath (toSumEquiv f.perm) (Sum.inl (g.perm a))
          (traceEquiv (toSumEquiv f.perm) (g.perm a)) :=
        tracePath_follow (toSumEquiv f.perm) (g.perm a)
      have hlift : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
          TracePath (toSumEquiv f.perm) x y →
          ∀ x' : Fin m' ⊕ Fin u, Equiv.sumCongr g.perm (Equiv.refl (Fin u)) x' = x →
            TracePath ((Equiv.sumCongr g.perm (Equiv.refl (Fin u))).trans (toSumEquiv f.perm))
              x' y := by
        intro x y h
        induction h with
        | stop h0 =>
          intro x' hx'
          exact TracePath.stop (by simp [hx', h0])
        | step =>
          rename_i _ v₁ _ hstep _ ih
          intro x' hx'
          exact TracePath.step (by simp [hx', hstep]) (ih (Sum.inr v₁) rfl)
      exact hlift htp (Sum.inl a) rfl
    · dsimp only
      have hc : countCycles ((Equiv.sumCongr g.perm (Equiv.refl (Fin u))).trans
          (toSumEquiv f.perm)) = countCycles (toSumEquiv f.perm) := by
        refine countCycles_eq_of_inr_eq _ _ fun v w => by simp
      rw [hc]; omega
  trace_tightening_right {m n n' u} f h := by
    change traceBij ⟨f.perm.trans (finEquivTensor h.perm (Equiv.refl (Fin u))),
        f.loops + (h.loops + 0)⟩ =
      ⟨(traceEquiv (toSumEquiv f.perm)).trans h.perm,
        f.loops + countCycles (toSumEquiv f.perm) + h.loops⟩
    unfold traceBij
    rw [toSumEquiv_trans, toSumEquiv_tensor]
    apply TracedBij.ext
    · apply Equiv.ext; intro a
      rw [traceEquiv_apply, Equiv.trans_apply, follow_eq_iff]
      have htp : TracePath (toSumEquiv f.perm) (Sum.inl a)
          (traceEquiv (toSumEquiv f.perm) a) :=
        tracePath_follow (toSumEquiv f.perm) a
      have hlift : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
          TracePath (toSumEquiv f.perm) x y →
          TracePath ((toSumEquiv f.perm).trans (Equiv.sumCongr h.perm (Equiv.refl (Fin u))))
            x (h.perm y) := by
        intro x y hp
        induction hp with
        | stop h0 => exact TracePath.stop (by simp [h0])
        | step hstep _ ih => exact TracePath.step (by simp [hstep]) ih
      exact hlift htp
    · dsimp only
      have hc : countCycles ((toSumEquiv f.perm).trans
          (Equiv.sumCongr h.perm (Equiv.refl (Fin u)))) = countCycles (toSumEquiv f.perm) := by
        refine countCycles_eq_of_inr_eq _ _ fun v w => ?_
        simp only [Equiv.trans_apply]
        cases toSumEquiv f.perm (Sum.inr v) <;> simp
      rw [hc]; omega
  trace_vanishing_unit {m n} f := by
    let f' : TracedBij (m + 0) (n + 0) := f
    change traceBij f' = homCast (Hom := TracedBij) (Nat.add_zero m) (Nat.add_zero n) f'
    rw [homCast_tracedBij]
    unfold traceBij
    apply TracedBij.ext
    · apply Equiv.ext; intro a
      rw [traceEquiv_apply, follow_eq_iff, homCast_finEquiv]
      apply TracePath.stop
      simp only [toSumEquiv, Equiv.trans_apply, finSumFinEquiv_apply_left]
      have hcast : finSumFinEquiv (Sum.inl (Fin.cast (Nat.add_zero n)
          (f'.perm (Fin.cast (Nat.add_zero m).symm a))) : Fin n ⊕ Fin 0) =
          f'.perm (Fin.castAdd 0 a) := by
        apply Fin.ext
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, Fin.val_cast]
        congr 2
      exact (Equiv.symm_apply_eq finSumFinEquiv).2 hcast.symm
    · dsimp only
      rw [countCycles_zero, Nat.add_zero]
  trace_vanishing_tensor {m n u v} f := by
    let f' : TracedBij (m + (u + v)) (n + (u + v)) := f
    change traceBij f' = traceBij (traceBij (homCast (Hom := TracedBij)
      (Nat.add_assoc m u v).symm (Nat.add_assoc n u v).symm f'))
    rw [homCast_tracedBij]
    unfold traceBij
    dsimp only
    rw [toSumEquiv_homCast_assoc]
    apply TracedBij.ext
    · exact traceEquiv_vanishing_tensor (toSumEquiv f'.perm)
    · dsimp only
      rw [countCycles_vanishing_tensor (toSumEquiv f'.perm)]
      omega
  trace_superposing {w m n u} f := by
    change ⟨finEquivTensor (Equiv.refl (Fin w)) (traceEquiv (toSumEquiv f.perm)),
        0 + (f.loops + countCycles (toSumEquiv f.perm))⟩ =
      traceBij (homCast (Hom := TracedBij) (Nat.add_assoc w m u).symm
        (Nat.add_assoc w n u).symm ⟨finEquivTensor (Equiv.refl (Fin w)) f.perm, 0 + f.loops⟩)
    rw [homCast_tracedBij]
    unfold traceBij
    let eL := toSumEquiv (homCast (Hom := fun a b => Fin a ≃ Fin b)
      (Nat.add_assoc w m u).symm (Nat.add_assoc w n u).symm
      (finEquivTensor (Equiv.refl (Fin w)) f.perm))
    have heL_inl_left : ∀ i : Fin w,
        eL (Sum.inl (Fin.castAdd m i)) = Sum.inl (Fin.castAdd n i) := by
      intro i
      apply finSumFinEquiv.injective
      apply Fin.ext
      simp only [eL, toSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
        finSumFinEquiv_apply_left, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
        Fin.val_castAdd, i.isLt, ↓reduceDIte, Equiv.refl_apply]
    have heL_inl_right : ∀ a : Fin m,
        eL (Sum.inl (Fin.natAdd w a)) =
          Sum.map (Fin.natAdd w) id (toSumEquiv f.perm (Sum.inl a)) := by
      intro a
      apply finSumFinEquiv.injective
      apply Fin.ext
      simp only [eL, toSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
        finSumFinEquiv_apply_left, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val]
      have hnot : ¬ (Fin.castAdd u (Fin.natAdd w a)).val < w := by
        simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨(Fin.castAdd u (Fin.natAdd w a)).val - w, by
          simp only [Fin.val_castAdd, Fin.val_natAdd]; omega⟩ : Fin (m + u)) = Fin.castAdd u a := by
        apply Fin.ext; simp only [Fin.val_castAdd, Fin.val_natAdd]; omega
      rw [hsub]
      cases hfa : finSumFinEquiv.symm (f.perm (Fin.castAdd u a)) with
      | inl y =>
        have hval := congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).1 hfa)
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hval
        simp [hval]
      | inr v =>
        have hval := congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).1 hfa)
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hval
        simp [hval, Nat.add_assoc]
    have heL_inr : ∀ v : Fin u,
        eL (Sum.inr v) = Sum.map (Fin.natAdd w) id (toSumEquiv f.perm (Sum.inr v)) := by
      intro v
      apply finSumFinEquiv.injective
      apply Fin.ext
      simp only [eL, toSumEquiv, Equiv.trans_apply, Equiv.apply_symm_apply,
        finSumFinEquiv_apply_right, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val]
      have hnot : ¬ (Fin.natAdd (w + m) v).val < w := by
        simp only [Fin.val_natAdd]; omega
      simp only [hnot, ↓reduceDIte]
      have hsub : (⟨(Fin.natAdd (w + m) v).val - w, by
          simp only [Fin.val_natAdd]; omega⟩ : Fin (m + u)) = Fin.natAdd m v := by
        apply Fin.ext; simp only [Fin.val_natAdd]; omega
      rw [hsub]
      cases hfv : finSumFinEquiv.symm (f.perm (Fin.natAdd m v)) with
      | inl y =>
        have hval := congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).1 hfv)
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hval
        simp [hval]
      | inr v' =>
        have hval := congrArg Fin.val ((Equiv.symm_apply_eq finSumFinEquiv).1 hfv)
        simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hval
        simp [hval, Nat.add_assoc]
    apply TracedBij.ext
    · apply Equiv.ext; intro x
      symm
      change traceEquiv eL x =
        finEquivTensor (Equiv.refl (Fin w)) (traceEquiv (toSumEquiv f.perm)) x
      rw [traceEquiv_apply, follow_eq_iff]
      refine Fin.addCases (fun i => ?_) (fun a => ?_) x
      · rw [finEquivTensor_apply_castAdd, Equiv.refl_apply]
        exact TracePath.stop (heL_inl_left i)
      · rw [finEquivTensor_apply_natAdd]
        have htp := tracePath_follow (toSumEquiv f.perm) a
        have hlift : ∀ {z : Fin m ⊕ Fin u} {y : Fin n},
            TracePath (toSumEquiv f.perm) z y →
            TracePath eL (Sum.map (Fin.natAdd w) id z) (Fin.natAdd w y) := by
          intro z y hp
          induction hp with
          | stop =>
            rename_i z' _ h0
            cases z' with
            | inl a' => exact TracePath.stop (by simp [heL_inl_right, h0])
            | inr v => exact TracePath.stop (by simp [heL_inr, h0])
          | step =>
            rename_i z' _ _ hstep _ ih
            cases z' with
            | inl a' => exact TracePath.step (by simp [heL_inl_right, hstep]) ih
            | inr v => exact TracePath.step (by simp [heL_inr, hstep]) ih
        exact hlift htp
    · dsimp only
      have hc : countCycles eL = countCycles (toSumEquiv f.perm) := by
        refine countCycles_eq_of_inr_eq eL (toSumEquiv f.perm) fun v v' => ?_
        rw [heL_inr]
        cases toSumEquiv f.perm (Sum.inr v) <;> simp
      change 0 + (f.loops + countCycles (toSumEquiv f.perm)) = 0 + f.loops + countCycles eL
      rw [hc]; omega
  trace_yanking u := by
    change traceBij ⟨finEquivBraid u u, 0⟩ = ⟨Equiv.refl (Fin u), 0⟩
    unfold traceBij
    rw [toSumEquiv_braid]
    apply TracedBij.ext
    · apply Equiv.ext; intro a
      rw [traceEquiv_apply, Equiv.refl_apply, follow_eq_iff]
      exact TracePath.step (v := a) (by simp [Equiv.sumComm])
        (TracePath.stop (by simp [Equiv.sumComm]))
    · dsimp only
      have hc : countCycles (Equiv.sumComm (Fin u) (Fin u)) = 0 := by
        unfold countCycles
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        simp only [isCycleMin, isCycleVertex, Bool.and_eq_true, not_and]
        intro h
        cases u with
        | zero => exact v.elim0
        | succ u' => simp [iterU, Equiv.sumComm] at h
      rw [hc]
  trace_sliding {m n u v} f g := by
    change traceBij ⟨f.perm.trans (finEquivTensor (Equiv.refl (Fin n)) g.perm),
        f.loops + (0 + g.loops)⟩ =
      traceBij ⟨(finEquivTensor (Equiv.refl (Fin m)) g.perm).trans f.perm,
        0 + g.loops + f.loops⟩
    unfold traceBij
    rw [toSumEquiv_trans, toSumEquiv_tensor, toSumEquiv_trans, toSumEquiv_tensor]
    apply TracedBij.ext
    · apply Equiv.ext; intro a
      rw [traceEquiv_apply, follow_eq_iff]
      have htp := tracePath_follow
        ((Equiv.sumCongr (Equiv.refl (Fin m)) g.perm).trans (toSumEquiv f.perm)) a
      have hlift : ∀ {x : Fin m ⊕ Fin v} {y : Fin n},
          TracePath ((Equiv.sumCongr (Equiv.refl (Fin m)) g.perm).trans (toSumEquiv f.perm)) x y →
          TracePath ((toSumEquiv f.perm).trans (Equiv.sumCongr (Equiv.refl (Fin n)) g.perm))
            (Sum.map id g.perm x) y := by
        intro x y hp
        induction hp with
        | stop =>
          rename_i x' y' h0
          exact TracePath.stop (by
            cases x' with
            | inl a' =>
              simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
                Sum.map_inl, id_eq] at h0 ⊢
              rw [h0]; rfl
            | inr v' =>
              simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr] at h0 ⊢
              rw [h0]; rfl)
        | step =>
          rename_i x' v' _ hstep _ ih
          exact TracePath.step (by
            cases x' with
            | inl a' =>
              simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.refl_apply,
                Sum.map_inl, id_eq] at hstep ⊢
              rw [hstep]; rfl
            | inr v'' =>
              simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr] at hstep ⊢
              rw [hstep]; rfl) ih
      exact hlift htp
    · dsimp only
      rw [countCycles_sliding (toSumEquiv f.perm) g.perm]
      omega

/-- **`FreeTracedBijPROP` is a `DaggerTracedPROP`**: `(trace f)† = trace (f†)`. -/
instance instDaggerTracedPROP : DaggerTracedPROP FreeTracedBijPROP where
  dagger_trace {m n u} f := by
    change ⟨(traceEquiv (toSumEquiv f.perm)).symm, f.loops + countCycles (toSumEquiv f.perm)⟩ =
      traceBij ⟨f.perm.symm, f.loops⟩
    unfold traceBij
    apply TracedBij.ext
    · rw [toSumEquiv_symm, traceEquiv_symm]
    · dsimp only
      rw [toSumEquiv_symm, countCycles_symm]

end FreeTracedBij

end CoherenceTheorems

