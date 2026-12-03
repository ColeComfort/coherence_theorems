/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.Coherence.FreeTracedBij

/-!
# Brauer Diagrams and the Brauer Dagger PROP

Constructs `BrauerDiagram m n` (fixed-point-free involutions on `Fin m ⊕ Fin n` paired with a
scalar loop count), its constructive terminating composition via `FreeTracedBij.traceEquiv` and
`FreeTracedBij.countCycles`, the algebraic laws, `BrauerPROP : DaggerPROP.{0}`, and its
`SelfDualPROP` and `SelfDualDaggerPROP` instances.
-/

@[expose] public section

namespace CoherenceTheorems

/-! ### Brauer Diagrams and Constructive Composition -/

/-- A Brauer diagram from `m` inputs to `n` outputs: a fixed-point-free involution pairing
the `m + n` boundary ports `Fin m ⊕ Fin n`, together with a count `loops : ℕ` of closed loops. -/
@[ext]
structure BrauerDiagram (m n : ℕ) where
  inv : Equiv.Perm (Fin m ⊕ Fin n)
  inv_involutive : ∀ x, inv (inv x) = x
  inv_no_fixed : ∀ x, inv x ≠ x
  loops : ℕ

namespace BrauerDiagram

open FreeTracedBij

theorem inv_symm {m n : ℕ} (d : BrauerDiagram m n) : d.inv.symm = d.inv := by
  ext x
  apply d.inv.injective
  rw [Equiv.apply_symm_apply, d.inv_involutive]

theorem homCast_eq {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (d : BrauerDiagram m₁ n₁) :
    homCast (Hom := BrauerDiagram) hm hn d =
      { inv :=
          ((Equiv.sumCongr (Fin.castOrderIso hm.symm).toEquiv
              (Fin.castOrderIso hn.symm).toEquiv).trans d.inv).trans
            (Equiv.sumCongr (Fin.castOrderIso hm).toEquiv (Fin.castOrderIso hn).toEquiv)
        inv_involutive := by subst hm; subst hn; intro x; simpa using d.inv_involutive x
        inv_no_fixed := by subst hm; subst hn; intro x; simpa using d.inv_no_fixed x
        loops := d.loops } := by
  subst hm; subst hn
  ext x
  · simp
  · rfl

/-! #### General Trace and Involution-Trace Helpers -/

/-- Any finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fpf_invol {α : Type*} [Fintype α]
    (f : α → α) (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have haux : ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → Even n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [← hcard]; exact ⟨0, rfl⟩
      · have hfa : f a ∈ s := hclosed a ha
        have hne_a : f a ≠ a := hne a
        let s' : Finset α := (s.erase a).erase (f a)
        have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.2 ⟨hne_a, hfa⟩
        have hcard' : s'.card + 2 = n := by
          have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
          have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_mem
          omega
        have hclosed' : ∀ x ∈ s', f x ∈ s' := by
          intro x hx
          have hx1 : x ≠ f a := (Finset.mem_erase.1 hx).1
          have hx2 : x ∈ s.erase a := (Finset.mem_erase.1 hx).2
          have hx3 : x ≠ a := (Finset.mem_erase.1 hx2).1
          have hx4 : x ∈ s := (Finset.mem_erase.1 hx2).2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hclosed x hx4⟩⟩
          · intro hfx; exact hx3 (by rw [← hf x, hfx, hf])
          · intro hfx; exact hx1 (by rw [← hf x, hfx])
        obtain ⟨k, hk⟩ := ih s'.card (by omega) s' rfl hclosed'
        exact ⟨k + 1, by omega⟩
  exact haux (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)

theorem finEquivBraid_inl (a b : ℕ) (i : Fin a) :
    finEquivBraid a b (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
  simp [finEquivBraid]

theorem finEquivBraid_inr (a b : ℕ) (j : Fin b) :
    finEquivBraid a b (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := by
  simp [finEquivBraid]

theorem finEquivTensor_inl {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (i : Fin m₁) :
    finEquivTensor e₁ e₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (e₁ i)) := by
  simp [finEquivTensor]

theorem finEquivTensor_inr {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (j : Fin m₂) :
    finEquivTensor e₁ e₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (e₂ j)) := by
  simp [finEquivTensor]

theorem assocSum_inl_inl (m u v : ℕ) (a : Fin m) :
    assocSum m u v (Sum.inl (finSumFinEquiv (Sum.inl a))) = Sum.inl a := by
  simp [assocSum]

theorem assocSum_inl_inr (m u v : ℕ) (i : Fin u) :
    assocSum m u v (Sum.inl (finSumFinEquiv (Sum.inr i))) =
      Sum.inr (finSumFinEquiv (Sum.inl i)) := by
  simp [assocSum]

theorem assocSum_inr' (m u v : ℕ) (j : Fin v) :
    assocSum m u v (Sum.inr j) = Sum.inr (finSumFinEquiv (Sum.inr j)) := by
  simp [assocSum]

/-- Sliding on `traceEquiv`: `f ≫ (id ⊕ g)` and `(id ⊕ g) ≫ f` have the same traced bijection. -/
theorem traceEquiv_sliding {m n u v : ℕ}
    (f : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin v) (g : Fin v ≃ Fin u) :
    traceEquiv (f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)) =
      traceEquiv ((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f) := by
  let eL := f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)
  let eR := (Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f
  have hpath : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
      TracePath eL x y → TracePath eR (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm x) y := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      cases hfx : f x' with
      | inl y'' =>
        simp only [eL, Equiv.trans_apply, hfx] at h0
        have hy : y'' = y' := Sum.inl.inj h0
        subst hy
        apply TracePath.stop
        cases x' <;> simp [eR, hfx]
      | inr v' =>
        simp only [eL, Equiv.trans_apply, hfx] at h0
        exact absurd h0 (by simp)
    | step =>
      rename_i x' u' y' hstep _ ih
      cases hfx : f x' with
      | inl y'' =>
        simp only [eL, Equiv.trans_apply, hfx] at hstep
        exact absurd hstep (by simp)
      | inr v' =>
        simp only [eL, Equiv.trans_apply, hfx] at hstep
        have hv : g v' = u' := Sum.inr.inj hstep
        have hstep' : eR (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm x') = Sum.inr v' := by
          cases x' <;> simp [eR, hfx]
        have ih' : TracePath eR (Sum.inr v') y' := by
          simpa [← hv] using ih
        exact TracePath.step hstep' ih'
  apply Equiv.ext; intro a
  apply Eq.symm
  rw [traceEquiv_apply, traceEquiv_apply, follow_eq_iff]
  simpa using hpath (tracePath_follow eL a)

/-- Conjugating the boundary ports of `e` commutes with `traceEquiv` and preserves `countCycles`. -/
theorem traceEquiv_boundary_conj {m m' n n' u : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') :
    traceEquiv (((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
        (Equiv.sumCongr β (Equiv.refl (Fin u)))) =
      (α.trans (traceEquiv e)).trans β := by
  let e' := ((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
    (Equiv.sumCongr β (Equiv.refl (Fin u)))
  have hpath : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
      TracePath e x y → TracePath e' (Equiv.sumCongr α.symm (Equiv.refl (Fin u)) x) (β y) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [e', h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := v')
      · cases x' <;> simp [e', hstep]
      · simpa using ih
  apply Equiv.ext; intro a
  rw [traceEquiv_apply, Equiv.trans_apply, Equiv.trans_apply, traceEquiv_apply, follow_eq_iff]
  simpa using hpath (tracePath_follow e (α a))

theorem countCycles_boundary_conj {m m' n n' u : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') :
    countCycles (((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
        (Equiv.sumCongr β (Equiv.refl (Fin u)))) = countCycles e := by
  refine countCycles_eq_of_inr_eq _ e fun v w => ?_
  cases he : e (Sum.inr v) <;> simp [he]

theorem traceEquiv_interface_conj {m n u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (g : Fin v ≃ Fin u) :
    traceEquiv (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
        (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm)) = traceEquiv e := by
  rw [traceEquiv_sliding]
  have hcancel : (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm).trans
      (Equiv.sumCongr (Equiv.refl (Fin m)) g) = Equiv.refl _ := by
    ext x; cases x <;> simp
  rw [← Equiv.trans_assoc, hcancel, Equiv.refl_trans]

theorem countCycles_interface_conj {m n u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (g : Fin v ≃ Fin u) :
    countCycles (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
        (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm)) = countCycles e := by
  rw [countCycles_sliding]
  have hcancel : (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm).trans
      (Equiv.sumCongr (Equiv.refl (Fin m)) g) = Equiv.refl _ := by
    ext x; cases x <;> simp
  rw [← Equiv.trans_assoc, hcancel, Equiv.refl_trans]

theorem traceEquiv_conj {m m' n n' u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') (g : Fin v ≃ Fin u) :
    traceEquiv (((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm)) =
      (α.trans (traceEquiv e)).trans β := by
  have h1 : ((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm) =
      ((Equiv.sumCongr α (Equiv.refl (Fin v))).trans
        (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
          (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm))).trans
        (Equiv.sumCongr β (Equiv.refl (Fin v))) := by
    ext x; cases x <;> simp
  rw [h1, traceEquiv_boundary_conj, traceEquiv_interface_conj]

theorem countCycles_conj {m m' n n' u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') (g : Fin v ≃ Fin u) :
    countCycles (((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm)) =
      countCycles e := by
  have h1 : ((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm) =
      ((Equiv.sumCongr α (Equiv.refl (Fin v))).trans
        (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
          (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm))).trans
        (Equiv.sumCongr β (Equiv.refl (Fin v))) := by
    ext x; cases x <;> simp
  rw [h1, countCycles_boundary_conj, countCycles_interface_conj]

/-- Canonical splitting
`(Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂)) ≃ (Fin m₁ ⊕ Fin u₁) ⊕ (Fin m₂ ⊕ Fin u₂)`. -/
def sumSplit (m₁ m₂ u₁ u₂ : ℕ) :
    Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂) ≃ (Fin m₁ ⊕ Fin u₁) ⊕ (Fin m₂ ⊕ Fin u₂) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin m₁) (Fin m₂) (Fin u₁) (Fin u₂))

/-- Disjoint sum of two traced bijections. -/
def sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂) ≃ Fin (n₁ + n₂) ⊕ Fin (u₁ + u₂) :=
  ((sumSplit m₁ m₂ u₁ u₂).trans (Equiv.sumCongr e₁ e₂)).trans (sumSplit n₁ n₂ u₁ u₂).symm

theorem traceEquiv_sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    traceEquiv (sumGlue e₁ e₂) = finEquivTensor (traceEquiv e₁) (traceEquiv e₂) := by
  have h1 : ∀ {x : Fin m₁ ⊕ Fin u₁} {y : Fin n₁},
      TracePath e₁ x y →
        TracePath (sumGlue e₁ e₂) ((sumSplit m₁ m₂ u₁ u₂).symm (Sum.inl x))
          (finSumFinEquiv (Sum.inl y)) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [sumGlue, sumSplit, h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := finSumFinEquiv (Sum.inl v'))
      · cases x' <;> simp [sumGlue, sumSplit, hstep]
      · simpa [sumSplit] using ih
  have h2 : ∀ {x : Fin m₂ ⊕ Fin u₂} {y : Fin n₂},
      TracePath e₂ x y →
        TracePath (sumGlue e₁ e₂) ((sumSplit m₁ m₂ u₁ u₂).symm (Sum.inr x))
          (finSumFinEquiv (Sum.inr y)) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [sumGlue, sumSplit, h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := finSumFinEquiv (Sum.inr v'))
      · cases x' <;> simp [sumGlue, sumSplit, hstep]
      · simpa [sumSplit] using ih
  apply Equiv.ext; intro a
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective a
  rw [traceEquiv_apply, follow_eq_iff]
  cases z with
  | inl i =>
    have ht := h1 (tracePath_follow e₁ i)
    simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, sumSplit,
      finEquivTensor_inl, traceEquiv_apply] using ht
  | inr j =>
    have ht := h2 (tracePath_follow e₂ j)
    simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, sumSplit,
      finEquivTensor_inr, traceEquiv_apply] using ht

theorem countCycles_sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    countCycles (sumGlue e₁ e₂) = countCycles e₁ + countCycles e₂ := by
  rw [countCycles_vanishing_tensor (sumGlue e₁ e₂)]
  let eAssoc : Fin ((m₁ + m₂) + u₁) ⊕ Fin u₂ ≃ Fin ((n₁ + n₂) + u₁) ⊕ Fin u₂ :=
    ((assocSum (m₁ + m₂) u₁ u₂).trans (sumGlue e₁ e₂)).trans (assocSum (n₁ + n₂) u₁ u₂).symm
  have hc2 : countCycles eAssoc = countCycles e₂ := by
    refine countCycles_eq_of_inr_eq eAssoc e₂ fun v w => ?_
    cases h : e₂ (Sum.inr v) <;> simp [eAssoc, sumGlue, sumSplit, assocSum, h]
  have hc1 : countCycles (toSumEquiv (traceEquiv eAssoc)) = countCycles e₁ := by
    refine countCycles_eq_of_inr_eq (toSumEquiv (traceEquiv eAssoc)) e₁ fun v w => ?_
    have hev : eAssoc (Sum.inl (finSumFinEquiv (Sum.inr v))) =
        match e₁ (Sum.inr v) with
        | Sum.inl y => Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl y))))
        | Sum.inr w' => Sum.inl (finSumFinEquiv (Sum.inr w')) := by
      cases h : e₁ (Sum.inr v) <;> simp [eAssoc, sumGlue, sumSplit, assocSum, h]
    cases h : e₁ (Sum.inr v) with
    | inl y =>
      rw [h] at hev
      have htr : traceEquiv eAssoc (finSumFinEquiv (Sum.inr v)) =
          finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl y))) :=
        (follow_eq_iff eAssoc _ _).2 (TracePath.stop hev)
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, htr]
    | inr w' =>
      rw [h] at hev
      have htr : traceEquiv eAssoc (finSumFinEquiv (Sum.inr v)) =
          finSumFinEquiv (Sum.inr w') :=
        (follow_eq_iff eAssoc _ _).2 (TracePath.stop hev)
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, htr]
  rw [hc2, hc1, Nat.add_comm]

/-! #### Involution-Trace Core: Fixed-Point-Freeness, Involutivity, and Even Cycle Count -/

/-- Conjugating `E = D ≫ (id ⊕ F)` by `(id ⊕ F)` yields `E.symm`. -/
theorem invTrace_symm_eq {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) :
    (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)).symm =
      (Equiv.sumCongr (Equiv.refl (Fin b)) F).trans
        ((D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)).trans
          (Equiv.sumCongr (Equiv.refl (Fin b)) F)) := by
  have hD_symm : D.symm = D := by
    apply Equiv.ext; intro x; apply D.injective; rw [Equiv.apply_symm_apply, hD_invol]
  have hF_symm : F.symm = F := by
    apply Equiv.ext; intro v; apply F.injective; rw [Equiv.apply_symm_apply, hF_invol]
  ext x
  cases x with
  | inl a =>
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, hD_symm, Equiv.trans_apply]
    cases h : D (Sum.inl a) with
    | inl a' => simp
    | inr v => simp [hF_invol]
  | inr v =>
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inr, hF_symm, hD_symm, Equiv.trans_apply]
    cases h : D (Sum.inr (F v)) with
    | inl a' => simp
    | inr w => simp [hF_invol]

/-- The traced bijection of `D ≫ (id ⊕ F)` is an involution. -/
theorem invTrace_involutive {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) :
    ∀ a : Fin b,
      traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F))
        (traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) a) = a := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  have hsymm : (traceEquiv E).symm = traceEquiv E := by
    rw [traceEquiv_symm, invTrace_symm_eq D hD_invol F hF_invol]
    have hF_symm : F.symm = F := by
      apply Equiv.ext; intro v; apply F.injective; rw [Equiv.apply_symm_apply, hF_invol]
    have hconj := traceEquiv_interface_conj E F
    rw [hF_symm] at hconj
    rw [← Equiv.trans_assoc, hconj]
  intro a
  calc
    traceEquiv E (traceEquiv E a) = (traceEquiv E).symm (traceEquiv E a) := by rw [hsymm]
    _ = a := Equiv.symm_apply_apply (traceEquiv E) a

/-- **Palindrome Lemma**: starting from any interface port `v : Fin u`, no path inside `Fin u`
under `E = D ≫ (id ⊕ F)` can reach its partner `F v`. -/
theorem no_uPath_flip {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    ∀ (n : ℕ) (v : Fin u),
      iterU (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) n v ≠ some (F v) := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v h
    match n with
    | 0 =>
      simp only [iterU] at h
      exact hF_ne v (Option.some.inj h).symm
    | 1 =>
      simp only [iterU, Equiv.trans_apply] at h
      cases hD : D (Sum.inr v) with
      | inl _ => rw [hD] at h; simp at h
      | inr w =>
        rw [hD] at h
        simp only [Equiv.sumCongr_apply, Sum.map_inr] at h
        have hw : w = v := F.injective (Option.some.inj h)
        rw [hw] at hD
        exact hD_ne (Sum.inr v) hD
    | k + 2 =>
      have hsplit1 : (k + 2) = 1 + (k + 1) := by omega
      have h1 := h
      rw [hsplit1, iterU_add] at h1
      cases hstep1 : iterU E 1 v with
      | none => rw [hstep1] at h1; simp at h1
      | some w₁ =>
        rw [hstep1, Option.bind_some] at h1
        have hEv : E (Sum.inr v) = Sum.inr w₁ := (iterU_one_eq_some E).1 hstep1
        have hDv : D (Sum.inr v) = Sum.inr (F w₁) := by
          cases hD : D (Sum.inr v) with
          | inl _ => simp [E, hD] at hEv
          | inr z =>
            simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inr] at hEv
            have hz : F z = w₁ := Sum.inr.inj hEv
            rw [← hz, hF_invol]
        have hDFw₁ : D (Sum.inr (F w₁)) = Sum.inr v := by
          rw [← hDv, hD_invol]
        have hEFw₁ : E (Sum.inr (F w₁)) = Sum.inr (F v) := by
          simp [E, hDFw₁]
        have hsplit2 : (k + 1) = k + 1 := rfl
        rw [hsplit2, iterU_add] at h1
        cases hstep2 : iterU E k w₁ with
        | none => rw [hstep2] at h1; simp at h1
        | some w₂ =>
          rw [hstep2, Option.bind_some] at h1
          have hEw₂ : E (Sum.inr w₂) = Sum.inr (F v) := (iterU_one_eq_some E).1 h1
          have hw₂ : w₂ = F w₁ := Sum.inr.inj (E.injective (hEw₂.trans hEFw₁.symm))
          rw [hw₂] at hstep2
          exact ih k (by omega) w₁ hstep2

/-- The traced bijection of `D ≫ (id ⊕ F)` has no fixed points. -/
theorem invTrace_no_fixed {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    ∀ a : Fin b, traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) a ≠ a := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  intro a hfix
  have htp : TracePath E (Sum.inl a) a := (follow_eq_iff E a a).1 hfix
  rcases (tracePath_iff_uPath (e := E)).1 htp with h0 | ⟨v, w, hv, hu, hw⟩
  · cases hD : D (Sum.inl a) with
    | inl a' =>
      simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply] at h0
      rw [Sum.inl.inj h0] at hD
      exact hD_ne (Sum.inl a) hD
    | inr _ => simp [E, hD] at h0
  · have hDa : D (Sum.inl a) = Sum.inr (F v) := by
      cases hD : D (Sum.inl a) with
      | inl _ => simp [E, hD] at hv
      | inr z =>
        simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inr] at hv
        rw [← Sum.inr.inj hv, hF_invol]
    have hEFv : E (Sum.inr (F v)) = Sum.inl a := by
      have hD2 : D (Sum.inr (F v)) = Sum.inl a := by rw [← hDa, hD_invol]
      simp [E, hD2]
    have hw_eq : w = F v := Sum.inr.inj (E.injective (hw.trans hEFv.symm))
    subst hw_eq
    have hu_iter : ∀ {x y : Fin u}, UPath E x y → ∃ k : ℕ, iterU E k x = some y := by
      intro x y hup
      induction hup with
      | refl _ => exact ⟨0, rfl⟩
      | step hst _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, by simp [iterU, hst, hk]⟩
    obtain ⟨k, hk⟩ := hu_iter hu
    exact no_uPath_flip D hD_invol hD_ne F hF_invol hF_ne k v hk

/-- Every closed cycle of `D ≫ (id ⊕ F)` is paired with its distinct reversed twin under `F`,
so `countCycles (D ≫ (id ⊕ F))` is always even! -/
theorem invTrace_even_cycles {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    Even (countCycles (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F))) := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  have hiter_symm : ∀ (k : ℕ) (v : Fin u),
      iterU E.symm k (F v) = (iterU E k v).map F := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      have hstep : E.symm (Sum.inr (F v)) =
          Equiv.sumCongr (Equiv.refl (Fin b)) F (E (Sum.inr v)) := by
        rw [invTrace_symm_eq D hD_invol F hF_invol]
        simp [E, hF_invol]
      simp only [iterU, hstep]
      cases hE : E (Sum.inr v) with
      | inl _ => simp
      | inr w => simp [ih w]
  have hcyc_F : ∀ v : Fin u, isCycleVertex E (F v) = isCycleVertex E v := by
    intro v
    rw [← isCycleVertex_symm_iff E (F v)]
    unfold isCycleVertex
    rw [hiter_symm]
    cases iterU E u v <;> rfl
  let revSet : CycleSet E → CycleSet E := fun x =>
    ⟨F x.val, by rw [hcyc_F]; exact x.property⟩
  have hrev_invol : ∀ x : CycleSet E, revSet (revSet x) = x :=
    fun x => Subtype.ext (hF_invol x.val)
  have hrev_step : ∀ x : CycleSet E,
      cyclePerm E (revSet (cyclePerm E x)) = revSet x := by
    intro x
    apply Subtype.ext
    have hx := cyclePerm_apply_eq E x
    have hstep : E.symm (Sum.inr (F x.val)) = Sum.inr (F (cyclePerm E x).val) := by
      rw [invTrace_symm_eq D hD_invol F hF_invol]
      simp [E, hF_invol, hx]
    have hfwd : E (Sum.inr (F (cyclePerm E x).val)) = Sum.inr (F x.val) :=
      ((Equiv.symm_apply_eq E).1 hstep).symm
    have hcp := cyclePerm_apply_eq E (revSet (cyclePerm E x))
    exact Sum.inr.inj (hcp.symm.trans hfwd)
  have hrev_same : ∀ a b : CycleSet E, SameCycle E a b → SameCycle E (revSet a) (revSet b) := by
    rintro a b ⟨k, rfl⟩
    have haux : ∀ (n : ℕ) (x : CycleSet E),
        SameCycle E (revSet ((cyclePerm E)^[n] x)) (revSet x) := by
      intro n
      induction n with
      | zero => intro x; exact SameCycle.refl E (revSet x)
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply]
        exact (ih (cyclePerm E x)).trans ⟨1, hrev_step x⟩
    exact (haux k a).symm
  let revQuot : CycleQuot E → CycleQuot E :=
    Quotient.lift (fun x => Quotient.mk (sameCycleSetoid E) (revSet x))
      (fun a b h => Quotient.sound (hrev_same a b h))
  have hq_invol : ∀ q : CycleQuot E, revQuot (revQuot q) = q := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    change Quotient.mk (sameCycleSetoid E) (revSet (revSet x)) = Quotient.mk (sameCycleSetoid E) x
    rw [hrev_invol]
  have hq_ne : ∀ q : CycleQuot E, revQuot q ≠ q := by
    intro q hq
    refine Quotient.inductionOn q (fun x hq => ?_) hq
    have hsc : SameCycle E (revSet x) x := Quotient.exact hq
    obtain ⟨k, hk⟩ := hsc.symm
    have hiter := cyclePerm_iterate_val E k x
    rw [hk] at hiter
    exact no_uPath_flip D hD_invol hD_ne F hF_invol hF_ne k x.val hiter
  rw [countCycles_eq_card_quot]
  exact even_card_of_fpf_invol revQuot hq_invol hq_ne

/-! #### Basic Operations and Constructive Composition on `BrauerDiagram` -/

/-- Lift a wire bijection `e : Fin m ≃ Fin n` to a loop-free Brauer diagram pairing
`inl i ↔ inr (e i)`. -/
def ofEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : BrauerDiagram m n where
  inv :=
    { toFun := Sum.elim (fun i => Sum.inr (e i)) (fun j => Sum.inl (e.symm j))
      invFun := Sum.elim (fun i => Sum.inr (e i)) (fun j => Sum.inl (e.symm j))
      left_inv := fun x => by cases x <;> simp
      right_inv := fun x => by cases x <;> simp }
  inv_involutive x := by cases x <;> simp
  inv_no_fixed x := by cases x <;> simp
  loops := 0

/-- Identity Brauer diagram on `n` wires. -/
def id (n : ℕ) : BrauerDiagram n n := ofEquiv (Equiv.refl (Fin n))

/-- Braiding Brauer diagram swapping `m` and `n` wires. -/
def braid (m n : ℕ) : BrauerDiagram (m + n) (n + m) := ofEquiv (finEquivBraid m n)

/-- Generating cup `0 ⟶ 2` pairing output `0` with output `1`. -/
def cup : BrauerDiagram 0 2 where
  inv :=
    { toFun := Sum.elim Fin.elim0 (fun j => Sum.inr (finEquivBraid 1 1 j))
      invFun := Sum.elim Fin.elim0 (fun j => Sum.inr (finEquivBraid 1 1 j))
      left_inv := fun x => by
        cases x with
        | inl i => exact i.elim0
        | inr j =>
          apply congrArg Sum.inr; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hj := j.isLt; split_ifs <;> omega
      right_inv := fun x => by
        cases x with
        | inl i => exact i.elim0
        | inr j =>
          apply congrArg Sum.inr; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hj := j.isLt; split_ifs <;> omega }
  inv_involutive x := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      apply congrArg Sum.inr; apply Fin.ext
      simp only [finEquivBraid_apply_val]
      have hj := j.isLt; split_ifs <;> omega
  inv_no_fixed x := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      intro h
      have hv := congrArg Fin.val (Sum.inr.inj h)
      simp only [finEquivBraid_apply_val] at hv
      have hj := j.isLt; split_ifs at hv <;> omega
  loops := 0

/-- Generating cap `2 ⟶ 0` pairing input `0` with input `1`. -/
def cap : BrauerDiagram 2 0 where
  inv :=
    { toFun := Sum.elim (fun i => Sum.inl (finEquivBraid 1 1 i)) Fin.elim0
      invFun := Sum.elim (fun i => Sum.inl (finEquivBraid 1 1 i)) Fin.elim0
      left_inv := fun x => by
        cases x with
        | inl i =>
          apply congrArg Sum.inl; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hi := i.isLt; split_ifs <;> omega
        | inr j => exact j.elim0
      right_inv := fun x => by
        cases x with
        | inl i =>
          apply congrArg Sum.inl; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hi := i.isLt; split_ifs <;> omega
        | inr j => exact j.elim0 }
  inv_involutive x := by
    cases x with
    | inl i =>
      apply congrArg Sum.inl; apply Fin.ext
      simp only [finEquivBraid_apply_val]
      have hi := i.isLt; split_ifs <;> omega
    | inr j => exact j.elim0
  inv_no_fixed x := by
    cases x with
    | inl i =>
      intro h
      have hv := congrArg Fin.val (Sum.inl.inj h)
      simp only [finEquivBraid_apply_val] at hv
      have hi := i.isLt; split_ifs at hv <;> omega
    | inr j => exact j.elim0
  loops := 0

/-- Dagger (vertical reflection) of a Brauer diagram: swaps inputs and outputs. -/
def dagger {m n : ℕ} (d : BrauerDiagram m n) : BrauerDiagram n m where
  inv := ((Equiv.sumComm (Fin n) (Fin m)).trans d.inv).trans (Equiv.sumComm (Fin m) (Fin n))
  inv_involutive x := by simp [d.inv_involutive]
  inv_no_fixed x h := by
    have h' := congrArg (Equiv.sumComm (Fin n) (Fin m)) h
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_swap] at h'
    exact d.inv_no_fixed (Sum.swap x) h'
  loops := d.loops

/-- Tensor product (side-by-side placement) of two Brauer diagrams. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    BrauerDiagram (m₁ + m₂) (n₁ + n₂) where
  inv := ((sumSplit m₁ m₂ n₁ n₂).trans (Equiv.sumCongr d₁.inv d₂.inv)).trans
    (sumSplit m₁ m₂ n₁ n₂).symm
  inv_involutive x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    cases h : sumSplit m₁ m₂ n₁ n₂ x with
    | inl a =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, d₁.inv_involutive]
      rw [← h, Equiv.symm_apply_apply]
    | inr b =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, d₂.inv_involutive]
      rw [← h, Equiv.symm_apply_apply]
  inv_no_fixed x h := by
    have h' := congrArg (sumSplit m₁ m₂ n₁ n₂) h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
    cases hs : sumSplit m₁ m₂ n₁ n₂ x with
    | inl a =>
      rw [hs] at h'
      exact d₁.inv_no_fixed a (Sum.inl.inj h')
    | inr b =>
      rw [hs] at h'
      exact d₂.inv_no_fixed b (Sum.inr.inj h')
  loops := d₁.loops + d₂.loops

/-- Canonical port-regrouping for composing `d₁ : m ⟶ k` with `d₂ : k ⟶ l`:
maps outer boundary `Fin (m + l)` and interface `Fin (k + k)` to
`(Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l)`. -/
def compSplit (m k l : ℕ) :
    Fin (m + l) ⊕ Fin (k + k) ≃ (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
      invFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
        | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
        | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
      left_inv := fun x => by rcases x with (i | j) | (a | b) <;> rfl
      right_inv := fun x => by rcases x with (i | a) | (b | j) <;> rfl }

/-- Disjoint-union involution of `d₁` and `d₂` on `Fin (m + l) ⊕ Fin (k + k)`. -/
def compDisjoint {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Equiv.Perm (Fin (m + l) ⊕ Fin (k + k)) :=
  ((compSplit m k l).trans (Equiv.sumCongr d₁.inv d₂.inv)).trans (compSplit m k l).symm

theorem compDisjoint_involutive {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l)
    (x : Fin (m + l) ⊕ Fin (k + k)) :
    compDisjoint d₁ d₂ (compDisjoint d₁ d₂ x) = x := by
  simp only [compDisjoint, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases h : compSplit m k l x with
  | inl a =>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, d₁.inv_involutive]
    rw [← h, Equiv.symm_apply_apply]
  | inr b =>
    simp only [Equiv.sumCongr_apply, Sum.map_inr, d₂.inv_involutive]
    rw [← h, Equiv.symm_apply_apply]

theorem compDisjoint_no_fixed {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l)
    (x : Fin (m + l) ⊕ Fin (k + k)) :
    compDisjoint d₁ d₂ x ≠ x := by
  intro h
  have h' := congrArg (compSplit m k l) h
  simp only [compDisjoint, Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  cases hs : compSplit m k l x with
  | inl a => rw [hs] at h'; exact d₁.inv_no_fixed a (Sum.inl.inj h')
  | inr b => rw [hs] at h'; exact d₂.inv_no_fixed b (Sum.inr.inj h')

/-- Interface flip `Fin (k + k) ≃ Fin (k + k)` identifying output `a` of `d₁` with input `a` of
`d₂`. -/
def flipU (k : ℕ) : Equiv.Perm (Fin (k + k)) := finEquivBraid k k

theorem flipU_inl (k : ℕ) (a : Fin k) :
    flipU k (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inr a) :=
  finEquivBraid_inl k k a

theorem flipU_inr (k : ℕ) (b : Fin k) :
    flipU k (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inl b) :=
  finEquivBraid_inr k k b

theorem flipU_involutive (k : ℕ) (v : Fin (k + k)) : flipU k (flipU k v) = v := by
  apply Fin.ext
  simp only [flipU, finEquivBraid_apply_val]
  have hv := v.isLt; split_ifs <;> omega

theorem flipU_no_fixed (k : ℕ) (v : Fin (k + k)) : flipU k v ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  simp only [flipU, finEquivBraid_apply_val] at hv
  have hlt := v.isLt; split_ifs at hv <;> omega

/-- Glued bijection on `Fin (m + l) ⊕ Fin (k + k)` for composing `d₁` and `d₂`. -/
def glueEquiv {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Equiv.Perm (Fin (m + l) ⊕ Fin (k + k)) :=
  (compDisjoint d₁ d₂).trans (Equiv.sumCongr (Equiv.refl (Fin (m + l))) (flipU k))

theorem glueEquiv_even_cycles {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Even (countCycles (glueEquiv d₁ d₂)) :=
  invTrace_even_cycles (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
    (compDisjoint_no_fixed d₁ d₂) (flipU k) (flipU_involutive k) (flipU_no_fixed k)

/-- Constructive composition of Brauer diagrams via `FreeTracedBij.traceEquiv` and
`FreeTracedBij.countCycles / 2`. -/
def comp {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) : BrauerDiagram m l where
  inv := (finSumFinEquiv.trans (traceEquiv (glueEquiv d₁ d₂))).trans finSumFinEquiv.symm
  inv_involutive x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    dsimp only [glueEquiv]
    rw [invTrace_involutive (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
      (flipU k) (flipU_involutive k)]
    exact Equiv.symm_apply_apply finSumFinEquiv x
  inv_no_fixed x h := by
    have h' := congrArg finSumFinEquiv h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
    exact invTrace_no_fixed (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
      (compDisjoint_no_fixed d₁ d₂) (flipU k) (flipU_involutive k) (flipU_no_fixed k)
      (finSumFinEquiv x) h'
  loops := d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2

/-! #### Algebraic Laws of `BrauerDiagram` -/

/-- Helper: if `e` exits `Fin u` in at most 2 steps from every `v : Fin u`,
then `countCycles e = 0`. -/
theorem countCycles_eq_zero_of_iterU_two_none {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (h : ∀ v : Fin u, iterU e 2 v = none) : countCycles e = 0 := by
  unfold countCycles
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hmin
  simp only [isCycleMin, Bool.and_eq_true] at hmin
  have h2 := isCycleVertex_forall_isSome e hmin.1 2
  rw [h v] at h2
  simp at h2

/-- Composing a Brauer diagram on the right with a wire permutation `ofEquiv e` simply
re-indexes its outputs by `e` and creates zero loops. -/
theorem comp_ofEquiv {m k l : ℕ} (d : BrauerDiagram m k) (e : Fin k ≃ Fin l) :
    comp d (ofEquiv e) =
      { inv := ((Equiv.sumCongr (Equiv.refl (Fin m)) e.symm).trans d.inv).trans
          (Equiv.sumCongr (Equiv.refl (Fin m)) e)
        inv_involutive := fun x => by simp [d.inv_involutive]
        inv_no_fixed := fun x h => by
          have h' := congrArg (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm) h
          have h'' : d.inv (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x) =
              Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x := by
            simpa [Equiv.trans_apply] using h'
          exact d.inv_no_fixed (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x) h''
        loops := d.loops } := by
  have hcyc : countCycles (glueEquiv d (ofEquiv e)) = 0 := by
    apply countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl a =>
      cases hda : d.inv (Sum.inr a) with
      | inl i =>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, glueEquiv,
          compDisjoint, compSplit, hda]
      | inr a' =>
        have hstep1 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inl a))) =
            Sum.inr (finSumFinEquiv (Sum.inr a')) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hda, flipU_inl]
        have hstep2 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inr a'))) =
            Sum.inl (finSumFinEquiv (Sum.inr (e a'))) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1, hstep2]
    | inr b =>
      have hstep1 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inr b))) =
          Sum.inl (finSumFinEquiv (Sum.inr (e b))) := by
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
          compDisjoint, compSplit, ofEquiv]
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1]
  ext x
  · simp only [comp, Equiv.trans_apply]
    have htr : ∀ z : Fin m ⊕ Fin l,
        traceEquiv (glueEquiv d (ofEquiv e)) (finSumFinEquiv z) =
          finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin m)) e
            (d.inv (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm z))) := by
      intro z
      rw [traceEquiv_apply, follow_eq_iff]
      cases z with
      | inl i =>
        cases hdi : d.inv (Sum.inl i) with
        | inl i' =>
          apply TracePath.stop
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdi]
        | inr a =>
          refine TracePath.step (v := finSumFinEquiv (Sum.inr a)) ?_ (TracePath.stop ?_)
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hdi, flipU_inl]
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, ofEquiv, hdi]
      | inr j =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inl (e.symm j))) ?_ ?_
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv, flipU_inr]
        · cases hd : d.inv (Sum.inr (e.symm j)) with
          | inl i' =>
            apply TracePath.stop
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hd]
          | inr a' =>
            refine TracePath.step (v := finSumFinEquiv (Sum.inr a')) ?_ (TracePath.stop ?_)
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, hd, flipU_inl]
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, ofEquiv, hd]
    rw [htr x, Equiv.symm_apply_apply]
  · change d.loops + 0 + countCycles (glueEquiv d (ofEquiv e)) / 2 = d.loops
    rw [hcyc]; simp

/-- Composing a Brauer diagram on the left with a wire permutation `ofEquiv e` simply
re-indexes its inputs by `e.symm` and creates zero loops. -/
theorem ofEquiv_comp {m k l : ℕ} (e : Fin m ≃ Fin k) (d : BrauerDiagram k l) :
    comp (ofEquiv e) d =
      { inv := ((Equiv.sumCongr e (Equiv.refl (Fin l))).trans d.inv).trans
          (Equiv.sumCongr e.symm (Equiv.refl (Fin l)))
        inv_involutive := fun x => by simp [d.inv_involutive]
        inv_no_fixed := fun x h => by
          have h' := congrArg (Equiv.sumCongr e (Equiv.refl (Fin l))) h
          have h'' : d.inv (Equiv.sumCongr e (Equiv.refl (Fin l)) x) =
              Equiv.sumCongr e (Equiv.refl (Fin l)) x := by
            simpa [Equiv.trans_apply] using h'
          exact d.inv_no_fixed (Equiv.sumCongr e (Equiv.refl (Fin l)) x) h''
        loops := d.loops } := by
  have hcyc : countCycles (glueEquiv (ofEquiv e) d) = 0 := by
    apply countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl a =>
      have hstep1 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inl a))) =
          Sum.inl (finSumFinEquiv (Sum.inl (e.symm a))) := by
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
          compDisjoint, compSplit, ofEquiv]
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1]
    | inr b =>
      cases hdb : d.inv (Sum.inl b) with
      | inr j =>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, glueEquiv,
          compDisjoint, compSplit, hdb]
      | inl b' =>
        have hstep1 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inr b))) =
            Sum.inr (finSumFinEquiv (Sum.inl b')) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdb, flipU_inr]
        have hstep2 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inl b'))) =
            Sum.inl (finSumFinEquiv (Sum.inl (e.symm b'))) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1, hstep2]
  ext x
  · simp only [comp, Equiv.trans_apply]
    have htr : ∀ z : Fin m ⊕ Fin l,
        traceEquiv (glueEquiv (ofEquiv e) d) (finSumFinEquiv z) =
          finSumFinEquiv (Equiv.sumCongr e.symm (Equiv.refl (Fin l))
            (d.inv (Equiv.sumCongr e (Equiv.refl (Fin l)) z))) := by
      intro z
      rw [traceEquiv_apply, follow_eq_iff]
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inr (e i))) ?_ ?_
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv, flipU_inl]
        · cases hd : d.inv (Sum.inl (e i)) with
          | inr j' =>
            apply TracePath.stop
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hd]
          | inl b' =>
            refine TracePath.step (v := finSumFinEquiv (Sum.inl b')) ?_ (TracePath.stop ?_)
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, hd, flipU_inr]
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, ofEquiv, hd]
      | inr j =>
        cases hdj : d.inv (Sum.inr j) with
        | inr j' =>
          apply TracePath.stop
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdj]
        | inl b =>
          refine TracePath.step (v := finSumFinEquiv (Sum.inl b)) ?_ (TracePath.stop ?_)
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hdj, flipU_inr]
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, ofEquiv, hdj]
    rw [htr x, Equiv.symm_apply_apply]
  · change 0 + d.loops + countCycles (glueEquiv (ofEquiv e) d) / 2 = d.loops
    rw [hcyc]; simp

theorem id_comp {m n : ℕ} (d : BrauerDiagram m n) : comp (id m) d = d := by
  rw [id, ofEquiv_comp]
  ext x <;> simp

theorem comp_id {m n : ℕ} (d : BrauerDiagram m n) : comp d (id n) = d := by
  rw [id, comp_ofEquiv]
  ext x <;> simp

theorem ofEquiv_trans {m k l : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin l) :
    comp (ofEquiv e₁) (ofEquiv e₂) = ofEquiv (e₁.trans e₂) := by
  rw [comp_ofEquiv]
  ext x
  · cases x <;> simp [ofEquiv]
  · rfl

theorem ofEquiv_tensor {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    tensor (ofEquiv e₁) (ofEquiv e₂) = ofEquiv (finEquivTensor e₁ e₂) := by
  ext x
  · cases x with
    | inl i =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
      cases z <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, ofEquiv,
        sumSplit, finEquivTensor_inl, finEquivTensor_inr]
    | inr j =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective j
      cases z <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, ofEquiv,
        sumSplit, finEquivTensor]
  · rfl

/-- Simultaneous 3-way gluing bijection on `Fin (m + r) ⊕ Fin ((k + k) + (l + l))` used to prove
associativity `(d₁ ≫ d₂) ≫ d₃ = d₁ ≫ (d₂ ≫ d₃)` in one shot via `FreeTracedBij`! -/
def tripleSplit (m k l r : ℕ) :
    Fin (m + r) ⊕ Fin ((k + k) + (l + l)) ≃
      ((Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l)) ⊕ (Fin l ⊕ Fin r) :=
  (Equiv.sumCongr finSumFinEquiv.symm
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm))).trans
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inl (Sum.inl a)) => Sum.inl (Sum.inl (Sum.inr a))
        | Sum.inr (Sum.inl (Sum.inr b)) => Sum.inl (Sum.inr (Sum.inl b))
        | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inl (Sum.inr (Sum.inr c))
        | Sum.inr (Sum.inr (Sum.inr d)) => Sum.inr (Sum.inl d)
      invFun := fun
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inl (Sum.inr a)) => Sum.inr (Sum.inl (Sum.inl a))
        | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inr b))
        | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inl c))
        | Sum.inr (Sum.inl d) => Sum.inr (Sum.inr (Sum.inr d))
        | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
      left_inv := fun x => by rcases x with (i | j) | ((a | b) | (c | d)) <;> rfl
      right_inv := fun x => by rcases x with ((i | a) | (b | c)) | (d | j) <;> rfl }

def tripleGlue {m k l r : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) (d₃ : BrauerDiagram l r) :
    Equiv.Perm (Fin (m + r) ⊕ Fin ((k + k) + (l + l))) :=
  (((tripleSplit m k l r).trans
      (Equiv.sumCongr (Equiv.sumCongr d₁.inv d₂.inv) d₃.inv)).trans
    (tripleSplit m k l r).symm).trans
    (Equiv.sumCongr (Equiv.refl (Fin (m + r))) (finEquivTensor (flipU k) (flipU l)))

/-- Associativity of Brauer diagram composition: `(d₁ ≫ d₂) ≫ d₃ = d₁ ≫ (d₂ ≫ d₃)`. -/
theorem comp_assoc {m k l r : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) (d₃ : BrauerDiagram l r) :
    comp (comp d₁ d₂) d₃ = comp d₁ (comp d₂ d₃) := by
  let T := tripleGlue d₁ d₂ d₃
  -- Right view: trace `l + l` first, then `k + k` -> equals `comp d₁ (comp d₂ d₃)`.
  have hRight :
      traceEquiv T = traceEquiv (glueEquiv d₁ (comp d₂ d₃)) ∧
      countCycles T = countCycles (glueEquiv d₂ d₃) + countCycles (glueEquiv d₁ (comp d₂ d₃)) := by
    let TR : Equiv.Perm (Fin ((m + r) + (k + k)) ⊕ Fin (l + l)) :=
      ((assocSum (m + r) (k + k) (l + l)).trans T).trans (assocSum (m + r) (k + k) (l + l)).symm
    let bR : Fin ((m + r) + (k + k)) ≃ Fin ((m + k) + (k + r)) :=
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
        ({ toFun := fun
            | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
            | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
            | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
           invFun := fun
            | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
            | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
            | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
           left_inv := fun x => by rcases x with (i | j) | (a | b) <;> rfl
           right_inv := fun x => by rcases x with (i | a) | (b | j) <;> rfl } :
          (Fin m ⊕ Fin r) ⊕ (Fin k ⊕ Fin k) ≃ (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin r))).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
    let d₁_fin : Equiv.Perm (Fin (m + k)) :=
      (finSumFinEquiv.symm.trans d₁.inv).trans finSumFinEquiv
    let e1R : Fin (m + k) ⊕ Fin 0 ≃ Fin (m + k) ⊕ Fin 0 :=
      Equiv.sumCongr d₁_fin (Equiv.refl (Fin 0))
    let e2R : Fin (k + r) ⊕ Fin (l + l) ≃ Fin (k + r) ⊕ Fin (l + l) := glueEquiv d₂ d₃
    let uCast : Fin (l + l) ≃ Fin (0 + (l + l)) :=
      (Fin.castOrderIso (Nat.zero_add (l + l)).symm).toEquiv
    let βR : Fin ((m + k) + (k + r)) ≃ Fin ((m + r) + (k + k)) :=
      bR.symm.trans (finEquivTensor (Equiv.refl (Fin (m + r))) (flipU k))
    have hTR_eq :
        TR = ((Equiv.sumCongr bR uCast).trans (sumGlue e1R e2R)).trans
          (Equiv.sumCongr βR uCast.symm) := by
      have huCast : ∀ v : Fin (l + l), uCast v = finSumFinEquiv (Sum.inr v) :=
        fun v => Fin.ext (by simp [uCast])
      have huCast_symm : ∀ v : Fin (l + l), uCast.symm (finSumFinEquiv (Sum.inr v)) = v :=
        fun v => by rw [← huCast v, Equiv.symm_apply_apply]
      ext x
      cases x with
      | inl z =>
        obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
        cases z with
        | inl mr =>
          obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
          cases mr with
          | inl i =>
            cases h1 : d₁.inv (Sum.inl i) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e1R, d₁_fin, h1,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl]
          | inr j =>
            cases h3 : d₃.inv (Sum.inr j) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
                compSplit, huCast_symm, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
        | inr kk =>
          obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
          cases kk with
          | inl a =>
            cases h1 : d₁.inv (Sum.inr a) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e1R, d₁_fin, h1,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl]
          | inr b =>
            cases h2 : d₂.inv (Sum.inl b) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
                compSplit, huCast_symm, h2, finEquivTensor_inl, finEquivTensor_inr, flipU_inl,
                flipU_inr]
      | inr ll =>
        obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
        cases ll with
        | inl c =>
          cases h2 : d₂.inv (Sum.inr c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
              tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
              compSplit, huCast, huCast_symm, h2, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, flipU_inr]
        | inr d =>
          cases h3 : d₃.inv (Sum.inl d) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
              tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
              compSplit, huCast, huCast_symm, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
    have hTR_tr : traceEquiv TR = (bR.trans (finEquivTensor d₁_fin (traceEquiv e2R))).trans βR := by
      have h1 : traceEquiv e1R = d₁_fin := by
        apply Equiv.ext; intro a
        rw [traceEquiv_apply, follow_eq_iff]
        apply TracePath.stop
        simp [e1R]
      rw [hTR_eq, traceEquiv_conj, traceEquiv_sumGlue, h1]
    have hTR_cyc : countCycles TR = countCycles (glueEquiv d₂ d₃) := by
      rw [hTR_eq, countCycles_conj, countCycles_sumGlue, countCycles_zero, Nat.zero_add]
    have hGlue : toSumEquiv (traceEquiv TR) = glueEquiv d₁ (comp d₂ d₃) := by
      rw [hTR_tr]
      ext x
      cases x with
      | inl mr =>
        obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
        cases mr with
        | inl i =>
          cases h1 : d₁.inv (Sum.inl i) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              d₁_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, h1]
        | inr j =>
          cases h23 : (comp d₂ d₃).inv (Sum.inr j) with
          | inl b =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inr j)) =
                finSumFinEquiv (Sum.inl b) := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inr, h23, htr]
          | inr j' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inr j)) =
                finSumFinEquiv (Sum.inr j') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h23, htr]
      | inr kk =>
        obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
        cases kk with
        | inl a =>
          cases h1 : d₁.inv (Sum.inr a) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              d₁_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, h1]
        | inr b =>
          cases h23 : (comp d₂ d₃).inv (Sum.inl b) with
          | inl b' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inl b)) =
                finSumFinEquiv (Sum.inl b') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inr, h23, htr]
          | inr j' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inl b)) =
                finSumFinEquiv (Sum.inr j') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h23, htr]
    constructor
    · rw [traceEquiv_vanishing_tensor T]; exact congrArg traceEquiv hGlue
    · rw [countCycles_vanishing_tensor T, hTR_cyc, hGlue]
  -- Left view: conjugate `T` by `finEquivBraid (k + k) (l + l)` on interface, trace `k + k` first.
  let sw : Fin ((l + l) + (k + k)) ≃ Fin ((k + k) + (l + l)) := finEquivBraid (l + l) (k + k)
  let T' : Equiv.Perm (Fin (m + r) ⊕ Fin ((l + l) + (k + k))) :=
    ((Equiv.sumCongr (Equiv.refl (Fin (m + r))) sw).trans T).trans
      (Equiv.sumCongr (Equiv.refl (Fin (m + r))) sw.symm)
  have hSwap_tr : traceEquiv T' = traceEquiv T := traceEquiv_interface_conj T sw
  have hSwap_cyc : countCycles T' = countCycles T := countCycles_interface_conj T sw
  have hLeft :
      traceEquiv T' = traceEquiv (glueEquiv (comp d₁ d₂) d₃) ∧
      countCycles T' = countCycles (glueEquiv d₁ d₂) + countCycles (glueEquiv (comp d₁ d₂) d₃) := by
    let TL : Equiv.Perm (Fin ((m + r) + (l + l)) ⊕ Fin (k + k)) :=
      ((assocSum (m + r) (l + l) (k + k)).trans T').trans (assocSum (m + r) (l + l) (k + k)).symm
    let bL : Fin ((m + r) + (l + l)) ≃ Fin ((l + r) + (m + l)) :=
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
        ({ toFun := fun
            | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
            | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
            | Sum.inr (Sum.inl c) => Sum.inr (Sum.inr c)
            | Sum.inr (Sum.inr d) => Sum.inl (Sum.inl d)
           invFun := fun
            | Sum.inl (Sum.inl d) => Sum.inr (Sum.inr d)
            | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
            | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inr (Sum.inr c) => Sum.inr (Sum.inl c)
           left_inv := fun x => by rcases x with (i | j) | (c | d) <;> rfl
           right_inv := fun x => by rcases x with (d | j) | (i | c) <;> rfl } :
          (Fin m ⊕ Fin r) ⊕ (Fin l ⊕ Fin l) ≃ (Fin l ⊕ Fin r) ⊕ (Fin m ⊕ Fin l))).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
    let d₃_fin : Equiv.Perm (Fin (l + r)) :=
      (finSumFinEquiv.symm.trans d₃.inv).trans finSumFinEquiv
    let e1L : Fin (l + r) ⊕ Fin 0 ≃ Fin (l + r) ⊕ Fin 0 :=
      Equiv.sumCongr d₃_fin (Equiv.refl (Fin 0))
    let e2L : Fin (m + l) ⊕ Fin (k + k) ≃ Fin (m + l) ⊕ Fin (k + k) := glueEquiv d₁ d₂
    let uCast : Fin (k + k) ≃ Fin (0 + (k + k)) :=
      (Fin.castOrderIso (Nat.zero_add (k + k)).symm).toEquiv
    let βL : Fin ((l + r) + (m + l)) ≃ Fin ((m + r) + (l + l)) :=
      bL.symm.trans (finEquivTensor (Equiv.refl (Fin (m + r))) (flipU l))
    have hTL_eq :
        TL = ((Equiv.sumCongr bL uCast).trans (sumGlue e1L e2L)).trans
          (Equiv.sumCongr βL uCast.symm) := by
      have huCast : ∀ v : Fin (k + k), uCast v = finSumFinEquiv (Sum.inr v) :=
        fun v => Fin.ext (by simp [uCast])
      have huCast_symm : ∀ v : Fin (k + k), uCast.symm (finSumFinEquiv (Sum.inr v)) = v :=
        fun v => by rw [← huCast v, Equiv.symm_apply_apply]
      have hsw_symm_inl : ∀ a : Fin (k + k),
          sw.symm (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inr a) := fun a => by
        apply sw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr _ _ a).symm
      have hsw_symm_inr : ∀ b : Fin (l + l),
          sw.symm (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inl b) := fun b => by
        apply sw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl _ _ b).symm
      ext x
      cases x with
      | inl z =>
        obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
        cases z with
        | inl mr =>
          obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
          cases mr with
          | inl i =>
            cases h1 : d₁.inv (Sum.inl i) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, hsw_symm_inl, bL, βL, sumGlue, sumSplit, e2L, glueEquiv,
                compDisjoint, compSplit, huCast_symm, h1, finEquivTensor_inl, flipU_inl]
          | inr j =>
            cases h3 : d₃.inv (Sum.inr j) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, hsw_symm_inr, bL, βL, sumGlue, sumSplit, e1L, d₃_fin,
                h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
        | inr ll =>
          obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
          cases ll with
          | inl c =>
            cases h2 : d₂.inv (Sum.inr c) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, finEquivBraid_inl, hsw_symm_inl, hsw_symm_inr, bL, βL,
                sumGlue, sumSplit, e2L, glueEquiv, compDisjoint, compSplit, huCast_symm, h2,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl, flipU_inr]
          | inr d =>
            cases h3 : d₃.inv (Sum.inl d) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, finEquivBraid_inl, hsw_symm_inr, bL, βL, sumGlue,
                sumSplit, e1L, d₃_fin, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
      | inr kk =>
        obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
        cases kk with
        | inl a =>
          cases h1 : d₁.inv (Sum.inr a) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
              tripleSplit, assocSum, sw, finEquivBraid_inr, hsw_symm_inl, bL, βL, sumGlue, sumSplit,
              e2L, glueEquiv, compDisjoint, compSplit, huCast, huCast_symm, h1, finEquivTensor_inl,
              flipU_inl]
        | inr b =>
          cases h2 : d₂.inv (Sum.inl b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
              tripleSplit, assocSum, sw, finEquivBraid_inr, hsw_symm_inl, hsw_symm_inr, bL, βL,
              sumGlue, sumSplit, e2L, glueEquiv, compDisjoint, compSplit, huCast, huCast_symm, h2,
              finEquivTensor_inl, finEquivTensor_inr, flipU_inl, flipU_inr]
    have hTL_tr : traceEquiv TL = (bL.trans (finEquivTensor d₃_fin (traceEquiv e2L))).trans βL := by
      have h1 : traceEquiv e1L = d₃_fin := by
        apply Equiv.ext; intro a
        rw [traceEquiv_apply, follow_eq_iff]
        apply TracePath.stop
        simp [e1L]
      rw [hTL_eq, traceEquiv_conj, traceEquiv_sumGlue, h1]
    have hTL_cyc : countCycles TL = countCycles (glueEquiv d₁ d₂) := by
      rw [hTL_eq, countCycles_conj, countCycles_sumGlue, countCycles_zero, Nat.zero_add]
    have hGlue : toSumEquiv (traceEquiv TL) = glueEquiv (comp d₁ d₂) d₃ := by
      rw [hTL_tr]
      ext x
      cases x with
      | inl mr =>
        obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
        cases mr with
        | inl i =>
          cases h12 : (comp d₁ d₂).inv (Sum.inl i) with
          | inl i' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inl i)) =
                finSumFinEquiv (Sum.inl i') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h12, htr]
          | inr c =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inl i)) =
                finSumFinEquiv (Sum.inr c) := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inl, h12, htr]
        | inr j =>
          cases h3 : d₃.inv (Sum.inr j) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              d₃_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inr, h3]
      | inr ll =>
        obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
        cases ll with
        | inl c =>
          cases h12 : (comp d₁ d₂).inv (Sum.inr c) with
          | inl i' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inr c)) =
                finSumFinEquiv (Sum.inl i') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h12, htr]
          | inr c' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inr c)) =
                finSumFinEquiv (Sum.inr c') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inl, h12, htr]
        | inr d =>
          cases h3 : d₃.inv (Sum.inl d) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              d₃_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inr, h3]
    constructor
    · rw [traceEquiv_vanishing_tensor T']; exact congrArg traceEquiv hGlue
    · rw [countCycles_vanishing_tensor T', hTL_cyc, hGlue]
  have htr_eq : traceEquiv (glueEquiv (comp d₁ d₂) d₃) = traceEquiv (glueEquiv d₁ (comp d₂ d₃)) :=
    hLeft.1.symm.trans (hSwap_tr.trans hRight.1)
  have hcyc_eq :
      countCycles (glueEquiv d₁ d₂) + countCycles (glueEquiv (comp d₁ d₂) d₃) =
      countCycles (glueEquiv d₂ d₃) + countCycles (glueEquiv d₁ (comp d₂ d₃)) :=
    hLeft.2.symm.trans (hSwap_cyc.trans hRight.2)
  obtain ⟨a, ha⟩ := glueEquiv_even_cycles d₁ d₂
  obtain ⟨b, hb⟩ := glueEquiv_even_cycles (comp d₁ d₂) d₃
  obtain ⟨c, hc⟩ := glueEquiv_even_cycles d₂ d₃
  obtain ⟨e, he⟩ := glueEquiv_even_cycles d₁ (comp d₂ d₃)
  ext x
  · change finSumFinEquiv.symm (traceEquiv (glueEquiv (comp d₁ d₂) d₃) (finSumFinEquiv x)) =
      finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ (comp d₂ d₃)) (finSumFinEquiv x))
    rw [htr_eq]
  · change (d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2) + d₃.loops +
        countCycles (glueEquiv (comp d₁ d₂) d₃) / 2 =
      d₁.loops + (d₂.loops + d₃.loops + countCycles (glueEquiv d₂ d₃) / 2) +
        countCycles (glueEquiv d₁ (comp d₂ d₃)) / 2
    omega

/-- Interchange law: `(d₁ ⊗ d₂) ≫ (d₃ ⊗ d₄) = (d₁ ≫ d₃) ⊗ (d₂ ≫ d₄)`. -/
theorem tensor_comp {m₁ k₁ l₁ m₂ k₂ l₂ : ℕ}
    (d₁ : BrauerDiagram m₁ k₁) (d₃ : BrauerDiagram k₁ l₁)
    (d₂ : BrauerDiagram m₂ k₂) (d₄ : BrauerDiagram k₂ l₂) :
    comp (tensor d₁ d₂) (tensor d₃ d₄) = tensor (comp d₁ d₃) (comp d₂ d₄) := by
  let bSw : Fin ((m₁ + m₂) + (l₁ + l₂)) ≃ Fin ((m₁ + l₁) + (m₂ + l₂)) :=
    ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
      (Equiv.sumSumSumComm (Fin m₁) (Fin m₂) (Fin l₁) (Fin l₂))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
  let uSw : Fin ((k₁ + k₂) + (k₁ + k₂)) ≃ Fin ((k₁ + k₁) + (k₂ + k₂)) :=
    ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
      (Equiv.sumSumSumComm (Fin k₁) (Fin k₂) (Fin k₁) (Fin k₂))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
  have hGlue :
      glueEquiv (tensor d₁ d₂) (tensor d₃ d₄) =
        ((Equiv.sumCongr bSw uSw).trans (sumGlue (glueEquiv d₁ d₃) (glueEquiv d₂ d₄))).trans
          (Equiv.sumCongr bSw.symm uSw.symm) := by
    ext x
    cases x with
    | inl ml =>
      obtain ⟨ml, rfl⟩ := finSumFinEquiv.surjective ml
      cases ml with
      | inl m12 =>
        obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
        cases m12 with
        | inl i₁ =>
          cases h : d₁.inv (Sum.inl i₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
        | inr i₂ =>
          cases h : d₂.inv (Sum.inl i₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
      | inr l12 =>
        obtain ⟨l12, rfl⟩ := finSumFinEquiv.surjective l12
        cases l12 with
        | inl j₁ =>
          cases h : d₃.inv (Sum.inr j₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
        | inr j₂ =>
          cases h : d₄.inv (Sum.inr j₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
    | inr kk =>
      obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
      cases kk with
      | inl a12 =>
        obtain ⟨a12, rfl⟩ := finSumFinEquiv.surjective a12
        cases a12 with
        | inl a₁ =>
          cases h : d₁.inv (Sum.inr a₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
        | inr a₂ =>
          cases h : d₂.inv (Sum.inr a₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
      | inr b12 =>
        obtain ⟨b12, rfl⟩ := finSumFinEquiv.surjective b12
        cases b12 with
        | inl b₁ =>
          cases h : d₃.inv (Sum.inl b₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
        | inr b₂ =>
          cases h : d₄.inv (Sum.inl b₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
  have htr : traceEquiv (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) =
      (bSw.trans
          (finEquivTensor (traceEquiv (glueEquiv d₁ d₃)) (traceEquiv (glueEquiv d₂ d₄)))).trans
        bSw.symm := by
    rw [hGlue, traceEquiv_conj, traceEquiv_sumGlue]
  have hcyc : countCycles (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) =
      countCycles (glueEquiv d₁ d₃) + countCycles (glueEquiv d₂ d₄) := by
    rw [hGlue, countCycles_conj, countCycles_sumGlue]
  obtain ⟨a, ha⟩ := glueEquiv_even_cycles d₁ d₃
  obtain ⟨b, hb⟩ := glueEquiv_even_cycles d₂ d₄
  ext x
  · change finSumFinEquiv.symm
        (traceEquiv (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) (finSumFinEquiv x)) =
      (tensor (comp d₁ d₃) (comp d₂ d₄)).inv x
    rw [htr]
    cases x with
    | inl m12 =>
      obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
      cases m12 with
      | inl i₁ =>
        cases h : (comp d₁ d₃).inv (Sum.inl i₁) with
        | inl i' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inl i₁)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
        | inr j' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inl i₁)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
      | inr i₂ =>
        cases h : (comp d₂ d₄).inv (Sum.inl i₂) with
        | inl i' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inl i₂)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
        | inr j' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inl i₂)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
    | inr l12 =>
      obtain ⟨l12, rfl⟩ := finSumFinEquiv.surjective l12
      cases l12 with
      | inl j₁ =>
        cases h : (comp d₁ d₃).inv (Sum.inr j₁) with
        | inl i' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inr j₁)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
        | inr j' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inr j₁)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
      | inr j₂ =>
        cases h : (comp d₂ d₄).inv (Sum.inr j₂) with
        | inl i' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inr j₂)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
        | inr j' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inr j₂)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
  · change (d₁.loops + d₂.loops) + (d₃.loops + d₄.loops) +
        countCycles (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) / 2 =
      (d₁.loops + d₃.loops + countCycles (glueEquiv d₁ d₃) / 2) +
        (d₂.loops + d₄.loops + countCycles (glueEquiv d₂ d₄) / 2)
    rw [hcyc]
    omega

theorem tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) (d₃ : BrauerDiagram m₃ n₃) :
    homCast (Hom := BrauerDiagram) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
      (tensor (tensor d₁ d₂) d₃) = tensor d₁ (tensor d₂ d₃) := by
  have hcastL : ∀ {a b c : ℕ} (x : Fin a),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inl x)) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl x))) := fun x =>
    Fin.ext (by simp)
  have hcastM : ∀ {a b c : ℕ} (y : Fin b),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl y)))) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr y))) := fun y =>
    Fin.ext (by simp)
  have hcastR : ∀ {a b c : ℕ} (z : Fin c),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z)))) =
        finSumFinEquiv (Sum.inr z) := fun z =>
    Fin.ext (by simp [Nat.add_assoc])
  have hcastL' : ∀ {a b c : ℕ} (x : Fin a),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl x)))) =
        finSumFinEquiv (Sum.inl x) := fun x =>
    Fin.ext (by simp)
  have hcastM' : ∀ {a b c : ℕ} (y : Fin b),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr y)))) =
        finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl y))) := fun y =>
    Fin.ext (by simp)
  have hcastR' : ∀ {a b c : ℕ} (z : Fin c),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inr z)) =
        finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z))) := fun z =>
    Fin.ext (by simp [Nat.add_assoc])
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl a =>
        cases h : d₁.inv (Sum.inl a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
            hcastL, hcastL']
      | inr bc =>
        obtain ⟨bc, rfl⟩ := finSumFinEquiv.surjective bc
        cases bc with
        | inl b =>
          cases h : d₂.inv (Sum.inl b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastM, hcastM']
        | inr c =>
          cases h : d₃.inv (Sum.inl c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastR, hcastR']
    | inr j =>
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j with
      | inl a =>
        cases h : d₁.inv (Sum.inr a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
            hcastL, hcastL']
      | inr bc =>
        obtain ⟨bc, rfl⟩ := finSumFinEquiv.surjective bc
        cases bc with
        | inl b =>
          cases h : d₂.inv (Sum.inr b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastM, hcastM']
        | inr c =>
          cases h : d₃.inv (Sum.inr c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastR, hcastR']
  · simp [tensor, Nat.add_assoc]

theorem tensor_zero_left {m n : ℕ} (d : BrauerDiagram m n) :
    homCast (Hom := BrauerDiagram) (Nat.zero_add m) (Nat.zero_add n) (tensor (id 0) d) = d := by
  have hcz : ∀ {k : ℕ} (i : Fin k),
      Fin.cast (Nat.zero_add k).symm i = finSumFinEquiv (Sum.inr i) := fun i =>
    Fin.ext (by simp)
  have hcz' : ∀ {k : ℕ} (i : Fin k),
      Fin.cast (Nat.zero_add k) (finSumFinEquiv (Sum.inr i)) = i := fun i =>
    Fin.ext (by simp)
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      cases h : d.inv (Sum.inl i) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
    | inr j =>
      cases h : d.inv (Sum.inr j) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
  · simp [tensor, id, ofEquiv]

theorem tensor_zero_right {m n : ℕ} (d : BrauerDiagram m n) :
    homCast (Hom := BrauerDiagram) (Nat.add_zero m) (Nat.add_zero n) (tensor d (id 0)) = d := by
  have hcz : ∀ {k : ℕ} (i : Fin k),
      (finSumFinEquiv (m := k) (n := 0)).symm i = Sum.inl i := fun {k} i =>
    (Equiv.symm_apply_eq (finSumFinEquiv (m := k) (n := 0))).2 (Fin.ext rfl)
  have hcz' : ∀ {k : ℕ} (i : Fin k),
      (finSumFinEquiv (m := k) (n := 0)) (Sum.inl i) = i := fun {k} i =>
    Fin.ext rfl
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      cases h : d.inv (Sum.inl i) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
    | inr j =>
      cases h : d.inv (Sum.inr j) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
  · simp [tensor, id, ofEquiv]

theorem braid_natural {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    comp (tensor d₁ d₂) (braid n₁ n₂) = comp (braid m₁ m₂) (tensor d₂ d₁) := by
  have hsymm_inl : ∀ (a b : ℕ) (i : Fin a),
      (finEquivBraid b a).symm (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
    intro a b i; apply (finEquivBraid b a).injective
    rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr b a i).symm
  have hsymm_inr : ∀ (a b : ℕ) (j : Fin b),
      (finEquivBraid b a).symm (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := by
    intro a b j; apply (finEquivBraid b a).injective
    rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl b a j).symm
  rw [braid, braid, comp_ofEquiv, ofEquiv_comp]
  ext x
  · cases x with
    | inl m12 =>
      obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
      cases m12 with
      | inl i₁ =>
        cases h : d₁.inv (Sum.inl i₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inl, hsymm_inr, h]
      | inr i₂ =>
        cases h : d₂.inv (Sum.inl i₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inr, hsymm_inl, h]
    | inr n21 =>
      obtain ⟨n21, rfl⟩ := finSumFinEquiv.surjective n21
      cases n21 with
      | inl j₂ =>
        cases h : d₂.inv (Sum.inr j₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inr, hsymm_inl, h]
      | inr j₁ =>
        cases h : d₁.inv (Sum.inr j₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inl, hsymm_inr, h]
  · simp [tensor, Nat.add_comm]

theorem dagger_comp {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    dagger (comp d₁ d₂) = comp (dagger d₂) (dagger d₁) := by
  let bSw : Fin (l + m) ≃ Fin (m + l) := finEquivBraid l m
  have hbSw_symm_inl : ∀ i : Fin m,
      bSw.symm (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := fun i => by
    apply bSw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr l m i).symm
  have hbSw_symm_inr : ∀ j : Fin l,
      bSw.symm (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := fun j => by
    apply bSw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl l m j).symm
  have hflip_symm : (flipU k).symm = flipU k := by
    apply Equiv.ext; intro v; apply (flipU k).injective
    rw [Equiv.apply_symm_apply, flipU_involutive]
  have hGlue :
      glueEquiv (dagger d₂) (dagger d₁) =
        ((Equiv.sumCongr bSw (flipU k)).trans (glueEquiv d₁ d₂)).trans
          (Equiv.sumCongr bSw.symm (flipU k).symm) := by
    rw [hflip_symm]
    ext x
    cases x with
    | inl lm =>
      obtain ⟨lm, rfl⟩ := finSumFinEquiv.surjective lm
      cases lm with
      | inl j =>
        cases h2 : d₂.inv (Sum.inr j) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, finEquivBraid_inl, hbSw_symm_inr, flipU_inl, flipU_inr, h2]
      | inr i =>
        cases h1 : d₁.inv (Sum.inl i) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, finEquivBraid_inr, hbSw_symm_inl, flipU_inl, flipU_inr, h1]
    | inr kk =>
      obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
      cases kk with
      | inl b =>
        cases h2 : d₂.inv (Sum.inl b) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, hbSw_symm_inr, flipU_inl, flipU_inr, h2]
      | inr a =>
        cases h1 : d₁.inv (Sum.inr a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, hbSw_symm_inl, flipU_inl, flipU_inr, h1]
  have htr : traceEquiv (glueEquiv (dagger d₂) (dagger d₁)) =
      (bSw.trans (traceEquiv (glueEquiv d₁ d₂))).trans bSw.symm := by
    rw [hGlue, traceEquiv_conj]
  have hcyc : countCycles (glueEquiv (dagger d₂) (dagger d₁)) =
      countCycles (glueEquiv d₁ d₂) := by
    rw [hGlue, countCycles_conj]
  ext x
  · change (Equiv.sumComm (Fin m) (Fin l))
        (finSumFinEquiv.symm
          (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv ((Equiv.sumComm (Fin l) (Fin m)) x)))) =
      finSumFinEquiv.symm
        (traceEquiv (glueEquiv (dagger d₂) (dagger d₁)) (finSumFinEquiv x))
    rw [htr]
    cases x with
    | inl j =>
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
      have hfin : bSw (finSumFinEquiv (Sum.inl j)) = finSumFinEquiv (Sum.inr j) :=
        finEquivBraid_inl l m j
      rw [hfin]
      cases ht :
          finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j))) with
      | inl i =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j)) =
            finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inl]
        simp
      | inr j' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j)) =
            finSumFinEquiv (Sum.inr j') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inr]
        simp
    | inr i =>
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
      have hfin : bSw (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inl i) :=
        finEquivBraid_inr l m i
      rw [hfin]
      cases ht :
          finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i))) with
      | inl i' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i)) =
            finSumFinEquiv (Sum.inl i') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inl]
        simp
      | inr j' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i)) =
            finSumFinEquiv (Sum.inr j') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inr]
        simp
  · change d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2 =
      d₂.loops + d₁.loops + countCycles (glueEquiv (dagger d₂) (dagger d₁)) / 2
    rw [hcyc]
    omega

theorem dagger_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    dagger (tensor d₁ d₂) = tensor (dagger d₁) (dagger d₂) := by
  ext x
  · cases x with
    | inl j =>
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j with
      | inl j₁ =>
        cases h : d₁.inv (Sum.inr j₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
      | inr j₂ =>
        cases h : d₂.inv (Sum.inr j₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
    | inr i =>
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl i₁ =>
        cases h : d₁.inv (Sum.inl i₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
      | inr i₂ =>
        cases h : d₂.inv (Sum.inl i₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
  · rfl

/-- Left snake equation in `BrauerDiagram`: `(id 1 ⊗ cup) ≫ (cap ⊗ id 1) = id 1`. -/
theorem cup_cap :
    comp (tensor (id 1) cup : BrauerDiagram 1 3) (tensor cap (id 1) : BrauerDiagram 3 1) =
      id 1 := by
  let dL : BrauerDiagram 1 3 := tensor (id 1) cup
  let dR : BrauerDiagram 3 1 := tensor cap (id 1)
  let E := glueEquiv dL dR
  have hE : ∀ x : Fin (1 + 1) ⊕ Fin (3 + 3),
      E x = match x with
        | Sum.inl ⟨0, _⟩ => Sum.inr ⟨3, by omega⟩
        | Sum.inl ⟨1, _⟩ => Sum.inr ⟨2, by omega⟩
        | Sum.inr ⟨0, _⟩ => Sum.inl ⟨0, by omega⟩
        | Sum.inr ⟨1, _⟩ => Sum.inr ⟨5, by omega⟩
        | Sum.inr ⟨2, _⟩ => Sum.inr ⟨4, by omega⟩
        | Sum.inr ⟨3, _⟩ => Sum.inr ⟨1, by omega⟩
        | Sum.inr ⟨4, _⟩ => Sum.inr ⟨0, by omega⟩
        | Sum.inr ⟨5, _⟩ => Sum.inl ⟨1, by omega⟩ := by
    rintro (⟨a, ha⟩ | ⟨v, hv⟩)
    · match a, ha with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · match v, hv with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
      | 2, _ => decide +revert
      | 3, _ => decide +revert
      | 4, _ => decide +revert
      | 5, _ => decide +revert
  have hcyc : countCycles E = 0 := by
    unfold countCycles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hmin
    simp only [isCycleMin, Bool.and_eq_true] at hmin
    have h4 := isCycleVertex_forall_isSome E hmin.1 4
    rcases v with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp [iterU, hE] at h4
    | 1, _ => simp [iterU, hE] at h4
    | 2, _ => simp [iterU, hE] at h4
    | 3, _ => simp [iterU, hE] at h4
    | 4, _ => simp [iterU, hE] at h4
    | 5, _ => simp [iterU, hE] at h4
  have htr0 : traceEquiv E ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨3, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨1, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨5, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  have htr1 : traceEquiv E ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨2, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨4, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨0, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  ext x
  · simp only [comp, Equiv.trans_apply]
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · match i, hi with
      | 0, _ =>
        have hf0 : finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin 1)) =
            (⟨0, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf0]
        change finSumFinEquiv.symm (traceEquiv E ⟨0, by omega⟩) = _
        rw [htr0]; rfl
    · match j, hj with
      | 0, _ =>
        have hf1 : finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1)) =
            (⟨1, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf1]
        change finSumFinEquiv.symm (traceEquiv E ⟨1, by omega⟩) = _
        rw [htr1]; rfl
  · change dL.loops + dR.loops + countCycles E / 2 = 0
    rw [hcyc]; rfl

/-- Right snake equation in `BrauerDiagram`: `(cup ⊗ id 1) ≫ (id 1 ⊗ cap) = id 1`. -/
theorem cap_cup :
    comp (tensor cup (id 1) : BrauerDiagram 1 3) (tensor (id 1) cap : BrauerDiagram 3 1) =
      id 1 := by
  let dL : BrauerDiagram 1 3 := tensor cup (id 1)
  let dR : BrauerDiagram 3 1 := tensor (id 1) cap
  let E := glueEquiv dL dR
  have hE : ∀ x : Fin (1 + 1) ⊕ Fin (3 + 3),
      E x = match x with
        | Sum.inl ⟨0, _⟩ => Sum.inr ⟨5, by omega⟩
        | Sum.inl ⟨1, _⟩ => Sum.inr ⟨0, by omega⟩
        | Sum.inr ⟨0, _⟩ => Sum.inr ⟨4, by omega⟩
        | Sum.inr ⟨1, _⟩ => Sum.inr ⟨3, by omega⟩
        | Sum.inr ⟨2, _⟩ => Sum.inl ⟨0, by omega⟩
        | Sum.inr ⟨3, _⟩ => Sum.inl ⟨1, by omega⟩
        | Sum.inr ⟨4, _⟩ => Sum.inr ⟨2, by omega⟩
        | Sum.inr ⟨5, _⟩ => Sum.inr ⟨1, by omega⟩ := by
    rintro (⟨a, ha⟩ | ⟨v, hv⟩)
    · match a, ha with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · match v, hv with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
      | 2, _ => decide +revert
      | 3, _ => decide +revert
      | 4, _ => decide +revert
      | 5, _ => decide +revert
  have hcyc : countCycles E = 0 := by
    unfold countCycles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hmin
    simp only [isCycleMin, Bool.and_eq_true] at hmin
    have h4 := isCycleVertex_forall_isSome E hmin.1 4
    rcases v with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp [iterU, hE] at h4
    | 1, _ => simp [iterU, hE] at h4
    | 2, _ => simp [iterU, hE] at h4
    | 3, _ => simp [iterU, hE] at h4
    | 4, _ => simp [iterU, hE] at h4
    | 5, _ => simp [iterU, hE] at h4
  have htr0 : traceEquiv E ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨5, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨1, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨3, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  have htr1 : traceEquiv E ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨0, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨4, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨2, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  ext x
  · simp only [comp, Equiv.trans_apply]
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · match i, hi with
      | 0, _ =>
        have hf0 : finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin 1)) =
            (⟨0, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf0]
        change finSumFinEquiv.symm (traceEquiv E ⟨0, by omega⟩) = _
        rw [htr0]; rfl
    · match j, hj with
      | 0, _ =>
        have hf1 : finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1)) =
            (⟨1, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf1]
        change finSumFinEquiv.symm (traceEquiv E ⟨1, by omega⟩) = _
        rw [htr1]; rfl
  · change dL.loops + dR.loops + countCycles E / 2 = 0
    rw [hcyc]; rfl

/-- Symmetry of the generating cup in `BrauerDiagram`. -/
theorem cup_symm : comp cup (braid 1 1) = cup := by
  rw [braid, comp_ofEquiv]
  ext x
  · rcases x with i | ⟨j, hj⟩
    · exact i.elim0
    · match j, hj with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
  · rfl

/-- Dagger of the generating cup is the generating cap. -/
theorem dagger_cup : dagger cup = cap := by
  ext x
  · rcases x with ⟨i, hi⟩ | j
    · match i, hi with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · exact j.elim0
  · rfl

end BrauerDiagram

/-! ### `BrauerPROP : DaggerPROP.{0}` and Self-Dual (Dagger) PROP Instances -/

/-- The free self-dual dagger compact closed PROP (Brauer category): morphisms `m ⟶ n` are
`BrauerDiagram m n` (fixed-point-free involutions on `Fin m ⊕ Fin n` paired with loop counts). -/
def BrauerPROP : DaggerPROP.{0} where
  Hom m n := BrauerDiagram m n
  id := BrauerDiagram.id
  comp := BrauerDiagram.comp
  tensor := BrauerDiagram.tensor
  braid := BrauerDiagram.braid
  id_comp := BrauerDiagram.id_comp
  comp_id := BrauerDiagram.comp_id
  assoc := BrauerDiagram.comp_assoc
  tensor_id m n := by
    change BrauerDiagram.tensor (BrauerDiagram.ofEquiv (Equiv.refl (Fin m)))
        (BrauerDiagram.ofEquiv (Equiv.refl (Fin n))) =
      BrauerDiagram.ofEquiv (Equiv.refl (Fin (m + n)))
    rw [BrauerDiagram.ofEquiv_tensor]
    congr 1
    exact PermPROP.tensor_id m n
  tensor_comp := BrauerDiagram.tensor_comp
  tensor_assoc := BrauerDiagram.tensor_assoc
  tensor_zero_left := BrauerDiagram.tensor_zero_left
  tensor_zero_right := BrauerDiagram.tensor_zero_right
  braid_natural := BrauerDiagram.braid_natural
  braid_symm m n := by
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid m n))
        (BrauerDiagram.ofEquiv (finEquivBraid n m)) =
      BrauerDiagram.ofEquiv (Equiv.refl (Fin (m + n)))
    rw [BrauerDiagram.ofEquiv_trans]
    congr 1
    exact PermPROP.braid_symm m n
  braid_hexagon m n k := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (e : Fin a₁ ≃ Fin b₁),
        homCast (Hom := BrauerDiagram) ha hb (BrauerDiagram.ofEquiv e) =
          BrauerDiagram.ofEquiv (homCast (Hom := fun x y => Fin x ≃ Fin y) ha hb e) := by
      rintro _ _ _ _ rfl rfl _; rfl
    simp only [BrauerDiagram.braid, BrauerDiagram.id, BrauerDiagram.ofEquiv_tensor, hcast,
      BrauerDiagram.ofEquiv_trans]
    exact congrArg BrauerDiagram.ofEquiv (PermPROP.braid_hexagon m n k)
  dagger := BrauerDiagram.dagger
  dagger_id n := by
    ext x
    · cases x <;> simp [BrauerDiagram.dagger, BrauerDiagram.id, BrauerDiagram.ofEquiv]
    · rfl
  dagger_comp := BrauerDiagram.dagger_comp
  dagger_dagger d := by
    ext x
    · cases x <;> simp [BrauerDiagram.dagger]
    · rfl
  dagger_tensor := BrauerDiagram.dagger_tensor
  dagger_braid m n := by
    have hsymm : (finEquivBraid m n).symm = finEquivBraid n m := by
      apply Equiv.ext; intro x
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
      apply (finEquivBraid m n).injective
      rw [Equiv.apply_symm_apply]
      cases z with
      | inl j => rw [BrauerDiagram.finEquivBraid_inl, BrauerDiagram.finEquivBraid_inr]
      | inr i => rw [BrauerDiagram.finEquivBraid_inr, BrauerDiagram.finEquivBraid_inl]
    have hsymm' : (finEquivBraid n m).symm = finEquivBraid m n := by
      rw [← hsymm, Equiv.symm_symm]
    ext x
    · cases x <;>
        simp [BrauerDiagram.dagger, BrauerDiagram.braid, BrauerDiagram.ofEquiv, hsymm, hsymm']
    · rfl

instance : SelfDualPROP BrauerPROP.toPROP where
  cup := BrauerDiagram.cup
  cap := BrauerDiagram.cap
  cup_cap := BrauerDiagram.cup_cap
  cap_cup := BrauerDiagram.cap_cup
  cup_symm := BrauerDiagram.cup_symm

instance : SelfDualDaggerPROP BrauerPROP where
  dagger_cup := BrauerDiagram.dagger_cup

end CoherenceTheorems
