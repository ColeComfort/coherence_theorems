/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Algebra.SelfDualPROP
public import CoherenceTheorems.Semantics.CompletenessTransfer
public import CoherenceTheorems.Tactics.SmcWire

/-!
# Selinger's `CPM` Construction & Purification Completeness Transfer

This file formalizes Selinger's Completely Positive Maps (`CPM`) construction on any
self-dual dagger PROP (`SelfDualDaggerPROP P`), together with pure embeddings, discarding,
causality, Stinespring/CJPV purification, and completeness transfer for discard-PROPs.

## Main definitions & results
* **Wiring & multi-wire cups/caps**: `midSwap`, `cupN_zero`, `capN_zero`, `cupN_one`, `capN_one`,
  `capN_symm`, `cupN_add`, `capN_add`, `dagger_capN`, `cupN_cupN_capN`.
* **Transpose & Complex Conjugate**: `transpose` (matching `SelfDualCompactCategory.transpose` on
  `P.Obj`) and `conj f := transpose (P.dagger f)`, with full algebraic laws (`conj_id`,
  `conj_comp`, `conj_tensor`, `conj_braid`, `conj_dagger`, `conj_conj`, `conj_cupN`, `conj_capN`,
  and `conjFunctor`).
* **Doubled-Wire CPM Construction**: `cpmOf g`, `IsCPM`, closure under `id`, `comp`, `cpmTensor`,
  `braid`, and `dagger`, bundled as `CPMProp P : DaggerPROP` with `SelfDualPROP` and
  `SelfDualDaggerPROP` instances.
* **Pure Embedding, Discard, Causality, & Purification (CJPV)**:
  * `ofPure P : DaggerPROPFunctor P (CPMProp P)`
  * `discard P`, `discardN P` with `discardN_zero`, `discardN_one`, `discardN_add`
  * `cpmOf_eq_ofPure_comp_discard` and `purification`
  * `IsIsometry`, `ofPure_isometry_discard`, `cpmOf_comp_isometry`
  * `IsCausal` and closure under `id`, `comp`, `tensor`, `braid`, `discardN`, and pure isometries
* **Functoriality & Completeness Transfer**:
  * `mapFunctor I hcup : DaggerPROPFunctor (CPMProp P) (CPMProp S)`
  * `mapFunctor_faithful_of_faithful`, `mapFunctor_isComplete_of_isComplete`,
    `mapFunctor_isFull_of_isFull`
  * `isComplete_of_purification` and `isComplete_of_purification_of_full` (CJPV purification-based
    completeness transfer for arbitrary discard-PROPs).
-/

@[expose] public section

universe u u₁ u₂ u₃

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

namespace CPM

/-! ### `homCast` Composition Helpers & Middle-Swap Wiring -/

private theorem comp_homCast_left {P : PROP.{u}} {m₁ m₂ n k : ℕ} (hm : m₁ = m₂)
    (f : P.Hom m₁ n) (g : P.Hom n k) :
    P.comp (homCast hm rfl f) g = homCast hm rfl (P.comp f g) := by
  subst hm; rfl

private theorem comp_homCast_right {P : PROP.{u}} {m n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : P.Hom m n) (g : P.Hom n k₁) :
    P.comp f (homCast rfl hk g) = homCast rfl hk (P.comp f g) := by
  subst hk; rfl

private theorem comp_homCast_mid {P : PROP.{u}} {m n₁ n₂ k : ℕ} (hn : n₁ = n₂)
    (f : P.Hom m n₁) (g : P.Hom n₁ k) :
    P.comp (homCast rfl hn f) (homCast hn rfl g) = P.comp f g := by
  subst hn; rfl

private theorem comp_homCast_mid_right {P : PROP.{u}} {m n₁ n₂ k : ℕ} (hn : n₁ = n₂)
    (f : P.Hom m n₁) (g : P.Hom n₂ k) :
    P.comp (homCast rfl hn f) g = P.comp f (homCast hn.symm rfl g) := by
  subst hn; rfl

private theorem homCast_split {Hom : ℕ → ℕ → Type u} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : Hom m₁ n₁) :
    homCast hm hn f = homCast rfl hn (homCast hm rfl f) := by
  subst hm; subst hn; rfl

/-- Canonical middle-swap wire isomorphism `(a + b) + (c + d) ⟶ (a + c) + (b + d)` swapping
the inner two blocks of widths `b` and `c`. -/
def midSwap (P : PROP.{u}) (a b c d : ℕ) :
    P.Hom ((a + b) + (c + d)) ((a + c) + (b + d)) :=
  homCast (by omega : a + ((b + c) + d) = (a + b) + (c + d))
    (by omega : a + ((c + b) + d) = (a + c) + (b + d))
    (P.tensor (P.id a) (P.tensor (P.braid b c) (P.id d)))

theorem midSwap_perm_apply_val (a b c d : ℕ) (x : Fin ((a + b) + (c + d))) :
    (DFunLike.coe (F := Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)))
      (midSwap PermPROP a b c d) x).val =
      if x.val < a then x.val
      else if x.val < a + b then c + x.val
      else if x.val < a + b + c then x.val - b
      else x.val := by
  change (homCast (Hom := fun m n => Fin m ≃ Fin n)
      (by omega : a + ((b + c) + d) = (a + b) + (c + d))
      (by omega : a + ((c + b) + d) = (a + c) + (b + d))
      (finEquivTensor (Equiv.refl (Fin a))
        (finEquivTensor (finEquivBraid b c) (Equiv.refl (Fin d)))) x).val = _
  rw [homCast_finEquiv]
  simp only [Fin.val_cast, finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
  have hx := x.isLt
  split_ifs <;> omega

private def permEquiv {m n : ℕ} (e : PermPROP.Hom m n) : Fin m ≃ Fin n := e

private theorem permPROP_hom_ext {m n : ℕ} {e₁ e₂ : PermPROP.Hom m n}
    (h : ∀ x : Fin m, (permEquiv e₁ x).val = (permEquiv e₂ x).val) : e₁ = e₂ :=
  Equiv.ext fun x => Fin.ext (h x)

private theorem permEquiv_id (n : ℕ) : permEquiv (PermPROP.id n) = Equiv.refl (Fin n) := rfl

private theorem permEquiv_comp {m n k : ℕ} (e₁ : PermPROP.Hom m n) (e₂ : PermPROP.Hom n k) :
    permEquiv (PermPROP.comp e₁ e₂) = (permEquiv e₁).trans (permEquiv e₂) := rfl

private theorem permEquiv_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : PermPROP.Hom m₁ n₁) (e₂ : PermPROP.Hom m₂ n₂) :
    permEquiv (PermPROP.tensor e₁ e₂) = finEquivTensor (permEquiv e₁) (permEquiv e₂) := rfl

private theorem permEquiv_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (e : PermPROP.Hom m₁ n₁) :
    permEquiv (homCast (Hom := PermPROP.Hom) hm hn e) =
      homCast (Hom := fun a b => Fin a ≃ Fin b) hm hn (permEquiv e) := by
  subst hm; subst hn; rfl

private theorem permEquiv_midSwap_apply_val (a b c d : ℕ) (x : Fin ((a + b) + (c + d))) :
    (permEquiv (midSwap PermPROP a b c d) x).val =
      if x.val < a then x.val
      else if x.val < a + b then c + x.val
      else if x.val < a + b + c then x.val - b
      else x.val :=
  midSwap_perm_apply_val a b c d x

theorem map_midSwap {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) (a b c d : ℕ) :
    F.map (midSwap P a b c d) = midSwap Q a b c d := by
  unfold midSwap
  rw [F.map_homCast, F.map_tensor, F.map_tensor, F.map_id, F.map_braid, F.map_id]

theorem elim_midSwap (P : PROP.{u}) (a b c d : ℕ) :
    (PermPROP.elim P).map (midSwap PermPROP a b c d) = midSwap P a b c d :=
  map_midSwap (PermPROP.elim P) a b c d

private theorem wire_isCPM_comp (P : PROP.{u}) (r k₂ k₁ : ℕ) :
    P.comp (midSwap P (r + k₂) k₁ (r + k₂) k₁)
        (homCast rfl (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁))
          (P.tensor (midSwap P r k₂ r k₂) (P.id (k₁ + k₁)))) =
      P.comp
        (P.comp
          (homCast rfl (by omega : ((r + k₂) + k₁) + ((r + k₂) + k₁) =
              (r + (k₂ + k₁)) + (r + (k₂ + k₁)))
            (P.id (((r + k₂) + k₁) + ((r + k₂) + k₁))))
          (midSwap P r (k₂ + k₁) r (k₂ + k₁)))
        (P.tensor (P.id (r + r)) (midSwap P k₂ k₁ k₂ k₁)) := by
  simp only [← elim_midSwap P, ← (PermPROP.elim P).map_id,
    ← (PermPROP.elim P).map_tensor, ← (PermPROP.elim P).map_homCast,
    ← (PermPROP.elim P).map_comp]
  congr 1; apply permPROP_hom_ext; intro x
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, permEquiv_homCast,
    Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, Equiv.refl_apply]
  set y₁ := permEquiv (midSwap PermPROP (r + k₂) k₁ (r + k₂) k₁) x
  have hy₁ : y₁.val = if x.val < r + k₂ then x.val
      else if x.val < r + k₂ + k₁ then r + k₂ + x.val
      else if x.val < r + k₂ + k₁ + (r + k₂) then x.val - k₁ else x.val :=
    permEquiv_midSwap_apply_val (r + k₂) k₁ (r + k₂) k₁ x
  set y₂ := finEquivTensor (permEquiv (midSwap PermPROP r k₂ r k₂)) (Equiv.refl (Fin (k₁ + k₁))) y₁
  have hy₂ : y₂.val = if y₁.val < (r + k₂) + (r + k₂) then
      (if y₁.val < r then y₁.val else if y₁.val < r + k₂ then r + y₁.val
        else if y₁.val < r + k₂ + r then y₁.val - k₂ else y₁.val)
      else (r + r) + (k₂ + k₂) + (y₁.val - ((r + k₂) + (r + k₂))) := by
    simp only [y₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  have hcast : ((r + k₂) + k₁) + ((r + k₂) + k₁) = (r + (k₂ + k₁)) + (r + (k₂ + k₁)) := by omega
  set z₁ := permEquiv (midSwap PermPROP r (k₂ + k₁) r (k₂ + k₁)) (Fin.cast hcast x)
  have hz₁ : z₁.val = if x.val < r then x.val
      else if x.val < r + (k₂ + k₁) then r + x.val
      else if x.val < r + (k₂ + k₁) + r then x.val - (k₂ + k₁) else x.val := by
    simpa only [Fin.val_cast] using
      permEquiv_midSwap_apply_val r (k₂ + k₁) r (k₂ + k₁) (Fin.cast hcast x)
  set z₂ := finEquivTensor (Equiv.refl (Fin (r + r))) (permEquiv (midSwap PermPROP k₂ k₁ k₂ k₁)) z₁
  have hz₂ : z₂.val = if z₁.val < r + r then z₁.val
      else (r + r) + (if z₁.val - (r + r) < k₂ then z₁.val - (r + r)
        else if z₁.val - (r + r) < k₂ + k₁ then k₂ + (z₁.val - (r + r))
        else if z₁.val - (r + r) < k₂ + k₁ + k₂ then (z₁.val - (r + r)) - k₁
        else z₁.val - (r + r)) := by
    simp only [z₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  change y₂.val = z₂.val
  have hx := x.isLt
  have hcases : x.val < r ∨ (r ≤ x.val ∧ x.val < r + k₂) ∨
      (r + k₂ ≤ x.val ∧ x.val < r + k₂ + k₁) ∨
      (r + k₂ + k₁ ≤ x.val ∧ x.val < r + k₂ + k₁ + r) ∨
      (r + k₂ + k₁ + r ≤ x.val ∧ x.val < r + k₂ + k₁ + r + k₂) ∨
      (r + k₂ + k₁ + r + k₂ ≤ x.val ∧ x.val < ((r + k₂) + k₁) + ((r + k₂) + k₁)) := by
    omega
  rcases hcases with h | h | h | h | h | h
  all_goals split_ifs at hy₁ <;> try omega
  all_goals split at hy₂ <;> try omega
  all_goals try (split_ifs at hy₂ <;> try omega)
  all_goals split_ifs at hz₁ <;> try omega
  all_goals split at hz₂ <;> try omega
  all_goals split_ifs at hz₂ <;> omega

private theorem wire_isCPM_tensor_val_lo (n₁ k₁ n₂ k₂ : ℕ)
    (x : Fin (((n₁ + k₁) + (n₂ + k₂)) + ((n₁ + k₁) + (n₂ + k₂))))
    (hlo : x.val < (n₁ + k₁) + (n₂ + k₂)) :
    (permEquiv (PermPROP.comp
        (PermPROP.comp (midSwap PermPROP (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂))
          (PermPROP.tensor (midSwap PermPROP n₁ k₁ n₁ k₁) (midSwap PermPROP n₂ k₂ n₂ k₂)))
        (PermPROP.comp (midSwap PermPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (PermPROP.tensor (midSwap PermPROP n₁ n₁ n₂ n₂)
            (PermPROP.id ((k₁ + k₁) + (k₂ + k₂)))))) x).val =
      (permEquiv (PermPROP.comp
        (PermPROP.comp (PermPROP.tensor (midSwap PermPROP n₁ k₁ n₂ k₂)
            (midSwap PermPROP n₁ k₁ n₂ k₂))
          (midSwap PermPROP (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂)))
        (PermPROP.tensor (PermPROP.id ((n₁ + n₂) + (n₁ + n₂)))
          (midSwap PermPROP k₁ k₂ k₁ k₂))) x).val := by
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, Equiv.trans_apply]
  set y₁ := permEquiv (midSwap PermPROP (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂)) x
  have hy₁ : y₁.val = if x.val < n₁ + k₁ then x.val
      else if x.val < (n₁ + k₁) + (n₂ + k₂) then (n₁ + k₁) + x.val
      else if x.val < (n₁ + k₁) + (n₂ + k₂) + (n₁ + k₁) then x.val - (n₂ + k₂) else x.val :=
    permEquiv_midSwap_apply_val (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂) x
  set y₂ := finEquivTensor (permEquiv (midSwap PermPROP n₁ k₁ n₁ k₁))
      (permEquiv (midSwap PermPROP n₂ k₂ n₂ k₂)) y₁
  have hy₂ : y₂.val = if y₁.val < (n₁ + k₁) + (n₁ + k₁) then
      (if y₁.val < n₁ then y₁.val else if y₁.val < n₁ + k₁ then n₁ + y₁.val
        else if y₁.val < n₁ + k₁ + n₁ then y₁.val - k₁ else y₁.val)
      else ((n₁ + n₁) + (k₁ + k₁)) +
        (if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ then y₁.val - ((n₁ + k₁) + (n₁ + k₁))
        else if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ + k₂ then
          n₂ + (y₁.val - ((n₁ + k₁) + (n₁ + k₁)))
        else if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ + k₂ + n₂ then
          (y₁.val - ((n₁ + k₁) + (n₁ + k₁))) - k₂
        else y₁.val - ((n₁ + k₁) + (n₁ + k₁))) := by
    simp only [y₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, dite_eq_ite]
  set y₃ := permEquiv (midSwap PermPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂)) y₂
  have hy₃ : y₃.val = if y₂.val < n₁ + n₁ then y₂.val
      else if y₂.val < (n₁ + n₁) + (k₁ + k₁) then (n₂ + n₂) + y₂.val
      else if y₂.val < (n₁ + n₁) + (k₁ + k₁) + (n₂ + n₂) then y₂.val - (k₁ + k₁) else y₂.val :=
    permEquiv_midSwap_apply_val (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂) y₂
  set y₄ := finEquivTensor (permEquiv (midSwap PermPROP n₁ n₁ n₂ n₂))
      (Equiv.refl (Fin ((k₁ + k₁) + (k₂ + k₂)))) y₃
  have hy₄ : y₄.val = if y₃.val < (n₁ + n₁) + (n₂ + n₂) then
      (if y₃.val < n₁ then y₃.val else if y₃.val < n₁ + n₁ then n₂ + y₃.val
        else if y₃.val < n₁ + n₁ + n₂ then y₃.val - n₁ else y₃.val)
      else ((n₁ + n₂) + (n₁ + n₂)) + (y₃.val - ((n₁ + n₁) + (n₂ + n₂))) := by
    simp only [y₄, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  set z₁ := finEquivTensor (permEquiv (midSwap PermPROP n₁ k₁ n₂ k₂))
      (permEquiv (midSwap PermPROP n₁ k₁ n₂ k₂)) x
  have hz₁ : z₁.val = if x.val < n₁ then x.val
      else if x.val < n₁ + k₁ then n₂ + x.val
      else if x.val < n₁ + k₁ + n₂ then x.val - k₁ else x.val := by
    simp only [z₁, finEquivTensor_apply_val, hlo, ↓reduceDIte, permEquiv_midSwap_apply_val]
  set z₂ := permEquiv (midSwap PermPROP (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂)) z₁
  have hz₂ : z₂.val = if z₁.val < n₁ + n₂ then z₁.val
      else if z₁.val < (n₁ + n₂) + (k₁ + k₂) then (n₁ + n₂) + z₁.val
      else if z₁.val < (n₁ + n₂) + (k₁ + k₂) + (n₁ + n₂) then z₁.val - (k₁ + k₂) else z₁.val :=
    permEquiv_midSwap_apply_val (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂) z₁
  set z₃ := finEquivTensor (Equiv.refl (Fin ((n₁ + n₂) + (n₁ + n₂))))
      (permEquiv (midSwap PermPROP k₁ k₂ k₁ k₂)) z₂
  have hz₃ : z₃.val = if z₂.val < (n₁ + n₂) + (n₁ + n₂) then z₂.val
      else ((n₁ + n₂) + (n₁ + n₂)) +
        (if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ then z₂.val - ((n₁ + n₂) + (n₁ + n₂))
        else if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ + k₂ then
          k₁ + (z₂.val - ((n₁ + n₂) + (n₁ + n₂)))
        else if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ + k₂ + k₁ then
          (z₂.val - ((n₁ + n₂) + (n₁ + n₂))) - k₂
        else z₂.val - ((n₁ + n₂) + (n₁ + n₂))) := by
    simp only [z₃, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  change y₄.val = z₃.val
  have hcases : x.val < n₁ ∨ (n₁ ≤ x.val ∧ x.val < n₁ + k₁) ∨
      (n₁ + k₁ ≤ x.val ∧ x.val < n₁ + k₁ + n₂) ∨
      (n₁ + k₁ + n₂ ≤ x.val ∧ x.val < n₁ + k₁ + n₂ + k₂) := by omega
  rcases hcases with h | h | h | h
  all_goals split_ifs at hy₁ <;> try omega
  all_goals split at hy₂ <;> try omega
  all_goals split_ifs at hy₂ <;> try omega
  all_goals split_ifs at hy₃ <;> try omega
  all_goals split at hy₄ <;> try omega
  all_goals try (split_ifs at hy₄ <;> try omega)
  all_goals split_ifs at hz₁ <;> try omega
  all_goals split_ifs at hz₂ <;> try omega
  all_goals split at hz₃ <;> try omega
  all_goals split_ifs at hz₃ <;> omega

private theorem wire_isCPM_tensor_val_hi (n₁ k₁ n₂ k₂ : ℕ)
    (x : Fin (((n₁ + k₁) + (n₂ + k₂)) + ((n₁ + k₁) + (n₂ + k₂))))
    (hhi : ¬ x.val < (n₁ + k₁) + (n₂ + k₂)) :
    (permEquiv (PermPROP.comp
        (PermPROP.comp (midSwap PermPROP (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂))
          (PermPROP.tensor (midSwap PermPROP n₁ k₁ n₁ k₁) (midSwap PermPROP n₂ k₂ n₂ k₂)))
        (PermPROP.comp (midSwap PermPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (PermPROP.tensor (midSwap PermPROP n₁ n₁ n₂ n₂)
            (PermPROP.id ((k₁ + k₁) + (k₂ + k₂)))))) x).val =
      (permEquiv (PermPROP.comp
        (PermPROP.comp (PermPROP.tensor (midSwap PermPROP n₁ k₁ n₂ k₂)
            (midSwap PermPROP n₁ k₁ n₂ k₂))
          (midSwap PermPROP (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂)))
        (PermPROP.tensor (PermPROP.id ((n₁ + n₂) + (n₁ + n₂)))
          (midSwap PermPROP k₁ k₂ k₁ k₂))) x).val := by
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, Equiv.trans_apply]
  set y₁ := permEquiv (midSwap PermPROP (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂)) x
  have hy₁ : y₁.val = if x.val < n₁ + k₁ then x.val
      else if x.val < (n₁ + k₁) + (n₂ + k₂) then (n₁ + k₁) + x.val
      else if x.val < (n₁ + k₁) + (n₂ + k₂) + (n₁ + k₁) then x.val - (n₂ + k₂) else x.val :=
    permEquiv_midSwap_apply_val (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂) x
  set y₂ := finEquivTensor (permEquiv (midSwap PermPROP n₁ k₁ n₁ k₁))
      (permEquiv (midSwap PermPROP n₂ k₂ n₂ k₂)) y₁
  have hy₂ : y₂.val = if y₁.val < (n₁ + k₁) + (n₁ + k₁) then
      (if y₁.val < n₁ then y₁.val else if y₁.val < n₁ + k₁ then n₁ + y₁.val
        else if y₁.val < n₁ + k₁ + n₁ then y₁.val - k₁ else y₁.val)
      else ((n₁ + n₁) + (k₁ + k₁)) +
        (if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ then y₁.val - ((n₁ + k₁) + (n₁ + k₁))
        else if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ + k₂ then
          n₂ + (y₁.val - ((n₁ + k₁) + (n₁ + k₁)))
        else if y₁.val - ((n₁ + k₁) + (n₁ + k₁)) < n₂ + k₂ + n₂ then
          (y₁.val - ((n₁ + k₁) + (n₁ + k₁))) - k₂
        else y₁.val - ((n₁ + k₁) + (n₁ + k₁))) := by
    simp only [y₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, dite_eq_ite]
  set y₃ := permEquiv (midSwap PermPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂)) y₂
  have hy₃ : y₃.val = if y₂.val < n₁ + n₁ then y₂.val
      else if y₂.val < (n₁ + n₁) + (k₁ + k₁) then (n₂ + n₂) + y₂.val
      else if y₂.val < (n₁ + n₁) + (k₁ + k₁) + (n₂ + n₂) then y₂.val - (k₁ + k₁) else y₂.val :=
    permEquiv_midSwap_apply_val (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂) y₂
  set y₄ := finEquivTensor (permEquiv (midSwap PermPROP n₁ n₁ n₂ n₂))
      (Equiv.refl (Fin ((k₁ + k₁) + (k₂ + k₂)))) y₃
  have hy₄ : y₄.val = if y₃.val < (n₁ + n₁) + (n₂ + n₂) then
      (if y₃.val < n₁ then y₃.val else if y₃.val < n₁ + n₁ then n₂ + y₃.val
        else if y₃.val < n₁ + n₁ + n₂ then y₃.val - n₁ else y₃.val)
      else ((n₁ + n₂) + (n₁ + n₂)) + (y₃.val - ((n₁ + n₁) + (n₂ + n₂))) := by
    simp only [y₄, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  set z₁ := finEquivTensor (permEquiv (midSwap PermPROP n₁ k₁ n₂ k₂))
      (permEquiv (midSwap PermPROP n₁ k₁ n₂ k₂)) x
  have hz₁ : z₁.val = ((n₁ + n₂) + (k₁ + k₂)) +
      (if x.val - ((n₁ + k₁) + (n₂ + k₂)) < n₁ then x.val - ((n₁ + k₁) + (n₂ + k₂))
      else if x.val - ((n₁ + k₁) + (n₂ + k₂)) < n₁ + k₁ then
        n₂ + (x.val - ((n₁ + k₁) + (n₂ + k₂)))
      else if x.val - ((n₁ + k₁) + (n₂ + k₂)) < n₁ + k₁ + n₂ then
        (x.val - ((n₁ + k₁) + (n₂ + k₂))) - k₁
      else x.val - ((n₁ + k₁) + (n₂ + k₂))) := by
    simp only [z₁, finEquivTensor_apply_val, hhi, ↓reduceDIte, permEquiv_midSwap_apply_val]
  set z₂ := permEquiv (midSwap PermPROP (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂)) z₁
  have hz₂ : z₂.val = if z₁.val < n₁ + n₂ then z₁.val
      else if z₁.val < (n₁ + n₂) + (k₁ + k₂) then (n₁ + n₂) + z₁.val
      else if z₁.val < (n₁ + n₂) + (k₁ + k₂) + (n₁ + n₂) then z₁.val - (k₁ + k₂) else z₁.val :=
    permEquiv_midSwap_apply_val (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂) z₁
  set z₃ := finEquivTensor (Equiv.refl (Fin ((n₁ + n₂) + (n₁ + n₂))))
      (permEquiv (midSwap PermPROP k₁ k₂ k₁ k₂)) z₂
  have hz₃ : z₃.val = if z₂.val < (n₁ + n₂) + (n₁ + n₂) then z₂.val
      else ((n₁ + n₂) + (n₁ + n₂)) +
        (if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ then z₂.val - ((n₁ + n₂) + (n₁ + n₂))
        else if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ + k₂ then
          k₁ + (z₂.val - ((n₁ + n₂) + (n₁ + n₂)))
        else if z₂.val - ((n₁ + n₂) + (n₁ + n₂)) < k₁ + k₂ + k₁ then
          (z₂.val - ((n₁ + n₂) + (n₁ + n₂))) - k₂
        else z₂.val - ((n₁ + n₂) + (n₁ + n₂))) := by
    simp only [z₃, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  change y₄.val = z₃.val
  have hx := x.isLt
  have hcases : (n₁ + k₁ + n₂ + k₂ ≤ x.val ∧ x.val < n₁ + k₁ + n₂ + k₂ + n₁) ∨
      (n₁ + k₁ + n₂ + k₂ + n₁ ≤ x.val ∧ x.val < n₁ + k₁ + n₂ + k₂ + n₁ + k₁) ∨
      (n₁ + k₁ + n₂ + k₂ + n₁ + k₁ ≤ x.val ∧ x.val < n₁ + k₁ + n₂ + k₂ + n₁ + k₁ + n₂) ∨
      (n₁ + k₁ + n₂ + k₂ + n₁ + k₁ + n₂ ≤ x.val ∧
        x.val < ((n₁ + k₁) + (n₂ + k₂)) + ((n₁ + k₁) + (n₂ + k₂))) := by omega
  rcases hcases with h | h | h | h
  all_goals split_ifs at hy₁ <;> try omega
  all_goals split at hy₂ <;> try omega
  all_goals split_ifs at hy₂ <;> try omega
  all_goals split_ifs at hy₃ <;> try omega
  all_goals split at hy₄ <;> try omega
  all_goals try (split_ifs at hy₄ <;> try omega)
  all_goals split_ifs at hz₁ <;> try omega
  all_goals split_ifs at hz₂ <;> try omega
  all_goals split at hz₃ <;> try omega
  all_goals split_ifs at hz₃ <;> omega

private theorem wire_isCPM_tensor (P : PROP.{u}) (n₁ k₁ n₂ k₂ : ℕ) :
    P.comp
        (P.comp (midSwap P (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂))
          (P.tensor (midSwap P n₁ k₁ n₁ k₁) (midSwap P n₂ k₂ n₂ k₂)))
        (P.comp (midSwap P (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (P.tensor (midSwap P n₁ n₁ n₂ n₂) (P.id ((k₁ + k₁) + (k₂ + k₂))))) =
      P.comp
        (P.comp (P.tensor (midSwap P n₁ k₁ n₂ k₂) (midSwap P n₁ k₁ n₂ k₂))
          (midSwap P (n₁ + n₂) (k₁ + k₂) (n₁ + n₂) (k₁ + k₂)))
        (P.tensor (P.id ((n₁ + n₂) + (n₁ + n₂))) (midSwap P k₁ k₂ k₁ k₂)) := by
  simp only [← elim_midSwap P, ← (PermPROP.elim P).map_id,
    ← (PermPROP.elim P).map_tensor, ← (PermPROP.elim P).map_comp]
  congr 1; apply permPROP_hom_ext; intro x
  by_cases h : x.val < (n₁ + k₁) + (n₂ + k₂)
  · exact wire_isCPM_tensor_val_lo n₁ k₁ n₂ k₂ x h
  · exact wire_isCPM_tensor_val_hi n₁ k₁ n₂ k₂ x h

private theorem wire_cpmTensor_assoc_left (P : PROP.{u}) (m₁ m₂ m₃ : ℕ) :
    homCast (congrArg₂ (· + ·) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc m₁ m₂ m₃))
        (Nat.add_assoc (m₁ + m₁) (m₂ + m₂) (m₃ + m₃))
        (P.comp (midSwap P (m₁ + m₂) m₃ (m₁ + m₂) m₃)
          (P.tensor (midSwap P m₁ m₂ m₁ m₂) (P.id (m₃ + m₃)))) =
      P.comp (midSwap P m₁ (m₂ + m₃) m₁ (m₂ + m₃))
        (P.tensor (P.id (m₁ + m₁)) (midSwap P m₂ m₃ m₂ m₃)) := by
  simp only [← elim_midSwap P, ← (PermPROP.elim P).map_id,
    ← (PermPROP.elim P).map_tensor, ← (PermPROP.elim P).map_comp,
    ← (PermPROP.elim P).map_homCast]
  congr 1; apply permPROP_hom_ext; intro x
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, permEquiv_homCast,
    Equiv.trans_apply, homCast_finEquiv, Fin.val_cast]
  have hcast : (m₁ + (m₂ + m₃)) + (m₁ + (m₂ + m₃)) = ((m₁ + m₂) + m₃) + ((m₁ + m₂) + m₃) :=
    (congrArg₂ (· + ·) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc m₁ m₂ m₃)).symm
  set y₁ := permEquiv (midSwap PermPROP (m₁ + m₂) m₃ (m₁ + m₂) m₃) (Fin.cast hcast x)
  have hy₁ : y₁.val = if x.val < m₁ + m₂ then x.val
      else if x.val < m₁ + m₂ + m₃ then (m₁ + m₂) + x.val
      else if x.val < m₁ + m₂ + m₃ + (m₁ + m₂) then x.val - m₃ else x.val := by
    simpa only [Fin.val_cast] using
      permEquiv_midSwap_apply_val (m₁ + m₂) m₃ (m₁ + m₂) m₃ (Fin.cast hcast x)
  set y₂ := finEquivTensor (permEquiv (midSwap PermPROP m₁ m₂ m₁ m₂))
      (Equiv.refl (Fin (m₃ + m₃))) y₁
  have hy₂ : y₂.val = if y₁.val < (m₁ + m₂) + (m₁ + m₂) then
      (if y₁.val < m₁ then y₁.val else if y₁.val < m₁ + m₂ then m₁ + y₁.val
        else if y₁.val < m₁ + m₂ + m₁ then y₁.val - m₂ else y₁.val)
      else ((m₁ + m₁) + (m₂ + m₂)) + (y₁.val - ((m₁ + m₂) + (m₁ + m₂))) := by
    simp only [y₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  set z₁ := permEquiv (midSwap PermPROP m₁ (m₂ + m₃) m₁ (m₂ + m₃)) x
  have hz₁ : z₁.val = if x.val < m₁ then x.val
      else if x.val < m₁ + (m₂ + m₃) then m₁ + x.val
      else if x.val < m₁ + (m₂ + m₃) + m₁ then x.val - (m₂ + m₃) else x.val :=
    permEquiv_midSwap_apply_val m₁ (m₂ + m₃) m₁ (m₂ + m₃) x
  set z₂ := finEquivTensor (Equiv.refl (Fin (m₁ + m₁)))
      (permEquiv (midSwap PermPROP m₂ m₃ m₂ m₃)) z₁
  have hz₂ : z₂.val = if z₁.val < m₁ + m₁ then z₁.val
      else (m₁ + m₁) + (if z₁.val - (m₁ + m₁) < m₂ then z₁.val - (m₁ + m₁)
        else if z₁.val - (m₁ + m₁) < m₂ + m₃ then m₂ + (z₁.val - (m₁ + m₁))
        else if z₁.val - (m₁ + m₁) < m₂ + m₃ + m₂ then (z₁.val - (m₁ + m₁)) - m₃
        else z₁.val - (m₁ + m₁)) := by
    simp only [z₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  change y₂.val = z₂.val
  have hx := x.isLt
  have hcases : x.val < m₁ ∨ (m₁ ≤ x.val ∧ x.val < m₁ + m₂) ∨
      (m₁ + m₂ ≤ x.val ∧ x.val < m₁ + m₂ + m₃) ∨
      (m₁ + m₂ + m₃ ≤ x.val ∧ x.val < m₁ + m₂ + m₃ + m₁) ∨
      (m₁ + m₂ + m₃ + m₁ ≤ x.val ∧ x.val < m₁ + m₂ + m₃ + m₁ + m₂) ∨
      (m₁ + m₂ + m₃ + m₁ + m₂ ≤ x.val ∧ x.val < (m₁ + (m₂ + m₃)) + (m₁ + (m₂ + m₃))) := by
    omega
  rcases hcases with h | h | h | h | h | h
  all_goals split_ifs at hy₁ <;> try omega
  all_goals split at hy₂ <;> try omega
  all_goals try (split_ifs at hy₂ <;> try omega)
  all_goals split_ifs at hz₁ <;> try omega
  all_goals split at hz₂ <;> try omega
  all_goals split_ifs at hz₂ <;> omega

private theorem wire_cpmTensor_assoc_right (P : PROP.{u}) (n₁ n₂ n₃ : ℕ) :
    homCast (Nat.add_assoc (n₁ + n₁) (n₂ + n₂) (n₃ + n₃))
        (congrArg₂ (· + ·) (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc n₁ n₂ n₃))
        (P.comp
          (P.tensor (midSwap P n₁ n₁ n₂ n₂) (P.id (n₃ + n₃)))
          (midSwap P (n₁ + n₂) (n₁ + n₂) n₃ n₃)) =
      P.comp
        (P.tensor (P.id (n₁ + n₁)) (midSwap P n₂ n₂ n₃ n₃))
        (midSwap P n₁ n₁ (n₂ + n₃) (n₂ + n₃)) := by
  simp only [← elim_midSwap P, ← (PermPROP.elim P).map_id,
    ← (PermPROP.elim P).map_tensor, ← (PermPROP.elim P).map_comp,
    ← (PermPROP.elim P).map_homCast]
  congr 1; apply permPROP_hom_ext; intro x
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, permEquiv_homCast,
    Equiv.trans_apply, homCast_finEquiv, Fin.val_cast]
  have hcast : (n₁ + n₁) + ((n₂ + n₂) + (n₃ + n₃)) = ((n₁ + n₁) + (n₂ + n₂)) + (n₃ + n₃) :=
    (Nat.add_assoc (n₁ + n₁) (n₂ + n₂) (n₃ + n₃)).symm
  set y₁ := finEquivTensor (permEquiv (midSwap PermPROP n₁ n₁ n₂ n₂))
      (Equiv.refl (Fin (n₃ + n₃))) (Fin.cast hcast x)
  have hy₁ : y₁.val = if x.val < (n₁ + n₁) + (n₂ + n₂) then
      (if x.val < n₁ then x.val else if x.val < n₁ + n₁ then n₂ + x.val
        else if x.val < n₁ + n₁ + n₂ then x.val - n₁ else x.val)
      else ((n₁ + n₂) + (n₁ + n₂)) + (x.val - ((n₁ + n₁) + (n₂ + n₂))) := by
    simp only [y₁, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      Fin.val_cast, dite_eq_ite]
  set y₂ := permEquiv (midSwap PermPROP (n₁ + n₂) (n₁ + n₂) n₃ n₃) y₁
  have hy₂ : y₂.val = if y₁.val < n₁ + n₂ then y₁.val
      else if y₁.val < (n₁ + n₂) + (n₁ + n₂) then n₃ + y₁.val
      else if y₁.val < (n₁ + n₂) + (n₁ + n₂) + n₃ then y₁.val - (n₁ + n₂) else y₁.val :=
    permEquiv_midSwap_apply_val (n₁ + n₂) (n₁ + n₂) n₃ n₃ y₁
  set z₁ := finEquivTensor (Equiv.refl (Fin (n₁ + n₁)))
      (permEquiv (midSwap PermPROP n₂ n₂ n₃ n₃)) x
  have hz₁ : z₁.val = if x.val < n₁ + n₁ then x.val
      else (n₁ + n₁) + (if x.val - (n₁ + n₁) < n₂ then x.val - (n₁ + n₁)
        else if x.val - (n₁ + n₁) < n₂ + n₂ then n₃ + (x.val - (n₁ + n₁))
        else if x.val - (n₁ + n₁) < n₂ + n₂ + n₃ then (x.val - (n₁ + n₁)) - n₂
        else x.val - (n₁ + n₁)) := by
    simp only [z₁, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  set z₂ := permEquiv (midSwap PermPROP n₁ n₁ (n₂ + n₃) (n₂ + n₃)) z₁
  have hz₂ : z₂.val = if z₁.val < n₁ then z₁.val
      else if z₁.val < n₁ + n₁ then (n₂ + n₃) + z₁.val
      else if z₁.val < n₁ + n₁ + (n₂ + n₃) then z₁.val - n₁ else z₁.val :=
    permEquiv_midSwap_apply_val n₁ n₁ (n₂ + n₃) (n₂ + n₃) z₁
  change y₂.val = z₂.val
  have hx := x.isLt
  have hcases : x.val < n₁ ∨ (n₁ ≤ x.val ∧ x.val < n₁ + n₁) ∨
      (n₁ + n₁ ≤ x.val ∧ x.val < n₁ + n₁ + n₂) ∨
      (n₁ + n₁ + n₂ ≤ x.val ∧ x.val < n₁ + n₁ + n₂ + n₂) ∨
      (n₁ + n₁ + n₂ + n₂ ≤ x.val ∧ x.val < n₁ + n₁ + n₂ + n₂ + n₃) ∨
      (n₁ + n₁ + n₂ + n₂ + n₃ ≤ x.val ∧ x.val < (n₁ + n₁) + ((n₂ + n₂) + (n₃ + n₃))) := by
    omega
  rcases hcases with h | h | h | h | h | h
  all_goals split at hy₁ <;> try omega
  all_goals try (split_ifs at hy₁ <;> try omega)
  all_goals split_ifs at hy₂ <;> try omega
  all_goals split at hz₁ <;> try omega
  all_goals try (split_ifs at hz₁ <;> try omega)
  all_goals split_ifs at hz₂ <;> omega

private theorem wire_dagger_cpmOf (P : PROP.{u}) (n k : ℕ) :
    P.comp
        (homCast rfl (congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm)
          (midSwap P n n (k + k) (k + k)))
        (midSwap P (n + k) k (n + k) k) =
      P.comp
        (P.tensor (P.id (n + n)) (midSwap P k k k k))
        (homCast (Nat.add_assoc (n + n) (k + k) (k + k)) rfl
          (P.tensor (midSwap P n n k k) (P.id (k + k)))) := by
  simp only [← elim_midSwap P, ← (PermPROP.elim P).map_id,
    ← (PermPROP.elim P).map_tensor, ← (PermPROP.elim P).map_homCast,
    ← (PermPROP.elim P).map_comp]
  congr 1; apply permPROP_hom_ext; intro x
  simp only [permEquiv_comp, permEquiv_tensor, permEquiv_id, permEquiv_homCast,
    Equiv.trans_apply, homCast_finEquiv, Fin.val_cast]
  set y₁ := permEquiv (midSwap PermPROP n n (k + k) (k + k)) x
  have hy₁ : y₁.val = if x.val < n then x.val
      else if x.val < n + n then (k + k) + x.val
      else if x.val < n + n + (k + k) then x.val - n else x.val :=
    permEquiv_midSwap_apply_val n n (k + k) (k + k) x
  have hcastY : (n + (k + k)) + (n + (k + k)) = ((n + k) + k) + ((n + k) + k) :=
    congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm
  set y₂ := permEquiv (midSwap PermPROP (n + k) k (n + k) k) (Fin.cast hcastY y₁)
  have hy₂ : y₂.val = if y₁.val < n + k then y₁.val
      else if y₁.val < n + k + k then (n + k) + y₁.val
      else if y₁.val < n + k + k + (n + k) then y₁.val - k else y₁.val := by
    simpa only [Fin.val_cast] using
      permEquiv_midSwap_apply_val (n + k) k (n + k) k (Fin.cast hcastY y₁)
  set z₁ := finEquivTensor (Equiv.refl (Fin (n + n))) (permEquiv (midSwap PermPROP k k k k)) x
  have hz₁ : z₁.val = if x.val < n + n then x.val
      else (n + n) + (if x.val - (n + n) < k then x.val - (n + n)
        else if x.val - (n + n) < k + k then k + (x.val - (n + n))
        else if x.val - (n + n) < k + k + k then (x.val - (n + n)) - k
        else x.val - (n + n)) := by
    simp only [z₁, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      dite_eq_ite]
  have hcastZ : (n + n) + ((k + k) + (k + k)) = ((n + n) + (k + k)) + (k + k) :=
    (Nat.add_assoc (n + n) (k + k) (k + k)).symm
  set z₂ := finEquivTensor (permEquiv (midSwap PermPROP n n k k))
      (Equiv.refl (Fin (k + k))) (Fin.cast hcastZ z₁)
  have hz₂ : z₂.val = if z₁.val < (n + n) + (k + k) then
      (if z₁.val < n then z₁.val else if z₁.val < n + n then k + z₁.val
        else if z₁.val < n + n + k then z₁.val - n else z₁.val)
      else ((n + k) + (n + k)) + (z₁.val - ((n + n) + (k + k))) := by
    simp only [z₂, finEquivTensor_apply_val, permEquiv_midSwap_apply_val, Equiv.refl_apply,
      Fin.val_cast, dite_eq_ite]
  change y₂.val = z₂.val
  have hx := x.isLt
  have hcases : x.val < n ∨ (n ≤ x.val ∧ x.val < n + n) ∨
      (n + n ≤ x.val ∧ x.val < n + n + k) ∨
      (n + n + k ≤ x.val ∧ x.val < n + n + k + k) ∨
      (n + n + k + k ≤ x.val ∧ x.val < n + n + k + k + k) ∨
      (n + n + k + k + k ≤ x.val ∧ x.val < (n + n) + ((k + k) + (k + k))) := by
    omega
  rcases hcases with h | h | h | h | h | h
  all_goals split_ifs at hy₁ <;> try omega
  all_goals split_ifs at hy₂ <;> try omega
  all_goals split at hz₁ <;> try omega
  all_goals try (split_ifs at hz₁ <;> try omega)
  all_goals split at hz₂ <;> try omega
  all_goals split_ifs at hz₂ <;> omega

theorem midSwap_invol (P : PROP.{u}) (a b c d : ℕ) :
    P.comp (midSwap P a b c d) (midSwap P a c b d) = P.id ((a + b) + (c + d)) := by
  smc_wire

theorem dagger_midSwap (P : DaggerPROP.{u}) (a b c d : ℕ) :
    P.dagger (midSwap P.toPROP a b c d) = midSwap P.toPROP a c b d := by
  unfold midSwap
  rw [homCast_dagger, P.dagger_tensor, P.dagger_tensor, P.dagger_id, P.dagger_braid, P.dagger_id]

theorem midSwap_natural (P : PROP.{u})
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : ℕ}
    (fa : P.Hom a₁ a₂) (fb : P.Hom b₁ b₂) (fc : P.Hom c₁ c₂) (fd : P.Hom d₁ d₂) :
    P.comp (P.tensor (P.tensor fa fb) (P.tensor fc fd)) (midSwap P a₂ b₂ c₂ d₂) =
      P.comp (midSwap P a₁ b₁ c₁ d₁) (P.tensor (P.tensor fa fc) (P.tensor fb fd)) := by
  have h1 : P.tensor (P.tensor fa fb) (P.tensor fc fd) =
      homCast (by omega : a₁ + ((b₁ + c₁) + d₁) = (a₁ + b₁) + (c₁ + d₁))
        (by omega : a₂ + ((b₂ + c₂) + d₂) = (a₂ + b₂) + (c₂ + d₂))
        (P.tensor fa (P.tensor (P.tensor fb fc) fd)) := by
    have ha := P.tensor_assoc fa fb (P.tensor fc fd)
    have hb := P.tensor_assoc fb fc fd
    rw [← hb, PermPROP.homCast_tensor_right] at ha
    rw [homCast_eq_iff] at ha
    simpa [homCast_trans] using ha
  have h2 : P.tensor (P.tensor fa fc) (P.tensor fb fd) =
      homCast (by omega : a₁ + ((c₁ + b₁) + d₁) = (a₁ + c₁) + (b₁ + d₁))
        (by omega : a₂ + ((c₂ + b₂) + d₂) = (a₂ + c₂) + (b₂ + d₂))
        (P.tensor fa (P.tensor (P.tensor fc fb) fd)) := by
    have ha := P.tensor_assoc fa fc (P.tensor fb fd)
    have hb := P.tensor_assoc fc fb fd
    rw [← hb, PermPROP.homCast_tensor_right] at ha
    rw [homCast_eq_iff] at ha
    simpa [homCast_trans] using ha
  rw [h1, h2]
  unfold midSwap
  rw [homCast_comp, homCast_comp, P.tensor_comp, P.tensor_comp, P.tensor_comp, P.tensor_comp,
    P.comp_id, P.id_comp, P.comp_id, P.id_comp, P.braid_natural]

/-! ### Multi-Wire Cup and Cap Identities -/

section MultiWireCupCap

variable (P : PROP.{u}) [SelfDualPROP P]

theorem cupN_zero : SelfDualPROP.cupN P 0 = P.id 0 := by
  unfold SelfDualPROP.cupN SelfDualPROP.cups
  have h0 : SelfDualPROP.interleavePerm 0 = Equiv.refl (Fin 0) := by ext x; exact x.elim0
  rw [h0, PermPROP.permHom_refl, P.comp_id]

theorem capN_zero : SelfDualPROP.capN P 0 = P.id 0 := by
  unfold SelfDualPROP.capN SelfDualPROP.caps
  have h0 : SelfDualPROP.interleavePerm 0 = Equiv.refl (Fin 0) := by ext x; exact x.elim0
  rw [h0, Equiv.refl_symm, PermPROP.permHom_refl, P.id_comp]

theorem cupN_one : SelfDualPROP.cupN P 1 = SelfDualPROP.cup (P := P) := by
  unfold SelfDualPROP.cupN SelfDualPROP.cups
  have h1 : SelfDualPROP.interleavePerm 1 = Equiv.refl (Fin 2) := by
    ext x
    simp only [SelfDualPROP.interleavePerm, Equiv.coe_fn_mk, Equiv.refl_apply]
    have hx := x.isLt
    split_ifs <;> omega
  rw [h1, PermPROP.permHom_refl, P.comp_id]
  change homCast (Nat.add_zero 0) (by omega : 0 + 2 = 1 + 1)
    (P.tensor (P.id 0) (SelfDualPROP.cup (P := P))) = SelfDualPROP.cup
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cup (P := P))

theorem capN_one : SelfDualPROP.capN P 1 = SelfDualPROP.cap (P := P) := by
  unfold SelfDualPROP.capN SelfDualPROP.caps
  have h1 : (SelfDualPROP.interleavePerm 1).symm = Equiv.refl (Fin 2) := by
    ext x
    simp only [SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
    have hx := x.isLt
    split_ifs <;> omega
  rw [h1, PermPROP.permHom_refl, P.id_comp]
  change homCast (by omega : 0 + 2 = 1 + 1) (Nat.add_zero 0)
    (P.tensor (P.id 0) (SelfDualPROP.cap (P := P))) = SelfDualPROP.cap
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cap (P := P))

theorem capN_symm (n : ℕ) :
    P.comp (P.braid n n) (SelfDualPROP.capN P n) = SelfDualPROP.capN P n :=
  SelfDualCompactCategory.cap_symm (C := P.Obj) ⟨n⟩

private theorem permHom_homCast (P : PROP.{u}) {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)) :
    PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
      homCast h h (PermPROP.permHom P σ) := by
  subst h; rfl

theorem cupN_add (m n : ℕ) :
    SelfDualPROP.cupN P (m + n) =
      P.comp (homCast (Nat.add_zero 0) rfl
        (P.tensor (SelfDualPROP.cupN P m) (SelfDualPROP.cupN P n)))
        (midSwap P m m n n) := by
  unfold SelfDualPROP.cupN
  have hsplit : homCast (Nat.add_zero 0) rfl
      (P.tensor
        (P.comp (SelfDualPROP.cups P m) (PermPROP.permHom P (SelfDualPROP.interleavePerm m)))
        (P.comp (SelfDualPROP.cups P n) (PermPROP.permHom P (SelfDualPROP.interleavePerm n)))) =
      P.comp
        (SelfDualPROP.cups P (m + n))
        (homCast (by omega : (m + m) + (n + n) = (m + n) + (m + n)) rfl
          (PermPROP.permHom P
            (finEquivTensor (SelfDualPROP.interleavePerm m) (SelfDualPROP.interleavePerm n)))) := by
    rw [← P.tensor_comp, ← PermPROP.permHom_tensor, ← SelfDualPROP.cups_add,
      homCast_comp (hm := Nat.add_zero 0)
        (hn := (by omega : (m + m) + (n + n) = (m + n) + (m + n)))
        (hk := rfl)]
  rw [hsplit, P.assoc]
  have hmid : midSwap P m m n n =
      homCast (by omega : (m + n) + (m + n) = (m + m) + (n + n)) rfl
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : m + ((m + n) + n) = (m + n) + (m + n))
            (by omega : m + ((n + m) + n) = (m + n) + (m + n))
            (finEquivTensor (Equiv.refl (Fin m))
              (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin n)))))) := by
    have h1 := ((PermPROP.elim P).map_homCast
      (by omega : m + ((m + n) + n) = (m + m) + (n + n))
      (by omega : m + ((n + m) + n) = (m + n) + (m + n))
      (PermPROP.tensor (PermPROP.id m)
        (PermPROP.tensor (PermPROP.braid m n) (PermPROP.id n)))).symm
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_tensor,
      (PermPROP.elim P).map_id, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h1
    have h2 := (PermPROP.elim P).map_homCast
      (by omega : (m + n) + (m + n) = (m + m) + (n + n)) rfl
      (homCast (Hom := PermPROP.Hom)
        (by omega : m + ((m + n) + n) = (m + n) + (m + n))
        (by omega : m + ((n + m) + n) = (m + n) + (m + n))
        (PermPROP.tensor (PermPROP.id m)
          (PermPROP.tensor (PermPROP.braid m n) (PermPROP.id n))))
    rw [homCast_trans] at h2
    exact h1.trans h2
  have hLperm : homCast (by omega : (m + m) + (n + n) = (m + n) + (m + n)) rfl
      (PermPROP.permHom P
        (finEquivTensor (SelfDualPROP.interleavePerm m) (SelfDualPROP.interleavePerm n))) =
      homCast rfl (by omega : (m + n) + (m + n) = (m + m) + (n + n))
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : (m + m) + (n + n) = (m + n) + (m + n))
            (by omega : (m + m) + (n + n) = (m + n) + (m + n))
            (finEquivTensor (SelfDualPROP.interleavePerm m) (SelfDualPROP.interleavePerm n)))) := by
    rw [permHom_homCast, homCast_trans]
  rw [hLperm, hmid, comp_homCast_mid, ← PermPROP.permHom_trans]
  congr 2
  ext x
  simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
    finEquivBraid_apply_val, SelfDualPROP.interleavePerm, Equiv.coe_fn_mk, Equiv.refl_apply]
  have hx := x.isLt
  split_ifs <;> omega

theorem capN_add (m n : ℕ) :
    SelfDualPROP.capN P (m + n) =
      P.comp (midSwap P m n m n)
        (homCast rfl (Nat.add_zero 0)
          (P.tensor (SelfDualPROP.capN P m) (SelfDualPROP.capN P n))) := by
  unfold SelfDualPROP.capN
  have hsplit : homCast rfl (Nat.add_zero 0)
      (P.tensor
        (P.comp (PermPROP.permHom P (SelfDualPROP.interleavePerm m).symm) (SelfDualPROP.caps P m))
        (P.comp (PermPROP.permHom P (SelfDualPROP.interleavePerm n).symm)
          (SelfDualPROP.caps P n))) =
      P.comp
        (homCast rfl (by omega : (m + m) + (n + n) = (m + n) + (m + n))
          (PermPROP.permHom P
            (finEquivTensor (SelfDualPROP.interleavePerm m).symm
              (SelfDualPROP.interleavePerm n).symm)))
        (SelfDualPROP.caps P (m + n)) := by
    rw [← P.tensor_comp, ← PermPROP.permHom_tensor, ← SelfDualPROP.caps_add,
      homCast_comp (hm := rfl)
        (hn := (by omega : (m + m) + (n + n) = (m + n) + (m + n)))
        (hk := Nat.add_zero 0)]
  rw [hsplit, ← P.assoc]
  have hmid : midSwap P m n m n =
      homCast rfl (by omega : (m + n) + (m + n) = (m + m) + (n + n))
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : m + ((n + m) + n) = (m + n) + (m + n))
            (by omega : m + ((m + n) + n) = (m + n) + (m + n))
            (finEquivTensor (Equiv.refl (Fin m))
              (finEquivTensor (finEquivBraid n m) (Equiv.refl (Fin n)))))) := by
    have h1 := ((PermPROP.elim P).map_homCast
      (by omega : m + ((n + m) + n) = (m + n) + (m + n))
      (by omega : m + ((m + n) + n) = (m + m) + (n + n))
      (PermPROP.tensor (PermPROP.id m)
        (PermPROP.tensor (PermPROP.braid n m) (PermPROP.id n)))).symm
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_tensor,
      (PermPROP.elim P).map_id, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h1
    have h2 := (PermPROP.elim P).map_homCast rfl
      (by omega : (m + n) + (m + n) = (m + m) + (n + n))
      (homCast (Hom := PermPROP.Hom)
        (by omega : m + ((n + m) + n) = (m + n) + (m + n))
        (by omega : m + ((m + n) + n) = (m + n) + (m + n))
        (PermPROP.tensor (PermPROP.id m)
          (PermPROP.tensor (PermPROP.braid n m) (PermPROP.id n))))
    rw [homCast_trans] at h2
    exact h1.trans h2
  have hRperm : homCast rfl (by omega : (m + m) + (n + n) = (m + n) + (m + n))
      (PermPROP.permHom P
        (finEquivTensor (SelfDualPROP.interleavePerm m).symm
          (SelfDualPROP.interleavePerm n).symm)) =
      homCast (by omega : (m + n) + (m + n) = (m + m) + (n + n)) rfl
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : (m + m) + (n + n) = (m + n) + (m + n))
            (by omega : (m + m) + (n + n) = (m + n) + (m + n))
            (finEquivTensor (SelfDualPROP.interleavePerm m).symm
              (SelfDualPROP.interleavePerm n).symm))) := by
    rw [permHom_homCast, homCast_trans]
  rw [hmid, hRperm, comp_homCast_mid, ← PermPROP.permHom_trans]
  congr 2
  ext x
  simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
    finEquivBraid_apply_val, SelfDualPROP.interleavePerm, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
  have hx := x.isLt
  split_ifs <;> omega

/-- Snake-like contraction of two parallel `cupN`s with a `capN` on their right legs yields
a single `cupN`. -/
theorem cupN_cupN_capN (k : ℕ) :
    P.comp (homCast (Nat.add_zero 0) rfl (P.tensor (SelfDualPROP.cupN P k) (SelfDualPROP.cupN P k)))
      (P.comp (midSwap P k k k k)
        (homCast rfl (Nat.add_zero (k + k)) (P.tensor (P.id (k + k)) (SelfDualPROP.capN P k)))) =
      SelfDualPROP.cupN P k := by
  have hsplit : homCast (Nat.add_zero 0) rfl
      (P.tensor (SelfDualPROP.cupN P k) (SelfDualPROP.cupN P k)) =
      P.comp (SelfDualPROP.cupN P k)
        (homCast (Nat.add_zero (k + k)) rfl
          (P.tensor (P.id (k + k)) (SelfDualPROP.cupN P k))) := by
    have h := P.tensor_comp (SelfDualPROP.cupN P k) (P.id (k + k)) (P.id 0) (SelfDualPROP.cupN P k)
    rw [P.comp_id, P.id_comp] at h
    have hz := P.tensor_zero_right (SelfDualPROP.cupN P k)
    rw [homCast_eq_iff] at hz
    rw [← h, ← homCast_comp (hm := Nat.add_zero 0) (hn := Nat.add_zero (k + k)) (hk := rfl),
      hz, homCast_trans, homCast_rfl]
  rw [hsplit, P.assoc]
  have hwire :
      P.comp (midSwap P k k k k)
        (homCast rfl (Nat.add_zero (k + k)) (P.tensor (P.id (k + k)) (SelfDualPROP.capN P k))) =
      P.comp
        (P.tensor (P.id (k + k)) (P.braid k k))
        (P.comp
          (homCast (by omega : k + ((k + k) + k) = (k + k) + (k + k))
            (by omega : k + (k + (k + k)) = (k + k) + (k + k))
            (P.tensor (P.id k) (P.braid (k + k) k)))
          (homCast rfl (Nat.add_zero (k + k))
            (P.tensor (P.id (k + k)) (SelfDualPROP.capN P k)))) := by
    rw [← P.assoc]
    congr 1
    smc_wire
  rw [hwire, ← P.assoc (homCast (Nat.add_zero (k + k)) rfl _)]
  have hcup_braid :
      P.comp
        (homCast (Nat.add_zero (k + k)) rfl (P.tensor (P.id (k + k)) (SelfDualPROP.cupN P k)))
        (P.tensor (P.id (k + k)) (P.braid k k)) =
      homCast (Nat.add_zero (k + k)) rfl (P.tensor (P.id (k + k)) (SelfDualPROP.cupN P k)) := by
    rw [comp_homCast_left, P.tensor_comp, P.id_comp, SelfDualPROP.cupN_symm]
  rw [hcup_braid]
  have hbraid_cap :
      P.comp
        (homCast (by omega : k + ((k + k) + k) = (k + k) + (k + k))
          (by omega : k + (k + (k + k)) = (k + k) + (k + k))
          (P.tensor (P.id k) (P.braid (k + k) k)))
        (homCast rfl (Nat.add_zero (k + k)) (P.tensor (P.id (k + k)) (SelfDualPROP.capN P k))) =
      homCast (by omega : k + (k + (k + k)) = (k + k) + (k + k)) rfl
        (P.tensor (P.id k)
          (homCast (Nat.add_assoc k k k) (Nat.zero_add k)
            (P.tensor (SelfDualPROP.capN P k) (P.id k)))) := by
    have hnat' : P.comp (P.braid (k + k) k) (P.tensor (P.id k) (SelfDualPROP.capN P k)) =
        P.comp (P.tensor (SelfDualPROP.capN P k) (P.id k)) (P.braid 0 k) :=
      (P.braid_natural (SelfDualPROP.capN P k) (P.id k)).symm
    have hb0 : P.braid 0 k = homCast (Nat.zero_add k).symm (Nat.add_zero k).symm (P.id k) := by
      smc_wire
    have hcap_swap : P.comp (P.braid (k + k) k)
        (homCast rfl (Nat.add_zero k) (P.tensor (P.id k) (SelfDualPROP.capN P k))) =
        homCast rfl (Nat.zero_add k) (P.tensor (SelfDualPROP.capN P k) (P.id k)) := by
      rw [comp_homCast_right, hnat', hb0]
      have hcid : P.comp (P.tensor (SelfDualPROP.capN P k) (P.id k))
          (homCast (Nat.zero_add k).symm (Nat.add_zero k).symm (P.id k)) =
          homCast rfl (Nat.add_zero k).symm
            (homCast rfl (Nat.zero_add k) (P.tensor (SelfDualPROP.capN P k) (P.id k))) := by
        have hc := homCast_comp (P := P) (hm := rfl) (hn := (Nat.zero_add k).symm)
          (hk := (Nat.add_zero k).symm)
          (homCast rfl (Nat.zero_add k) (P.tensor (SelfDualPROP.capN P k) (P.id k))) (P.id k)
        rw [homCast_trans, homCast_rfl, P.comp_id] at hc
        exact hc
      rw [hcid, homCast_trans, homCast_rfl]
    have hreassoc : P.tensor (P.id (k + k)) (SelfDualPROP.capN P k) =
        homCast (Nat.add_assoc k k (k + k)).symm (Nat.add_assoc k k 0).symm
          (P.tensor (P.id k) (P.tensor (P.id k) (SelfDualPROP.capN P k))) := by
      rw [← P.tensor_id k k, ← P.tensor_assoc, homCast_trans, homCast_rfl]
    rw [hreassoc, homCast_trans]
    have hright : homCast (Nat.add_assoc k k (k + k)).symm
        ((Nat.add_assoc k k 0).symm.trans (Nat.add_zero (k + k)))
        (P.tensor (P.id k) (P.tensor (P.id k) (SelfDualPROP.capN P k))) =
        homCast (by omega : k + (k + (k + k)) = (k + k) + (k + k)) rfl
          (P.tensor (P.id k)
            (homCast rfl (Nat.add_zero k) (P.tensor (P.id k) (SelfDualPROP.capN P k)))) := by
      rw [PermPROP.homCast_tensor_right, homCast_trans]
    rw [hright, homCast_comp (hn := (by omega : k + (k + (k + k)) = (k + k) + (k + k))),
      P.tensor_comp, P.id_comp, hcap_swap, PermPROP.homCast_tensor_right,
      PermPROP.homCast_tensor_right, homCast_trans, homCast_trans]
  rw [hbraid_cap]
  have hsnake :
      P.comp
        (homCast (Nat.add_zero (k + k)) rfl (P.tensor (P.id (k + k)) (SelfDualPROP.cupN P k)))
        (homCast (by omega : k + (k + (k + k)) = (k + k) + (k + k)) rfl
          (P.tensor (P.id k)
            (homCast (Nat.add_assoc k k k) (Nat.zero_add k)
              (P.tensor (SelfDualPROP.capN P k) (P.id k))))) =
      P.id (k + k) := by
    have hL : P.tensor (P.id (k + k)) (SelfDualPROP.cupN P k) =
        homCast (Nat.add_assoc k k 0).symm (Nat.add_assoc k k (k + k)).symm
          (P.tensor (P.id k) (P.tensor (P.id k) (SelfDualPROP.cupN P k))) := by
      rw [← P.tensor_id k k, ← P.tensor_assoc, homCast_trans, homCast_rfl]
    rw [hL, homCast_trans,
      homCast_comp (hn := (by omega : k + (k + (k + k)) = (k + k) + (k + k))),
      P.tensor_comp, P.id_comp]
    have hsn := SelfDualPROP.cupN_capN P k
    have hsn' : P.comp (P.tensor (P.id k) (SelfDualPROP.cupN P k))
        (homCast (Nat.add_assoc k k k) (Nat.zero_add k)
          (P.tensor (SelfDualPROP.capN P k) (P.id k))) =
        homCast (Nat.add_zero k).symm rfl (P.id k) := by
      rw [homCast_split (Nat.add_assoc k k k) (Nat.zero_add k), comp_homCast_right, hsn,
        homCast_trans]
    rw [hsn', PermPROP.homCast_tensor_right, homCast_trans, P.tensor_id, homCast_id]
  rw [hsnake, P.comp_id]

end MultiWireCupCap

theorem dagger_capN (P : DaggerPROP.{u}) [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P] (n : ℕ) :
    P.dagger (SelfDualPROP.capN P.toPROP n) = SelfDualPROP.cupN P.toPROP n := by
  rw [← SelfDualDaggerPROP.dagger_cupN P n, P.dagger_dagger]

/-! ### Transpose and Complex Conjugate in a `SelfDualDaggerPROP` -/

section Transpose

variable {P : PROP.{u}} [SelfDualPROP P]

/-- Transpose `transpose f : P.Hom n m` of a morphism `f : P.Hom m n` in any `SelfDualPROP P`,
defined via `cupN` and `capN` and agreeing with `SelfDualCompactCategory.transpose` on `P.Obj`. -/
def transpose {m n : ℕ} (f : P.Hom m n) : P.Hom n m :=
  P.comp
    (homCast (Nat.add_zero n) rfl (P.tensor (P.id n) (SelfDualPROP.cupN P m)))
    (homCast (Nat.add_assoc n m m) (Nat.zero_add m)
      (P.tensor (P.comp (P.tensor (P.id n) f) (SelfDualPROP.capN P n)) (P.id m)))

theorem transpose_eq_selfDual {m n : ℕ} (f : P.Hom m n) :
    transpose f =
      SelfDualCompactCategory.transpose (C := P.Obj) (X := ⟨m⟩) (Y := ⟨n⟩) f := by
  unfold transpose SelfDualCompactCategory.transpose
  let a : (⟨n⟩ : P.Obj) ⟶ ⟨n + (m + m)⟩ :=
    homCast (Nat.add_zero n) rfl (P.tensor (P.id n) (SelfDualPROP.cupN P m))
  let b : (⟨n + (m + m)⟩ : P.Obj) ⟶ ⟨m⟩ :=
    homCast (Nat.add_assoc n m m) (Nat.zero_add m)
      (P.tensor (P.comp (P.tensor (P.id n) f) (SelfDualPROP.capN P n)) (P.id m))
  have h1 : a =
      (ρ_ (⟨n⟩ : P.Obj)).inv ≫ (⟨n⟩ : P.Obj) ◁ SelfDualCompactCategory.cup (⟨m⟩ : P.Obj) := by
    dsimp only [a]
    rw [PROP.homCast_eq_eqToHom]
    simp [PROP.rightUnitor_eqToIso]
    rfl
  have h2 : b =
      (α_ (⟨n⟩ : P.Obj) ⟨m⟩ ⟨m⟩).inv ≫
        ((⟨n⟩ : P.Obj) ◁ (f : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩) ≫ SelfDualCompactCategory.cap (⟨n⟩ : P.Obj)) ▷
          (⟨m⟩ : P.Obj) ≫
        (λ_ (⟨m⟩ : P.Obj)).hom := by
    dsimp only [b]
    rw [PROP.homCast_eq_eqToHom]
    simp only [PROP.associator_eqToIso, PROP.leftUnitor_eqToIso, eqToIso.inv, eqToIso.hom]
    rfl
  change a ≫ b = _
  rw [h1, h2]
  simp only [Category.assoc]

@[simp]
theorem transpose_id (n : ℕ) : transpose (P.id n) = P.id n := by
  rw [transpose_eq_selfDual]
  exact SelfDualCompactCategory.transpose_id (C := P.Obj) ⟨n⟩

@[simp]
theorem transpose_comp {m n k : ℕ} (f : P.Hom m n) (g : P.Hom n k) :
    transpose (P.comp f g) = P.comp (transpose g) (transpose f) := by
  rw [transpose_eq_selfDual, transpose_eq_selfDual, transpose_eq_selfDual]
  exact SelfDualCompactCategory.transpose_comp (C := P.Obj) (f := f) (g := g)

@[simp]
theorem transpose_transpose {m n : ℕ} (f : P.Hom m n) : transpose (transpose f) = f := by
  rw [transpose_eq_selfDual, transpose_eq_selfDual]
  exact SelfDualCompactCategory.transpose_transpose (C := P.Obj) (f := f)

theorem transpose_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    transpose (homCast hm hn f) = homCast hn hm (transpose f) := by
  subst hm; subst hn; rfl

theorem cupN_slide {m n : ℕ} (f : P.Hom m n) :
    P.comp (SelfDualPROP.cupN P m) (P.tensor f (P.id m)) =
      P.comp (SelfDualPROP.cupN P n) (P.tensor (P.id n) (transpose f)) := by
  rw [transpose_eq_selfDual]
  exact SelfDualCompactCategory.cup_slide (C := P.Obj) (f := f)

theorem capN_slide {m n : ℕ} (f : P.Hom m n) :
    P.comp (P.tensor (P.id n) f) (SelfDualPROP.capN P n) =
      P.comp (P.tensor (transpose f) (P.id m)) (SelfDualPROP.capN P m) := by
  rw [transpose_eq_selfDual]
  exact SelfDualCompactCategory.cap_slide (C := P.Obj) (f := f)

/-- Uniqueness of transpose via the cup-sliding equation. -/
theorem eq_transpose_of_cupN_slide {m n : ℕ} {f : P.Hom m n} {g : P.Hom n m}
    (h : P.comp (SelfDualPROP.cupN P m) (P.tensor f (P.id m)) =
      P.comp (SelfDualPROP.cupN P n) (P.tensor (P.id n) g)) :
    g = transpose f := by
  let _ : ExactPairing (⟨n⟩ : P.Obj) ⟨n⟩ :=
    SelfDualCompactCategory.exactPairingSelf (⟨n⟩ : P.Obj)
  have heq : (η_ (⟨n⟩ : P.Obj) ⟨n⟩) ≫ (⟨n⟩ : P.Obj) ◁ (g : (⟨n⟩ : P.Obj) ⟶ ⟨m⟩) =
      (η_ (⟨n⟩ : P.Obj) ⟨n⟩) ≫ (⟨n⟩ : P.Obj) ◁ (transpose f : (⟨n⟩ : P.Obj) ⟶ ⟨m⟩) :=
    h.symm.trans (cupN_slide f)
  have h' := congrArg
    (tensorLeftHomEquiv (𝟙_ P.Obj) (⟨n⟩ : P.Obj) (⟨n⟩ : P.Obj) (⟨m⟩ : P.Obj)).symm heq
  simp only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h'
  exact (cancel_epi (ρ_ (⟨n⟩ : P.Obj)).hom).1 h'

theorem transpose_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    transpose (P.tensor f g) = P.tensor (transpose f) (transpose g) := by
  symm
  apply eq_transpose_of_cupN_slide
  rw [cupN_add P m₁ m₂, cupN_add P n₁ n₂, P.assoc, P.assoc]
  rw [← P.tensor_id m₁ m₂, ← P.tensor_id n₁ n₂]
  rw [← midSwap_natural P f (P.id m₁) g (P.id m₂)]
  rw [← midSwap_natural P (P.id n₁) (transpose f) (P.id n₂) (transpose g)]
  rw [← P.assoc, ← P.assoc]
  congr 1
  rw [comp_homCast_left, comp_homCast_left, P.tensor_comp, P.tensor_comp,
    cupN_slide f, cupN_slide g]

theorem transpose_braid (m n : ℕ) : transpose (P.braid m n) = P.braid n m := by
  symm
  apply eq_transpose_of_cupN_slide
  rw [cupN_add P m n, cupN_add P n m, P.assoc, P.assoc]
  have hswap : homCast (Nat.add_zero 0) rfl
      (P.tensor (SelfDualPROP.cupN P m) (SelfDualPROP.cupN P n)) =
      P.comp (homCast (Nat.add_zero 0) rfl
        (P.tensor (SelfDualPROP.cupN P n) (SelfDualPROP.cupN P m)))
        (P.braid (n + n) (m + m)) := by
    rw [comp_homCast_left, P.braid_natural]
    have hb00 : P.braid 0 0 = P.id 0 := by smc_wire
    rw [hb00, P.id_comp]
  rw [hswap, P.assoc]
  congr 1
  smc_wire

theorem transpose_cupN (n : ℕ) :
    transpose (SelfDualPROP.cupN P n) = SelfDualPROP.capN P n := by
  unfold transpose
  rw [cupN_zero]
  have hz : homCast (Nat.add_zero (n + n)) rfl (P.tensor (P.id (n + n)) (P.id 0)) =
      P.id (n + n) := by
    rw [P.tensor_id, homCast_id]
  rw [hz, P.id_comp]
  have hr : homCast (Nat.add_assoc (n + n) 0 0) (Nat.zero_add 0)
      (P.tensor (P.comp (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n))
        (SelfDualPROP.capN P (n + n))) (P.id 0)) =
      P.comp (homCast (Nat.add_zero (n + n)) rfl
        (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)))
        (SelfDualPROP.capN P (n + n)) := by
    rw [comp_homCast_left]
    exact P.tensor_zero_right
      (P.comp (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)) (SelfDualPROP.capN P (n + n)))
  rw [hr, capN_add P n n, ← P.assoc]
  have hstep :
      P.comp (homCast (Nat.add_zero (n + n)) rfl
          (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)))
        (midSwap P n n n n) =
      P.comp (P.braid n n)
        (P.comp
          (homCast (by omega : n + (n + 0) = n + n) rfl
            (P.tensor (P.id n) (P.tensor (P.id n) (SelfDualPROP.cupN P n))))
          (homCast (by omega : (n + (n + n)) + n = n + (n + (n + n)))
            (by omega : ((n + n) + n) + n = (n + n) + (n + n))
            (P.tensor (P.braid n (n + n)) (P.id n)))) := by
    have hL : homCast (Nat.add_zero (n + n)) rfl
        (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)) =
        P.comp (P.braid n n)
          (P.comp
            (homCast (Nat.add_zero (n + n)) rfl
              (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)))
            (P.tensor (P.braid n n) (P.id (n + n)))) := by
      have hnb : P.comp (P.braid n n) (homCast (Nat.add_zero (n + n)) rfl
          (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n))) =
          homCast (Nat.add_zero (n + n)) rfl
            (P.tensor (P.braid n n) (SelfDualPROP.cupN P n)) := by
        have h := P.tensor_comp (P.braid n n) (P.id (n + n)) (P.id 0) (SelfDualPROP.cupN P n)
        rw [P.comp_id, P.id_comp] at h
        have htr := P.tensor_zero_right (P.braid n n)
        rw [homCast_eq_iff] at htr
        have hc := homCast_comp (P := P) (hm := Nat.add_zero (n + n))
          (hn := Nat.add_zero (n + n)) (hk := rfl)
          (P.tensor (P.braid n n) (P.id 0)) (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n))
        rw [h, htr, homCast_trans, homCast_rfl] at hc
        exact hc
      rw [← P.assoc, hnb, comp_homCast_left, P.tensor_comp, P.braid_symm, P.comp_id]
    conv_lhs => rw [hL]
    rw [P.assoc, P.assoc]
    congr 1
    have hreassoc : homCast (Nat.add_zero (n + n)) rfl
        (P.tensor (P.id (n + n)) (SelfDualPROP.cupN P n)) =
        homCast (by omega : n + (n + 0) = n + n) (Nat.add_assoc n n (n + n)).symm
          (P.tensor (P.id n) (P.tensor (P.id n) (SelfDualPROP.cupN P n))) := by
      rw [← P.tensor_id n n, ← P.tensor_assoc, homCast_trans]
    rw [hreassoc, homCast_split (by omega : n + (n + 0) = n + n) (Nat.add_assoc n n (n + n)).symm]
    have hpull :
        P.comp
          (homCast rfl (Nat.add_assoc n n (n + n)).symm
            (homCast (by omega : n + (n + 0) = n + n) rfl
              (P.tensor (P.id n) (P.tensor (P.id n) (SelfDualPROP.cupN P n)))))
          (P.comp (P.tensor (P.braid n n) (P.id (n + n))) (midSwap P n n n n)) =
        P.comp
          (homCast (by omega : n + (n + 0) = n + n) rfl
            (P.tensor (P.id n) (P.tensor (P.id n) (SelfDualPROP.cupN P n))))
          (homCast (Nat.add_assoc n n (n + n)) rfl
            (P.comp (P.tensor (P.braid n n) (P.id (n + n))) (midSwap P n n n n))) :=
      comp_homCast_mid_right (Nat.add_assoc n n (n + n)).symm _ _
    rw [hpull]
    congr 1
    smc_wire
  rw [hstep, P.assoc, P.assoc]
  have hmid :
      P.comp
        (homCast (by omega : (n + (n + n)) + n = n + (n + (n + n)))
          (by omega : ((n + n) + n) + n = (n + n) + (n + n))
          (P.tensor (P.braid n (n + n)) (P.id n)))
        (homCast rfl (Nat.add_zero 0)
          (P.tensor (SelfDualPROP.capN P n) (SelfDualPROP.capN P n))) =
      P.comp
        (P.tensor (P.id n)
          (homCast (Nat.add_assoc n n n) (Nat.zero_add n)
            (P.tensor (SelfDualPROP.capN P n) (P.id n))))
        (SelfDualPROP.capN P n) := by
    have hcap_split : homCast rfl (Nat.add_zero 0)
        (P.tensor (SelfDualPROP.capN P n) (SelfDualPROP.capN P n)) =
        P.comp
          (homCast rfl (Nat.zero_add (n + n))
            (P.tensor (SelfDualPROP.capN P n) (P.id (n + n))))
          (SelfDualPROP.capN P n) := by
      have h := P.tensor_comp (SelfDualPROP.capN P n) (P.id 0)
        (P.id (n + n)) (SelfDualPROP.capN P n)
      rw [P.comp_id, P.id_comp] at h
      have htl := P.tensor_zero_left (SelfDualPROP.capN P n)
      rw [homCast_eq_iff] at htl
      rw [← h, ← homCast_comp (hm := rfl) (hn := Nat.zero_add (n + n)) (hk := Nat.add_zero 0),
        htl, homCast_trans, homCast_rfl]
    rw [hcap_split, ← P.assoc]
    congr 1
    have hsplit : P.tensor (SelfDualPROP.capN P n) (P.id (n + n)) =
        homCast (Nat.add_assoc (n + n) n n) (Nat.add_assoc 0 n n)
          (P.tensor (P.tensor (SelfDualPROP.capN P n) (P.id n)) (P.id n)) := by
      rw [← P.tensor_id n n, P.tensor_assoc]
    rw [hsplit, homCast_trans,
      homCast_comp (hn := (by omega : ((n + n) + n) + n = (n + n) + (n + n))),
      P.tensor_comp, P.id_comp]
    have hnat : P.comp (P.braid n (n + n)) (P.tensor (SelfDualPROP.capN P n) (P.id n)) =
        P.comp (P.tensor (P.id n) (SelfDualPROP.capN P n)) (P.braid n 0) :=
      (P.braid_natural (P.id n) (SelfDualPROP.capN P n)).symm
    have hb0 : P.braid n 0 = homCast (Nat.add_zero n).symm (Nat.zero_add n).symm (P.id n) := by
      smc_wire
    rw [hnat, hb0]
    have hcomp_id : P.comp (P.tensor (P.id n) (SelfDualPROP.capN P n))
        (homCast (Nat.add_zero n).symm (Nat.zero_add n).symm (P.id n)) =
        homCast rfl (by omega : n + 0 = 0 + n)
          (P.tensor (P.id n) (SelfDualPROP.capN P n)) := by
      have hc := homCast_comp (P := P) (hm := rfl) (hn := (Nat.add_zero n).symm)
        (hk := (Nat.zero_add n).symm)
        (homCast rfl (Nat.add_zero n) (P.tensor (P.id n) (SelfDualPROP.capN P n))) (P.id n)
      rw [homCast_trans, homCast_rfl, P.comp_id] at hc
      exact hc
    rw [hcomp_id, PermPROP.homCast_tensor_left, homCast_trans]
    rw [PermPROP.homCast_tensor_right, ← P.tensor_assoc, homCast_trans]
  rw [hmid, ← P.assoc (homCast (by omega : n + (n + 0) = n + n) rfl _)]
  have hsnake :
      P.comp
        (homCast (by omega : n + (n + 0) = n + n) rfl
          (P.tensor (P.id n) (P.tensor (P.id n) (SelfDualPROP.cupN P n))))
        (P.tensor (P.id n)
          (homCast (Nat.add_assoc n n n) (Nat.zero_add n)
            (P.tensor (SelfDualPROP.capN P n) (P.id n)))) =
      P.id (n + n) := by
    rw [comp_homCast_left, P.tensor_comp, P.id_comp]
    have hsn := SelfDualPROP.cupN_capN P n
    have hsn' : P.comp (P.tensor (P.id n) (SelfDualPROP.cupN P n))
        (homCast (Nat.add_assoc n n n) (Nat.zero_add n)
          (P.tensor (SelfDualPROP.capN P n) (P.id n))) =
        homCast (Nat.add_zero n).symm rfl (P.id n) := by
      rw [homCast_split (Nat.add_assoc n n n) (Nat.zero_add n), comp_homCast_right, hsn,
        homCast_trans]
    rw [hsn', PermPROP.homCast_tensor_right, homCast_trans, P.tensor_id, homCast_id]
  rw [hsnake, P.id_comp, capN_symm]

theorem transpose_capN (n : ℕ) :
    transpose (SelfDualPROP.capN P n) = SelfDualPROP.cupN P n := by
  rw [← transpose_cupN, transpose_transpose]

end Transpose

section ConjugateBasic

variable {P : DaggerPROP.{u}} [SelfDualPROP P.toPROP]

/-- Complex conjugate `conj f := (f†)ᵀ : P.Hom m n` in any `SelfDualDaggerPROP P`. -/
def conj {m n : ℕ} (f : P.Hom m n) : P.Hom m n :=
  transpose (P.dagger f)

@[simp]
theorem conj_id (n : ℕ) : conj (P.id n) = P.id n := by
  unfold conj; rw [P.dagger_id, transpose_id]

@[simp]
theorem conj_comp {m n k : ℕ} (f : P.Hom m n) (g : P.Hom n k) :
    conj (P.comp f g) = P.comp (conj f) (conj g) := by
  unfold conj; rw [P.dagger_comp, transpose_comp]

@[simp]
theorem conj_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
    conj (P.tensor f g) = P.tensor (conj f) (conj g) := by
  unfold conj; rw [P.dagger_tensor, transpose_tensor]

@[simp]
theorem conj_braid (m n : ℕ) : conj (P.braid m n) = P.braid m n := by
  unfold conj; rw [P.dagger_braid, transpose_braid]

theorem conj_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    conj (homCast hm hn f) = homCast hm hn (conj f) := by
  subst hm; subst hn; rfl

@[simp]
theorem conj_midSwap (a b c d : ℕ) :
    conj (midSwap P.toPROP a b c d) = midSwap P.toPROP a b c d := by
  unfold midSwap
  rw [conj_homCast, conj_tensor, conj_tensor, conj_id, conj_braid, conj_id]

@[simp]
theorem transpose_conj {m n : ℕ} (f : P.Hom m n) : transpose (conj f) = P.dagger f := by
  unfold conj; rw [transpose_transpose]

end ConjugateBasic

section ConjugateDagger

variable {P : DaggerPROP.{u}} [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]

theorem dagger_transpose {m n : ℕ} (f : P.Hom m n) :
    P.dagger (transpose f) = transpose (P.dagger f) := by
  rw [transpose_eq_selfDual, transpose_eq_selfDual]
  exact SelfDualDaggerCompactCategory.dagger_transpose (C := P.toPROP.Obj) (f := f)

@[simp]
theorem conj_dagger {m n : ℕ} (f : P.Hom m n) :
    conj (P.dagger f) = P.dagger (conj f) := by
  unfold conj; rw [dagger_transpose]

@[simp]
theorem conj_conj {m n : ℕ} (f : P.Hom m n) : conj (conj f) = f := by
  unfold conj; rw [← dagger_transpose, transpose_transpose, P.dagger_dagger]

@[simp]
theorem conj_cupN (n : ℕ) :
    conj (SelfDualPROP.cupN P.toPROP n) = SelfDualPROP.cupN P.toPROP n := by
  unfold conj; rw [SelfDualDaggerPROP.dagger_cupN, transpose_capN]

@[simp]
theorem conj_capN (n : ℕ) :
    conj (SelfDualPROP.capN P.toPROP n) = SelfDualPROP.capN P.toPROP n := by
  unfold conj; rw [dagger_capN, transpose_cupN]

@[simp]
theorem conj_cup : conj (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := P.toPROP) := by
  rw [← cupN_one, conj_cupN]

@[simp]
theorem conj_cap : conj (SelfDualPROP.cap (P := P.toPROP)) = SelfDualPROP.cap (P := P.toPROP) := by
  rw [← capN_one, conj_capN]

/-- Complex conjugation packaged as an involutive `DaggerPROPFunctor P P`. -/
def conjFunctor (P : DaggerPROP.{u}) [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P] :
    DaggerPROPFunctor P P where
  map f := conj f
  map_id n := conj_id n
  map_comp f g := conj_comp f g
  map_tensor f g := conj_tensor f g
  map_braid m n := conj_braid m n
  map_dagger f := conj_dagger f

end ConjugateDagger

/-! ### Doubled-Wire CPM Morphisms and `CPMProp P` -/

section CPMBasic

variable {P : DaggerPROP.{u}} [SelfDualPROP P.toPROP]

/-- Trace out `k` doubled ancilla wires from `(n + k) + (n + k)` to `n + n` via `midSwap` and
`capN k`. -/
def traceAncilla (P : PROP.{u}) [SelfDualPROP P] (n k : ℕ) :
    P.Hom ((n + k) + (n + k)) (n + n) :=
  P.comp (midSwap P n k n k)
    (homCast rfl (Nat.add_zero (n + n)) (P.tensor (P.id (n + n)) (SelfDualPROP.capN P k)))

/-- Selinger's CPM doubling construction on `g : P.Hom m (n + k)`:
`(g ⊗ conj g) ≫ midSwap n k n k ≫ (id (n + n) ⊗ capN k)`. -/
def cpmOf {m n k : ℕ} (g : P.Hom m (n + k)) : P.Hom (m + m) (n + n) :=
  P.comp (P.tensor g (conj g)) (traceAncilla P.toPROP n k)

/-- A doubled-wire morphism `f : P.Hom (m + m) (n + n)` is completely positive (`IsCPM`) if it
arises from some Kraus/Stinespring dilation `g : P.Hom m (n + k)` via `cpmOf g`. -/
def IsCPM {m n : ℕ} (f : P.Hom (m + m) (n + n)) : Prop :=
  ∃ (k : ℕ) (g : P.Hom m (n + k)), f = cpmOf g

/-- Doubled-wire tensor product in `CPMProp P`, conjugated by `midSwap`. -/
def cpmTensor {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : P.Hom (m₁ + m₁) (n₁ + n₁)) (f₂ : P.Hom (m₂ + m₂) (n₂ + n₂)) :
    P.Hom ((m₁ + m₂) + (m₁ + m₂)) ((n₁ + n₂) + (n₁ + n₂)) :=
  P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
    (P.comp (P.tensor f₁ f₂) (midSwap P.toPROP n₁ n₁ n₂ n₂))

theorem traceAncilla_zero (n : ℕ) :
    traceAncilla P.toPROP n 0 =
      homCast (by omega : (n + n) = (n + 0) + (n + 0)) rfl (P.id (n + n)) := by
  unfold traceAncilla
  rw [capN_zero]
  smc_wire

theorem cpmOf_zero {m n : ℕ} (g : P.Hom m n) :
    cpmOf (homCast rfl (Nat.add_zero n).symm g) = P.tensor g (conj g) := by
  unfold cpmOf
  rw [conj_homCast, traceAncilla_zero, homCast_tensor]
  rw [homCast_comp (hm := rfl) (hn := (by omega : n + n = (n + 0) + (n + 0))) (hk := rfl),
    P.comp_id, homCast_rfl]

theorem isCPM_pure {m n : ℕ} (g : P.Hom m n) : IsCPM (P.tensor g (conj g)) :=
  ⟨0, homCast rfl (Nat.add_zero n).symm g, (cpmOf_zero g).symm⟩

theorem isCPM_id (n : ℕ) : IsCPM (P := P) (P.id (n + n)) := by
  rw [← P.tensor_id n n]
  have h := isCPM_pure (P.id n)
  rwa [conj_id] at h

theorem isCPM_braid (m n : ℕ) : IsCPM (P := P) (P.tensor (P.braid m n) (P.braid m n)) := by
  have h := isCPM_pure (P.braid m n)
  rwa [conj_braid] at h

theorem isCPM_comp {m n r : ℕ} {f : P.Hom (m + m) (n + n)} {h : P.Hom (n + n) (r + r)}
    (hf : IsCPM f) (hh : IsCPM h) : IsCPM (P.comp f h) := by
  rcases hf with ⟨k₁, g₁, rfl⟩
  rcases hh with ⟨k₂, g₂, rfl⟩
  refine ⟨k₂ + k₁, homCast rfl (Nat.add_assoc r k₂ k₁) (P.comp g₁ (P.tensor g₂ (P.id k₁))), ?_⟩
  unfold cpmOf traceAncilla
  rw [conj_homCast, conj_comp, conj_tensor, conj_id, homCast_tensor, ← P.tensor_comp]
  have hpull_g2 :
      P.comp
        (homCast rfl (Nat.add_zero (n + n))
          (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k₁)))
        (P.tensor g₂ (conj g₂)) =
      P.comp
        (P.tensor (P.tensor g₂ (conj g₂)) (P.id (k₁ + k₁)))
        (homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
          (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁))) := by
    have hL : P.comp
        (homCast rfl (Nat.add_zero (n + n))
          (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k₁)))
        (P.tensor g₂ (conj g₂)) =
        homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
          (P.tensor (P.tensor g₂ (conj g₂)) (SelfDualPROP.capN P.toPROP k₁)) := by
      have htr := P.tensor_zero_right (P.tensor g₂ (conj g₂))
      rw [homCast_eq_iff] at htr
      have hc := homCast_comp (P := P.toPROP) (hm := rfl) (hn := Nat.add_zero (n + n))
        (hk := Nat.add_zero ((r + k₂) + (r + k₂)))
        (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k₁))
        (P.tensor (P.tensor g₂ (conj g₂)) (P.id 0))
      rw [P.tensor_comp, P.id_comp, P.comp_id, htr, homCast_trans, homCast_rfl] at hc
      exact hc
    have hR : P.comp
        (P.tensor (P.tensor g₂ (conj g₂)) (P.id (k₁ + k₁)))
        (homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
          (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁))) =
        homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
          (P.tensor (P.tensor g₂ (conj g₂)) (SelfDualPROP.capN P.toPROP k₁)) := by
      rw [comp_homCast_right, P.tensor_comp, P.comp_id, P.id_comp]
    exact hL.trans hR.symm
  have hmid_nat :
      P.comp (midSwap P.toPROP n k₁ n k₁)
        (P.tensor (P.tensor g₂ (conj g₂)) (P.id (k₁ + k₁))) =
      P.comp (P.tensor (P.tensor g₂ (P.id k₁)) (P.tensor (conj g₂) (P.id k₁)))
        (midSwap P.toPROP (r + k₂) k₁ (r + k₂) k₁) := by
    rw [← P.tensor_id k₁ k₁]
    exact (midSwap_natural P.toPROP g₂ (P.id k₁) (conj g₂) (P.id k₁)).symm
  calc
    P.comp
        (P.comp (P.tensor g₁ (conj g₁))
          (P.comp (midSwap P.toPROP n k₁ n k₁)
            (homCast rfl (Nat.add_zero (n + n))
              (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k₁)))))
        (P.comp (P.tensor g₂ (conj g₂))
          (P.comp (midSwap P.toPROP r k₂ r k₂)
            (homCast rfl (Nat.add_zero (r + r))
              (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))))
      = P.comp (P.tensor g₁ (conj g₁))
          (P.comp (midSwap P.toPROP n k₁ n k₁)
            (P.comp
              (P.comp
                (homCast rfl (Nat.add_zero (n + n))
                  (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k₁)))
                (P.tensor g₂ (conj g₂)))
              (P.comp (midSwap P.toPROP r k₂ r k₂)
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))))) := by
        simp only [P.assoc]
    _ = P.comp (P.tensor g₁ (conj g₁))
          (P.comp (P.tensor (P.tensor g₂ (P.id k₁)) (P.tensor (conj g₂) (P.id k₁)))
            (P.comp (midSwap P.toPROP (r + k₂) k₁ (r + k₂) k₁)
              (P.comp
                (homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
                  (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁)))
                (P.comp (midSwap P.toPROP r k₂ r k₂)
                  (homCast rfl (Nat.add_zero (r + r))
                    (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂))))))) := by
        rw [hpull_g2, P.assoc (P.tensor (P.tensor g₂ (conj g₂)) (P.id (k₁ + k₁))),
          ← P.assoc (midSwap P.toPROP n k₁ n k₁), hmid_nat]
        simp only [P.assoc]
    _ = P.comp
          (P.comp (P.tensor g₁ (conj g₁))
            (P.tensor (P.tensor g₂ (P.id k₁)) (P.tensor (conj g₂) (P.id k₁))))
          (P.comp
            (homCast rfl (by omega : ((r + k₂) + k₁) + ((r + k₂) + k₁) =
                (r + (k₂ + k₁)) + (r + (k₂ + k₁)))
              (P.id (((r + k₂) + k₁) + ((r + k₂) + k₁))))
            (P.comp (midSwap P.toPROP r (k₂ + k₁) r (k₂ + k₁))
              (homCast rfl (Nat.add_zero (r + r))
                (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP (k₂ + k₁)))))) := by
        rw [P.assoc]
        congr 1
        congr 1
        rw [capN_add P.toPROP k₂ k₁]
        have hcap_split :
            homCast rfl (Nat.add_zero (r + r))
              (P.tensor (P.id (r + r))
                (P.comp (midSwap P.toPROP k₂ k₁ k₂ k₁)
                  (homCast rfl (Nat.add_zero 0)
                    (P.tensor (SelfDualPROP.capN P.toPROP k₂)
                      (SelfDualPROP.capN P.toPROP k₁))))) =
            P.comp
              (P.tensor (P.id (r + r)) (midSwap P.toPROP k₂ k₁ k₂ k₁))
              (homCast rfl (Nat.add_zero (r + r))
                (P.tensor (P.id (r + r))
                  (homCast rfl (Nat.add_zero 0)
                    (P.tensor (SelfDualPROP.capN P.toPROP k₂)
                      (SelfDualPROP.capN P.toPROP k₁))))) := by
          conv_rhs => rw [comp_homCast_right, P.tensor_comp, P.id_comp]
        rw [hcap_split]
        have hLcap :
            P.comp
              (homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
                (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁)))
              (P.comp (midSwap P.toPROP r k₂ r k₂)
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))) =
            P.comp
              (homCast rfl (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁))
                (P.tensor (midSwap P.toPROP r k₂ r k₂) (P.id (k₁ + k₁))))
              (homCast rfl (Nat.add_zero (r + r))
                (P.tensor (P.id (r + r))
                  (homCast rfl (Nat.add_zero 0)
                    (P.tensor (SelfDualPROP.capN P.toPROP k₂)
                      (SelfDualPROP.capN P.toPROP k₁))))) := by
          have h1 : P.comp
              (homCast rfl (Nat.add_zero ((r + k₂) + (r + k₂)))
                (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁)))
              (P.comp (midSwap P.toPROP r k₂ r k₂)
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))) =
              homCast rfl (Nat.add_zero (r + r))
                (P.tensor
                  (P.comp (midSwap P.toPROP r k₂ r k₂)
                    (homCast rfl (Nat.add_zero (r + r))
                      (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂))))
                  (SelfDualPROP.capN P.toPROP k₁)) := by
            have htr := P.tensor_zero_right
              (P.comp (midSwap P.toPROP r k₂ r k₂)
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂))))
            rw [homCast_eq_iff] at htr
            have hc := homCast_comp (P := P.toPROP) (hm := rfl)
              (hn := Nat.add_zero ((r + k₂) + (r + k₂))) (hk := Nat.add_zero (r + r))
              (P.tensor (P.id ((r + k₂) + (r + k₂))) (SelfDualPROP.capN P.toPROP k₁))
              (P.tensor
                (P.comp (midSwap P.toPROP r k₂ r k₂)
                  (homCast rfl (Nat.add_zero (r + r))
                    (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂))))
                (P.id 0))
            rw [P.tensor_comp, P.id_comp, P.comp_id, htr, homCast_trans, homCast_rfl] at hc
            exact hc
          rw [h1]
          have h2 : P.tensor
              (P.comp (midSwap P.toPROP r k₂ r k₂)
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂))))
              (SelfDualPROP.capN P.toPROP k₁) =
              P.comp
                (P.tensor (midSwap P.toPROP r k₂ r k₂) (P.id (k₁ + k₁)))
                (P.tensor
                  (homCast rfl (Nat.add_zero (r + r))
                    (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))
                  (SelfDualPROP.capN P.toPROP k₁)) := by
            rw [P.tensor_comp, P.id_comp]
          rw [h2, ← comp_homCast_right]
          have h3 : homCast rfl (Nat.add_zero (r + r))
              (P.tensor
                (homCast rfl (Nat.add_zero (r + r))
                  (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP k₂)))
                (SelfDualPROP.capN P.toPROP k₁)) =
              homCast (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁)).symm (Nat.add_zero (r + r))
                (P.tensor (P.id (r + r))
                  (homCast rfl (Nat.add_zero 0)
                    (P.tensor (SelfDualPROP.capN P.toPROP k₂)
                      (SelfDualPROP.capN P.toPROP k₁)))) := by
            rw [PermPROP.homCast_tensor_left, PermPROP.homCast_tensor_right, homCast_trans,
              homCast_trans, ← P.tensor_assoc, homCast_trans]
          rw [h3, homCast_split (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁)).symm
            (Nat.add_zero (r + r))]
          have h4 := comp_homCast_mid (P := P.toPROP) (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁))
            (P.tensor (midSwap P.toPROP r k₂ r k₂) (P.id (k₁ + k₁)))
            (homCast (Nat.add_assoc (r + r) (k₂ + k₂) (k₁ + k₁)).symm rfl
              (homCast rfl (Nat.add_zero (r + r))
                (P.tensor (P.id (r + r))
                  (homCast rfl (Nat.add_zero 0)
                    (P.tensor (SelfDualPROP.capN P.toPROP k₂)
                      (SelfDualPROP.capN P.toPROP k₁))))))
          rw [homCast_trans, homCast_rfl] at h4
          exact h4.symm
        rw [hLcap, ← P.assoc, ← P.assoc, ← P.assoc]
        congr 1
        exact wire_isCPM_comp P.toPROP r k₂ k₁
    _ = P.comp
          (homCast rfl (by omega : ((r + k₂) + k₁) + ((r + k₂) + k₁) =
              (r + (k₂ + k₁)) + (r + (k₂ + k₁)))
            (P.comp (P.tensor g₁ (conj g₁))
              (P.tensor (P.tensor g₂ (P.id k₁)) (P.tensor (conj g₂) (P.id k₁)))))
          (P.comp (midSwap P.toPROP r (k₂ + k₁) r (k₂ + k₁))
            (homCast rfl (Nat.add_zero (r + r))
              (P.tensor (P.id (r + r)) (SelfDualPROP.capN P.toPROP (k₂ + k₁))))) := by
        rw [← P.assoc]
        congr 1
        rw [comp_homCast_right, P.comp_id]

theorem isCPM_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {f₁ : P.Hom (m₁ + m₁) (n₁ + n₁)} {f₂ : P.Hom (m₂ + m₂) (n₂ + n₂)}
    (hf₁ : IsCPM f₁) (hf₂ : IsCPM f₂) :
    IsCPM (cpmTensor f₁ f₂) := by
  rcases hf₁ with ⟨k₁, g₁, rfl⟩
  rcases hf₂ with ⟨k₂, g₂, rfl⟩
  refine ⟨k₁ + k₂, P.comp (P.tensor g₁ g₂) (midSwap P.toPROP n₁ k₁ n₂ k₂), ?_⟩
  unfold cpmTensor cpmOf traceAncilla
  rw [conj_comp, conj_tensor, conj_midSwap]
  conv_rhs => rw [← P.tensor_comp]
  have hL : P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
      (P.tensor
        (P.comp (P.tensor g₁ (conj g₁))
          (P.comp (midSwap P.toPROP n₁ k₁ n₁ k₁)
            (homCast rfl (Nat.add_zero (n₁ + n₁))
              (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁)))))
        (P.comp (P.tensor g₂ (conj g₂))
          (P.comp (midSwap P.toPROP n₂ k₂ n₂ k₂)
            (homCast rfl (Nat.add_zero (n₂ + n₂))
              (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂)))))) =
      P.comp (P.tensor (P.tensor g₁ g₂) (P.tensor (conj g₁) (conj g₂)))
        (P.comp (midSwap P.toPROP (n₁ + k₁) (n₂ + k₂) (n₁ + k₁) (n₂ + k₂))
          (P.comp
            (P.tensor (midSwap P.toPROP n₁ k₁ n₁ k₁) (midSwap P.toPROP n₂ k₂ n₂ k₂))
            (P.tensor
              (homCast rfl (Nat.add_zero (n₁ + n₁))
                (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁)))
              (homCast rfl (Nat.add_zero (n₂ + n₂))
                (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂)))))) := by
    rw [← P.tensor_comp, ← P.tensor_comp, ← P.assoc, ← P.assoc,
      ← midSwap_natural P.toPROP g₁ g₂ (conj g₁) (conj g₂)]
    simp only [P.assoc]
  rw [← P.assoc (midSwap P.toPROP m₁ m₂ m₁ m₂), hL]
  simp only [P.assoc]
  congr 1
  rw [capN_add P.toPROP k₁ k₂]
  have hRcap :
      homCast rfl (Nat.add_zero ((n₁ + n₂) + (n₁ + n₂)))
        (P.tensor (P.id ((n₁ + n₂) + (n₁ + n₂)))
          (P.comp (midSwap P.toPROP k₁ k₂ k₁ k₂)
            (homCast rfl (Nat.add_zero 0)
              (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))))) =
      P.comp
        (P.tensor (P.id ((n₁ + n₂) + (n₁ + n₂))) (midSwap P.toPROP k₁ k₂ k₁ k₂))
        (homCast rfl (Nat.add_zero ((n₁ + n₂) + (n₁ + n₂)))
          (P.tensor (P.id ((n₁ + n₂) + (n₁ + n₂)))
            (homCast rfl (Nat.add_zero 0)
              (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))))) := by
    conv_rhs => rw [comp_homCast_right, P.tensor_comp, P.id_comp]
  rw [hRcap]
  have hLcap :
      P.comp
        (P.tensor
          (homCast rfl (Nat.add_zero (n₁ + n₁))
            (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁)))
          (homCast rfl (Nat.add_zero (n₂ + n₂))
            (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂))))
        (midSwap P.toPROP n₁ n₁ n₂ n₂) =
      P.comp
        (P.comp (midSwap P.toPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (P.tensor (midSwap P.toPROP n₁ n₁ n₂ n₂) (P.id ((k₁ + k₁) + (k₂ + k₂)))))
        (homCast rfl (Nat.add_zero ((n₁ + n₂) + (n₁ + n₂)))
          (P.tensor (P.id ((n₁ + n₂) + (n₁ + n₂)))
            (homCast rfl (Nat.add_zero 0)
              (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))))) := by
    rw [homCast_tensor]
    have hnat : P.comp
        (P.tensor
          (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁))
          (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂)))
        (midSwap P.toPROP (n₁ + n₁) 0 (n₂ + n₂) 0) =
        P.comp (midSwap P.toPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (P.tensor
            (P.tensor (P.id (n₁ + n₁)) (P.id (n₂ + n₂)))
            (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))) :=
      midSwap_natural P.toPROP (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁)
        (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂)
    have hswap0 : midSwap P.toPROP (n₁ + n₁) 0 (n₂ + n₂) 0 =
        homCast (by omega : (n₁ + n₁) + (n₂ + n₂) = ((n₁ + n₁) + 0) + ((n₂ + n₂) + 0))
          (by omega : (n₁ + n₁) + (n₂ + n₂) = ((n₁ + n₁) + (n₂ + n₂)) + (0 + 0))
          (P.id ((n₁ + n₁) + (n₂ + n₂))) := by
      smc_wire
    have h1 : homCast rfl (congrArg₂ (· + ·) (Nat.add_zero (n₁ + n₁)) (Nat.add_zero (n₂ + n₂)))
        (P.tensor
          (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁))
          (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂))) =
        P.comp (midSwap P.toPROP (n₁ + n₁) (k₁ + k₁) (n₂ + n₂) (k₂ + k₂))
          (homCast rfl (Nat.add_zero ((n₁ + n₁) + (n₂ + n₂)))
            (P.tensor (P.id ((n₁ + n₁) + (n₂ + n₂)))
              (homCast rfl (Nat.add_zero 0)
                (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))))) := by
      have h' := congrArg (homCast rfl (by omega : ((n₁ + n₁) + (n₂ + n₂)) + (0 + 0) =
          (n₁ + n₁) + (n₂ + n₂))) hnat
      rw [hswap0, ← comp_homCast_right] at h'
      have hL' : P.comp
            (P.tensor
              (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁))
              (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂)))
            (homCast rfl (by omega : ((n₁ + n₁) + (n₂ + n₂)) + (0 + 0) = (n₁ + n₁) + (n₂ + n₂))
              (homCast (by omega : (n₁ + n₁) + (n₂ + n₂) = ((n₁ + n₁) + 0) + ((n₂ + n₂) + 0))
                (by omega : (n₁ + n₁) + (n₂ + n₂) = ((n₁ + n₁) + (n₂ + n₂)) + (0 + 0))
                (P.id ((n₁ + n₁) + (n₂ + n₂))))) =
          homCast rfl (congrArg₂ (· + ·) (Nat.add_zero (n₁ + n₁)) (Nat.add_zero (n₂ + n₂)))
            (P.tensor
              (P.tensor (P.id (n₁ + n₁)) (SelfDualPROP.capN P.toPROP k₁))
              (P.tensor (P.id (n₂ + n₂)) (SelfDualPROP.capN P.toPROP k₂))) := by
        rw [homCast_trans, homCast_rfl, homCast_rfl]
        exact P.comp_id _
      rw [hL'] at h'
      rw [h', ← comp_homCast_right, PermPROP.homCast_tensor_right, homCast_trans, P.tensor_id]
    rw [h1, P.assoc, P.assoc]
    congr 1
    have htr := P.tensor_zero_right (midSwap P.toPROP n₁ n₁ n₂ n₂)
    rw [homCast_eq_iff] at htr
    have hL2 : P.comp
        (homCast rfl (Nat.add_zero ((n₁ + n₁) + (n₂ + n₂)))
          (P.tensor (P.id ((n₁ + n₁) + (n₂ + n₂)))
            (homCast rfl (Nat.add_zero 0)
              (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂)))))
        (midSwap P.toPROP n₁ n₁ n₂ n₂) =
        homCast rfl (Nat.add_zero ((n₁ + n₂) + (n₁ + n₂)))
          (P.tensor (midSwap P.toPROP n₁ n₁ n₂ n₂)
            (homCast rfl (Nat.add_zero 0)
              (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂)))) := by
      have hc := homCast_comp (P := P.toPROP) (hm := rfl)
        (hn := Nat.add_zero ((n₁ + n₁) + (n₂ + n₂)))
        (hk := Nat.add_zero ((n₁ + n₂) + (n₁ + n₂)))
        (P.tensor (P.id ((n₁ + n₁) + (n₂ + n₂)))
          (homCast rfl (Nat.add_zero 0)
            (P.tensor (SelfDualPROP.capN P.toPROP k₁) (SelfDualPROP.capN P.toPROP k₂))))
        (P.tensor (midSwap P.toPROP n₁ n₁ n₂ n₂) (P.id 0))
      rw [P.tensor_comp, P.id_comp, P.comp_id, htr, homCast_trans, homCast_rfl] at hc
      exact hc
    rw [hL2, comp_homCast_right, P.tensor_comp, P.comp_id, P.id_comp]
  rw [hLcap]
  conv_lhs => rw [← P.assoc, ← P.assoc]
  conv_rhs => rw [← P.assoc, ← P.assoc]
  congr 1
  exact wire_isCPM_tensor P.toPROP n₁ k₁ n₂ k₂

/-- Witness morphism `n ⟶ m + k` for the dagger of `cpmOf g` (`g : m ⟶ n + k`), obtained by
bending the `k` ancilla wires of `P.dagger g` from input to output via `cupN k`. -/
def cpmDaggerWitness {m n k : ℕ} (g : P.Hom m (n + k)) : P.Hom n (m + k) :=
  P.comp
    (homCast (Nat.add_zero n) (Nat.add_assoc n k k).symm
      (P.tensor (P.id n) (SelfDualPROP.cupN P.toPROP k)))
    (P.tensor (P.dagger g) (P.id k))

theorem homCast_cpm_val
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : { f : P.Hom (m₁ + m₁) (n₁ + n₁) // IsCPM f }) :
    (homCast (Hom := fun a b => { f : P.Hom (a + a) (b + b) // IsCPM f }) hm hn f).val =
      homCast (congrArg₂ (· + ·) hm hm) (congrArg₂ (· + ·) hn hn) f.val := by
  subst hm; subst hn; rfl

end CPMBasic

section CPMTensorLaws

variable {P : DaggerPROP.{u}}

theorem cpmTensor_id (m n : ℕ) :
    cpmTensor (P := P) (P.id (m + m)) (P.id (n + n)) = P.id ((m + n) + (m + n)) := by
  unfold cpmTensor
  rw [P.tensor_id, P.id_comp, midSwap_invol]

theorem cpmTensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (f₁ : P.Hom (m₁ + m₁) (n₁ + n₁)) (f₂ : P.Hom (m₂ + m₂) (n₂ + n₂))
    (f₃ : P.Hom (m₃ + m₃) (n₃ + n₃)) :
    homCast (congrArg₂ (· + ·) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc m₁ m₂ m₃))
      (congrArg₂ (· + ·) (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc n₁ n₂ n₃))
      (cpmTensor (cpmTensor f₁ f₂) f₃) =
      cpmTensor f₁ (cpmTensor f₂ f₃) := by
  have hL : cpmTensor (cpmTensor f₁ f₂) f₃ =
      P.comp
        (P.comp (midSwap P.toPROP (m₁ + m₂) m₃ (m₁ + m₂) m₃)
          (P.tensor (midSwap P.toPROP m₁ m₂ m₁ m₂) (P.id (m₃ + m₃))))
        (P.comp
          (P.tensor (P.tensor f₁ f₂) f₃)
          (P.comp
            (P.tensor (midSwap P.toPROP n₁ n₁ n₂ n₂) (P.id (n₃ + n₃)))
            (midSwap P.toPROP (n₁ + n₂) (n₁ + n₂) n₃ n₃))) := by
    unfold cpmTensor
    have ht : P.tensor
        (P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
          (P.comp (P.tensor f₁ f₂) (midSwap P.toPROP n₁ n₁ n₂ n₂))) f₃ =
        P.comp (P.tensor (midSwap P.toPROP m₁ m₂ m₁ m₂) (P.id (m₃ + m₃)))
          (P.comp (P.tensor (P.tensor f₁ f₂) f₃)
            (P.tensor (midSwap P.toPROP n₁ n₁ n₂ n₂) (P.id (n₃ + n₃)))) := by
      rw [P.tensor_comp, P.tensor_comp, P.id_comp, P.comp_id]
    rw [ht]
    simp only [P.assoc]
  have hR : cpmTensor f₁ (cpmTensor f₂ f₃) =
      P.comp
        (P.comp (midSwap P.toPROP m₁ (m₂ + m₃) m₁ (m₂ + m₃))
          (P.tensor (P.id (m₁ + m₁)) (midSwap P.toPROP m₂ m₃ m₂ m₃)))
        (P.comp
          (P.tensor f₁ (P.tensor f₂ f₃))
          (P.comp
            (P.tensor (P.id (n₁ + n₁)) (midSwap P.toPROP n₂ n₂ n₃ n₃))
            (midSwap P.toPROP n₁ n₁ (n₂ + n₃) (n₂ + n₃)))) := by
    unfold cpmTensor
    have ht : P.tensor f₁
        (P.comp (midSwap P.toPROP m₂ m₃ m₂ m₃)
          (P.comp (P.tensor f₂ f₃) (midSwap P.toPROP n₂ n₂ n₃ n₃))) =
        P.comp (P.tensor (P.id (m₁ + m₁)) (midSwap P.toPROP m₂ m₃ m₂ m₃))
          (P.comp (P.tensor f₁ (P.tensor f₂ f₃))
            (P.tensor (P.id (n₁ + n₁)) (midSwap P.toPROP n₂ n₂ n₃ n₃))) := by
      rw [P.tensor_comp, P.tensor_comp, P.id_comp, P.comp_id]
    rw [ht]
    simp only [P.assoc]
  rw [hL, hR, ← P.tensor_assoc f₁ f₂ f₃]
  rw [← homCast_comp (hn := Nat.add_assoc (m₁ + m₁) (m₂ + m₂) (m₃ + m₃)),
    ← homCast_comp (hm := Nat.add_assoc (m₁ + m₁) (m₂ + m₂) (m₃ + m₃))
      (hn := Nat.add_assoc (n₁ + n₁) (n₂ + n₂) (n₃ + n₃))]
  rw [wire_cpmTensor_assoc_left P.toPROP m₁ m₂ m₃, wire_cpmTensor_assoc_right P.toPROP n₁ n₂ n₃]

theorem cpmTensor_zero_left {m n : ℕ} (f : P.Hom (m + m) (n + n)) :
    homCast (congrArg₂ (· + ·) (Nat.zero_add m) (Nat.zero_add m))
      (congrArg₂ (· + ·) (Nat.zero_add n) (Nat.zero_add n))
      (cpmTensor (P.id (0 + 0)) f) = f := by
  unfold cpmTensor
  have hz := P.tensor_zero_left f
  rw [homCast_eq_iff] at hz
  have h0 : P.tensor (P.id (0 + 0)) f =
      homCast (Nat.zero_add (m + m)).symm (Nat.zero_add (n + n)).symm f := hz
  rw [h0]
  have hwL : homCast (congrArg₂ (· + ·) (Nat.zero_add m) (Nat.zero_add m))
      (Nat.zero_add (m + m)) (midSwap P.toPROP 0 m 0 m) = P.id (m + m) := by
    smc_wire
  have hwR : homCast (Nat.zero_add (n + n))
      (congrArg₂ (· + ·) (Nat.zero_add n) (Nat.zero_add n))
      (midSwap P.toPROP 0 0 n n) = P.id (n + n) := by
    smc_wire
  rw [← homCast_comp (hn := Nat.zero_add (m + m)),
    ← homCast_comp (hm := Nat.zero_add (m + m)) (hn := Nat.zero_add (n + n)),
    homCast_trans, homCast_rfl, hwL, hwR, P.id_comp, P.comp_id]

theorem cpmTensor_zero_right {m n : ℕ} (f : P.Hom (m + m) (n + n)) :
    homCast (congrArg₂ (· + ·) (Nat.add_zero m) (Nat.add_zero m))
      (congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n))
      (cpmTensor f (P.id (0 + 0))) = f := by
  rw [homCast_rfl]
  unfold cpmTensor
  have hz := P.tensor_zero_right f
  rw [homCast_eq_iff] at hz
  have h0 : P.tensor f (P.id (0 + 0)) =
      homCast (Nat.add_zero (m + m)).symm (Nat.add_zero (n + n)).symm f := hz
  rw [h0]
  have hwL : midSwap P.toPROP m 0 m 0 =
      homCast rfl (Nat.add_zero (m + m)).symm (P.id (m + m)) := by
    smc_wire
  have hwR : midSwap P.toPROP n n 0 0 =
      homCast (Nat.add_zero (n + n)).symm rfl (P.id (n + n)) := by
    smc_wire
  rw [hwL, hwR, homCast_split (Nat.add_zero (m + m)).symm (Nat.add_zero (n + n)).symm,
    comp_homCast_mid (Nat.add_zero (n + n)).symm, P.comp_id,
    comp_homCast_mid (Nat.add_zero (m + m)).symm]
  exact P.id_comp f

theorem cpmTensor_double {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : P.Hom m₁ n₁) (g₁ : P.Hom m₁ n₁) (f₂ : P.Hom m₂ n₂) (g₂ : P.Hom m₂ n₂) :
    cpmTensor (P.tensor f₁ g₁) (P.tensor f₂ g₂) = P.tensor (P.tensor f₁ f₂) (P.tensor g₁ g₂) := by
  unfold cpmTensor
  rw [midSwap_natural P.toPROP f₁ g₁ f₂ g₂, ← P.assoc, midSwap_invol, P.id_comp]

theorem cpmBraid_hexagon (m n k : ℕ) :
    homCast (congrArg₂ (· + ·) (Nat.add_assoc m n k).symm (Nat.add_assoc m n k).symm)
      (congrArg₂ (· + ·) (Nat.add_assoc n k m) (Nat.add_assoc n k m))
      (P.tensor (P.braid m (n + k)) (P.braid m (n + k))) =
    P.comp (cpmTensor (P.tensor (P.braid m n) (P.braid m n)) (P.id (k + k)))
      (homCast (congrArg₂ (· + ·) (Nat.add_assoc n m k).symm (Nat.add_assoc n m k).symm) rfl
        (cpmTensor (P.id (n + n)) (P.tensor (P.braid m k) (P.braid m k)))) := by
  rw [← P.tensor_id k k, ← P.tensor_id n n, cpmTensor_double, cpmTensor_double]
  rw [← homCast_tensor (hm₁ := (Nat.add_assoc m n k).symm) (hn₁ := Nat.add_assoc n k m)
      (hm₂ := (Nat.add_assoc m n k).symm) (hn₂ := Nat.add_assoc n k m),
    ← homCast_tensor (hm₁ := (Nat.add_assoc n m k).symm) (hn₁ := rfl)
      (hm₂ := (Nat.add_assoc n m k).symm) (hn₂ := rfl),
    P.braid_hexagon m n k, P.tensor_comp]

end CPMTensorLaws

section CPMDagger

variable {P : DaggerPROP.{u}} [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]

theorem dagger_cpmOf {m n k : ℕ} (g : P.Hom m (n + k)) :
    P.dagger (cpmOf g) = cpmOf (cpmDaggerWitness g) := by
  unfold cpmOf traceAncilla cpmDaggerWitness
  rw [P.dagger_comp, P.dagger_comp, homCast_dagger, P.dagger_tensor, P.dagger_id, dagger_capN,
    dagger_midSwap, P.dagger_tensor, ← conj_dagger]
  rw [conj_comp, conj_homCast, conj_tensor, conj_id, conj_cupN, conj_tensor, conj_id,
    ← P.tensor_comp, P.assoc]
  have hmid_g :
      P.comp
        (P.tensor (P.tensor (P.dagger g) (P.id k)) (P.tensor (conj (P.dagger g)) (P.id k)))
        (P.comp (midSwap P.toPROP m k m k)
          (homCast rfl (Nat.add_zero (m + m))
            (P.tensor (P.id (m + m)) (SelfDualPROP.capN P.toPROP k)))) =
      P.comp
        (midSwap P.toPROP (n + k) k (n + k) k)
        (P.comp
          (homCast rfl (Nat.add_zero ((n + k) + (n + k)))
            (P.tensor (P.id ((n + k) + (n + k))) (SelfDualPROP.capN P.toPROP k)))
          (P.tensor (P.dagger g) (conj (P.dagger g)))) := by
    rw [← P.assoc, midSwap_natural P.toPROP (P.dagger g) (P.id k) (conj (P.dagger g)) (P.id k),
      P.assoc, P.tensor_id]
    congr 1
    have hL : P.comp
        (P.tensor (P.tensor (P.dagger g) (conj (P.dagger g))) (P.id (k + k)))
        (homCast rfl (Nat.add_zero (m + m))
          (P.tensor (P.id (m + m)) (SelfDualPROP.capN P.toPROP k))) =
        homCast rfl (Nat.add_zero (m + m))
          (P.tensor (P.tensor (P.dagger g) (conj (P.dagger g)))
            (SelfDualPROP.capN P.toPROP k)) := by
      rw [comp_homCast_right, P.tensor_comp, P.comp_id, P.id_comp]
    have hR : P.comp
        (homCast rfl (Nat.add_zero ((n + k) + (n + k)))
          (P.tensor (P.id ((n + k) + (n + k))) (SelfDualPROP.capN P.toPROP k)))
        (P.tensor (P.dagger g) (conj (P.dagger g))) =
        homCast rfl (Nat.add_zero (m + m))
          (P.tensor (P.tensor (P.dagger g) (conj (P.dagger g)))
            (SelfDualPROP.capN P.toPROP k)) := by
      have htr := P.tensor_zero_right (P.tensor (P.dagger g) (conj (P.dagger g)))
      rw [homCast_eq_iff] at htr
      have hc := homCast_comp (P := P.toPROP) (hm := rfl)
        (hn := Nat.add_zero ((n + k) + (n + k))) (hk := Nat.add_zero (m + m))
        (P.tensor (P.id ((n + k) + (n + k))) (SelfDualPROP.capN P.toPROP k))
        (P.tensor (P.tensor (P.dagger g) (conj (P.dagger g))) (P.id 0))
      rw [P.tensor_comp, P.id_comp, P.comp_id, htr, homCast_trans, homCast_rfl] at hc
      exact hc
    exact hL.trans hR.symm
  conv_lhs => rw [← P.assoc]
  conv_rhs => rw [P.assoc, hmid_g, ← P.assoc (midSwap P.toPROP (n + k) k (n + k) k), ← P.assoc]
  congr 1
  rw [homCast_tensor]
  have hpull :
      homCast (congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n))
        (congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm)
        (P.tensor
          (P.tensor (P.id n) (SelfDualPROP.cupN P.toPROP k))
          (P.tensor (P.id n) (SelfDualPROP.cupN P.toPROP k))) =
      P.comp
        (homCast (Nat.add_zero (n + n)) rfl
          (P.tensor (P.id (n + n))
            (homCast (Nat.add_zero 0) rfl
              (P.tensor (SelfDualPROP.cupN P.toPROP k) (SelfDualPROP.cupN P.toPROP k)))))
        (homCast rfl (congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm)
          (midSwap P.toPROP n n (k + k) (k + k))) := by
    have hnat := midSwap_natural P.toPROP (P.id n) (SelfDualPROP.cupN P.toPROP k)
      (P.id n) (SelfDualPROP.cupN P.toPROP k)
    have hinv := congrArg (fun x => P.comp x (midSwap P.toPROP n n (k + k) (k + k))) hnat
    rw [P.assoc, midSwap_invol, P.comp_id, P.tensor_id] at hinv
    have hms0 : midSwap P.toPROP n 0 n 0 =
        homCast (by omega : (n + n) + (0 + 0) = (n + 0) + (n + 0)) rfl
          (P.id ((n + n) + (0 + 0))) := by
      smc_wire
    have hL' : P.comp (midSwap P.toPROP n 0 n 0)
        (P.tensor (P.id (n + n))
          (P.tensor (SelfDualPROP.cupN P.toPROP k) (SelfDualPROP.cupN P.toPROP k))) =
        homCast (by omega : (n + n) + (0 + 0) = (n + 0) + (n + 0)) rfl
          (P.tensor (P.id (n + n))
            (P.tensor (SelfDualPROP.cupN P.toPROP k) (SelfDualPROP.cupN P.toPROP k))) := by
      rw [hms0, comp_homCast_left, P.id_comp]
    rw [hL'] at hinv
    have hc := congrArg
      (homCast (congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n))
        (congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm))
      hinv
    rw [← homCast_comp (hm := congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n)) (hn := rfl)
      (hk := congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm),
      homCast_trans] at hc
    rw [PermPROP.homCast_tensor_right, homCast_trans]
    exact hc
  rw [hpull, P.assoc]
  have hmid_cap :
      P.comp
        (homCast rfl (congrArg₂ (· + ·) (Nat.add_assoc n k k).symm (Nat.add_assoc n k k).symm)
          (midSwap P.toPROP n n (k + k) (k + k)))
        (P.comp (midSwap P.toPROP (n + k) k (n + k) k)
          (homCast rfl (Nat.add_zero ((n + k) + (n + k)))
            (P.tensor (P.id ((n + k) + (n + k))) (SelfDualPROP.capN P.toPROP k)))) =
      P.comp
        (P.tensor (P.id (n + n))
          (P.comp (midSwap P.toPROP k k k k)
            (homCast rfl (Nat.add_zero (k + k))
              (P.tensor (P.id (k + k)) (SelfDualPROP.capN P.toPROP k)))))
        (midSwap P.toPROP n n k k) := by
    have hR : P.comp
        (P.tensor (P.id (n + n))
          (P.comp (midSwap P.toPROP k k k k)
            (homCast rfl (Nat.add_zero (k + k))
              (P.tensor (P.id (k + k)) (SelfDualPROP.capN P.toPROP k)))))
        (midSwap P.toPROP n n k k) =
        P.comp
          (P.comp
            (P.tensor (P.id (n + n)) (midSwap P.toPROP k k k k))
            (homCast (Nat.add_assoc (n + n) (k + k) (k + k)) rfl
              (P.tensor (midSwap P.toPROP n n k k) (P.id (k + k)))))
          (homCast rfl (Nat.add_zero ((n + k) + (n + k)))
            (P.tensor (P.id ((n + k) + (n + k))) (SelfDualPROP.capN P.toPROP k))) := by
      have hsplit : P.tensor (P.id (n + n))
          (P.comp (midSwap P.toPROP k k k k)
            (homCast rfl (Nat.add_zero (k + k))
              (P.tensor (P.id (k + k)) (SelfDualPROP.capN P.toPROP k)))) =
          P.comp (P.tensor (P.id (n + n)) (midSwap P.toPROP k k k k))
            (P.tensor (P.id (n + n))
              (homCast rfl (Nat.add_zero (k + k))
                (P.tensor (P.id (k + k)) (SelfDualPROP.capN P.toPROP k)))) := by
        rw [P.tensor_comp, P.id_comp]
      rw [hsplit, P.assoc, P.assoc]
      congr 1
      have h1 : P.tensor (P.id (n + n))
          (homCast rfl (Nat.add_zero (k + k))
            (P.tensor (P.id (k + k)) (SelfDualPROP.capN P.toPROP k))) =
          homCast (Nat.add_assoc (n + n) (k + k) (k + k)) (Nat.add_zero ((n + n) + (k + k)))
            (P.tensor (P.id ((n + n) + (k + k))) (SelfDualPROP.capN P.toPROP k)) := by
        rw [PermPROP.homCast_tensor_right, ← P.tensor_assoc, homCast_trans, P.tensor_id]
      rw [h1]
      have htr := P.tensor_zero_right (midSwap P.toPROP n n k k)
      rw [homCast_eq_iff] at htr
      have hc := homCast_comp (P := P.toPROP)
        (hm := Nat.add_assoc (n + n) (k + k) (k + k))
        (hn := Nat.add_zero ((n + n) + (k + k)))
        (hk := Nat.add_zero ((n + k) + (n + k)))
        (P.tensor (P.id ((n + n) + (k + k))) (SelfDualPROP.capN P.toPROP k))
        (P.tensor (midSwap P.toPROP n n k k) (P.id 0))
      rw [P.tensor_comp, P.id_comp, P.comp_id, htr, homCast_trans, homCast_rfl] at hc
      rw [hc]
      rw [homCast_comp (hm := Nat.add_assoc (n + n) (k + k) (k + k)) (hn := rfl)
        (hk := Nat.add_zero ((n + k) + (n + k))), P.tensor_comp, P.comp_id, P.id_comp]
    rw [hR, ← P.assoc]
    congr 1
    exact wire_dagger_cpmOf P.toPROP n k
  rw [hmid_cap, ← P.assoc]
  congr 1
  rw [comp_homCast_left, P.tensor_comp, P.id_comp, cupN_cupN_capN]

theorem isCPM_dagger {m n : ℕ} {f : P.Hom (m + m) (n + n)} (hf : IsCPM f) :
    IsCPM (P.dagger f) := by
  rcases hf with ⟨k, g, rfl⟩
  exact ⟨k, cpmDaggerWitness g, dagger_cpmOf g⟩

end CPMDagger

/-- **Selinger's `CPM` construction** bundled as a `DaggerPROP`: objects are `ℕ` (representing
doubled wire bundles `n + n` in `P`) and morphisms `m ⟶ n` are completely positive maps
`{ f : P.Hom (m + m) (n + n) // IsCPM f }`. -/
def CPMProp (P : DaggerPROP.{u}) [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P] :
    DaggerPROP.{u} where
  Hom m n := { f : P.Hom (m + m) (n + n) // IsCPM f }
  id n := ⟨P.id (n + n), isCPM_id n⟩
  comp f g := ⟨P.comp f.val g.val, isCPM_comp f.property g.property⟩
  tensor f g := ⟨cpmTensor f.val g.val, isCPM_tensor f.property g.property⟩
  braid m n := ⟨P.tensor (P.braid m n) (P.braid m n), isCPM_braid m n⟩
  id_comp f := Subtype.ext (P.id_comp f.val)
  comp_id f := Subtype.ext (P.comp_id f.val)
  assoc f g h := Subtype.ext (P.assoc f.val g.val h.val)
  tensor_id m n := Subtype.ext (cpmTensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ := Subtype.ext (by
    change P.comp (cpmTensor f₁.val f₂.val) (cpmTensor g₁.val g₂.val) =
      cpmTensor (P.comp f₁.val g₁.val) (P.comp f₂.val g₂.val)
    unfold cpmTensor
    simp only [P.assoc]
    congr 1
    rw [← P.assoc (P.tensor f₁.val f₂.val), P.assoc (P.tensor f₁.val f₂.val),
      ← P.assoc (midSwap P.toPROP _ _ _ _), midSwap_invol, P.id_comp,
      ← P.assoc (P.tensor f₁.val f₂.val), P.tensor_comp])
  tensor_assoc f₁ f₂ f₃ := Subtype.ext (by
    rw [homCast_cpm_val]
    exact cpmTensor_assoc f₁.val f₂.val f₃.val)
  tensor_zero_left f := Subtype.ext (by
    rw [homCast_cpm_val]
    exact cpmTensor_zero_left f.val)
  tensor_zero_right f := Subtype.ext (by
    rw [homCast_cpm_val]
    exact cpmTensor_zero_right f.val)
  braid_natural {m₁ n₁ m₂ n₂} f g := Subtype.ext (by
    change P.comp (cpmTensor f.val g.val) (P.tensor (P.braid n₁ n₂) (P.braid n₁ n₂)) =
      P.comp (P.tensor (P.braid m₁ m₂) (P.braid m₁ m₂)) (cpmTensor g.val f.val)
    unfold cpmTensor
    have hwR : P.comp (midSwap P.toPROP n₁ n₁ n₂ n₂) (P.tensor (P.braid n₁ n₂) (P.braid n₁ n₂)) =
        P.comp (P.braid (n₁ + n₁) (n₂ + n₂)) (midSwap P.toPROP n₂ n₂ n₁ n₁) := by
      smc_wire
    have hwL : P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂) (P.braid (m₁ + m₁) (m₂ + m₂)) =
        P.comp (P.tensor (P.braid m₁ m₂) (P.braid m₁ m₂)) (midSwap P.toPROP m₂ m₁ m₂ m₁) := by
      smc_wire
    calc
      P.comp
          (P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
            (P.comp (P.tensor f.val g.val) (midSwap P.toPROP n₁ n₁ n₂ n₂)))
          (P.tensor (P.braid n₁ n₂) (P.braid n₁ n₂))
        = P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
            (P.comp (P.tensor f.val g.val)
              (P.comp (midSwap P.toPROP n₁ n₁ n₂ n₂)
                (P.tensor (P.braid n₁ n₂) (P.braid n₁ n₂)))) := by
          simp only [P.assoc]
      _ = P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂)
            (P.comp (P.comp (P.tensor f.val g.val) (P.braid (n₁ + n₁) (n₂ + n₂)))
              (midSwap P.toPROP n₂ n₂ n₁ n₁)) := by
          rw [hwR, P.assoc]
      _ = P.comp (P.comp (midSwap P.toPROP m₁ m₂ m₁ m₂) (P.braid (m₁ + m₁) (m₂ + m₂)))
            (P.comp (P.tensor g.val f.val) (midSwap P.toPROP n₂ n₂ n₁ n₁)) := by
          rw [P.braid_natural]; simp only [P.assoc]
      _ = _ := by rw [hwL]; simp only [P.assoc])
  braid_symm m n := Subtype.ext (by
    change P.comp (P.tensor (P.braid m n) (P.braid m n))
        (P.tensor (P.braid n m) (P.braid n m)) = P.id ((m + n) + (m + n))
    rw [P.tensor_comp, P.braid_symm, P.tensor_id])
  braid_hexagon m n k := Subtype.ext (by
    change (homCast (Hom := fun a b => { f : P.Hom (a + a) (b + b) // IsCPM f })
        (Nat.add_assoc m n k).symm (Nat.add_assoc n k m)
        ⟨P.tensor (P.braid m (n + k)) (P.braid m (n + k)), isCPM_braid m (n + k)⟩).val =
      P.comp (cpmTensor (P.tensor (P.braid m n) (P.braid m n)) (P.id (k + k)))
        (homCast (Hom := fun a b => { f : P.Hom (a + a) (b + b) // IsCPM f })
          (Nat.add_assoc n m k).symm rfl
          ⟨cpmTensor (P.id (n + n)) (P.tensor (P.braid m k) (P.braid m k)), _⟩).val
    rw [homCast_cpm_val, homCast_cpm_val]
    exact cpmBraid_hexagon m n k)
  dagger f := ⟨P.dagger f.val, isCPM_dagger f.property⟩
  dagger_id n := Subtype.ext (P.dagger_id (n + n))
  dagger_comp f g := Subtype.ext (P.dagger_comp f.val g.val)
  dagger_dagger f := Subtype.ext (P.dagger_dagger f.val)
  dagger_tensor f g := Subtype.ext (by
    change P.dagger (cpmTensor f.val g.val) = cpmTensor (P.dagger f.val) (P.dagger g.val)
    unfold cpmTensor
    rw [P.dagger_comp, P.dagger_comp, P.dagger_tensor, dagger_midSwap, dagger_midSwap, P.assoc])
  dagger_braid m n := Subtype.ext (by
    change P.dagger (P.tensor (P.braid m n) (P.braid m n)) = P.tensor (P.braid n m) (P.braid n m)
    rw [P.dagger_tensor, P.dagger_braid])

theorem homCast_CPMProp_val {P : DaggerPROP.{u}} [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : (CPMProp P).Hom m₁ n₁) :
    (homCast (Hom := (CPMProp P).Hom) hm hn f).val =
      homCast (congrArg₂ (· + ·) hm hm) (congrArg₂ (· + ·) hn hn) f.val := by
  subst hm; subst hn; rfl

/-! ### Isometries in a `DaggerPROP` -/

section Isometry

/-- A morphism `u : P.Hom m n` in a `DaggerPROP` is an **isometry** if `u ≫ u† = id m`. -/
def IsIsometry {P : DaggerPROP.{u}} {m n : ℕ} (u : P.Hom m n) : Prop :=
  P.comp u (P.dagger u) = P.id m

theorem isIsometry_id (P : DaggerPROP.{u}) (n : ℕ) : IsIsometry (P.id n) := by
  unfold IsIsometry; rw [P.dagger_id, P.id_comp]

theorem isIsometry_comp {P : DaggerPROP.{u}} {m n k : ℕ} {u : P.Hom m n} {v : P.Hom n k}
    (hu : IsIsometry u) (hv : IsIsometry v) :
    IsIsometry (P.comp u v) := by
  unfold IsIsometry at *
  rw [P.dagger_comp, P.assoc, ← P.assoc v, hv, P.id_comp, hu]

theorem isIsometry_tensor {P : DaggerPROP.{u}} {m₁ n₁ m₂ n₂ : ℕ}
    {u : P.Hom m₁ n₁} {v : P.Hom m₂ n₂}
    (hu : IsIsometry u) (hv : IsIsometry v) :
    IsIsometry (P.tensor u v) := by
  unfold IsIsometry at *
  rw [P.dagger_tensor, P.tensor_comp, hu, hv, P.tensor_id]

theorem isIsometry_braid (P : DaggerPROP.{u}) (m n : ℕ) : IsIsometry (P.braid m n) := by
  unfold IsIsometry; rw [P.dagger_braid, P.braid_symm]

theorem isIsometry_of_map_isIsometry {P : DaggerPROP.{u₁}} {S : DaggerPROP.{u₂}}
    (I : DaggerPROPFunctor P S) (hComp : I.toPROPFunctor.IsComplete)
    {m n : ℕ} {u : P.Hom m n} (hu : IsIsometry (I.map u)) :
    IsIsometry u := by
  apply hComp
  rw [I.map_comp, I.map_dagger, I.map_id]
  exact hu

end Isometry

/-! ### Pure Embedding, Self-Dual Structure, Discard, Causality, & Purification (CJPV) -/

section PureDiscardPurification

variable (P : DaggerPROP.{u}) [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]

/-- Pure embedding `ofPure P : P → CPMProp P` sending `g : P.Hom m n` to `g ⊗ conj g`
(equivalently `cpmOf (homCast rfl (Nat.add_zero n).symm g)` with `k = 0`). -/
def ofPure : DaggerPROPFunctor P (CPMProp P) where
  map g := ⟨P.tensor g (conj g), isCPM_pure g⟩
  map_id n := Subtype.ext (by
    change P.tensor (P.id n) (conj (P.id n)) = P.id (n + n)
    rw [conj_id, P.tensor_id])
  map_comp f g := Subtype.ext (by
    change P.tensor (P.comp f g) (conj (P.comp f g)) =
      P.comp (P.tensor f (conj f)) (P.tensor g (conj g))
    rw [conj_comp, P.tensor_comp])
  map_tensor f g := Subtype.ext (by
    change P.tensor (P.tensor f g) (conj (P.tensor f g)) =
      cpmTensor (P.tensor f (conj f)) (P.tensor g (conj g))
    rw [conj_tensor, cpmTensor_double])
  map_braid m n := Subtype.ext (by
    change P.tensor (P.braid m n) (conj (P.braid m n)) = P.tensor (P.braid m n) (P.braid m n)
    rw [conj_braid])
  map_dagger f := Subtype.ext (by
    change P.tensor (P.dagger f) (conj (P.dagger f)) = P.dagger (P.tensor f (conj f))
    rw [P.dagger_tensor, conj_dagger])

/-- `CPMProp P` inherits a canonical `SelfDualPROP` structure via `ofPure P`. -/
instance instSelfDualPROP_CPMProp : SelfDualPROP (CPMProp P).toPROP where
  cup := (ofPure P).map (SelfDualPROP.cup (P := P.toPROP))
  cap := (ofPure P).map (SelfDualPROP.cap (P := P.toPROP))
  cup_cap := by
    have h := congrArg (ofPure P).map (SelfDualPROP.cup_cap (P := P.toPROP))
    rw [(ofPure P).map_comp, (ofPure P).map_tensor, (ofPure P).map_tensor,
      (ofPure P).map_id] at h
    exact h
  cap_cup := by
    have h := congrArg (ofPure P).map (SelfDualPROP.cap_cup (P := P.toPROP))
    rw [(ofPure P).map_comp, (ofPure P).map_tensor, (ofPure P).map_tensor,
      (ofPure P).map_id] at h
    exact h
  cup_symm := by
    have h := congrArg (ofPure P).map (SelfDualPROP.cup_symm (P := P.toPROP))
    rw [(ofPure P).map_comp, (ofPure P).map_braid] at h
    exact h

/-- `CPMProp P` inherits a canonical `SelfDualDaggerPROP` structure via `ofPure P`. -/
instance instSelfDualDaggerPROP_CPMProp : SelfDualDaggerPROP (CPMProp P) where
  dagger_cup := by
    change (CPMProp P).dagger ((ofPure P).map (SelfDualPROP.cup (P := P.toPROP))) =
      (ofPure P).map (SelfDualPROP.cap (P := P.toPROP))
    rw [← (ofPure P).map_dagger, SelfDualDaggerPROP.dagger_cup_eq]

omit [SelfDualDaggerPROP P] in
theorem isCPM_capN (n : ℕ) :
    IsCPM (P := P) (m := n) (n := 0) (SelfDualPROP.capN P.toPROP n) := by
  refine ⟨n, homCast rfl (Nat.zero_add n).symm (P.id n), ?_⟩
  unfold cpmOf traceAncilla
  rw [conj_homCast, conj_id, homCast_tensor, P.tensor_id]
  have h1 : P.comp
      (homCast rfl (congrArg₂ (· + ·) (Nat.zero_add n).symm (Nat.zero_add n).symm)
        (P.id (n + n)))
      (midSwap P.toPROP 0 n 0 n) =
      homCast (Nat.zero_add (n + n)) rfl (P.id (0 + (n + n))) := by
    simp only [← elim_midSwap P.toPROP, ← (PermPROP.elim P.toPROP).map_id,
      ← (PermPROP.elim P.toPROP).map_homCast, ← (PermPROP.elim P.toPROP).map_comp]
    congr 1; apply permPROP_hom_ext; intro x
    simp only [permEquiv_comp, permEquiv_id, permEquiv_homCast, Equiv.trans_apply,
      homCast_finEquiv, Fin.val_cast, permEquiv_midSwap_apply_val, Equiv.refl_apply]
    have hx := x.isLt; repeat' (first | omega | split)
  rw [← P.assoc, h1]
  have h2 := P.tensor_zero_left (SelfDualPROP.capN P.toPROP n)
  have hc : P.comp
      (homCast (Nat.zero_add (n + n)) rfl (P.id (0 + (n + n))))
      (homCast rfl (Nat.add_zero (0 + 0))
        (P.tensor (P.id (0 + 0)) (SelfDualPROP.capN P.toPROP n))) =
      homCast (Nat.zero_add (n + n)) (Nat.zero_add 0)
        (P.tensor (P.id 0) (SelfDualPROP.capN P.toPROP n)) := by
    rw [homCast_comp (hm := Nat.zero_add (n + n)) (hn := rfl) (hk := Nat.add_zero (0 + 0)),
      P.id_comp]
  rw [hc, h2]

/-- Single-wire discard (partial trace) `1 ⟶ 0` in `CPMProp P`, given by the Bell cap. -/
def discard : (CPMProp P).Hom 1 0 :=
  ⟨SelfDualPROP.cap (P := P.toPROP), by
    rw [← capN_one]; exact isCPM_capN P 1⟩

/-- `n`-wire discard (partial trace) `n ⟶ 0` in `CPMProp P`, given by `capN P.toPROP n`. -/
def discardN (n : ℕ) : (CPMProp P).Hom n 0 :=
  ⟨SelfDualPROP.capN P.toPROP n, isCPM_capN P n⟩

@[simp]
theorem discardN_zero : discardN P 0 = (CPMProp P).id 0 :=
  Subtype.ext (capN_zero P.toPROP)

@[simp]
theorem discardN_one : discardN P 1 = discard P :=
  Subtype.ext (capN_one P.toPROP)

/-- Discard is strictly monoidal: discarding `m + n` wires equals discarding `m` and `n` wires
in parallel. -/
theorem discardN_add (m n : ℕ) :
    discardN P (m + n) = (CPMProp P).tensor (discardN P m) (discardN P n) := by
  apply Subtype.ext
  change SelfDualPROP.capN P.toPROP (m + n) =
    cpmTensor (P := P) (m₁ := m) (n₁ := 0) (m₂ := n) (n₂ := 0)
      (SelfDualPROP.capN P.toPROP m) (SelfDualPROP.capN P.toPROP n)
  unfold cpmTensor
  have hm0 : midSwap P.toPROP 0 0 0 0 = P.id 0 := by smc_wire
  rw [hm0, P.comp_id]
  simpa [homCast_rfl] using capN_add P.toPROP m n

/-- **Purification equality**: every `cpmOf g` literally factors as the pure embedding
`(ofPure P).map g` followed by discarding the `k` ancilla wires via `id n ⊗ discardN P k`. -/
theorem cpmOf_eq_ofPure_comp_discard {m n k : ℕ} (g : P.Hom m (n + k)) :
    (⟨cpmOf g, ⟨k, g, rfl⟩⟩ : (CPMProp P).Hom m n) =
      (CPMProp P).comp ((ofPure P).map g)
        (homCast (Hom := (CPMProp P).Hom) rfl (Nat.add_zero n)
          ((CPMProp P).tensor ((CPMProp P).id n) (discardN P k))) := by
  apply Subtype.ext
  change cpmOf g = P.comp (P.tensor g (conj g))
    (homCast (Hom := (CPMProp P).Hom) rfl (Nat.add_zero n)
      ((CPMProp P).tensor ((CPMProp P).id n) (discardN P k))).val
  rw [homCast_CPMProp_val]
  unfold cpmOf traceAncilla
  congr 1
  change P.comp (midSwap P.toPROP n k n k)
      (homCast rfl (Nat.add_zero (n + n))
        (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k))) =
    homCast rfl (congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n))
      (cpmTensor (P := P) (m₁ := n) (n₁ := n) (m₂ := k) (n₂ := 0)
        (P.id (n + n)) (SelfDualPROP.capN P.toPROP k))
  unfold cpmTensor
  rw [← comp_homCast_right, ← comp_homCast_right]
  congr 1
  have hm : homCast rfl (congrArg₂ (· + ·) (Nat.add_zero n) (Nat.add_zero n))
      (midSwap P.toPROP n n 0 0) =
      homCast (Nat.add_zero (n + n)).symm rfl (P.id (n + n)) := by
    smc_wire
  rw [hm]
  have hc := homCast_comp (P := P.toPROP) (hm := rfl) (hn := (Nat.add_zero (n + n)).symm)
    (hk := rfl)
    (homCast rfl (Nat.add_zero (n + n)) (P.tensor (P.id (n + n)) (SelfDualPROP.capN P.toPROP k)))
    (P.id (n + n))
  rw [homCast_trans, homCast_rfl, P.comp_id] at hc
  exact hc.symm

/-- **Purification Theorem**: every morphism in `CPMProp P` has a pure dilation
`g : P.Hom m (n + k)` whose ancilla is discarded. -/
theorem purification {m n : ℕ} (f : (CPMProp P).Hom m n) :
    ∃ (k : ℕ) (g : P.Hom m (n + k)),
      f = (CPMProp P).comp ((ofPure P).map g)
        (homCast (Hom := (CPMProp P).Hom) rfl (Nat.add_zero n)
          ((CPMProp P).tensor ((CPMProp P).id n) (discardN P k))) := by
  rcases f with ⟨f, k, g, rfl⟩
  exact ⟨k, g, cpmOf_eq_ofPure_comp_discard P g⟩

/-- Discarding absorbs any pure isometry: `ofPure u ≫ discardN k' = discardN k`. -/
theorem ofPure_isometry_discard {k k' : ℕ} (u : P.Hom k k') (hu : IsIsometry u) :
    (CPMProp P).comp ((ofPure P).map u) (discardN P k') = discardN P k := by
  apply Subtype.ext
  change P.comp (P.tensor u (conj u)) (SelfDualPROP.capN P.toPROP k') =
    SelfDualPROP.capN P.toPROP k
  have hsplit : P.tensor u (conj u) =
      P.comp (P.tensor u (P.id k)) (P.tensor (P.id k') (conj u)) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  rw [hsplit, P.assoc, capN_slide (conj u), transpose_conj, ← P.assoc, P.tensor_comp, hu,
    P.id_comp, P.tensor_id, P.id_comp]

/-- Composing a purification `g : m ⟶ n + k` on the ancilla with any isometry `u : k ⟶ k'`
leaves the resulting CPM morphism unchanged. -/
theorem cpmOf_comp_isometry {m n k k' : ℕ} (g : P.Hom m (n + k)) (u : P.Hom k k')
    (hu : IsIsometry u) :
    cpmOf (P.comp g (P.tensor (P.id n) u)) = cpmOf g := by
  have h : (⟨cpmOf (P.comp g (P.tensor (P.id n) u)), ⟨k', _, rfl⟩⟩ : (CPMProp P).Hom m n) =
      ⟨cpmOf g, ⟨k, g, rfl⟩⟩ := by
    rw [cpmOf_eq_ofPure_comp_discard, cpmOf_eq_ofPure_comp_discard]
    rw [(ofPure P).map_comp, (ofPure P).map_tensor, (ofPure P).map_id, (CPMProp P).assoc]
    congr 1
    rw [comp_homCast_right, (CPMProp P).tensor_comp, (CPMProp P).id_comp,
      ofPure_isometry_discard P u hu]
  exact congrArg Subtype.val h

/-- A morphism `f : (CPMProp P).Hom m n` is **causal** (trace-preserving / CPTP) if
`f ≫ discardN P n = discardN P m`. -/
def IsCausal {m n : ℕ} (f : (CPMProp P).Hom m n) : Prop :=
  (CPMProp P).comp f (discardN P n) = discardN P m

theorem isCausal_id (n : ℕ) : IsCausal P ((CPMProp P).id n) :=
  (CPMProp P).id_comp (discardN P n)

theorem isCausal_comp {m n k : ℕ} {f : (CPMProp P).Hom m n} {g : (CPMProp P).Hom n k}
    (hf : IsCausal P f) (hg : IsCausal P g) :
    IsCausal P ((CPMProp P).comp f g) := by
  unfold IsCausal at *
  rw [(CPMProp P).assoc, hg, hf]

theorem isCausal_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {f : (CPMProp P).Hom m₁ n₁} {g : (CPMProp P).Hom m₂ n₂}
    (hf : IsCausal P f) (hg : IsCausal P g) :
    IsCausal P ((CPMProp P).tensor f g) := by
  unfold IsCausal at *
  rw [discardN_add P n₁ n₂, (CPMProp P).tensor_comp, hf, hg, ← discardN_add P m₁ m₂]

theorem isCausal_ofPure_isometry {m n : ℕ} (u : P.Hom m n) (hu : IsIsometry u) :
    IsCausal P ((ofPure P).map u) :=
  ofPure_isometry_discard P u hu

theorem isCausal_braid (m n : ℕ) : IsCausal P ((CPMProp P).braid m n) := by
  rw [← (ofPure P).map_braid]
  exact isCausal_ofPure_isometry P (P.braid m n) (isIsometry_braid P m n)

theorem isCausal_discardN (n : ℕ) : IsCausal P (discardN P n) := by
  unfold IsCausal
  rw [discardN_zero, (CPMProp P).comp_id]

theorem isCausal_cpmOf_isometry {m n k : ℕ} (g : P.Hom m (n + k)) (hg : IsIsometry g) :
    IsCausal P (⟨cpmOf g, ⟨k, g, rfl⟩⟩ : (CPMProp P).Hom m n) := by
  rw [cpmOf_eq_ofPure_comp_discard]
  unfold IsCausal
  rw [(CPMProp P).assoc]
  have hdisc : (CPMProp P).comp
      (homCast (Hom := (CPMProp P).Hom) rfl (Nat.add_zero n)
        ((CPMProp P).tensor ((CPMProp P).id n) (discardN P k)))
      (discardN P n) = discardN P (n + k) := by
    rw [discardN_add P n k]
    have htr := (CPMProp P).tensor_zero_right (discardN P n)
    rw [homCast_eq_iff] at htr
    have hc := homCast_comp (P := (CPMProp P).toPROP) (hm := rfl) (hn := Nat.add_zero n) (hk := rfl)
      ((CPMProp P).tensor ((CPMProp P).id n) (discardN P k))
      ((CPMProp P).tensor (discardN P n) ((CPMProp P).id 0))
    rw [(CPMProp P).tensor_comp, (CPMProp P).id_comp, (CPMProp P).comp_id,
      htr, homCast_trans, homCast_rfl] at hc
    exact hc
  rw [hdisc]
  exact ofPure_isometry_discard P g hg

end PureDiscardPurification

/-! ### Functoriality of `CPM` and Purification Completeness Transfer -/

section FunctorialityAndCompleteness

theorem map_permHom {P : PROP.{u₁}} {S : PROP.{u₂}} (I : PROPFunctor P S)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    I.map (PermPROP.permHom P σ) = PermPROP.permHom S σ := by
  have huniq : (PermPROP.elim P).comp I = PermPROP.elim S :=
    PermPROP.elim_unique S ((PermPROP.elim P).comp I)
  exact congrArg (fun F : PROPFunctor PermPROP S => F.map σ) huniq

variable {P : DaggerPROP.{u₁}} {S : DaggerPROP.{u₂}}
  [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]
  [SelfDualPROP S.toPROP] [SelfDualDaggerPROP S]

theorem map_cap_of_map_cup (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP)) :
    I.map (SelfDualPROP.cap (P := P.toPROP)) = SelfDualPROP.cap (P := S.toPROP) := by
  rw [← SelfDualDaggerPROP.dagger_cup_eq P, I.map_dagger, hcup, SelfDualDaggerPROP.dagger_cup_eq S]

omit [SelfDualDaggerPROP P] [SelfDualDaggerPROP S] in
theorem map_cups (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP)) :
    ∀ k : ℕ, I.map (SelfDualPROP.cups P.toPROP k) = SelfDualPROP.cups S.toPROP k
  | 0 => I.map_id 0
  | k + 1 => by
    unfold SelfDualPROP.cups
    rw [I.map_homCast, I.map_tensor, map_cups I hcup k, hcup]

theorem map_caps (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (k : ℕ) :
    I.map (SelfDualPROP.caps P.toPROP k) = SelfDualPROP.caps S.toPROP k := by
  rw [← SelfDualDaggerPROP.dagger_cups P k, I.map_dagger, map_cups I hcup k,
    SelfDualDaggerPROP.dagger_cups S k]

omit [SelfDualDaggerPROP P] [SelfDualDaggerPROP S] in
theorem map_cupN (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (n : ℕ) :
    I.map (SelfDualPROP.cupN P.toPROP n) = SelfDualPROP.cupN S.toPROP n := by
  unfold SelfDualPROP.cupN
  rw [I.map_comp, map_cups I hcup n, map_permHom I.toPROPFunctor]

theorem map_capN (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (n : ℕ) :
    I.map (SelfDualPROP.capN P.toPROP n) = SelfDualPROP.capN S.toPROP n := by
  unfold SelfDualPROP.capN
  rw [I.map_comp, map_permHom I.toPROPFunctor, map_caps I hcup n]

theorem map_transpose (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    {m n : ℕ} (f : P.Hom m n) :
    I.map (transpose f) = transpose (I.map f) := by
  unfold transpose
  rw [I.map_comp, I.map_homCast, I.map_homCast, I.map_tensor, I.map_tensor, I.map_comp,
    I.map_tensor, I.map_id, I.map_id, map_cupN I hcup m, map_capN I hcup n]

theorem map_conj (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    {m n : ℕ} (f : P.Hom m n) :
    I.map (conj f) = conj (I.map f) := by
  unfold conj
  rw [map_transpose I hcup, I.map_dagger]

theorem map_cpmOf (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    {m n k : ℕ} (g : P.Hom m (n + k)) :
    I.map (cpmOf g) = cpmOf (I.map g) := by
  unfold cpmOf traceAncilla
  rw [I.map_comp, I.map_comp, I.map_tensor, map_conj I hcup, map_midSwap I.toPROPFunctor,
    I.map_homCast, I.map_tensor, I.map_id, map_capN I hcup k]

theorem isCPM_map (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    {m n : ℕ} {f : P.Hom (m + m) (n + n)} (hf : IsCPM f) :
    IsCPM (I.map f) := by
  rcases hf with ⟨k, g, rfl⟩
  exact ⟨k, I.map g, map_cpmOf I hcup g⟩

/-- Functorial lift of a cup-preserving `DaggerPROPFunctor I : P → S` to
`CPMProp P → CPMProp S`. -/
def mapFunctor (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP)) :
    DaggerPROPFunctor (CPMProp P) (CPMProp S) where
  map f := ⟨I.map f.val, isCPM_map I hcup f.property⟩
  map_id n := Subtype.ext (I.map_id (n + n))
  map_comp f g := Subtype.ext (I.map_comp f.val g.val)
  map_tensor f g := Subtype.ext (by
    change I.map (cpmTensor f.val g.val) = cpmTensor (I.map f.val) (I.map g.val)
    unfold cpmTensor
    rw [I.map_comp, I.map_comp, I.map_tensor, map_midSwap I.toPROPFunctor,
      map_midSwap I.toPROPFunctor])
  map_braid m n := Subtype.ext (by
    change I.map (P.tensor (P.braid m n) (P.braid m n)) = S.tensor (S.braid m n) (S.braid m n)
    rw [I.map_tensor, I.map_braid])
  map_dagger f := Subtype.ext (I.map_dagger f.val)

theorem mapFunctor_ofPure (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    {m n : ℕ} (g : P.Hom m n) :
    (mapFunctor I hcup).map ((ofPure P).map g) = (ofPure S).map (I.map g) := by
  apply Subtype.ext
  change I.map (P.tensor g (conj g)) = S.tensor (I.map g) (conj (I.map g))
  rw [I.map_tensor, map_conj I hcup]

theorem mapFunctor_discardN (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (n : ℕ) :
    (mapFunctor I hcup).map (discardN P n) = discardN S n :=
  Subtype.ext (map_capN I hcup n)

/-- **Unconditional Faithfulness Lifting for `CPM`**: if `I : P → S` is faithful on `P`, then
`CPM.mapFunctor I hcup : CPMProp P → CPMProp S` is automatically faithful. -/
theorem mapFunctor_faithful_of_faithful (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (hFaith : I.toPROPFunctor.IsFaithful) :
    (mapFunctor I hcup).toPROPFunctor.IsFaithful :=
  fun h => Subtype.ext (hFaith (congrArg Subtype.val h))

/-- **Unconditional Completeness Lifting for `CPM`**: semantic completeness of `I : P → S`
lifts directly to semantic completeness of `CPM.mapFunctor I hcup : CPMProp P → CPMProp S`. -/
theorem mapFunctor_isComplete_of_isComplete (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (hComp : I.toPROPFunctor.IsComplete) :
    (mapFunctor I hcup).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (mapFunctor_faithful_of_faithful I hcup hComp.isFaithful)

/-- Fullness of `I : P → S` lifts directly to fullness of `CPM.mapFunctor I hcup`. -/
theorem mapFunctor_isFull_of_isFull (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (hFull : I.toPROPFunctor.IsFull) :
    (mapFunctor I hcup).toPROPFunctor.IsFull := by
  intro m n f
  rcases f with ⟨f, k, g', rfl⟩
  obtain ⟨g, hg⟩ := hFull g'
  refine ⟨⟨cpmOf g, ⟨k, g, rfl⟩⟩, Subtype.ext ?_⟩
  change I.map (cpmOf g) = cpmOf g'
  rw [map_cpmOf I hcup, hg]

omit [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P] in
/-- **CJPV Purification-Based Discard Completeness Transfer**:
Given a pure self-dual dagger PROP `P` with complete semantics `I : P → S` and any discard-PROP
`D` equipped with a pure embedding `ι : P → D`, discard family `discardD : ∀ n, D.Hom n 0`, and
compatible CPM semantics `J : D → CPMProp S`, if:
1. every morphism in `D` admits a purification `ι g ≫ (id n ⊗ discardD k)` (`hpurify`),
2. `discardD` absorbs pure isometries (`habsorb`), and
3. equal CPM semantics `cpmOf (I g₁) = cpmOf (I g₂)` implies Stinespring / purification
   equivalence up to pure isometries `u₁, u₂` on the ancillas (`hstinespring`),

then `J` is **complete** on `D`. -/
theorem isComplete_of_purification
    {D : PROP.{u₃}}
    (I : DaggerPROPFunctor P S)
    (ι : PROPFunctor P.toPROP D)
    (discardD : ∀ n : ℕ, D.Hom n 0)
    (J : PROPFunctor D (CPMProp S).toPROP)
    (hComp : I.toPROPFunctor.IsComplete)
    (hJ_pure : ∀ {m n : ℕ} (g : P.Hom m n), J.map (ι.map g) = (ofPure S).map (I.map g))
    (hJ_discard : ∀ k : ℕ, J.map (discardD k) = discardN S k)
    (hpurify : ∀ {m n : ℕ} (f : D.Hom m n),
      ∃ (k : ℕ) (g : P.Hom m (n + k)),
        f = D.comp (ι.map g)
          (homCast (Hom := D.Hom) rfl (Nat.add_zero n) (D.tensor (D.id n) (discardD k))))
    (habsorb : ∀ {k k' : ℕ} (u : P.Hom k k'),
      IsIsometry u → D.comp (ι.map u) (discardD k') = discardD k)
    (hstinespring : ∀ {m n k₁ k₂ : ℕ} (g₁ : P.Hom m (n + k₁)) (g₂ : P.Hom m (n + k₂)),
      cpmOf (I.map g₁) = cpmOf (I.map g₂) →
      ∃ (k : ℕ) (u₁ : P.Hom k₁ k) (u₂ : P.Hom k₂ k),
        IsIsometry u₁ ∧ IsIsometry u₂ ∧
        S.comp (I.map g₁) (S.tensor (S.id n) (I.map u₁)) =
          S.comp (I.map g₂) (S.tensor (S.id n) (I.map u₂))) :
    J.IsComplete := by
  intro m n f₁ f₂ hEq
  obtain ⟨k₁, g₁, rfl⟩ := hpurify f₁
  obtain ⟨k₂, g₂, rfl⟩ := hpurify f₂
  have hJ_eval : ∀ {k : ℕ} (g : P.Hom m (n + k)),
      (J.map (D.comp (ι.map g)
        (homCast (Hom := D.Hom) rfl (Nat.add_zero n) (D.tensor (D.id n) (discardD k))))).val =
      cpmOf (I.map g) := by
    intro k g
    rw [J.map_comp, J.map_homCast, J.map_tensor, J.map_id, hJ_pure, hJ_discard,
      ← cpmOf_eq_ofPure_comp_discard S (I.map g)]
  have hcpm : cpmOf (I.map g₁) = cpmOf (I.map g₂) := by
    rw [← hJ_eval g₁, ← hJ_eval g₂, hEq]
  obtain ⟨k, u₁, u₂, hu₁, hu₂, hst⟩ := hstinespring g₁ g₂ hcpm
  have hP : P.comp g₁ (P.tensor (P.id n) u₁) = P.comp g₂ (P.tensor (P.id n) u₂) := by
    apply hComp
    rw [I.map_comp, I.map_tensor, I.map_id, I.map_comp, I.map_tensor, I.map_id]
    exact hst
  have hD_absorb : ∀ {k₀ : ℕ} (g : P.Hom m (n + k₀)) (u : P.Hom k₀ k),
      IsIsometry u →
      D.comp (ι.map (P.comp g (P.tensor (P.id n) u)))
        (homCast (Hom := D.Hom) rfl (Nat.add_zero n) (D.tensor (D.id n) (discardD k))) =
      D.comp (ι.map g)
        (homCast (Hom := D.Hom) rfl (Nat.add_zero n) (D.tensor (D.id n) (discardD k₀))) := by
    intro k₀ g u hu
    rw [ι.map_comp, ι.map_tensor, ι.map_id, D.assoc, comp_homCast_right, D.tensor_comp,
      D.id_comp, habsorb u hu]
  rw [← hD_absorb g₁ u₁ hu₁, ← hD_absorb g₂ u₂ hu₂, hP]

omit [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P] in
/-- **CJPV Discard Completeness Transfer from Pure Universality & Completeness**:
When the pure semantics `I : P → S` is both full (universal) and complete, semantic Stinespring
uniqueness in `S` (with isometries `v₁, v₂` in `S`) lifts automatically to `P`, yielding
completeness of `J : D → CPMProp S`. -/
theorem isComplete_of_purification_of_full
    {D : PROP.{u₃}}
    (I : DaggerPROPFunctor P S)
    (ι : PROPFunctor P.toPROP D)
    (discardD : ∀ n : ℕ, D.Hom n 0)
    (J : PROPFunctor D (CPMProp S).toPROP)
    (hFull : I.toPROPFunctor.IsFull)
    (hComp : I.toPROPFunctor.IsComplete)
    (hJ_pure : ∀ {m n : ℕ} (g : P.Hom m n), J.map (ι.map g) = (ofPure S).map (I.map g))
    (hJ_discard : ∀ k : ℕ, J.map (discardD k) = discardN S k)
    (hpurify : ∀ {m n : ℕ} (f : D.Hom m n),
      ∃ (k : ℕ) (g : P.Hom m (n + k)),
        f = D.comp (ι.map g)
          (homCast (Hom := D.Hom) rfl (Nat.add_zero n) (D.tensor (D.id n) (discardD k))))
    (habsorb : ∀ {k k' : ℕ} (u : P.Hom k k'),
      IsIsometry u → D.comp (ι.map u) (discardD k') = discardD k)
    (hstinespringS : ∀ {m n k₁ k₂ : ℕ} (g₁ : S.Hom m (n + k₁)) (g₂ : S.Hom m (n + k₂)),
      cpmOf g₁ = cpmOf g₂ →
      ∃ (k : ℕ) (v₁ : S.Hom k₁ k) (v₂ : S.Hom k₂ k),
        IsIsometry v₁ ∧ IsIsometry v₂ ∧
        S.comp g₁ (S.tensor (S.id n) v₁) = S.comp g₂ (S.tensor (S.id n) v₂)) :
    J.IsComplete := by
  refine isComplete_of_purification I ι discardD J hComp hJ_pure hJ_discard hpurify habsorb ?_
  intro m n k₁ k₂ g₁ g₂ hcpm
  obtain ⟨k, v₁, v₂, hv₁, hv₂, hst⟩ := hstinespringS (I.map g₁) (I.map g₂) hcpm
  obtain ⟨u₁, hu₁Eq⟩ := hFull v₁
  obtain ⟨u₂, hu₂Eq⟩ := hFull v₂
  refine ⟨k, u₁, u₂, ?_, ?_, ?_⟩
  · exact isIsometry_of_map_isIsometry I hComp (hu₁Eq.symm ▸ hv₁)
  · exact isIsometry_of_map_isIsometry I hComp (hu₂Eq.symm ▸ hv₂)
  · rw [hu₁Eq, hu₂Eq]; exact hst

end FunctorialityAndCompleteness

end CPM

end CoherenceTheorems
