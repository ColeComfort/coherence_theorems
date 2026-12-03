/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.CPM
public import CoherenceTheorems.Completeness.Transfer

/-!
# Purification-Based Completeness Transfer for `CPM`

Completeness-lifting theorems on top of Selinger's `CPMProp`:

* `CPM.mapFunctor_isComplete_of_isComplete`: completeness of `I : P → S` lifts directly to
  `CPM.mapFunctor I hcup : CPMProp P → CPMProp S`.
* `CPM.isComplete_of_purification` / `CPM.isComplete_of_purification_of_full`: CJPV-style
  purification-based discard completeness transfer from pure calculi to discard PROPs.
-/

@[expose] public section

universe u₁ u₂ u₃

namespace CoherenceTheorems

namespace CPM

section CompletenessTransfer

variable {P : DaggerPROP.{u₁}} [SelfDualPROP P.toPROP] [SelfDualDaggerPROP P]
variable {S : DaggerPROP.{u₂}} [SelfDualPROP S.toPROP] [SelfDualDaggerPROP S]

private theorem comp_homCast_right {Q : PROP.{u₃}} {m n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : Q.Hom m n) (g : Q.Hom n k₁) :
    Q.comp f (homCast rfl hk g) = homCast rfl hk (Q.comp f g) := by
  subst hk; rfl

/-- **Unconditional Completeness Lifting for `CPM`**: semantic completeness of `I : P → S`
lifts directly to semantic completeness of `CPM.mapFunctor I hcup : CPMProp P → CPMProp S`. -/
theorem mapFunctor_isComplete_of_isComplete (I : DaggerPROPFunctor P S)
    (hcup : I.map (SelfDualPROP.cup (P := P.toPROP)) = SelfDualPROP.cup (P := S.toPROP))
    (hComp : I.toPROPFunctor.IsComplete) :
    (mapFunctor I hcup).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (mapFunctor_faithful_of_faithful I hcup hComp.isFaithful)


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
  · exact isIsometry_of_map_isIsometry I hComp.isFaithful (hu₁Eq.symm ▸ hv₁)
  · exact isIsometry_of_map_isIsometry I hComp.isFaithful (hu₂Eq.symm ▸ hv₂)
  · rw [hu₁Eq, hu₂Eq]; exact hst

end CompletenessTransfer

end CPM

end CoherenceTheorems
