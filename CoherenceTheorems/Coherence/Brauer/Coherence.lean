/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.Brauer.Diagram

/-!
# Self-Dual Brauer Coherence (`BrauerPROP.elim`, `elim_unique`, `elimDagger`)

Proves the universal property of `BrauerPROP` as the free monochrome self-dual (dagger) compact
closed PROP: every `d : BrauerDiagram m n` factors into permutations, parallel caps, scalar loops,
and parallel cups (`BrauerFactor`, `exists_factor`), with hyperoctahedral invariance
(`interpFactor_eq`), yielding the unique `PROPFunctor` `BrauerPROP.elim P`, its uniqueness
`BrauerPROP.elim_unique`, and dagger preservation `BrauerPROP.elimDagger D`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Self-Dual Brauer Coherence (`BrauerPROP.elim`, `elim_unique`, `elimDagger`) -/

namespace BrauerPROP

open FreeTracedBij

/-! #### `PermPROP` Bridge & Right Scalar Sliding -/

theorem permElimMap_refl (P : PROP.{u}) (n : ℕ) :
    PermPROP.elimMap P (Equiv.refl (Fin n)) = P.id n :=
  (PermPROP.elim P).map_id n

theorem permElimMap_trans (P : PROP.{u}) {m k l : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin l) :
    PermPROP.elimMap P (e₁.trans e₂) =
      P.comp (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) := by
  let f₁ : PermPROP.Hom m k := e₁
  let f₂ : PermPROP.Hom k l := e₂
  exact (PermPROP.elim P).map_comp f₁ f₂

theorem permElimMap_tensor (P : PROP.{u}) {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    PermPROP.elimMap P (finEquivTensor e₁ e₂) =
      P.tensor (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) := by
  let f₁ : PermPROP.Hom m₁ n₁ := e₁
  let f₂ : PermPROP.Hom m₂ n₂ := e₂
  exact (PermPROP.elim P).map_tensor f₁ f₂

theorem permElimMap_braid (P : PROP.{u}) (m n : ℕ) :
    PermPROP.elimMap P (finEquivBraid m n) = P.braid m n :=
  (PermPROP.elim P).map_braid m n

theorem permElimMap_homCast (P : PROP.{u}) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (e : Fin m₁ ≃ Fin n₁) :
    homCast hm hn (PermPROP.elimMap P e) =
      PermPROP.elimMap P (((Fin.castOrderIso hm.symm).toEquiv.trans e).trans
        (Fin.castOrderIso hn).toEquiv) := by
  subst hm; subst hn
  have h1 : ((Fin.castOrderIso (rfl : m₁ = m₁)).toEquiv.trans e).trans
      (Fin.castOrderIso (rfl : n₁ = n₁)).toEquiv = e := by
    ext x; rfl
  rw [homCast_rfl, h1]

theorem ofEquiv_eq_permElimMap {m n : ℕ} (e : Fin m ≃ Fin n) :
    BrauerDiagram.ofEquiv e = PermPROP.elimMap BrauerPROP.toPROP e := by
  let F : PROPFunctor PermPROP BrauerPROP.toPROP :=
    { map := fun {a b} f => BrauerDiagram.ofEquiv f
      map_id := fun _ => rfl
      map_comp := fun f g => (BrauerDiagram.ofEquiv_trans f g).symm
      map_tensor := fun f g => (BrauerDiagram.ofEquiv_tensor f g).symm
      map_braid := fun _ _ => rfl }
  have hF : F = PermPROP.elim BrauerPROP.toPROP := PermPROP.elim_unique BrauerPROP.toPROP F
  exact congrArg (fun G : PROPFunctor PermPROP BrauerPROP.toPROP => G.map e) hF

theorem scalar_comm_right (P : PROP.{u}) {m n : ℕ} (s : P.Hom 0 0) (f : P.Hom m n) :
    P.comp (P.tensor (P.id m) s) f = P.comp f (P.tensor (P.id n) s) := by
  have hf : P.tensor f (P.id 0) = f := by
    simpa [homCast_rfl] using P.tensor_zero_right f
  have hL : P.comp (P.tensor (P.id m) s) f = P.tensor f s := by
    conv_lhs => rw [← hf]
    rw [P.tensor_comp, P.id_comp, P.comp_id]
  have hR : P.comp f (P.tensor (P.id n) s) = P.tensor f s := by
    conv_lhs => rw [← hf]
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  exact hL.trans hR.symm

theorem glueEquiv_eq_of_inv_eq {m k l : ℕ}
    {d₁ d₁' : BrauerDiagram m k} {d₂ d₂' : BrauerDiagram k l}
    (h₁ : d₁.inv = d₁'.inv) (h₂ : d₂.inv = d₂'.inv) :
    BrauerDiagram.glueEquiv d₁ d₂ = BrauerDiagram.glueEquiv d₁' d₂' := by
  simp only [BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, h₁, h₂]

/-! #### Concrete `BrauerDiagram` Evaluation of `loopPow`, `cups`, `caps`, and `stdDiagram` -/

theorem loop_brauer :
    SelfDualPROP.loop BrauerPROP.toPROP =
      ({ inv := Equiv.refl (Fin 0 ⊕ Fin 0)
         inv_involutive := fun _ => rfl
         inv_no_fixed := fun x => by cases x with | inl i => exact i.elim0 | inr j => exact j.elim0
         loops := 1 } : BrauerDiagram 0 0) := by
  have hcyc : countCycles (BrauerDiagram.glueEquiv BrauerDiagram.cup BrauerDiagram.cap) = 2 := by
    decide
  apply BrauerDiagram.ext
  · apply Equiv.ext; intro x
    cases x with
    | inl i => exact i.elim0
    | inr j => exact j.elim0
  · change 0 + 0 +
      countCycles (BrauerDiagram.glueEquiv BrauerDiagram.cup BrauerDiagram.cap) / 2 = 1
    rw [hcyc]

theorem loopPow_brauer (l : ℕ) :
    SelfDualPROP.loopPow BrauerPROP.toPROP l =
      ({ inv := Equiv.refl (Fin 0 ⊕ Fin 0)
         inv_involutive := fun _ => rfl
         inv_no_fixed := fun x => by cases x with | inl i => exact i.elim0 | inr j => exact j.elim0
         loops := l } : BrauerDiagram 0 0) := by
  induction l with
  | zero =>
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · rfl
  | succ l ih =>
    change BrauerDiagram.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
      (SelfDualPROP.loop BrauerPROP.toPROP) = _
    rw [ih, loop_brauer]
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · change l + 1 + countCycles _ / 2 = l + 1
      rw [countCycles_zero]

theorem comp_id_tensor_loopPow {m n : ℕ} (l : ℕ) (d : BrauerDiagram m n) :
    BrauerDiagram.comp
        (BrauerDiagram.tensor (BrauerDiagram.id m) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
        d =
      { inv := d.inv
        inv_involutive := d.inv_involutive
        inv_no_fixed := d.inv_no_fixed
        loops := l + d.loops } := by
  let L : BrauerDiagram m m :=
    BrauerDiagram.tensor (BrauerDiagram.id m) (SelfDualPROP.loopPow BrauerPROP.toPROP l)
  have hinv : L.inv = (BrauerDiagram.id m).inv := by
    have hcz : ∀ (i : Fin m),
        (finSumFinEquiv (m := m) (n := 0)).symm i = Sum.inl i := fun i =>
      (Equiv.symm_apply_eq (finSumFinEquiv (m := m) (n := 0))).2 (Fin.ext rfl)
    have hcz' : ∀ (i : Fin m),
        (finSumFinEquiv (m := m) (n := 0)) (Sum.inl i) = i := fun _ => Fin.ext rfl
    ext x
    cases x with
    | inl i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, L, BrauerDiagram.tensor,
        BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz, hcz']
    | inr j =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, L, BrauerDiagram.tensor,
        BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz, hcz']
  have hG : BrauerDiagram.glueEquiv L d = BrauerDiagram.glueEquiv (BrauerDiagram.id m) d :=
    glueEquiv_eq_of_inv_eq hinv rfl
  have hid := BrauerDiagram.id_comp d
  have hid_inv : ∀ x, (BrauerDiagram.comp (BrauerDiagram.id m) d).inv x = d.inv x := fun x =>
    congrArg (fun b : BrauerDiagram m n => b.inv x) hid
  have hid_loops : (BrauerDiagram.comp (BrauerDiagram.id m) d).loops = d.loops :=
    congrArg BrauerDiagram.loops hid
  have hcyc_div : countCycles (BrauerDiagram.glueEquiv (BrauerDiagram.id m) d) / 2 = 0 := by
    change 0 + d.loops + countCycles (BrauerDiagram.glueEquiv (BrauerDiagram.id m) d) / 2 =
      d.loops at hid_loops
    omega
  ext x
  · change finSumFinEquiv.symm (traceEquiv (BrauerDiagram.glueEquiv L d) (finSumFinEquiv x)) =
      d.inv x
    rw [hG]
    exact hid_inv x
  · change L.loops + d.loops + countCycles (BrauerDiagram.glueEquiv L d) / 2 = l + d.loops
    have hLloops : L.loops = l := by
      change 0 + (SelfDualPROP.loopPow BrauerPROP.toPROP l).loops = l
      rw [loopPow_brauer]
      simp
    rw [hG, hcyc_div, hLloops]
    omega

/-- Canonical `k` parallel adjacent cups diagram `0 ⟶ k + k`. -/
def cupsDiagram (k : ℕ) : BrauerDiagram 0 (k + k) where
  inv := Equiv.sumCongr (Equiv.refl (Fin 0)) (SelfDualPROP.pairFlip k)
  inv_involutive x := by
    cases x with
    | inl i => exact i.elim0
    | inr j => simp [SelfDualPROP.pairFlip_invol]
  inv_no_fixed x h := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr] at h
      exact SelfDualPROP.pairFlip_ne k j (Sum.inr.inj h)
  loops := 0

/-- Canonical `c` parallel adjacent caps diagram `c + c ⟶ 0`. -/
def capsDiagram (c : ℕ) : BrauerDiagram (c + c) 0 where
  inv := Equiv.sumCongr (SelfDualPROP.pairFlip c) (Equiv.refl (Fin 0))
  inv_involutive x := by
    cases x with
    | inl i => simp [SelfDualPROP.pairFlip_invol]
    | inr j => exact j.elim0
  inv_no_fixed x h := by
    cases x with
    | inl i =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl] at h
      exact SelfDualPROP.pairFlip_ne c i (Sum.inl.inj h)
    | inr j => exact j.elim0
  loops := 0

theorem cups_brauer (k : ℕ) : SelfDualPROP.cups BrauerPROP.toPROP k = cupsDiagram k := by
  induction k with
  | zero =>
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · rfl
  | succ k ih =>
    have hstep : SelfDualPROP.cups BrauerPROP.toPROP (k + 1) =
        homCast (Hom := BrauerDiagram) (Nat.add_zero 0)
          (by omega : (k + k) + 2 = (k + 1) + (k + 1))
          (BrauerDiagram.tensor (SelfDualPROP.cups BrauerPROP.toPROP k) BrauerDiagram.cup) := rfl
    rw [hstep, ih, BrauerDiagram.homCast_eq]
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j =>
        simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
          Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inr, RelIso.coe_fn_toEquiv,
          Fin.castOrderIso_apply, cupsDiagram, BrauerDiagram.tensor, BrauerDiagram.sumSplit,
          BrauerDiagram.cup]
        obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (Fin.cast (by omega) j : Fin ((k + k) + 2))
        rw [← hz, Equiv.symm_apply_apply]
        cases z with
        | inl a =>
          change Sum.inr (Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (finSumFinEquiv (Sum.inl (SelfDualPROP.pairFlip k a)))) =
            Sum.inr (SelfDualPROP.pairFlip (k + 1) j)
          congr 1
          apply Fin.ext
          have hja : j.val = a.val := by
            have := congrArg Fin.val hz
            simpa [finSumFinEquiv_apply_left] using this.symm
          simp only [Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd,
            SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hja]
        | inr b =>
          change Sum.inr (Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (finSumFinEquiv (Sum.inr (finEquivBraid 1 1 b)))) =
            Sum.inr (SelfDualPROP.pairFlip (k + 1) j)
          congr 1
          apply Fin.ext
          have hjb : j.val = (k + k) + b.val := by
            have := congrArg Fin.val hz
            simpa [finSumFinEquiv_apply_right] using this.symm
          have hblt : b.val < 2 := b.isLt
          simp only [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
            finEquivBraid_apply_val, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hjb]
          split_ifs <;> omega
    · rfl

theorem caps_brauer (c : ℕ) : SelfDualPROP.caps BrauerPROP.toPROP c = capsDiagram c := by
  have hdag : BrauerDiagram.dagger (SelfDualPROP.cups BrauerPROP.toPROP c) =
      SelfDualPROP.caps BrauerPROP.toPROP c := SelfDualDaggerPROP.dagger_cups BrauerPROP c
  rw [← hdag, cups_brauer]
  apply BrauerDiagram.ext
  · apply Equiv.ext; intro x
    cases x with
    | inl i => simp [BrauerDiagram.dagger, cupsDiagram, capsDiagram]
    | inr j => exact j.elim0
  · rfl

/-- Standard normal-form Brauer diagram `stdDiagram t c k l`:
`t` through-wires on the left, `c` adjacent caps on the remaining inputs, `k` adjacent cups on the
remaining outputs, and `l` closed loops. -/
def stdDiagram (t c k l : ℕ) : BrauerDiagram (t + (c + c)) (t + (k + k)) where
  inv :=
    ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      { toFun := fun
          | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
          | Sum.inl (Sum.inr a) => Sum.inl (Sum.inr (SelfDualPROP.pairFlip c a))
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr (SelfDualPROP.pairFlip k b))
        invFun := fun
          | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
          | Sum.inl (Sum.inr a) => Sum.inl (Sum.inr (SelfDualPROP.pairFlip c a))
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr (SelfDualPROP.pairFlip k b))
        left_inv := fun x => by
          rcases x with (i | a) | (i | b) <;>
            simp [SelfDualPROP.pairFlip_invol]
        right_inv := fun x => by
          rcases x with (i | a) | (i | b) <;>
            simp [SelfDualPROP.pairFlip_invol] }).trans
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  inv_involutive x := by
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z <;> simp [SelfDualPROP.pairFlip_invol]
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z <;> simp [SelfDualPROP.pairFlip_invol]
  inv_no_fixed x h := by
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z with
      | inl i => simp at h
      | inr a =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Sum.inl.injEq] at h
        have ha := Sum.inr.inj (finSumFinEquiv.injective h)
        exact SelfDualPROP.pairFlip_ne c a ha
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z with
      | inl i => simp at h
      | inr b =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Sum.inr.injEq] at h
        have hb := Sum.inr.inj (finSumFinEquiv.injective h)
        exact SelfDualPROP.pairFlip_ne k b hb
  loops := l

/-- Standard normal-form morphism in any `SelfDualPROP P`. -/
def stdHom (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.Hom (t + (c + c)) (t + (k + k)) :=
  P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
    (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
      (P.tensor (P.id t) (SelfDualPROP.cups P k)))

theorem stdDiagram_eq_stdHom (t c k l : ℕ) :
    stdDiagram t c k l = stdHom BrauerPROP.toPROP t c k l := by
  change stdDiagram t c k l =
    BrauerDiagram.comp
      (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.caps BrauerPROP.toPROP c))
      (BrauerDiagram.comp
        (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
        (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k)))
  rw [comp_id_tensor_loopPow, caps_brauer, cups_brauer]
  let dL : BrauerDiagram (t + (c + c)) t :=
    BrauerDiagram.tensor (BrauerDiagram.id t) (capsDiagram c)
  let dR0 : BrauerDiagram t (t + (k + k)) :=
    BrauerDiagram.tensor (BrauerDiagram.id t) (cupsDiagram k)
  let dR : BrauerDiagram t (t + (k + k)) :=
    { inv := dR0.inv
      inv_involutive := dR0.inv_involutive
      inv_no_fixed := dR0.inv_no_fixed
      loops := l + dR0.loops }
  have hcz : ∀ (i : Fin t),
      (finSumFinEquiv (m := t) (n := 0)).symm i = Sum.inl i := fun i =>
    (Equiv.symm_apply_eq (finSumFinEquiv (m := t) (n := 0))).2 (Fin.ext rfl)
  have hcz' : ∀ (i : Fin t),
      (finSumFinEquiv (m := t) (n := 0)) (Sum.inl i) = i := fun _ => Fin.ext rfl
  have hdL_inl_inl : ∀ i : Fin t,
      dL.inv (Sum.inl (finSumFinEquiv (Sum.inl i))) = Sum.inr i := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz']
  have hdL_inl_inr : ∀ a : Fin (c + c),
      dL.inv (Sum.inl (finSumFinEquiv (Sum.inr a))) =
        Sum.inl (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c a))) := fun a => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, capsDiagram]
  have hdL_inr : ∀ i : Fin t,
      dL.inv (Sum.inr i) = Sum.inl (finSumFinEquiv (Sum.inl i)) := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz]
  have hdR_inl : ∀ i : Fin t,
      dR.inv (Sum.inl i) = Sum.inr (finSumFinEquiv (Sum.inl i)) := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz]
  have hdR_inr_inl : ∀ i : Fin t,
      dR.inv (Sum.inr (finSumFinEquiv (Sum.inl i))) = Sum.inl i := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz']
  have hdR_inr_inr : ∀ b : Fin (k + k),
      dR.inv (Sum.inr (finSumFinEquiv (Sum.inr b))) =
        Sum.inr (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k b))) := fun b => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, cupsDiagram]
  have hcyc : countCycles (BrauerDiagram.glueEquiv dL dR) = 0 := by
    apply BrauerDiagram.countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU,
        BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inr]
    | inr i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU,
        BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inl]
  ext x
  · change (stdDiagram t c k l).inv x =
      finSumFinEquiv.symm (traceEquiv (BrauerDiagram.glueEquiv dL dR) (finSumFinEquiv x))
    apply Eq.symm
    rw [Equiv.symm_apply_eq, traceEquiv_apply, follow_eq_iff]
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inr i)) ?_ (TracePath.stop ?_)
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inl_inl,
            BrauerDiagram.flipU_inl]
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inl, stdDiagram]
      | inr a =>
        apply TracePath.stop
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inl_inr, stdDiagram]
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inl i)) ?_ (TracePath.stop ?_)
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inr_inl,
            BrauerDiagram.flipU_inr]
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inr, stdDiagram]
      | inr b =>
        apply TracePath.stop
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inr_inr, stdDiagram]
  · change l = dL.loops + (l + dR0.loops) + countCycles (BrauerDiagram.glueEquiv dL dR) / 2
    rw [hcyc]
    change l = (0 + 0) + (l + (0 + 0)) + 0 / 2
    omega

/-! #### Factorization Existence (`exists_factor`) -/

/-- Any finite type with a fixed-point-free involution can be paired with `pairFlip k`
on `Fin (k + k)`. -/
theorem exists_pairEquiv_of_fpf_invol {α : Type*} [Finite α]
    (f : α → α) (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    ∃ (k : ℕ) (e : α ≃ Fin (k + k)), ∀ x, e (f x) = SelfDualPROP.pairFlip k (e x) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have haux : ∀ (n : ℕ) (s : Finset α), s.card = n → (hclosed : ∀ x ∈ s, f x ∈ s) →
      ∃ (k : ℕ) (e : {x // x ∈ s} ≃ Fin (k + k)),
        ∀ (x : {x // x ∈ s}),
          e ⟨f x.1, hclosed x.1 x.2⟩ = SelfDualPROP.pairFlip k (e x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · let e0 : {x // x ∈ (∅ : Finset α)} ≃ Fin (0 + 0) :=
          { toFun := fun x => nomatch x.2
            invFun := fun y => Fin.elim0 y
            left_inv := fun x => nomatch x.2
            right_inv := fun y => Fin.elim0 y }
        exact ⟨0, e0, fun x => nomatch x.2⟩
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
        have hs'_sub : ∀ x ∈ s', x ∈ s := fun x hx =>
          (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
        obtain ⟨k', e', he'⟩ := ih s'.card (by omega) s' rfl hclosed'
        let toF : {x // x ∈ s} → Fin ((k' + 1) + (k' + 1)) := fun x =>
          if h1 : x.1 = a then ⟨k' + k', by omega⟩
          else if h2 : x.1 = f a then ⟨k' + k' + 1, by omega⟩
          else ⟨(e' ⟨x.1, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, x.2⟩⟩⟩).val,
            by have := (e' ⟨x.1, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, x.2⟩⟩⟩).isLt
               omega⟩
        let invF : Fin ((k' + 1) + (k' + 1)) → {x // x ∈ s} := fun y =>
          if h1 : y.val = k' + k' then ⟨a, ha⟩
          else if h2 : y.val = k' + k' + 1 then ⟨f a, hfa⟩
          else ⟨(e'.symm ⟨y.val, by omega⟩).1, hs'_sub _ (e'.symm ⟨y.val, by omega⟩).2⟩
        have hleft : Function.LeftInverse invF toF := by
          rintro ⟨x, hx⟩
          dsimp only [toF, invF]
          by_cases h1 : x = a
          · subst h1; simp
          · by_cases h2 : x = f a
            · subst h2; simp [h1]
            · have hx' : x ∈ s' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩
              have hlt : (e' ⟨x, hx'⟩).val < k' + k' := (e' ⟨x, hx'⟩).isLt
              simp only [h1, h2, ↓reduceDIte]
              have hn1 : (e' ⟨x, hx'⟩).val ≠ k' + k' := by omega
              have hn2 : (e' ⟨x, hx'⟩).val ≠ k' + k' + 1 := by omega
              simp only [hn1, hn2, ↓reduceDIte]
              apply Subtype.ext
              simp
        have hright : Function.RightInverse invF toF := by
          intro y
          dsimp only [toF, invF]
          by_cases h1 : y.val = k' + k'
          · simp only [h1, ↓reduceDIte]
            exact Fin.ext h1.symm
          · by_cases h2 : y.val = k' + k' + 1
            · have hneq : k' + k' + 1 ≠ k' + k' := by omega
              simp only [h2, hneq, hne_a, ↓reduceDIte]
              exact Fin.ext h2.symm
            · simp only [h1, h2, ↓reduceDIte]
              have hmem := (e'.symm ⟨y.val, by omega⟩).2
              have hne2 : (e'.symm ⟨y.val, by omega⟩).1 ≠ f a := (Finset.mem_erase.1 hmem).1
              have hne1 : (e'.symm ⟨y.val, by omega⟩).1 ≠ a :=
                (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).1
              simp only [hne1, hne2, ↓reduceDIte]
              apply Fin.ext
              simp
        refine ⟨k' + 1, { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright },
          ?_⟩
        rintro ⟨x, hx⟩
        dsimp only [Equiv.coe_fn_mk, toF]
        by_cases h1 : x = a
        · subst h1
          simp only [hne_a, ↓reduceDIte]
          apply Fin.ext
          simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
          split_ifs <;> omega
        · by_cases h2 : x = f a
          · subst h2
            simp only [hf, hne_a, ↓reduceDIte]
            apply Fin.ext
            simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
            split_ifs <;> omega
          · have hx' : x ∈ s' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩
            have hfx' : f x ∈ s' := hclosed' x hx'
            have hfx1 : f x ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hfx').2).1
            have hfx2 : f x ≠ f a := (Finset.mem_erase.1 hfx').1
            simp only [h1, h2, hfx1, hfx2, ↓reduceDIte]
            have hpair := congrArg Fin.val (he' ⟨x, hx'⟩)
            apply Fin.ext
            simpa [SelfDualPROP.pairFlip] using hpair
  obtain ⟨k, e, he⟩ := haux (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  let e' : α ≃ Fin (k + k) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans e
  refine ⟨k, e', fun x => ?_⟩
  simpa [e'] using he ⟨x, Finset.mem_univ x⟩

/-- A factorization of a Brauer diagram `d : BrauerDiagram m n` into
`ofEquiv σ ≫ stdDiagram t c k d.loops ≫ ofEquiv τ`. -/
structure BrauerFactor {m n : ℕ} (d : BrauerDiagram m n) where
  t : ℕ
  c : ℕ
  k : ℕ
  σ : Fin m ≃ Fin (t + (c + c))
  τ : Fin (t + (k + k)) ≃ Fin n
  eq : d = BrauerDiagram.comp (BrauerDiagram.ofEquiv σ)
    (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ))

theorem exists_factor {m n : ℕ} (d : BrauerDiagram m n) : Nonempty (BrauerFactor d) := by
  classical
  let TL := { i : Fin m // (d.inv (Sum.inl i)).isRight }
  let CL := { i : Fin m // (d.inv (Sum.inl i)).isLeft }
  let TR := { j : Fin n // (d.inv (Sum.inr j)).isLeft }
  let KR := { j : Fin n // (d.inv (Sum.inr j)).isRight }
  -- Bijection `TL ≃ TR` induced by `d.inv`.
  have hTL_inv : ∀ i : TL, ∃ j : Fin n, d.inv (Sum.inl i.1) = Sum.inr j := by
    rintro ⟨i, hi⟩
    cases h : d.inv (Sum.inl i) with
    | inl _ => simp [h] at hi
    | inr j => exact ⟨j, rfl⟩
  have hTR_inv : ∀ j : TR, ∃ i : Fin m, d.inv (Sum.inr j.1) = Sum.inl i := by
    rintro ⟨j, hj⟩
    cases h : d.inv (Sum.inr j) with
    | inl i => exact ⟨i, rfl⟩
    | inr _ => simp [h] at hj
  let toTR : TL → TR := fun i =>
    let j := Classical.choose (hTL_inv i)
    have hj : d.inv (Sum.inl i.1) = Sum.inr j := Classical.choose_spec (hTL_inv i)
    ⟨j, by
      have hback : d.inv (Sum.inr j) = Sum.inl i.1 := by rw [← hj, d.inv_involutive]
      simp [hback]⟩
  let toTL : TR → TL := fun j =>
    let i := Classical.choose (hTR_inv j)
    have hi : d.inv (Sum.inr j.1) = Sum.inl i := Classical.choose_spec (hTR_inv j)
    ⟨i, by
      have hback : d.inv (Sum.inl i) = Sum.inr j.1 := by rw [← hi, d.inv_involutive]
      simp [hback]⟩
  have htoTR_spec : ∀ i : TL, d.inv (Sum.inl i.1) = Sum.inr (toTR i).1 := fun i =>
    Classical.choose_spec (hTL_inv i)
  have htoTL_spec : ∀ j : TR, d.inv (Sum.inr j.1) = Sum.inl (toTL j).1 := fun j =>
    Classical.choose_spec (hTR_inv j)
  let eThrough : TL ≃ TR :=
    { toFun := toTR
      invFun := toTL
      left_inv := fun i => by
        apply Subtype.ext
        have h1 := htoTR_spec i
        have h2 := htoTL_spec (toTR i)
        rw [← h1, d.inv_involutive] at h2
        exact (Sum.inl.inj h2).symm
      right_inv := fun j => by
        apply Subtype.ext
        have h1 := htoTL_spec j
        have h2 := htoTR_spec (toTL j)
        rw [← h1, d.inv_involutive] at h2
        exact (Sum.inr.inj h2).symm }
  -- Fixed-point-free involution on `CL`.
  have hCL_inv : ∀ i : CL, ∃ i' : Fin m, d.inv (Sum.inl i.1) = Sum.inl i' := by
    rintro ⟨i, hi⟩
    cases h : d.inv (Sum.inl i) with
    | inl i' => exact ⟨i', rfl⟩
    | inr _ => simp [h] at hi
  let fCL : CL → CL := fun i =>
    let i' := Classical.choose (hCL_inv i)
    have hi' : d.inv (Sum.inl i.1) = Sum.inl i' := Classical.choose_spec (hCL_inv i)
    ⟨i', by
      have hback : d.inv (Sum.inl i') = Sum.inl i.1 := by rw [← hi', d.inv_involutive]
      simp [hback]⟩
  have hfCL_spec : ∀ i : CL, d.inv (Sum.inl i.1) = Sum.inl (fCL i).1 := fun i =>
    Classical.choose_spec (hCL_inv i)
  have hfCL_invol : ∀ i : CL, fCL (fCL i) = i := fun i => by
    apply Subtype.ext
    have h1 := hfCL_spec i
    have h2 := hfCL_spec (fCL i)
    rw [← h1, d.inv_involutive] at h2
    exact (Sum.inl.inj h2).symm
  have hfCL_ne : ∀ i : CL, fCL i ≠ i := fun i h => by
    have h1 := hfCL_spec i
    rw [h] at h1
    exact d.inv_no_fixed (Sum.inl i.1) h1
  -- Fixed-point-free involution on `KR`.
  have hKR_inv : ∀ j : KR, ∃ j' : Fin n, d.inv (Sum.inr j.1) = Sum.inr j' := by
    rintro ⟨j, hj⟩
    cases h : d.inv (Sum.inr j) with
    | inl _ => simp [h] at hj
    | inr j' => exact ⟨j', rfl⟩
  let fKR : KR → KR := fun j =>
    let j' := Classical.choose (hKR_inv j)
    have hj' : d.inv (Sum.inr j.1) = Sum.inr j' := Classical.choose_spec (hKR_inv j)
    ⟨j', by
      have hback : d.inv (Sum.inr j') = Sum.inr j.1 := by rw [← hj', d.inv_involutive]
      simp [hback]⟩
  have hfKR_spec : ∀ j : KR, d.inv (Sum.inr j.1) = Sum.inr (fKR j).1 := fun j =>
    Classical.choose_spec (hKR_inv j)
  have hfKR_invol : ∀ j : KR, fKR (fKR j) = j := fun j => by
    apply Subtype.ext
    have h1 := hfKR_spec j
    have h2 := hfKR_spec (fKR j)
    rw [← h1, d.inv_involutive] at h2
    exact (Sum.inr.inj h2).symm
  have hfKR_ne : ∀ j : KR, fKR j ≠ j := fun j h => by
    have h1 := hfKR_spec j
    rw [h] at h1
    exact d.inv_no_fixed (Sum.inr j.1) h1
  -- Enumerate `TL`, pair `CL`, pair `KR`.
  let t : ℕ := Fintype.card TL
  let eT : TL ≃ Fin t := Fintype.equivFin TL
  obtain ⟨c, eC, heC⟩ := exists_pairEquiv_of_fpf_invol fCL hfCL_invol hfCL_ne
  obtain ⟨k, eK, heK⟩ := exists_pairEquiv_of_fpf_invol fKR hfKR_invol hfKR_ne
  -- Split `Fin m ≃ TL ⊕ CL` and `Fin n ≃ TR ⊕ KR`.
  let splitL : Fin m ≃ TL ⊕ CL :=
    { toFun := fun i =>
        if h : (d.inv (Sum.inl i)).isRight then Sum.inl ⟨i, h⟩
        else Sum.inr ⟨i, by cases hd : d.inv (Sum.inl i) <;> simp [hd] at h ⊢⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        cases x with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ (d.inv (Sum.inl i.1)).isRight := by
            rcases i with ⟨i, hi⟩
            cases hd : d.inv (Sum.inl i) <;> simp [hd] at hi ⊢
          simp [hnot] }
  let splitR : Fin n ≃ TR ⊕ KR :=
    { toFun := fun j =>
        if h : (d.inv (Sum.inr j)).isLeft then Sum.inl ⟨j, h⟩
        else Sum.inr ⟨j, by cases hd : d.inv (Sum.inr j) <;> simp [hd] at h ⊢⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun j => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        cases x with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : ¬ (d.inv (Sum.inr j.1)).isLeft := by
            rcases j with ⟨j, hj⟩
            cases hd : d.inv (Sum.inr j) <;> simp [hd] at hj ⊢
          simp [hnot] }
  let σ : Fin m ≃ Fin (t + (c + c)) :=
    (splitL.trans (Equiv.sumCongr eT eC)).trans finSumFinEquiv
  let τ : Fin (t + (k + k)) ≃ Fin n :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (eT.symm.trans eThrough) eK.symm)).trans
      splitR.symm
  refine ⟨⟨t, c, k, σ, τ, ?_⟩⟩
  rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]
  ext x
  · cases x with
    | inl i =>
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      by_cases hR : (d.inv (Sum.inl i)).isRight
      · have hσ : σ i = finSumFinEquiv (Sum.inl (eT ⟨i, hR⟩)) := by
          simp [σ, splitL, hR]
        rw [hσ]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hτ : τ (finSumFinEquiv (Sum.inl (eT ⟨i, hR⟩))) = (eThrough ⟨i, hR⟩).1 := by
          simp [τ, splitR]
        rw [hτ]
        exact htoTR_spec ⟨i, hR⟩
      · have hL : (d.inv (Sum.inl i)).isLeft := by
          cases hd : d.inv (Sum.inl i) <;> simp [hd] at hR ⊢
        have hσ : σ i = finSumFinEquiv (Sum.inr (eC ⟨i, hL⟩)) := by
          simp [σ, splitL, hR]
        rw [hσ]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hσ_symm : σ.symm (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c (eC ⟨i, hL⟩)))) =
            (fCL ⟨i, hL⟩).1 := by
          rw [← heC ⟨i, hL⟩]
          simp [σ, splitL]
        rw [hσ_symm]
        exact hfCL_spec ⟨i, hL⟩
    | inr j =>
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      by_cases hL : (d.inv (Sum.inr j)).isLeft
      · have hτ_symm : τ.symm j = finSumFinEquiv (Sum.inl (eT (eThrough.symm ⟨j, hL⟩))) := by
          simp [τ, splitR, hL]
        rw [hτ_symm]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hσ_symm : σ.symm (finSumFinEquiv (Sum.inl (eT (eThrough.symm ⟨j, hL⟩)))) =
            (eThrough.symm ⟨j, hL⟩).1 := by
          simp [σ, splitL]
        rw [hσ_symm]
        exact htoTL_spec ⟨j, hL⟩
      · have hR : (d.inv (Sum.inr j)).isRight := by
          cases hd : d.inv (Sum.inr j) <;> simp [hd] at hL ⊢
        have hτ_symm : τ.symm j = finSumFinEquiv (Sum.inr (eK ⟨j, hR⟩)) := by
          simp [τ, splitR, hL]
        rw [hτ_symm]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hτ : τ (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k (eK ⟨j, hR⟩)))) =
            (fKR ⟨j, hR⟩).1 := by
          rw [← heK ⟨j, hR⟩]
          simp [τ, splitR]
        rw [hτ]
        exact hfKR_spec ⟨j, hR⟩
  · rfl

/-! #### Factorization Interpretation & Invariance (`interpFactor_eq`) -/

/-- Interpret a factorization `F : BrauerFactor d` in any `SelfDualPROP P`. -/
def interpFactor (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} {d : BrauerDiagram m n}
    (F : BrauerFactor d) : P.Hom m n :=
  P.comp (PermPROP.elimMap P F.σ)
    (P.comp (stdHom P F.t F.c F.k d.loops) (PermPROP.elimMap P F.τ))

/-- Invariance of `interpFactor`: any two factorizations of the same Brauer diagram evaluate to
the exact same morphism in every `SelfDualPROP P`. -/
theorem interpFactor_eq (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} {d : BrauerDiagram m n}
    (F₁ F₂ : BrauerFactor d) : interpFactor P F₁ = interpFactor P F₂ := by
  classical
  -- Step 1: Show `F₁.t = F₂.t`, `F₁.c = F₂.c`, `F₁.k = F₂.k`.
  have hcount : ∀ (F : BrauerFactor d),
      F.t = Fintype.card { i : Fin m // (d.inv (Sum.inl i)).isRight } := by
    intro F
    have hmem : ∀ i : Fin m, (d.inv (Sum.inl i)).isRight ↔
        (finSumFinEquiv.symm (F.σ i)).isLeft := by
      intro i
      have hd := congrArg (fun b : BrauerDiagram m n => b.inv (Sum.inl i)) F.eq
      rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp] at hd
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply] at hd
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (F.σ i)
      rw [← hz, Equiv.symm_apply_apply]
      rw [← hz] at hd
      cases z with
      | inl a => simp [stdDiagram] at hd; simp [hd]
      | inr a => simp [stdDiagram] at hd; simp [hd]
    have hex : ∀ x : { i : Fin m // (d.inv (Sum.inl i)).isRight },
        ∃ a : Fin F.t, F.σ x.1 = finSumFinEquiv (Sum.inl a) := by
      rintro ⟨i, hi⟩
      have hL := (hmem i).1 hi
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (F.σ i)
      rw [← hz, Equiv.symm_apply_apply] at hL
      cases z with
      | inl a => exact ⟨a, hz.symm⟩
      | inr _ => simp at hL
    let e : { i : Fin m // (d.inv (Sum.inl i)).isRight } ≃ Fin F.t :=
      { toFun := fun x => Classical.choose (hex x)
        invFun := fun a =>
          ⟨F.σ.symm (finSumFinEquiv (Sum.inl a)), (hmem _).2 (by simp)⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp only
          have hspec : F.σ x.1 = finSumFinEquiv (Sum.inl (Classical.choose (hex x))) :=
            Classical.choose_spec (hex x)
          rw [← hspec, Equiv.symm_apply_apply]
        right_inv := fun a => by
          let x : { i : Fin m // (d.inv (Sum.inl i)).isRight } :=
            ⟨F.σ.symm (finSumFinEquiv (Sum.inl a)), (hmem _).2 (by simp)⟩
          have hspec : F.σ x.1 = finSumFinEquiv (Sum.inl (Classical.choose (hex x))) :=
            Classical.choose_spec (hex x)
          have h1 : F.σ x.1 = finSumFinEquiv (Sum.inl a) := Equiv.apply_symm_apply F.σ _
          exact Sum.inl.inj (finSumFinEquiv.injective (hspec.symm.trans h1)) }
    exact (Fintype.card_fin F.t).symm.trans (Fintype.card_congr e.symm)
  have ht : F₁.t = F₂.t := (hcount F₁).trans (hcount F₂).symm
  have hm1 : m = F₁.t + (F₁.c + F₁.c) := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₁.σ
  have hm2 : m = F₂.t + (F₂.c + F₂.c) := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₂.σ
  have hn1 : F₁.t + (F₁.k + F₁.k) = n := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₁.τ
  have hn2 : F₂.t + (F₂.k + F₂.k) = n := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₂.τ
  have hc : F₁.c = F₂.c := by omega
  have hk : F₁.k = F₂.k := by omega
  rcases F₁ with ⟨t, c, k, σ₁, τ₁, heq₁⟩
  rcases F₂ with ⟨t₂, c₂, k₂, σ₂, τ₂, heq₂⟩
  dsimp only at ht hc hk
  subst ht; subst hc; subst hk
  -- Step 2: Set `α := σ₁.symm.trans σ₂` and `β := τ₂.trans τ₁.symm`.
  let α : Equiv.Perm (Fin (t + (c + c))) := σ₁.symm.trans σ₂
  let β : Equiv.Perm (Fin (t + (k + k))) := τ₂.trans τ₁.symm
  have hstd : stdDiagram t c k d.loops =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv α)
        (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv β)) := by
    have h := heq₁.symm.trans heq₂
    have hL := congrArg (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)) h
    have hR := congrArg (fun b => BrauerDiagram.comp b (BrauerDiagram.ofEquiv τ₁.symm)) hL
    have hLHS :
        BrauerDiagram.comp
            (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁)
                (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₁))))
            (BrauerDiagram.ofEquiv τ₁.symm) =
          stdDiagram t c k d.loops := by
      rw [← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv σ₁.symm),
        BrauerDiagram.ofEquiv_trans, Equiv.symm_trans_self]
      change BrauerDiagram.comp
          (BrauerDiagram.comp (BrauerDiagram.id _)
            (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₁)))
          (BrauerDiagram.ofEquiv τ₁.symm) = stdDiagram t c k d.loops
      rw [BrauerDiagram.id_comp, BrauerDiagram.comp_assoc, BrauerDiagram.ofEquiv_trans,
        Equiv.self_trans_symm]
      exact BrauerDiagram.comp_id _
    have hRHS :
        BrauerDiagram.comp
            (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₂)
                (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₂))))
            (BrauerDiagram.ofEquiv τ₁.symm) =
          BrauerDiagram.comp (BrauerDiagram.ofEquiv α)
            (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv β)) := by
      rw [← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv σ₁.symm),
        BrauerDiagram.ofEquiv_trans, BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc,
        BrauerDiagram.ofEquiv_trans]
    exact hLHS.symm.trans (hR.trans hRHS)
  -- Step 3: Extract `α = finEquivTensor α_t α_c` and `β = finEquivTensor α_t.symm β_k`
  -- with `α_c` commuting with `pairFlip c` and `β_k` commuting with `pairFlip k`.
  have hstd_inv : ∀ x,
      (stdDiagram t c k d.loops).inv x =
        Equiv.sumCongr α.symm β
          ((stdDiagram t c k d.loops).inv (Equiv.sumCongr α β.symm x)) := by
    intro x
    have hx := congrArg (fun b => b.inv x) hstd
    rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp] at hx
    simpa [Equiv.trans_apply] using hx
  -- For `i : Fin t`, `α (inl i)` must be `inl (α_t i)` and `β (inl (α_t i)) = inl i`.
  have hα_inl : ∀ i : Fin t, ∃ i' : Fin t, α (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl i') ∧ β (finSumFinEquiv (Sum.inl i')) =
      finSumFinEquiv (Sum.inl i) := by
    intro i
    have hi := hstd_inv (Sum.inl (finSumFinEquiv (Sum.inl i)))
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk] at hi
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (α (finSumFinEquiv (Sum.inl i)))
    rw [← hz, Equiv.symm_apply_apply] at hi
    cases z with
    | inl i' =>
      simp only [Sum.map_inr, Sum.inr.injEq] at hi
      exact ⟨i', hz.symm, hi.symm⟩
    | inr a => simp at hi
  let α_t_fun : Fin t → Fin t := fun i => Classical.choose (hα_inl i)
  have hα_t_spec : ∀ i : Fin t,
      α (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (α_t_fun i)) ∧
      β (finSumFinEquiv (Sum.inl (α_t_fun i))) = finSumFinEquiv (Sum.inl i) := fun i =>
    Classical.choose_spec (hα_inl i)
  have hα_t_inj : Function.Injective α_t_fun := by
    intro i₁ i₂ h
    have h1 := (hα_t_spec i₁).1
    have h2 := (hα_t_spec i₂).1
    rw [h] at h1
    exact Sum.inl.inj (finSumFinEquiv.injective (α.injective (h1.trans h2.symm)))
  let α_t : Equiv.Perm (Fin t) := Equiv.ofBijective α_t_fun
    (Finite.injective_iff_bijective.1 hα_t_inj)
  have hα_inl_eq : ∀ i : Fin t, α (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (α_t i)) := fun i => (hα_t_spec i).1
  have hβ_inl_eq : ∀ j : Fin t, β (finSumFinEquiv (Sum.inl j)) =
      finSumFinEquiv (Sum.inl (α_t.symm j)) := fun j => by
    have happ : α_t_fun (α_t.symm j) = j := α_t.apply_symm_apply j
    have h2 := (hα_t_spec (α_t.symm j)).2
    rwa [happ] at h2
  -- Since `α` preserves `inl (Fin t)`, it preserves `inr (Fin (c + c))`.
  have hα_inr : ∀ a : Fin (c + c), ∃ a' : Fin (c + c),
      α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr a') := by
    intro a
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (α (finSumFinEquiv (Sum.inr a)))
    cases z with
    | inl j =>
      have hcontra := hα_inl_eq (α_t.symm j)
      simp only [Equiv.apply_symm_apply] at hcontra
      have heq := α.injective (hz.symm.trans hcontra.symm)
      have hsum := finSumFinEquiv.injective heq
      cases hsum
    | inr a' => exact ⟨a', hz.symm⟩
  let α_c_fun : Fin (c + c) → Fin (c + c) := fun a => Classical.choose (hα_inr a)
  have hα_c_spec : ∀ a : Fin (c + c),
      α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (α_c_fun a)) := fun a =>
    Classical.choose_spec (hα_inr a)
  have hα_c_inj : Function.Injective α_c_fun := by
    intro a₁ a₂ h
    have h1 := hα_c_spec a₁
    have h2 := hα_c_spec a₂
    rw [h] at h1
    exact Sum.inr.inj (finSumFinEquiv.injective (α.injective (h1.trans h2.symm)))
  let α_c : Equiv.Perm (Fin (c + c)) := Equiv.ofBijective α_c_fun
    (Finite.injective_iff_bijective.1 hα_c_inj)
  have hα_eq : α = finEquivTensor α_t α_c := by
    apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => rw [hα_inl_eq, BrauerDiagram.finEquivTensor_inl]
    | inr a => rw [hα_c_spec, BrauerDiagram.finEquivTensor_inr]; rfl
  -- Similarly `β` preserves `inr (Fin (k + k))`.
  have hβ_inr : ∀ b : Fin (k + k), ∃ b' : Fin (k + k),
      β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr b') := by
    intro b
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (β (finSumFinEquiv (Sum.inr b)))
    cases z with
    | inl j =>
      have hcontra := hβ_inl_eq (α_t j)
      simp only [Equiv.symm_apply_apply] at hcontra
      have heq := β.injective (hz.symm.trans hcontra.symm)
      have hsum := finSumFinEquiv.injective heq
      cases hsum
    | inr b' => exact ⟨b', hz.symm⟩
  let β_k_fun : Fin (k + k) → Fin (k + k) := fun b => Classical.choose (hβ_inr b)
  have hβ_k_spec : ∀ b : Fin (k + k),
      β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (β_k_fun b)) := fun b =>
    Classical.choose_spec (hβ_inr b)
  have hβ_k_inj : Function.Injective β_k_fun := by
    intro b₁ b₂ h
    have h1 := hβ_k_spec b₁
    have h2 := hβ_k_spec b₂
    rw [h] at h1
    exact Sum.inr.inj (finSumFinEquiv.injective (β.injective (h1.trans h2.symm)))
  let β_k : Equiv.Perm (Fin (k + k)) := Equiv.ofBijective β_k_fun
    (Finite.injective_iff_bijective.1 hβ_k_inj)
  have hβ_eq : β = finEquivTensor α_t.symm β_k := by
    apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => rw [hβ_inl_eq, BrauerDiagram.finEquivTensor_inl]
    | inr b => rw [hβ_k_spec, BrauerDiagram.finEquivTensor_inr]; rfl
  -- Show `α_c` commutes with `pairFlip c` and `β_k` commutes with `pairFlip k`.
  have hα_c_comm : ∀ a : Fin (c + c),
      α_c (SelfDualPROP.pairFlip c a) = SelfDualPROP.pairFlip c (α_c a) := by
    intro a
    have ha := hstd_inv (Sum.inl (finSumFinEquiv (Sum.inr a)))
    have hαa : α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (α_c a)) := hα_c_spec a
    have hαp : α (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c a))) =
        finSumFinEquiv (Sum.inr (α_c (SelfDualPROP.pairFlip c a))) := hα_c_spec _
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, hαa, Sum.inl.injEq] at ha
    have ha' := congrArg α ha
    rw [Equiv.apply_symm_apply, hαp] at ha'
    exact Sum.inr.inj (finSumFinEquiv.injective ha')
  have hβ_k_comm : ∀ b : Fin (k + k),
      β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b) := by
    intro b
    have hβb : β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (β_k b)) := hβ_k_spec b
    have hβsymm : β.symm (finSumFinEquiv (Sum.inr (β_k b))) = finSumFinEquiv (Sum.inr b) := by
      rw [← hβb, Equiv.symm_apply_apply]
    have hb := hstd_inv (Sum.inr (finSumFinEquiv (Sum.inr (β_k b))))
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, hβsymm, Sum.inr.injEq] at hb
    have hβp : β (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k b))) =
        finSumFinEquiv (Sum.inr (β_k (SelfDualPROP.pairFlip k b))) := hβ_k_spec _
    rw [hβp] at hb
    exact (Sum.inr.inj (finSumFinEquiv.injective hb)).symm
  -- Step 4: Algebraic rewrite in `P`!
  have hσ2 : σ₂ = σ₁.trans α := by ext x; simp [α]
  have hτ2 : τ₂ = β.trans τ₁ := by ext x; simp [β]
  simp only [interpFactor, hσ2, hτ2, permElimMap_trans, hα_eq, hβ_eq, permElimMap_tensor]
  have hmid :
      P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
        (P.comp (stdHom P t c k d.loops)
          (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))) =
      stdHom P t c k d.loops := by
    have hcaps : P.comp (PermPROP.elimMap P α_c) (SelfDualPROP.caps P c) =
        SelfDualPROP.caps P c :=
      SelfDualPROP.caps_precomp_permHom_of_comm P α_c hα_c_comm
    have hcups : P.comp (SelfDualPROP.cups P k) (PermPROP.elimMap P β_k) =
        SelfDualPROP.cups P k :=
      SelfDualPROP.cups_comp_permHom_of_comm P β_k hβ_k_comm
    have hαt_cancel : P.comp (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_t.symm) = P.id t := by
      rw [← permElimMap_trans, Equiv.self_trans_symm, permElimMap_refl]
    have hL_split :
        P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.caps P c) =
          P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) := by
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have hR_split :
        P.tensor (PermPROP.elimMap P α_t.symm) (SelfDualPROP.cups P k) =
          P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0))
            (P.tensor (P.id t) (SelfDualPROP.cups P k)) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    unfold stdHom
    calc
      P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
          (P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
                (P.tensor (P.id t) (SelfDualPROP.cups P k))))
            (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k)))
          = P.comp
              (P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
                (P.tensor (P.id t) (SelfDualPROP.caps P c)))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
                (P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
                  (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k)))) := by
            simp only [P.assoc]
      _ = P.comp (P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.tensor (PermPROP.elimMap P α_t.symm) (SelfDualPROP.cups P k))) := by
            rw [P.tensor_comp, P.comp_id, hcaps, P.tensor_comp, P.id_comp, hcups]
      _ = P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
              (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0))
                (P.tensor (P.id t) (SelfDualPROP.cups P k)))) := by
            rw [hL_split, hR_split]
      _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp
              (P.comp
                (P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
                  (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops)))
                (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0)))
              (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
            simp only [P.assoc]
      _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
            rw [P.tensor_comp, P.comp_id, P.id_comp, P.tensor_comp, hαt_cancel, P.comp_id]
  calc
    P.comp (PermPROP.elimMap P σ₁)
        (P.comp (stdHom P t c k d.loops) (PermPROP.elimMap P τ₁))
        = P.comp (PermPROP.elimMap P σ₁)
            (P.comp
              (P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
                (P.comp (stdHom P t c k d.loops)
                  (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))))
              (PermPROP.elimMap P τ₁)) := by rw [hmid]
    _ = P.comp (P.comp (PermPROP.elimMap P σ₁)
            (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c)))
          (P.comp (stdHom P t c k d.loops)
            (P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))
              (PermPROP.elimMap P τ₁))) := by
          simp only [P.assoc]

/-- The canonical interpretation of any Brauer diagram `d : BrauerDiagram m n` in any
`SelfDualPROP P`. -/
noncomputable def elimMap (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) : P.Hom m n :=
  interpFactor P (Classical.choice (exists_factor d))

theorem elimMap_eq_interpFactor (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    {d : BrauerDiagram m n} (F : BrauerFactor d) : elimMap P d = interpFactor P F :=
  interpFactor_eq P (Classical.choice (exists_factor d)) F

theorem elimMap_ofEquiv (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} (e : Fin m ≃ Fin n) :
    elimMap P (BrauerDiagram.ofEquiv e) = PermPROP.elimMap P e := by
  let F : BrauerFactor (BrauerDiagram.ofEquiv e) :=
    { t := m
      c := 0
      k := 0
      σ := Equiv.refl (Fin m)
      τ := e
      eq := by
        have hstd : stdDiagram m 0 0 (BrauerDiagram.ofEquiv e).loops = BrauerDiagram.id m := by
          rw [stdDiagram_eq_stdHom]
          have h0 : BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0) =
              BrauerDiagram.id m := by
            simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id m)
          change BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))
            (BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))
              (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))) = BrauerDiagram.id m
          rw [h0]
          exact (BrauerDiagram.id_comp _).trans (BrauerDiagram.id_comp _)
        rw [hstd]
        change BrauerDiagram.ofEquiv e =
          BrauerDiagram.comp (BrauerDiagram.id m)
            (BrauerDiagram.comp (BrauerDiagram.id m) (BrauerDiagram.ofEquiv e))
        rw [BrauerDiagram.id_comp, BrauerDiagram.id_comp] }
  rw [elimMap_eq_interpFactor P F]
  simp only [interpFactor, F, permElimMap_refl, P.id_comp, stdHom, BrauerDiagram.ofEquiv,
    SelfDualPROP.caps, SelfDualPROP.loopPow, SelfDualPROP.cups]
  have h0 : P.tensor (P.id m) (P.id 0) = P.id m := by
    simpa [homCast_rfl] using P.tensor_zero_right (P.id m)
  rw [h0]
  exact (congrArg (fun f => P.comp f (PermPROP.elimMap P e))
    ((P.id_comp _).trans (P.id_comp _))).trans (P.id_comp _)

theorem elimMap_stdDiagram (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    elimMap P (stdDiagram t c k l) = stdHom P t c k l := by
  let F : BrauerFactor (stdDiagram t c k l) :=
    { t := t, c := c, k := k
      σ := Equiv.refl _
      τ := Equiv.refl _
      eq := by
        change stdDiagram t c k l =
          BrauerDiagram.comp (BrauerDiagram.id _)
            (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.id _))
        rw [BrauerDiagram.comp_id, BrauerDiagram.id_comp] }
  rw [elimMap_eq_interpFactor P F]
  simp only [interpFactor, F, permElimMap_refl, P.id_comp, P.comp_id]
  rfl

theorem elimMap_comp_ofEquiv (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (d : BrauerDiagram m k) (e : Fin k ≃ Fin l) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)) =
      P.comp (elimMap P d) (PermPROP.elimMap P e) := by
  obtain ⟨F⟩ := exists_factor d
  have hloops : (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)).loops = d.loops := by
    rw [BrauerDiagram.comp_ofEquiv]
  let F' : BrauerFactor (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)) :=
    { t := F.t, c := F.c, k := F.k
      σ := F.σ
      τ := F.τ.trans e
      eq := by
        rw [hloops, ← BrauerDiagram.ofEquiv_trans,
          ← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops),
          ← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv F.σ), ← F.eq] }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops, permElimMap_trans, P.assoc]

theorem elimMap_ofEquiv_comp (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (e : Fin m ≃ Fin k) (d : BrauerDiagram k l) :
    elimMap P (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d) =
      P.comp (PermPROP.elimMap P e) (elimMap P d) := by
  obtain ⟨F⟩ := exists_factor d
  have hloops : (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d).loops = d.loops := by
    rw [BrauerDiagram.ofEquiv_comp]
  let F' : BrauerFactor (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d) :=
    { t := F.t, c := F.c, k := F.k
      σ := e.trans F.σ
      τ := F.τ
      eq := by
        rw [hloops, ← BrauerDiagram.ofEquiv_trans, BrauerDiagram.comp_assoc, ← F.eq] }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops, permElimMap_trans, P.assoc]

/-! #### Universal Algebraic Reductions in Any `SelfDualPROP P` -/

theorem homCast_comp_left {P : PROP.{u}} {m₁ m₂ n k : ℕ} (hm : m₁ = m₂)
    (f : P.Hom m₁ n) (g : P.Hom n k) :
    P.comp (homCast hm rfl f) g = homCast hm rfl (P.comp f g) := by
  subst hm; rfl

theorem homCast_comp_right {P : PROP.{u}} {m n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : P.Hom m n) (g : P.Hom n k₁) :
    P.comp f (homCast rfl hk g) = homCast rfl hk (P.comp f g) := by
  subst hk; rfl

theorem homCast_id_comp {P : PROP.{u}} {a b c : ℕ} (h : a = b) (g : P.Hom b c) :
    P.comp (homCast rfl h (P.id a)) g = homCast h.symm rfl g := by
  subst h; exact P.id_comp g

theorem comp_homCast_id {P : PROP.{u}} {a b c : ℕ} (h : b = c) (f : P.Hom a b) :
    P.comp f (homCast rfl h (P.id b)) = homCast rfl h f := by
  subst h; exact P.comp_id f

theorem comp_homCast_id_both {P : PROP.{u}} {a b c d : ℕ} (h1 : c = b) (h2 : c = d)
    (f : P.Hom a b) :
    P.comp f (homCast h1 h2 (P.id c)) = homCast rfl (h1.symm.trans h2) f := by
  subst h1; subst h2; exact P.comp_id f

theorem homCast_id_comp_both {P : PROP.{u}} {a b c d : ℕ} (h1 : b = a) (h2 : b = c)
    (g : P.Hom c d) :
    P.comp (homCast h1 h2 (P.id b)) g = homCast (h2.symm.trans h1) rfl g := by
  subst h1; subst h2; exact P.id_comp g

theorem homCast_tensor_id_left {P : PROP.{u}} {a b m₂ n₂ : ℕ} (h : a = b) (f : P.Hom m₂ n₂) :
    P.tensor (P.id a) f = homCast (congrArg (· + m₂) h.symm) (congrArg (· + n₂) h.symm)
      (P.tensor (P.id b) f) := by
  subst h; rfl

theorem elimMap_castOrderIso (P : PROP.{u}) {a b : ℕ} (h : a = b) :
    PermPROP.elimMap P (Fin.castOrderIso h).toEquiv = homCast rfl h (P.id a) := by
  subst h
  have : (Fin.castOrderIso (rfl : a = a)).toEquiv = Equiv.refl (Fin a) := by ext x; rfl
  rw [this, permElimMap_refl, homCast_rfl]

theorem braid_zero_one (P : PROP.{u}) : P.braid 0 1 = P.id 1 := by
  rw [← permElimMap_braid, ← permElimMap_refl]
  congr 1
  apply Equiv.ext; rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => decide +revert

theorem braid_two_one_cap (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.braid 2 1) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) =
      P.tensor (SelfDualPROP.cap (P := P)) (P.id 1) := by
  have h := P.braid_natural (SelfDualPROP.cap (P := P)) (P.id 1)
  rw [braid_zero_one, P.comp_id] at h
  exact h.symm

theorem cup_cup_cap_mid (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)))
      (P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
        (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P)))) =
      SelfDualPROP.cup (P := P) := by
  have hL :
      P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)) =
        P.comp (SelfDualPROP.cup (P := P))
          (P.tensor (m₁ := 1) (P.id 1)
            (P.tensor (m₁ := 1) (P.id 1) (SelfDualPROP.cup (P := P)))) := by
    have h1 : P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)) =
        P.comp (P.tensor (SelfDualPROP.cup (P := P)) (P.id 0))
          (P.tensor (P.id 2) (SelfDualPROP.cup (P := P))) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    have h2 : P.tensor (SelfDualPROP.cup (P := P)) (P.id 0) = SelfDualPROP.cup (P := P) := by
      simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cup (P := P))
    have h3 : P.tensor (P.id 2) (SelfDualPROP.cup (P := P)) =
        P.tensor (P.id 1) (P.tensor (P.id 1) (SelfDualPROP.cup (P := P))) := by
      have ha := P.tensor_assoc (P.id 1) (P.id 1) (SelfDualPROP.cup (P := P))
      rw [P.tensor_id 1 1] at ha
      simpa [homCast_rfl] using ha
    rw [h1, h2, h3]
  have hR :
      P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
        (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P))) =
      P.tensor (P.id 1) (P.tensor (SelfDualPROP.cap (P := P)) (P.id 1)) := by
    have h3 : P.tensor (P.id 2) (SelfDualPROP.cap (P := P)) =
        P.tensor (P.id 1) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) := by
      have ha := P.tensor_assoc (P.id 1) (P.id 1) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id 1 1] at ha
      simpa [homCast_rfl] using ha
    rw [h3, P.tensor_comp, P.id_comp, braid_two_one_cap]
  rw [hL, hR, P.assoc, P.tensor_comp, P.id_comp, SelfDualPROP.cup_cap, P.tensor_id 1 1, P.comp_id]

theorem stdHom_comp_symm (P : PROP.{u}) [SelfDualPROP P] {t c k l : ℕ}
    (α_t : Equiv.Perm (Fin t)) (β_k : Equiv.Perm (Fin (k + k)))
    (hβ : ∀ b, β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b)) :
    P.comp (stdHom P t c k l) (PermPROP.elimMap P (finEquivTensor α_t β_k)) =
      P.comp (PermPROP.elimMap P (finEquivTensor α_t (Equiv.refl (Fin (c + c)))))
        (stdHom P t c k l) := by
  have hcups : P.comp (SelfDualPROP.cups P k) (PermPROP.elimMap P β_k) =
      SelfDualPROP.cups P k :=
    SelfDualPROP.cups_comp_permHom_of_comm P β_k hβ
  have hL1 :
      P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.cups P k) =
        P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
          (P.tensor (P.id t) (SelfDualPROP.cups P k)) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hL2 :
      P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
        (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) =
      P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
        (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) := by
    rw [P.tensor_comp, P.id_comp, P.comp_id, P.tensor_comp, P.comp_id, P.id_comp]
  have hL3 :
      P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
        (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) =
      P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id (c + c)))
        (P.tensor (P.id t) (SelfDualPROP.caps P c)) := by
    rw [P.tensor_comp, P.id_comp, P.comp_id, P.tensor_comp, P.comp_id, P.id_comp]
  simp only [permElimMap_tensor, permElimMap_refl, stdHom]
  calc
    P.comp
        (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))))
        (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P β_k))
        = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
                (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P β_k)))) := by
          simp only [P.assoc]
    _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.cups P k))) := by
          rw [P.tensor_comp, P.id_comp, hcups]
    _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
          rw [hL1]; simp only [P.assoc]
    _ = P.comp
          (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
          rw [hL2]; simp only [P.assoc]
    _ = P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id (c + c)))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.tensor (P.id t) (SelfDualPROP.cups P k)))) := by
          rw [hL3]; simp only [P.assoc]

theorem stdHom_comp_loop (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.comp (stdHom P t c k l)
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.loop P)) =
      stdHom P t c k (l + 1) := by
  unfold stdHom
  rw [P.assoc, P.assoc, ← scalar_comm_right P (SelfDualPROP.loop P)
    (P.tensor (P.id t) (SelfDualPROP.cups P k)),
    ← P.assoc (P.tensor (P.id t) (SelfDualPROP.loopPow P l)), P.tensor_comp, P.id_comp]
  rfl

theorem stdHom_comp_cup (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.comp (stdHom P t c k l)
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
      P.comp (stdHom P t c (k + 1) l)
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k + 1) + (k + 1)) = (t + (k + k)) + 2)).toEquiv) := by
  have hcups_step :
      P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
      homCast rfl (by omega : t + ((k + 1) + (k + 1)) = (t + (k + k)) + 2)
        (P.tensor (P.id t) (SelfDualPROP.cups P (k + 1))) := by
    have ha := P.tensor_assoc (P.id t) (SelfDualPROP.cups P k) (SelfDualPROP.cup (P := P))
    have hL : P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (SelfDualPROP.cup (P := P)) := by
      have h0 : P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (P.id 0) =
          P.tensor (P.id t) (SelfDualPROP.cups P k) := by
        simpa [homCast_rfl] using P.tensor_zero_right (P.tensor (P.id t) (SelfDualPROP.cups P k))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hL]
    have hsucc : SelfDualPROP.cups P (k + 1) =
        homCast (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
          (P.tensor (SelfDualPROP.cups P k) (SelfDualPROP.cup (P := P))) := rfl
    rw [hsucc, PermPROP.homCast_tensor_right, homCast_trans]
    rw [← ha, homCast_trans, homCast_rfl]
  unfold stdHom
  rw [P.assoc, P.assoc, hcups_step, elimMap_castOrderIso, comp_homCast_id,
    homCast_comp_right, homCast_comp_right]

theorem stdHom_cap_case1 (P : PROP.{u}) [SelfDualPROP P] (t c k' l : ℕ) :
    P.comp (stdHom P t c (k' + 1) l)
      (P.comp
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv)
        (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      stdHom P t c k' (l + 1) := by
  have h1 := stdHom_comp_cup P t c k' l
  have hstep :
      P.comp (stdHom P t c (k' + 1) l)
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv) =
      P.comp (stdHom P t c k' l)
        (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))) :=
    h1.symm
  rw [← P.assoc, hstep, P.assoc, P.tensor_comp, P.id_comp]
  exact stdHom_comp_loop P t c k' l

theorem stdHom_cap_case2 (P : PROP.{u}) [SelfDualPROP P] (t c k' l : ℕ) :
    let eA : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + (k' + k')) + 4) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin ((t + (k' + k')) + 4) ≃ Fin ((t + (k' + k')) + (1 + (2 + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eC : Fin ((t + (k' + k')) + (1 + (1 + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₂ : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
      ((eA.trans eB).trans
        (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
          (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC
    P.comp (stdHom P t c (k' + 2) l)
      (P.comp (PermPROP.elimMap P π₂)
        (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P)))) =
      stdHom P t c (k' + 1) l := by
  intro eA eB eC π₂
  let e1 : Fin (t + ((k' + 1) + (k' + 1))) ≃ Fin ((t + (k' + k')) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let e2 : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  have hcup1 := stdHom_comp_cup P t c k' l
  have hcup2 := stdHom_comp_cup P t c (k' + 1) l
  have h2cups :
      P.comp (stdHom P t c (k' + 2) l) (PermPROP.elimMap P eA) =
        P.comp (stdHom P t c k' l)
          (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k')))
            (P.tensor (m₁ := 0) (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)))) := by
    have heA : eA = e2.trans (finEquivTensor e1 (Equiv.refl (Fin 2))) := by
      apply Equiv.ext; intro x
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (e2 x)
      rw [Equiv.trans_apply, ← hz]
      cases z with
      | inl a =>
        rw [BrauerDiagram.finEquivTensor_inl]
        apply Fin.ext
        have h1 : x.val = a.val := by
          have := congrArg Fin.val hz
          simpa [e2, finSumFinEquiv_apply_left] using this.symm
        simp [eA, e1, h1]
      | inr b =>
        rw [BrauerDiagram.finEquivTensor_inr]
        apply Fin.ext
        have h1 : x.val = (t + ((k' + 1) + (k' + 1))) + b.val := by
          have := congrArg Fin.val hz
          simpa [e2, finSumFinEquiv_apply_right] using this.symm
        simp [eA, h1]; omega
    rw [heA, permElimMap_trans, ← P.assoc, ← hcup2, P.assoc]
    have hslide :
        P.comp (P.tensor (m₁ := t + ((k' + 1) + (k' + 1)))
            (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cup (P := P)))
          (PermPROP.elimMap P (finEquivTensor e1 (Equiv.refl (Fin 2)))) =
        P.comp (PermPROP.elimMap P e1)
          (P.tensor (m₁ := (t + (k' + k')) + 2)
            (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cup (P := P))) := by
      rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp, P.comp_id]
      have h0 : P.tensor (PermPROP.elimMap P e1) (P.id 0) = PermPROP.elimMap P e1 := by
        simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P e1)
      conv_rhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hslide, ← P.assoc, ← hcup1, P.assoc]
    congr 1
    have ha := P.tensor_assoc (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))
      (SelfDualPROP.cup (P := P))
    have hL :
        P.comp (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
          (P.tensor (m₁ := (t + (k' + k')) + 2)
            (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
          (SelfDualPROP.cup (P := P)) := by
      have h0 : P.tensor (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))) (P.id 0) =
          P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)) := by
        simpa [homCast_rfl] using
          P.tensor_zero_right (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hL]
    simpa [homCast_rfl] using ha
  have hmid_cap :
      P.comp
        (PermPROP.elimMap P
          ((eB.trans (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
            (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC))
        (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P))) =
      P.comp
        (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k')))
          (P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
            (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P)))))
        (PermPROP.elimMap P e1.symm) := by
    have heC : eC = finEquivTensor e1.symm (Equiv.refl (Fin 2)) := by
      apply Equiv.ext; intro x
      apply Fin.ext
      rw [finEquivTensor_apply_val]
      simp only [eC, e1, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        Equiv.refl_apply]
      have hsymm : ∀ (a : Fin ((t + (k' + k')) + 2)),
          ((Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv.symm a).val =
          a.val := fun a => rfl
      split_ifs with h
      · rw [hsymm]
      · omega
    have hcap_slide :
        P.comp (PermPROP.elimMap P (finEquivTensor e1.symm (Equiv.refl (Fin 2))))
          (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P))) =
        P.comp (P.tensor (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cap (P := P)))
          (PermPROP.elimMap P e1.symm) := by
      rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.comp_id, P.id_comp]
      have h0 : P.tensor (PermPROP.elimMap P e1.symm) (P.id 0) = PermPROP.elimMap P e1.symm := by
        simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P e1.symm)
      conv_rhs => rw [← h0]
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have heB : eB = Equiv.refl _ := by ext x; rfl
    rw [heC, permElimMap_trans, P.assoc, hcap_slide, ← P.assoc, permElimMap_trans, heB,
      permElimMap_refl, P.id_comp, permElimMap_tensor, permElimMap_refl, permElimMap_tensor,
      permElimMap_refl, permElimMap_braid]
    congr 1
    have ha := P.tensor_assoc (P.id (t + (k' + k'))) (P.id 2) (SelfDualPROP.cap (P := P))
    rw [P.tensor_id] at ha
    have hcap_assoc : P.tensor (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cap (P := P)) =
        P.tensor (P.id (t + (k' + k'))) (P.tensor (P.id 2) (SelfDualPROP.cap (P := P))) := by
      simpa [homCast_rfl] using ha
    rw [hcap_assoc, P.tensor_comp, P.id_comp]
  have hπ2 : π₂ = eA.trans ((eB.trans
      (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
        (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC) := by
    ext x; rfl
  rw [hπ2, permElimMap_trans, P.assoc, hmid_cap, ← P.assoc, ← P.assoc, h2cups,
    P.assoc (stdHom P t c k' l), P.tensor_comp, P.id_comp, cup_cup_cap_mid, hcup1,
    P.assoc, ← permElimMap_trans, Equiv.self_trans_symm, permElimMap_refl, P.comp_id]

theorem stdHom_cap_case3 (P : PROP.{u}) [SelfDualPROP P] (t' c k' l : ℕ) :
    let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
      ((eA.trans
        (finEquivTensor (Equiv.refl (Fin t'))
          (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
        (eB.trans
          (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
        eC
    let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
      ((Fin.castOrderIso (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
        (Fin.castOrderIso (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
    P.comp (stdHom P (t' + 1) c (k' + 1) l)
      (P.comp (PermPROP.elimMap P π₃)
        (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      P.comp (stdHom P (t' + 1) c k' l) (PermPROP.elimMap P τ₃) := by
  intro eA eB eC π₃ τ₃
  let e1 : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let eSwap : Fin (((t' + 1) + (k' + k')) + 2) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
    finEquivTensor τ₃ (Equiv.refl (Fin 2))
  let eMid : Fin (((t' + 1) + (k' + k')) + 2) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  have hπ3_eq : π₃ = (e1.trans eSwap).trans
      ((eMid.trans
        (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1))).trans eC) := by
    apply Equiv.ext; intro x
    simp only [π₃, eA, eB, eC, e1, eSwap, eMid, τ₃, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
      Fin.castOrderIso_apply]
    congr 1; congr 1
    apply Fin.ext
    have hcast : ∀ (u : Fin ((t' + 1) + ((k' + 1) + (k' + 1)))),
        (finEquivTensor (Equiv.refl (Fin t'))
          (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2)))
          (Fin.cast (by omega) u)).val =
        (finEquivTensor
          (((Fin.castOrderIso
              (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
            (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
            (Fin.castOrderIso
              (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv)
          (Equiv.refl (Fin 2))
          (Fin.cast (by omega) u)).val := by
      intro u
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective
        (Fin.cast (by omega) u : Fin (((t' + 1) + (k' + k')) + 2))
      rw [← hz]
      cases z with
      | inl a =>
        rw [BrauerDiagram.finEquivTensor_inl]
        obtain ⟨z2, hz2⟩ := finSumFinEquiv.surjective
          ((Fin.castOrderIso
            (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv a)
        rw [Equiv.trans_apply, Equiv.trans_apply, ← hz2]
        cases z2 with
        | inl i =>
          rw [BrauerDiagram.finEquivTensor_inl]
          have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
              finSumFinEquiv (Sum.inl i) := by
            apply Fin.ext
            have h1 := congrArg Fin.val hz
            have h2 := congrArg Fin.val hz2
            simp [finSumFinEquiv_apply_left] at h1 h2
            simp [h1, h2]
          rw [hu, BrauerDiagram.finEquivTensor_inl]
          simp
        | inr w =>
          rw [BrauerDiagram.finEquivTensor_inr]
          have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl w))) := by
            apply Fin.ext
            have h1 := congrArg Fin.val hz
            have h2 := congrArg Fin.val hz2
            simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h1 h2
            simp [h1, h2]
          rw [hu, BrauerDiagram.finEquivTensor_inr, BrauerDiagram.finEquivTensor_inl]
          simp
      | inr b =>
        rw [BrauerDiagram.finEquivTensor_inr]
        have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
            finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b))) := by
          apply Fin.ext
          have h1 := congrArg Fin.val hz
          simp [finSumFinEquiv_apply_right] at h1
          simp; omega
        rw [hu, BrauerDiagram.finEquivTensor_inr, BrauerDiagram.finEquivTensor_inr]
        simp; omega
    simpa [Fin.val_cast] using hcast x
  have hcup := stdHom_comp_cup P (t' + 1) c k' l
  have hslide :
      P.comp (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)))
        (PermPROP.elimMap P eSwap) =
      P.comp (PermPROP.elimMap P τ₃)
        (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P))) := by
    rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp, P.comp_id]
    have h0 : P.tensor (PermPROP.elimMap P τ₃) (P.id 0) = PermPROP.elimMap P τ₃ := by
      simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P τ₃)
    conv_rhs => rw [← h0]
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hsnake :
      P.comp (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)))
        (P.comp
          (PermPROP.elimMap P
            ((eMid.trans
              (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1))).trans eC))
          (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      P.id ((t' + 1) + (k' + k')) := by
    have hcast_n : (t' + 1) + (k' + k') = (t' + (k' + k')) + 1 := by omega
    have hcup_assoc :
        homCast hcast_n (by omega : ((t' + 1) + (k' + k')) + 2 = (t' + (k' + k')) + (1 + 2))
          (P.tensor (m₁ := (t' + 1) + (k' + k'))
            (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.id (t' + (k' + k'))) (P.tensor (P.id 1) (SelfDualPROP.cup (P := P))) := by
      have ha := P.tensor_assoc (P.id (t' + (k' + k'))) (P.id 1) (SelfDualPROP.cup (P := P))
      rw [P.tensor_id] at ha
      have h1 := homCast_tensor_id_left hcast_n (SelfDualPROP.cup (P := P))
      rw [h1, homCast_trans, ha]
    have hcap_assoc :
        homCast (by omega : ((t' + 1) + (k' + k')) + 2 = (t' + (k' + k')) + (1 + 2)) hcast_n
          (P.tensor (m₁ := (t' + 1) + (k' + k')) (n₁ := (t' + 1) + (k' + k'))
            (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P))) =
        P.tensor (P.id (t' + (k' + k'))) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) := by
      have ha := P.tensor_assoc (P.id (t' + (k' + k'))) (P.id 1) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id] at ha
      have h1 := homCast_tensor_id_left hcast_n (SelfDualPROP.cap (P := P))
      rw [h1, homCast_trans, ha]
    have hcap' :
        P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)) =
          homCast (by omega : (t' + (k' + k')) + (1 + 2) = ((t' + 1) + (k' + k')) + 2)
            hcast_n.symm
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cap (P := P)))) := by
      rw [← hcap_assoc, homCast_trans, homCast_rfl]
    have hcup' :
        P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)) =
          homCast hcast_n.symm
            (by omega : (t' + (k' + k')) + (1 + 2) = ((t' + 1) + (k' + k')) + 2)
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cup (P := P)))) := by
      rw [← hcup_assoc, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (PermPROP.elimMap P eC)
            (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P))) =
          homCast rfl hcast_n.symm
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cap (P := P)))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcap', homCast_trans]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, homCast_comp_right, P.tensor_comp, P.id_comp,
      braid_two_one_cap, elimMap_castOrderIso, homCast_id_comp, homCast_trans, hcup',
      PermPROP.homCast_comp, P.tensor_comp, P.id_comp, SelfDualPROP.cup_cap, P.tensor_id]
    have hid_cast : ∀ {a b : ℕ} (h : a = b), homCast h h (P.id a) = P.id b := by
      rintro a _ rfl; rfl
    exact hid_cast hcast_n.symm
  rw [hπ3_eq, permElimMap_trans, permElimMap_trans, ← P.assoc, ← P.assoc,
    ← P.assoc (stdHom P (t' + 1) c (k' + 1) l), ← hcup, P.assoc (stdHom P (t' + 1) c k' l),
    hslide, ← P.assoc (stdHom P (t' + 1) c k' l), P.assoc (P.comp (stdHom P (t' + 1) c k' l) _),
    P.assoc (P.comp (stdHom P (t' + 1) c k' l) _),
    P.assoc (P.tensor (m₁ := (t' + 1) + (k' + k')) _ _), hsnake, P.comp_id]

theorem stdHom_cap_case4 (P : PROP.{u}) [SelfDualPROP P] (t' c k l : ℕ) :
    let eA : Fin ((t' + 2) + (k + k)) ≃ Fin (t' + (2 + (k + k))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin (t' + ((k + k) + 2)) ≃ Fin ((t' + (k + k)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₄ : Fin ((t' + 2) + (k + k)) ≃ Fin ((t' + (k + k)) + 2) :=
      (eA.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (k + k)))).trans eB
    let eL1 : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + (2 + (c + c))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eL2 : Fin (t' + ((c + c) + 2)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let σ₄ : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
      (eL1.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (c + c)))).trans eL2
    P.comp (stdHom P (t' + 2) c k l)
      (P.comp (PermPROP.elimMap P π₄)
        (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))) =
      P.comp (PermPROP.elimMap P σ₄) (stdHom P t' (c + 1) k l) := by
  intro eA eB π₄ eL1 eL2 σ₄
  have hstep1 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))
        (P.comp (PermPROP.elimMap P π₄)
          (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))) =
      P.comp (P.tensor (P.id t') (SelfDualPROP.cap (P := P)))
        (P.tensor (P.id t') (SelfDualPROP.cups P k)) := by
    have hcups_assoc :
        P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k) =
          homCast rfl (by omega : t' + (2 + (k + k)) = (t' + 2) + (k + k))
            (P.tensor (P.id t') (P.tensor (P.id 2) (SelfDualPROP.cups P k))) := by
      have ha := P.tensor_assoc (P.id t') (P.id 2) (SelfDualPROP.cups P k)
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hcap_assoc :
        P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)) =
          homCast (by omega : t' + ((k + k) + 2) = (t' + (k + k)) + 2) rfl
            (P.tensor (P.id t') (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P)))) := by
      have ha := P.tensor_assoc (P.id t') (P.id (k + k)) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hbn :
        P.comp (P.tensor (P.id 2) (SelfDualPROP.cups P k))
          (P.comp (P.braid 2 (k + k)) (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P)))) =
        P.comp (SelfDualPROP.cap (P := P)) (SelfDualPROP.cups P k) := by
      have h1 := P.braid_natural (P.id 2) (SelfDualPROP.cups P k)
      have hb20 : P.braid 2 0 = homCast rfl (Nat.zero_add 2).symm (P.id 2) := by
        rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
        congr 1; apply Equiv.ext; rintro ⟨i, hi⟩
        match i, hi with | 0, _ => decide +revert | 1, _ => decide +revert
      rw [hb20, homCast_id_comp] at h1
      rw [← P.assoc, h1, homCast_comp_left, P.tensor_comp, P.comp_id, P.id_comp]
      have h2 : P.tensor (SelfDualPROP.cups P k) (SelfDualPROP.cap (P := P)) =
          P.comp (P.tensor (P.id 0) (SelfDualPROP.cap (P := P)))
            (P.tensor (SelfDualPROP.cups P k) (P.id 0)) := by
        rw [P.tensor_comp, P.id_comp, P.comp_id]
      have h3 : P.tensor (SelfDualPROP.cups P k) (P.id 0) = SelfDualPROP.cups P k := by
        simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cups P k)
      have h4 := P.tensor_zero_left (SelfDualPROP.cap (P := P))
      rw [h2, h3, ← homCast_comp_left, h4]
    have hinner :
        P.comp (PermPROP.elimMap P eB)
            (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P))) =
          P.tensor (P.id t') (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcap_assoc, homCast_trans, homCast_rfl]
    rw [hcups_assoc, permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, elimMap_castOrderIso, homCast_id_comp,
      PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp, hbn,
      homCast_rfl, P.tensor_comp, P.id_comp]
  have hstep2 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
        (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))) =
      P.comp (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P)))
        (P.tensor (P.id t') (SelfDualPROP.loopPow P l)) :=
    scalar_comm_right P (SelfDualPROP.loopPow P l)
      (P.tensor (P.id t') (SelfDualPROP.cap (P := P)))
  have hstep3 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
        (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))) =
      P.comp (PermPROP.elimMap P σ₄) (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1))) := by
    have hcaps_succ : SelfDualPROP.caps P (c + 1) =
        homCast (by omega : (c + c) + 2 = (c + 1) + (c + 1)) (Nat.add_zero 0)
          (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P))) := rfl
    have hbn :
        P.comp (P.braid 2 (c + c))
          (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P))) =
        homCast rfl (Nat.zero_add 0).symm
          (P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c)) := by
      have h1 := P.braid_natural (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c)
      have hb00 : P.braid 0 0 = P.id 0 := by
        rw [← permElimMap_braid, ← permElimMap_refl]
        congr 1; apply Equiv.ext; intro x; exact x.elim0
      rw [hb00, P.comp_id] at h1
      exact h1.symm
    have hcaps_assoc :
        P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c) =
          homCast (by omega : t' + (2 + (c + c)) = (t' + 2) + (c + c)) rfl
            (P.tensor (P.id t') (P.tensor (P.id 2) (SelfDualPROP.caps P c))) := by
      have ha := P.tensor_assoc (P.id t') (P.id 2) (SelfDualPROP.caps P c)
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hL :
        P.comp (P.tensor (P.id 2) (SelfDualPROP.caps P c)) (SelfDualPROP.cap (P := P)) =
          P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c) := by
      have h0 : P.tensor (SelfDualPROP.cap (P := P)) (P.id 0) = SelfDualPROP.cap (P := P) := by
        simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cap (P := P))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have hinner :
        P.comp (PermPROP.elimMap P eL2) (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1))) =
          homCast rfl (by omega : t' + (0 + 0) = t' + 0)
            (P.tensor (P.id t')
              (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P)))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcaps_succ, PermPROP.homCast_tensor_right,
        homCast_trans]
    rw [hcaps_assoc, homCast_comp_left, P.tensor_comp, P.id_comp, hL, permElimMap_trans,
      permElimMap_trans, permElimMap_tensor, permElimMap_refl, permElimMap_braid, P.assoc, P.assoc,
      hinner, homCast_comp_right, P.tensor_comp, P.id_comp, hbn, PermPROP.homCast_tensor_right,
      homCast_trans, elimMap_castOrderIso, homCast_id_comp, homCast_trans]
  unfold stdHom
  calc
    P.comp
        (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))))
        (P.comp (PermPROP.elimMap P π₄)
          (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P))))
        = P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
              (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))
                (P.comp (PermPROP.elimMap P π₄)
                  (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))))) := by
          simp only [P.assoc]
    _ = P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
          (P.comp
            (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
              (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))))
            (P.tensor (P.id t') (SelfDualPROP.cups P k))) := by
          rw [hstep1]; simp only [P.assoc]
    _ = P.comp
          (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
            (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))))
          (P.comp (P.tensor (P.id t') (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t') (SelfDualPROP.cups P k))) := by
          rw [hstep2]; simp only [P.assoc]
    _ = P.comp (PermPROP.elimMap P σ₄)
          (P.comp (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1)))
            (P.comp (P.tensor (P.id t') (SelfDualPROP.loopPow P l))
              (P.tensor (P.id t') (SelfDualPROP.cups P k)))) := by
          rw [hstep3]; simp only [P.assoc]

/-! #### Hyperoctahedral Permutation Placement Helpers -/

theorem blockPerm_comm_pairFlip {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin (k + k)) :
    SelfDualPROP.blockPerm π (SelfDualPROP.pairFlip k x) =
      SelfDualPROP.pairFlip k (SelfDualPROP.blockPerm π x) := by
  have hx := x.isLt
  apply Fin.ext
  simp only [SelfDualPROP.blockPerm, SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
  by_cases h1 : x.val % 2 = 0
  · have hq : (x.val + 1) / 2 = x.val / 2 := by omega
    have hr : (x.val + 1) % 2 = 1 := by omega
    have hpar : (2 * (π ⟨x.val / 2, by omega⟩).val + 0) % 2 = 0 := by omega
    have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [h1, ↓reduceIte, hpar, hfin, hr]
  · have hq : (x.val - 1) / 2 = x.val / 2 := by omega
    have hr : (x.val - 1) % 2 = 0 := by omega
    have hpar : (2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 ≠ 0 := by omega
    have hfin : (⟨(x.val - 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [h1, ↓reduceIte, hpar, hfin, hr]
    omega

theorem flipPairsPerm_comm_pairFlip {k : ℕ} (s : Fin k → Bool) (x : Fin (k + k)) :
    SelfDualPROP.flipPairsPerm s (SelfDualPROP.pairFlip k x) =
      SelfDualPROP.pairFlip k (SelfDualPROP.flipPairsPerm s x) := by
  have hx := x.isLt
  apply Fin.ext
  rw [SelfDualPROP.flipPairsPerm_apply_val]
  have h1 := SelfDualPROP.flipPairsPerm_apply_val s x
  by_cases hp : x.val % 2 = 0
  · have hpf : (SelfDualPROP.pairFlip k x).val = x.val + 1 := by
      simp [SelfDualPROP.pairFlip, hp]
    have hq : (x.val + 1) / 2 = x.val / 2 := by omega
    have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [hpf, hfin]
    cases hs : s ⟨x.val / 2, by omega⟩ <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    · simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1, hp, ↓reduceIte]
    · have h1' : (SelfDualPROP.flipPairsPerm s x).val = x.val + 1 := by
        simpa [SelfDualPROP.pairFlip, hp] using h1
      have hodd : (x.val + 1) % 2 ≠ 0 := by omega
      simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1', hp, hodd, ↓reduceIte]
  · have hpf : (SelfDualPROP.pairFlip k x).val = x.val - 1 := by
      simp [SelfDualPROP.pairFlip, hp]
    have hq : (x.val - 1) / 2 = x.val / 2 := by omega
    have hfin : (⟨(x.val - 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [hpf, hfin]
    cases hs : s ⟨x.val / 2, by omega⟩ <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    · simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1, hp, ↓reduceIte]
    · have h1' : (SelfDualPROP.flipPairsPerm s x).val = x.val - 1 := by
        simpa [SelfDualPROP.pairFlip, hp] using h1
      have heven : (x.val - 1) % 2 = 0 := by omega
      simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1', hp, heven, ↓reduceIte]

theorem exists_pairFlip_comm_last1 {k' : ℕ} (u : Fin ((k' + 1) + (k' + 1))) :
    ∃ ρ : Equiv.Perm (Fin ((k' + 1) + (k' + 1))),
      (∀ x, ρ (SelfDualPROP.pairFlip (k' + 1) x) = SelfDualPROP.pairFlip (k' + 1) (ρ x)) ∧
      ρ u = ⟨k' + k', by omega⟩ := by
  have hu := u.isLt
  let b : Fin (k' + 1) := ⟨u.val / 2, by omega⟩
  let π : Equiv.Perm (Fin (k' + 1)) := Equiv.swap b ⟨k', by omega⟩
  let s : Fin (k' + 1) → Bool := fun j => if j.val = k' then decide (u.val % 2 = 1) else false
  let ρ : Equiv.Perm (Fin ((k' + 1) + (k' + 1))) :=
    (SelfDualPROP.blockPerm π).trans (SelfDualPROP.flipPairsPerm s)
  refine ⟨ρ, fun x => ?_, ?_⟩
  · simp only [ρ, Equiv.trans_apply, blockPerm_comm_pairFlip, flipPairsPerm_comm_pairFlip]
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u).val = 2 * k' + u.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      have hπ : π ⟨u.val / 2, by omega⟩ = ⟨k', by omega⟩ := Equiv.swap_apply_left b ⟨k', by omega⟩
      rw [hπ]
    have hq : (SelfDualPROP.blockPerm π u).val / 2 = k' := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u).val / 2, by omega⟩ = decide (u.val % 2 = 1) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u.val % 2 = 1
    · have hodd : (SelfDualPROP.blockPerm π u).val % 2 ≠ 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hodd]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

theorem exists_pairFlip_comm_last2 {k' : ℕ} (u₁ u₂ : Fin ((k' + 2) + (k' + 2)))
    (hne_blk : u₁.val / 2 ≠ u₂.val / 2) :
    ∃ ρ : Equiv.Perm (Fin ((k' + 2) + (k' + 2))),
      (∀ x, ρ (SelfDualPROP.pairFlip (k' + 2) x) = SelfDualPROP.pairFlip (k' + 2) (ρ x)) ∧
      ρ u₁ = ⟨k' + k' + 1, by omega⟩ ∧ ρ u₂ = ⟨k' + k' + 2, by omega⟩ := by
  have hu₁ := u₁.isLt
  have hu₂ := u₂.isLt
  let b₁ : Fin (k' + 2) := ⟨u₁.val / 2, by omega⟩
  let b₂ : Fin (k' + 2) := ⟨u₂.val / 2, by omega⟩
  have hbne : b₁ ≠ b₂ := fun h => hne_blk (congrArg Fin.val h)
  let π₁ : Equiv.Perm (Fin (k' + 2)) := Equiv.swap b₁ ⟨k', by omega⟩
  let b₂' : Fin (k' + 2) := π₁ b₂
  have hb2'_ne : b₂' ≠ ⟨k', by omega⟩ := by
    intro h
    have := π₁.injective (h.trans (Equiv.swap_apply_left b₁ ⟨k', by omega⟩).symm)
    exact hbne this.symm
  let π₂ : Equiv.Perm (Fin (k' + 2)) := Equiv.swap b₂' ⟨k' + 1, by omega⟩
  let π : Equiv.Perm (Fin (k' + 2)) := π₁.trans π₂
  have hπ1 : π b₁ = ⟨k', by omega⟩ := by
    simp only [π, Equiv.trans_apply, π₁, Equiv.swap_apply_left, π₂]
    exact Equiv.swap_apply_of_ne_of_ne hb2'_ne.symm
      (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)
  have hπ2 : π b₂ = ⟨k' + 1, by omega⟩ := by
    simp only [π, Equiv.trans_apply, π₂]
    exact Equiv.swap_apply_left b₂' ⟨k' + 1, by omega⟩
  let s : Fin (k' + 2) → Bool := fun j =>
    if j.val = k' then decide (u₁.val % 2 = 0)
    else if j.val = k' + 1 then decide (u₂.val % 2 = 1)
    else false
  let ρ : Equiv.Perm (Fin ((k' + 2) + (k' + 2))) :=
    (SelfDualPROP.blockPerm π).trans (SelfDualPROP.flipPairsPerm s)
  refine ⟨ρ, fun x => ?_, ?_, ?_⟩
  · simp only [ρ, Equiv.trans_apply, blockPerm_comm_pairFlip, flipPairsPerm_comm_pairFlip]
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u₁).val = 2 * k' + u₁.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      change 2 * (π b₁).val + u₁.val % 2 = 2 * k' + u₁.val % 2
      rw [hπ1]
    have hq : (SelfDualPROP.blockPerm π u₁).val / 2 = k' := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u₁).val / 2, by omega⟩ = decide (u₁.val % 2 = 0) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u₁.val % 2 = 0
    · have hev : (SelfDualPROP.blockPerm π u₁).val % 2 = 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hev]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u₂).val = 2 * (k' + 1) + u₂.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      change 2 * (π b₂).val + u₂.val % 2 = 2 * (k' + 1) + u₂.val % 2
      rw [hπ2]
    have hq : (SelfDualPROP.blockPerm π u₂).val / 2 = k' + 1 := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u₂).val / 2, by omega⟩ = decide (u₂.val % 2 = 1) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u₂.val % 2 = 1
    · have hodd : (SelfDualPROP.blockPerm π u₂).val % 2 ≠ 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hodd]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

theorem equiv_fix_last2 {n : ℕ} (g : Equiv.Perm (Fin (n + 2)))
    (h0 : g (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) = finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
    (h1 : g (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) = finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) :
    ∃ g₀ : Equiv.Perm (Fin n), g = finEquivTensor g₀ (Equiv.refl (Fin 2)) := by
  classical
  have hinl : ∀ i : Fin n, ∃ i' : Fin n,
      g (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl i') := by
    intro i
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (g (finSumFinEquiv (Sum.inl i)))
    cases z with
    | inl i' => exact ⟨i', hz.symm⟩
    | inr b =>
      rcases b with ⟨b, hb⟩
      match b, hb with
      | 0, _ =>
        have := finSumFinEquiv.injective (g.injective (hz.symm.trans h0.symm))
        cases this
      | 1, _ =>
        have := finSumFinEquiv.injective (g.injective (hz.symm.trans h1.symm))
        cases this
  let g₀_fun : Fin n → Fin n := fun i => Classical.choose (hinl i)
  have hg₀_spec : ∀ i : Fin n,
      g (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (g₀_fun i)) := fun i =>
    Classical.choose_spec (hinl i)
  have hg₀_inj : Function.Injective g₀_fun := by
    intro i₁ i₂ h
    have h₁ := hg₀_spec i₁
    have h₂ := hg₀_spec i₂
    rw [h] at h₁
    exact Sum.inl.inj (finSumFinEquiv.injective (g.injective (h₁.trans h₂.symm)))
  let g₀ : Equiv.Perm (Fin n) := Equiv.ofBijective g₀_fun (Finite.injective_iff_bijective.1 hg₀_inj)
  refine ⟨g₀, ?_⟩
  apply Equiv.ext; intro x
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
  cases z with
  | inl i => rw [hg₀_spec, BrauerDiagram.finEquivTensor_inl]; rfl
  | inr b =>
    rcases b with ⟨b, hb⟩
    rw [BrauerDiagram.finEquivTensor_inr]
    match b, hb with
    | 0, _ => exact h0
    | 1, _ => exact h1

/-! #### Generator Composition Lemmas for `elimMap` -/

theorem slide_cup_perm (Q : PROP.{u}) [SelfDualPROP Q] {a b : ℕ} (e : Fin a ≃ Fin b) :
    Q.comp (PermPROP.elimMap Q e) (Q.tensor (m₁ := b) (Q.id b) (SelfDualPROP.cup (P := Q))) =
      Q.comp (Q.tensor (m₁ := a) (Q.id a) (SelfDualPROP.cup (P := Q)))
        (PermPROP.elimMap Q (finEquivTensor e (Equiv.refl (Fin 2)))) := by
  rw [permElimMap_tensor, permElimMap_refl, Q.tensor_comp, Q.id_comp, Q.comp_id]
  have h0 : Q.tensor (PermPROP.elimMap Q e) (Q.id 0) = PermPROP.elimMap Q e := by
    simpa [homCast_rfl] using Q.tensor_zero_right (PermPROP.elimMap Q e)
  conv_lhs => rw [← h0]
  rw [Q.tensor_comp, Q.comp_id, Q.id_comp]

theorem slide_cap_perm (Q : PROP.{u}) [SelfDualPROP Q] {n : ℕ} (g₀ : Equiv.Perm (Fin n)) :
    Q.comp (PermPROP.elimMap Q (finEquivTensor g₀ (Equiv.refl (Fin 2))))
        (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) =
      Q.comp (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) (PermPROP.elimMap Q g₀) := by
  rw [permElimMap_tensor, permElimMap_refl, Q.tensor_comp, Q.comp_id, Q.id_comp]
  have h0 : Q.tensor (PermPROP.elimMap Q g₀) (Q.id 0) = PermPROP.elimMap Q g₀ := by
    simpa [homCast_rfl] using Q.tensor_zero_right (PermPROP.elimMap Q g₀)
  conv_rhs => rw [← h0]
  rw [Q.tensor_comp, Q.id_comp, Q.comp_id]

theorem cap_swap_last2 (Q : PROP.{u}) [SelfDualPROP Q] (n : ℕ) :
    Q.comp (PermPROP.elimMap Q (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))
        (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) =
      Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q)) := by
  rw [permElimMap_tensor, permElimMap_refl, permElimMap_braid, Q.tensor_comp, Q.id_comp,
    SelfDualPROP.cap_symm]

theorem elimMap_comp_id_tensor_loop (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.comp d
        (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.loop P)) := by
  obtain ⟨F⟩ := exists_factor d
  have hD : BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k (d.loops + 1))
          (BrauerDiagram.ofEquiv F.τ)) := by
    conv_lhs => rw [F.eq]
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc]
    have hslide := scalar_comm_right BrauerPROP.toPROP (SelfDualPROP.loop BrauerPROP.toPROP)
      (BrauerDiagram.ofEquiv F.τ)
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerPROP.toPROP.comp (BrauerDiagram.ofEquiv F.τ)
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loop BrauerPROP.toPROP)))) = _
    rw [← hslide]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerDiagram.id (F.t + (F.k + F.k)))
              (SelfDualPROP.loop BrauerPROP.toPROP))
            (BrauerDiagram.ofEquiv F.τ))) = _
    rw [← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops),
      stdDiagram_eq_stdHom, stdDiagram_eq_stdHom]
    have hstd := stdHom_comp_loop BrauerPROP.toPROP F.t F.c F.k d.loops
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerPROP.toPROP.comp (stdHom BrauerPROP.toPROP F.t F.c F.k d.loops)
            (BrauerPROP.toPROP.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerPROP.toPROP.id (F.t + (F.k + F.k)))
              (SelfDualPROP.loop BrauerPROP.toPROP)))
          (BrauerDiagram.ofEquiv F.τ)) = _
    rw [hstd]
  have hloops : (BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))).loops =
      d.loops + 1 := by
    rw [hD, BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]; rfl
  let F' : BrauerFactor (BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) :=
    { t := F.t, c := F.c, k := F.k, σ := F.σ, τ := F.τ, eq := by rw [hloops]; exact hD }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops]
  rw [P.assoc, P.assoc, ← scalar_comm_right P (SelfDualPROP.loop P) (PermPROP.elimMap P F.τ),
    ← P.assoc (stdHom P F.t F.c F.k d.loops), stdHom_comp_loop]

theorem elimMap_comp_id_tensor_cup (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.cup (P := P))) := by
  obtain ⟨F⟩ := exists_factor d
  let eCup : Fin (F.t + ((F.k + 1) + (F.k + 1))) ≃ Fin ((F.t + (F.k + F.k)) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let τ' : Fin (F.t + ((F.k + 1) + (F.k + 1))) ≃ Fin (n + 2) :=
    eCup.trans (finEquivTensor F.τ (Equiv.refl (Fin 2)))
  have hD : BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c (F.k + 1) d.loops) (BrauerDiagram.ofEquiv τ')) := by
    conv_lhs => rw [F.eq]
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc]
    have hsl := slide_cup_perm BrauerPROP.toPROP F.τ
    simp only [← ofEquiv_eq_permElimMap] at hsl
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerPROP.toPROP.comp (BrauerDiagram.ofEquiv F.τ)
            (BrauerPROP.toPROP.tensor (m₁ := n) (BrauerPROP.toPROP.id n)
              (SelfDualPROP.cup (P := BrauerPROP.toPROP))))) = _
    rw [hsl]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerDiagram.id (F.t + (F.k + F.k))) BrauerDiagram.cup)
            (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2)))))) = _
    rw [← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops)]
    have hstd := stdHom_comp_cup BrauerPROP.toPROP F.t F.c F.k d.loops
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at hstd
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerPROP.toPROP.comp (stdDiagram F.t F.c F.k d.loops)
            (BrauerPROP.toPROP.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerPROP.toPROP.id (F.t + (F.k + F.k)))
              (SelfDualPROP.cup (P := BrauerPROP.toPROP))))
          (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2))))) = _
    rw [hstd]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram F.t F.c (F.k + 1) d.loops)
            (BrauerDiagram.ofEquiv eCup))
          (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2))))) = _
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.ofEquiv_trans]
  have hloops :
      (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)).loops =
        d.loops := by
    rw [hD, BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]; rfl
  let F' : BrauerFactor
      (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)) :=
    { t := F.t, c := F.c, k := F.k + 1, σ := F.σ, τ := τ', eq := by rw [hloops]; exact hD }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops]
  rw [P.assoc, P.assoc, slide_cup_perm P F.τ, ← P.assoc (stdHom P F.t F.c F.k d.loops),
    stdHom_comp_cup P F.t F.c F.k d.loops, P.assoc, ← permElimMap_trans]

/-- Reduction helper for cap composition: given `π` agreeing with `τ` on the two cap ports,
the remaining `n` outputs factor through `g₀` which slides past `id n ⊗ cap`. -/
theorem elimMap_cap_reduce (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ π : Fin (t + (k + k)) ≃ Fin (n + 2))
    (h0 : π.symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
      τ.symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))
    (h1 : π.symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
      τ.symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)))
    (hbase : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv π))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (P.comp (stdHom P t c k l) (PermPROP.elimMap P π))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hg0 : (π.symm.trans τ) (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
      finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
    simp only [Equiv.trans_apply, h0, Equiv.apply_symm_apply]
  have hg1 : (π.symm.trans τ) (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
      finSumFinEquiv (Sum.inr ⟨1, by omega⟩) := by
    simp only [Equiv.trans_apply, h1, Equiv.apply_symm_apply]
  obtain ⟨g₀, hg⟩ := equiv_fix_last2 (π.symm.trans τ) hg0 hg1
  have hτ : τ = π.trans (finEquivTensor g₀ (Equiv.refl (Fin 2))) := by
    rw [← hg]; ext x; simp
  have hslB : BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivTensor g₀ (Equiv.refl (Fin 2))))
      (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap) =
      BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)
        (BrauerDiagram.ofEquiv g₀) := by
    have h := slide_cap_perm BrauerPROP.toPROP g₀
    simp only [← ofEquiv_eq_permElimMap] at h
    exact h
  rw [hτ, ← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    BrauerDiagram.comp_assoc (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv π)),
    hslB, ← BrauerDiagram.comp_assoc, elimMap_comp_ofEquiv, hbase]
  rw [elimMap_comp_ofEquiv, elimMap_comp_ofEquiv, elimMap_stdDiagram,
    P.assoc (P.comp (stdHom P t c k l) _), ← slide_cap_perm P g₀, ← P.assoc]

/-- Symmetry helper for cap composition: pre-conjugating `τ` by `(α_t ⊗ β_k)` preserves the goal. -/
theorem elimMap_cap_symm_step (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ : Fin (t + (k + k)) ≃ Fin (n + 2))
    (α_t : Equiv.Perm (Fin t)) (β_k : Equiv.Perm (Fin (k + k)))
    (hβ : ∀ b, β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b))
    (hsub : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv ((finEquivTensor α_t β_k).symm.trans τ)))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp
        (elimMap P
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv ((finEquivTensor α_t β_k).symm.trans τ))))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hτ : τ = (finEquivTensor α_t β_k).trans ((finEquivTensor α_t β_k).symm.trans τ) := by
    ext x; simp
  have hsymB : BrauerDiagram.comp (stdDiagram t c k l)
      (BrauerDiagram.ofEquiv (finEquivTensor α_t β_k)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivTensor α_t (Equiv.refl (Fin (c + c)))))
        (stdDiagram t c k l) := by
    have h := stdHom_comp_symm BrauerPROP.toPROP (c := c) (l := l) α_t β_k hβ
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
    exact h
  have hsymP := stdHom_comp_symm P (c := c) (l := l) α_t β_k hβ
  rw [hτ, ← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    hsymB, BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc, elimMap_ofEquiv_comp,
    ← BrauerDiagram.comp_assoc (stdDiagram t c k l), hsub,
    BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv _), elimMap_ofEquiv_comp, P.assoc]

/-- Swap helper for cap composition: swapping the last two ports via `id n ⊗ braid 1 1`
preserves the goal by `cap_symm`. -/
theorem elimMap_cap_swap_step (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ : Fin (t + (k + k)) ≃ Fin (n + 2))
    (hsub : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv
              (τ.trans (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp
        (elimMap P
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv
              (τ.trans (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1))))))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hswB : BrauerDiagram.comp
      (BrauerDiagram.ofEquiv (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))
      (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap) =
      BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap := by
    have h := cap_swap_last2 BrauerPROP.toPROP n
    simp only [← ofEquiv_eq_permElimMap] at h
    exact h
  rw [← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    BrauerDiagram.comp_assoc (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)),
    hswB] at hsub
  rw [hsub, elimMap_comp_ofEquiv, P.assoc, cap_swap_last2 P n]

/-- Helper: compose a normal-form diagram `stdDiagram ≫ ofEquiv τ` with `id n ⊗ cap`. -/
theorem elimMap_comp_id_tensor_cap (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m (n + 2)) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  obtain ⟨F⟩ := exists_factor d
  suffices hmain : ∀ (t c k l : ℕ) (τ : Fin (t + (k + k)) ≃ Fin (n + 2)),
      elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) by
    rw [F.eq, BrauerDiagram.comp_assoc, elimMap_ofEquiv_comp, elimMap_ofEquiv_comp,
      hmain F.t F.c F.k d.loops F.τ, P.assoc]
  intro t c k l τ
  let p₁ : Fin (n + 2) := finSumFinEquiv (Sum.inr ⟨0, by omega⟩)
  let p₂ : Fin (n + 2) := finSumFinEquiv (Sum.inr ⟨1, by omega⟩)
  have hpne : p₁ ≠ p₂ := by
    intro h
    have h1 := Sum.inr.inj (finSumFinEquiv.injective h)
    have h2 : (0 : ℕ) = 1 := congrArg Fin.val h1
    omega
  have hqne : τ.symm p₁ ≠ τ.symm p₂ := fun h => hpne (τ.symm.injective h)
  have hcard_eq : t + (k + k) = n + 2 := by
    simpa [Fintype.card_fin] using Fintype.card_congr τ
  cases hq1 : finSumFinEquiv.symm (τ.symm p₁) with
  | inr u₁ =>
    cases hq2 : finSumFinEquiv.symm (τ.symm p₂) with
    | inr u₂ =>
      have hu₁ : τ.symm p₁ = finSumFinEquiv (Sum.inr u₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hu₂ : τ.symm p₂ = finSumFinEquiv (Sum.inr u₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      have hune : u₁ ≠ u₂ := fun h => hqne (by rw [hu₁, hu₂, h])
      by_cases hsame : u₂ = SelfDualPROP.pairFlip k u₁
      · -- **Case 1**: Same cup (`k = k' + 1`).
        cases k with
        | zero => exact u₁.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₁⟩ := exists_pairFlip_comm_last1 u₁
          have hρ_u₂ : ρ u₂ = ⟨k' + k' + 1, by omega⟩ := by
            rw [hsame, hρ_comm, hρ_u₁]
            apply Fin.ext; simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
            split_ifs <;> omega
          apply elimMap_cap_symm_step P τ (Equiv.refl (Fin t)) ρ hρ_comm
          have hn_eq : t + (k' + k') = n := by omega
          subst hn_eq
          let π₁ : Fin (t + ((k' + 1) + (k' + 1))) ≃ Fin ((t + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          refine elimMap_cap_reduce P _ π₁ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply Fin.ext; simp [π₁, finSumFinEquiv_apply_right]
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply Fin.ext; simp [π₁, finSumFinEquiv_apply_right]; omega
          · have hB : BrauerDiagram.comp (stdDiagram t c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₁)
                  (BrauerDiagram.tensor (BrauerDiagram.id (t + (k' + k'))) BrauerDiagram.cap)) =
                stdDiagram t c k' (l + 1) := by
              have h := stdHom_cap_case1 BrauerPROP.toPROP t c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case1 P t c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_stdDiagram, ← hP, P.assoc]
      · -- **Case 2**: Two different cups (`k = k' + 2`).
        have hblk_ne : u₁.val / 2 ≠ u₂.val / 2 := by
          intro hdiv
          apply hsame
          apply Fin.ext
          have := u₁.isLt; have := u₂.isLt
          have hne_val : u₁.val ≠ u₂.val := fun h => hune (Fin.ext h)
          simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
          split_ifs <;> omega
        match k with
        | 0 => exact u₁.elim0
        | 1 =>
          have := u₁.isLt; have := u₂.isLt; omega
        | k' + 2 =>
          obtain ⟨ρ, hρ_comm, hρ_u₁, hρ_u₂⟩ := exists_pairFlip_comm_last2 u₁ u₂ hblk_ne
          apply elimMap_cap_symm_step P τ (Equiv.refl (Fin t)) ρ hρ_comm
          have hn_eq : t + ((k' + 1) + (k' + 1)) = n := by omega
          subst hn_eq
          let eA : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + (k' + k')) + 4) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin ((t + (k' + k')) + 4) ≃ Fin ((t + (k' + k')) + (1 + (2 + 1))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t + (k' + k')) + (1 + (1 + 2))) ≃
              Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₂ : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
            ((eA.trans eB).trans
              (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
                (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC
          refine elimMap_cap_reduce P _ π₂ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply π₂.injective
            rw [Equiv.apply_symm_apply]
            have h1 : (eA.trans eB) (finSumFinEquiv (Sum.inr ⟨k' + k' + 1, by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, eB, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
                Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd]
              omega
            simp only [π₂, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply π₂.injective
            rw [Equiv.apply_symm_apply]
            have h1 : (eA.trans eB) (finSumFinEquiv (Sum.inr ⟨k' + k' + 2, by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, eB, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
                Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd]
              omega
            simp only [π₂, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · have hB : BrauerDiagram.comp (stdDiagram t c (k' + 2) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₂)
                  (BrauerDiagram.tensor (BrauerDiagram.id (t + ((k' + 1) + (k' + 1))))
                    BrauerDiagram.cap)) =
                stdDiagram t c (k' + 1) l := by
              have h := stdHom_cap_case2 BrauerPROP.toPROP t c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case2 P t c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_stdDiagram, ← hP, P.assoc]
    | inl i₂ =>
      -- **Case 3b**: `p₁` is a cup, `p₂` is a through-wire. Swap `(p₁, p₂)` to reduce to Case 3a!
      apply elimMap_cap_swap_step P τ
      have hu₁ : τ.symm p₁ = finSumFinEquiv (Sum.inr u₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hi₂ : τ.symm p₂ = finSumFinEquiv (Sum.inl i₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      cases t with
      | zero => exact i₂.elim0
      | succ t' =>
        cases k with
        | zero => exact u₁.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₁⟩ := exists_pairFlip_comm_last1 u₁
          let α_t : Equiv.Perm (Fin (t' + 1)) := Equiv.swap i₂ ⟨t', by omega⟩
          apply elimMap_cap_symm_step P _ α_t ρ hρ_comm
          have hn_eq : (t' + 1) + (k' + k') = n := by omega
          subst hn_eq
          let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            ((eA.trans
              (finEquivTensor (Equiv.refl (Fin t'))
                (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
              (eB.trans
                (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
              eC
          have hsw0 : (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
              finSumFinEquiv (Sum.inr ⟨1, by omega⟩) := by
            apply (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).injective
            rw [Equiv.apply_symm_apply, BrauerDiagram.finEquivTensor_inr]
            congr 1
          have hsw1 : (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
              finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
            apply (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).injective
            rw [Equiv.apply_symm_apply, BrauerDiagram.finEquivTensor_inr]
            congr 1
          refine elimMap_cap_reduce P _ π₃ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hsw0, hi₂, BrauerDiagram.finEquivTensor_inl]
            have hα : α_t i₂ = ⟨t', by omega⟩ := Equiv.swap_apply_left i₂ ⟨t', by omega⟩
            rw [hα]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr
                (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivTensor_inl, BrauerDiagram.finEquivBraid_inl, h2]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hsw1, hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inr ⟨k' + k', by omega⟩)) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              Equiv.refl_apply, h2, BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
              ((Fin.castOrderIso
                (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
                (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
                (Fin.castOrderIso
                  (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
            have hB : BrauerDiagram.comp (stdDiagram (t' + 1) c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₃)
                  (BrauerDiagram.tensor (BrauerDiagram.id ((t' + 1) + (k' + k')))
                    BrauerDiagram.cap)) =
                BrauerDiagram.comp (stdDiagram (t' + 1) c k' l) (BrauerDiagram.ofEquiv τ₃) := by
              have h := stdHom_cap_case3 BrauerPROP.toPROP t' c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case3 P t' c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP,
              P.assoc]
  | inl i₁ =>
    cases hq2 : finSumFinEquiv.symm (τ.symm p₂) with
    | inr u₂ =>
      -- **Case 3a**: `p₁` is a through-wire, `p₂` is a cup.
      have hi₁ : τ.symm p₁ = finSumFinEquiv (Sum.inl i₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hu₂ : τ.symm p₂ = finSumFinEquiv (Sum.inr u₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      cases t with
      | zero => exact i₁.elim0
      | succ t' =>
        cases k with
        | zero => exact u₂.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₂⟩ := exists_pairFlip_comm_last1 u₂
          let α_t : Equiv.Perm (Fin (t' + 1)) := Equiv.swap i₁ ⟨t', by omega⟩
          apply elimMap_cap_symm_step P τ α_t ρ hρ_comm
          have hn_eq : (t' + 1) + (k' + k') = n := by omega
          subst hn_eq
          let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            ((eA.trans
              (finEquivTensor (Equiv.refl (Fin t'))
                (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
              (eB.trans
                (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
              eC
          refine elimMap_cap_reduce P _ π₃ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hi₁, BrauerDiagram.finEquivTensor_inl]
            have hα : α_t i₁ = ⟨t', by omega⟩ := Equiv.swap_apply_left i₁ ⟨t', by omega⟩
            rw [hα]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr
                (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivTensor_inl, BrauerDiagram.finEquivBraid_inl, h2]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inr ⟨k' + k', by omega⟩)) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              Equiv.refl_apply, h2, BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
              ((Fin.castOrderIso
                (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
                (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
                (Fin.castOrderIso
                  (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
            have hB : BrauerDiagram.comp (stdDiagram (t' + 1) c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₃)
                  (BrauerDiagram.tensor (BrauerDiagram.id ((t' + 1) + (k' + k')))
                    BrauerDiagram.cap)) =
                BrauerDiagram.comp (stdDiagram (t' + 1) c k' l) (BrauerDiagram.ofEquiv τ₃) := by
              have h := stdHom_cap_case3 BrauerPROP.toPROP t' c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case3 P t' c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP,
              P.assoc]
    | inl i₂ =>
      -- **Case 4**: Both cap ports are through-wires (`t = t' + 2`).
      have hi₁ : τ.symm p₁ = finSumFinEquiv (Sum.inl i₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hi₂ : τ.symm p₂ = finSumFinEquiv (Sum.inl i₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      have hine : i₁ ≠ i₂ := fun h => hqne (by rw [hi₁, hi₂, h])
      match t with
      | 0 => exact i₁.elim0
      | 1 =>
        have := i₁.isLt; have := i₂.isLt
        exact absurd (Fin.ext (by omega)) hine
      | t' + 2 =>
        let α₁ : Equiv.Perm (Fin (t' + 2)) := Equiv.swap i₁ ⟨t', by omega⟩
        let i₂' : Fin (t' + 2) := α₁ i₂
        have hi₂'_ne : i₂' ≠ ⟨t', by omega⟩ := by
          intro h
          have := α₁.injective (h.trans (Equiv.swap_apply_left i₁ ⟨t', by omega⟩).symm)
          exact hine this.symm
        let α₂ : Equiv.Perm (Fin (t' + 2)) := Equiv.swap i₂' ⟨t' + 1, by omega⟩
        let α_t : Equiv.Perm (Fin (t' + 2)) := α₁.trans α₂
        have hα1 : α_t i₁ = ⟨t', by omega⟩ := by
          simp only [α_t, Equiv.trans_apply, α₁, Equiv.swap_apply_left, α₂]
          exact Equiv.swap_apply_of_ne_of_ne hi₂'_ne.symm
            (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)
        have hα2 : α_t i₂ = ⟨t' + 1, by omega⟩ := by
          simp only [α_t, Equiv.trans_apply, α₂]
          exact Equiv.swap_apply_left i₂' ⟨t' + 1, by omega⟩
        apply elimMap_cap_symm_step P τ α_t (Equiv.refl (Fin (k + k))) (fun _ => rfl)
        have hn_eq : t' + (k + k) = n := by omega
        subst hn_eq
        let eA : Fin ((t' + 2) + (k + k)) ≃ Fin (t' + (2 + (k + k))) :=
          (Fin.castOrderIso (by omega)).toEquiv
        let eB : Fin (t' + ((k + k) + 2)) ≃ Fin ((t' + (k + k)) + 2) :=
          (Fin.castOrderIso (by omega)).toEquiv
        let π₄ : Fin ((t' + 2) + (k + k)) ≃ Fin ((t' + (k + k)) + 2) :=
          (eA.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (k + k)))).trans eB
        refine elimMap_cap_reduce P _ π₄ ?_ ?_ ?_
        · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          rw [hi₁, BrauerDiagram.finEquivTensor_inl, hα1]
          apply π₄.injective; rw [Equiv.apply_symm_apply]
          have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
            apply Fin.ext
            simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
              Fin.val_natAdd]
            omega
          simp only [π₄, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
            BrauerDiagram.finEquivBraid_inl]
          apply Fin.ext
          simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          rw [hi₂, BrauerDiagram.finEquivTensor_inl, hα2]
          apply π₄.injective; rw [Equiv.apply_symm_apply]
          have h1 : eA (finSumFinEquiv (Sum.inl ⟨t' + 1, by omega⟩)) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
            apply Fin.ext
            simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
              Fin.val_natAdd]
          simp only [π₄, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
            BrauerDiagram.finEquivBraid_inl]
          apply Fin.ext
          simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        · let eL1 : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + (2 + (c + c))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eL2 : Fin (t' + ((c + c) + 2)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let σ₄ : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
            (eL1.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (c + c)))).trans eL2
          have hB : BrauerDiagram.comp (stdDiagram (t' + 2) c k l)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₄)
                (BrauerDiagram.tensor (BrauerDiagram.id (t' + (k + k))) BrauerDiagram.cap)) =
              BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₄) (stdDiagram t' (c + 1) k l) := by
            have h := stdHom_cap_case4 BrauerPROP.toPROP t' c k l
            simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
            exact h
          have hP := stdHom_cap_case4 P t' c k l
          rw [BrauerDiagram.comp_assoc, hB, elimMap_ofEquiv_comp, elimMap_stdDiagram, ← hP,
            P.assoc]

/-! #### Full Functoriality (`elimMap_comp`, `elimMap_tensor`) -/

theorem id_tensor_caps_succ (Q : PROP.{u}) [SelfDualPROP Q] (t c : ℕ) :
    let eC : Fin (t + ((c + 1) + (c + 1))) ≃ Fin ((t + (c + c)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    Q.tensor (Q.id t) (SelfDualPROP.caps Q (c + 1)) =
      Q.comp (PermPROP.elimMap Q eC)
        (Q.comp (Q.tensor (Q.id (t + (c + c))) (SelfDualPROP.cap (P := Q)))
          (Q.tensor (m₁ := t) (Q.id t) (SelfDualPROP.caps Q c))) := by
  intro eC
  have hsucc : SelfDualPROP.caps Q (c + 1) =
      homCast (by omega : (c + c) + 2 = (c + 1) + (c + 1)) (Nat.add_zero 0)
        (Q.tensor (SelfDualPROP.caps Q c) (SelfDualPROP.cap (P := Q))) := rfl
  have ha := Q.tensor_assoc (Q.id t) (SelfDualPROP.caps Q c) (SelfDualPROP.cap (P := Q))
  have hstep :
      Q.comp (Q.tensor (Q.id (t + (c + c))) (SelfDualPROP.cap (P := Q)))
        (Q.tensor (m₁ := t) (Q.id t) (SelfDualPROP.caps Q c)) =
      Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.caps Q c)) (SelfDualPROP.cap (P := Q)) := by
    have h0 : Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.caps Q c)) (Q.id 0) =
        Q.tensor (Q.id t) (SelfDualPROP.caps Q c) := by
      simpa [homCast_rfl] using Q.tensor_zero_right (Q.tensor (Q.id t) (SelfDualPROP.caps Q c))
    conv_lhs => rw [← h0]
    rw [Q.tensor_comp, Q.id_comp, Q.comp_id]
  rw [hsucc, PermPROP.homCast_tensor_right, elimMap_castOrderIso, hstep, homCast_id_comp,
    ← ha, homCast_trans]

theorem id_tensor_cups_succ (Q : PROP.{u}) [SelfDualPROP Q] (t k : ℕ) :
    let eK : Fin ((t + (k + k)) + 2) ≃ Fin (t + ((k + 1) + (k + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    Q.tensor (Q.id t) (SelfDualPROP.cups Q (k + 1)) =
      Q.comp
        (Q.comp (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
          (Q.tensor (m₁ := t + (k + k)) (Q.id (t + (k + k))) (SelfDualPROP.cup (P := Q))))
        (PermPROP.elimMap Q eK) := by
  intro eK
  have hsucc : SelfDualPROP.cups Q (k + 1) =
      homCast (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
        (Q.tensor (SelfDualPROP.cups Q k) (SelfDualPROP.cup (P := Q))) := rfl
  have ha := Q.tensor_assoc (Q.id t) (SelfDualPROP.cups Q k) (SelfDualPROP.cup (P := Q))
  have hstep :
      Q.comp (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
        (Q.tensor (m₁ := t + (k + k)) (Q.id (t + (k + k))) (SelfDualPROP.cup (P := Q))) =
      Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.cups Q k)) (SelfDualPROP.cup (P := Q)) := by
    have h0 : Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.cups Q k)) (Q.id 0) =
        Q.tensor (Q.id t) (SelfDualPROP.cups Q k) := by
      simpa [homCast_rfl] using Q.tensor_zero_right (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
    conv_lhs => rw [← h0]
    rw [Q.tensor_comp, Q.comp_id, Q.id_comp]
  rw [hsucc, PermPROP.homCast_tensor_right, elimMap_castOrderIso, hstep, comp_homCast_id,
    ← ha, homCast_trans]

theorem elimMap_comp_id_tensor_caps (P : PROP.{u}) [SelfDualPROP P] {m t : ℕ} :
    ∀ (c : ℕ) (d : BrauerDiagram m (t + (c + c))),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.caps BrauerPROP.toPROP c))) =
        P.comp (elimMap P d) (P.tensor (P.id t) (SelfDualPROP.caps P c))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t) (BrauerDiagram.id 0) =
        BrauerDiagram.id t := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id t)
    have hP : P.tensor (P.id t) (P.id 0) = P.id t := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id t)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id t)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id t) (P.id 0))
    rw [hB, hP]
    exact by
      have hcB : BrauerDiagram.comp (d : BrauerDiagram m t) (BrauerDiagram.id t) = d :=
        BrauerDiagram.comp_id d
      have hcP : P.comp (elimMap P (d : BrauerDiagram m t)) (P.id t) = elimMap P d :=
        P.comp_id _
      rw [hcB, hcP]
  | c + 1, d => by
    let eC : Fin (t + ((c + 1) + (c + 1))) ≃ Fin ((t + (c + c)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t)
        (SelfDualPROP.caps BrauerPROP.toPROP (c + 1)) =
        BrauerDiagram.comp (BrauerDiagram.ofEquiv eC)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id (t + (c + c))) BrauerDiagram.cap)
            (BrauerDiagram.tensor (m₁ := t) (BrauerDiagram.id t)
              (SelfDualPROP.caps BrauerPROP.toPROP c))) := by
      have h := id_tensor_caps_succ BrauerPROP.toPROP t c
      simp only [← ofEquiv_eq_permElimMap] at h
      exact h
    have hP := id_tensor_caps_succ P t c
    rw [hB, ← BrauerDiagram.comp_assoc, ← BrauerDiagram.comp_assoc,
      elimMap_comp_id_tensor_caps P c, elimMap_comp_id_tensor_cap, elimMap_comp_ofEquiv,
      hP, P.assoc, P.assoc]

theorem elimMap_comp_id_tensor_loopPow (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} :
    ∀ (l : ℕ) (d : BrauerDiagram m n),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))) =
        P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.loopPow P l))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id n) (BrauerDiagram.id 0) =
        BrauerDiagram.id n := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id n)
    have hP : P.tensor (P.id n) (P.id 0) = P.id n := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id n)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id n) (P.id 0))
    rw [hB, hP, BrauerDiagram.comp_id, P.comp_id]
  | l + 1, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id n)
        (SelfDualPROP.loopPow BrauerPROP.toPROP (l + 1)) =
        BrauerDiagram.comp
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP)) := by
      have h : BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
          (BrauerPROP.toPROP.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
            (SelfDualPROP.loop BrauerPROP.toPROP)) =
          BrauerPROP.toPROP.comp
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loopPow BrauerPROP.toPROP l))
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loop BrauerPROP.toPROP)) := by
        rw [BrauerPROP.toPROP.tensor_comp, BrauerPROP.toPROP.id_comp]
      exact h
    have hP : P.tensor (P.id n) (SelfDualPROP.loopPow P (l + 1)) =
        P.comp (P.tensor (P.id n) (SelfDualPROP.loopPow P l))
          (P.tensor (P.id n) (SelfDualPROP.loop P)) := by
      change P.tensor (P.id n) (P.comp (SelfDualPROP.loopPow P l) (SelfDualPROP.loop P)) = _
      rw [P.tensor_comp, P.id_comp]
    rw [hB, ← BrauerDiagram.comp_assoc]
    let d' : BrauerDiagram m n :=
      BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n)
        (SelfDualPROP.loopPow BrauerPROP.toPROP l))
    change elimMap P (BrauerDiagram.comp d'
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) = _
    rw [elimMap_comp_id_tensor_loop P d']
    change P.comp (elimMap P (BrauerDiagram.comp d
        (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))))
      (P.tensor (P.id n) (SelfDualPROP.loop P)) = _
    rw [elimMap_comp_id_tensor_loopPow P l, hP, P.assoc]

theorem elimMap_comp_id_tensor_cups (P : PROP.{u}) [SelfDualPROP P] {m t : ℕ} :
    ∀ (k : ℕ) (d : BrauerDiagram m t),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k))) =
        P.comp (elimMap P d) (P.tensor (P.id t) (SelfDualPROP.cups P k))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t) (BrauerDiagram.id 0) =
        BrauerDiagram.id t := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id t)
    have hP : P.tensor (P.id t) (P.id 0) = P.id t := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id t)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id t)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id t) (P.id 0))
    rw [hB, hP, BrauerDiagram.comp_id, P.comp_id]
  | k + 1, d => by
    let eK : Fin ((t + (k + k)) + 2) ≃ Fin (t + ((k + 1) + (k + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t)
        (SelfDualPROP.cups BrauerPROP.toPROP (k + 1)) =
        BrauerDiagram.comp
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k))
            (BrauerDiagram.tensor (m₁ := t + (k + k))
              (BrauerDiagram.id (t + (k + k))) BrauerDiagram.cup))
          (BrauerDiagram.ofEquiv eK) := by
      have h := id_tensor_cups_succ BrauerPROP.toPROP t k
      simp only [← ofEquiv_eq_permElimMap] at h
      exact h
    have hP := id_tensor_cups_succ P t k
    rw [hB, ← BrauerDiagram.comp_assoc, ← BrauerDiagram.comp_assoc, elimMap_comp_ofEquiv,
      elimMap_comp_id_tensor_cup, elimMap_comp_id_tensor_cups P k, hP]
    simp only [P.assoc]
    rfl

theorem elimMap_comp (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    elimMap P (BrauerDiagram.comp d₁ d₂) = P.comp (elimMap P d₁) (elimMap P d₂) := by
  obtain ⟨F⟩ := exists_factor d₂
  rw [elimMap_eq_interpFactor P F]
  let capsB : BrauerDiagram (F.c + F.c) 0 := SelfDualPROP.caps BrauerPROP.toPROP F.c
  let loopB : BrauerDiagram 0 0 := SelfDualPROP.loopPow BrauerPROP.toPROP d₂.loops
  let cupsB : BrauerDiagram 0 (F.k + F.k) := SelfDualPROP.cups BrauerPROP.toPROP F.k
  have hd2 : d₂ = BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
      (BrauerDiagram.comp
        (BrauerDiagram.comp
          (BrauerDiagram.tensor (BrauerDiagram.id F.t) capsB)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id F.t) loopB)
            (BrauerDiagram.tensor (BrauerDiagram.id F.t) cupsB)))
        (BrauerDiagram.ofEquiv F.τ)) := by
    conv_lhs => rw [F.eq, stdDiagram_eq_stdHom]
    rfl
  conv_lhs => rw [hd2]
  simp only [← BrauerDiagram.comp_assoc]
  rw [elimMap_comp_ofEquiv]
  let dmid1 : BrauerDiagram m F.t :=
    BrauerDiagram.comp (BrauerDiagram.comp d₁ (BrauerDiagram.ofEquiv F.σ))
      (BrauerDiagram.tensor (BrauerDiagram.id F.t) capsB)
  let dmid2 : BrauerDiagram m F.t :=
    BrauerDiagram.comp dmid1 (BrauerDiagram.tensor (BrauerDiagram.id F.t) loopB)
  change P.comp (elimMap P (BrauerDiagram.comp dmid2
      (BrauerDiagram.tensor (BrauerDiagram.id F.t) (SelfDualPROP.cups BrauerPROP.toPROP F.k))))
    (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_cups P F.k dmid2]
  change P.comp (P.comp (elimMap P (BrauerDiagram.comp dmid1
      (BrauerDiagram.tensor (BrauerDiagram.id F.t)
        (SelfDualPROP.loopPow BrauerPROP.toPROP d₂.loops))))
    (P.tensor (P.id F.t) (SelfDualPROP.cups P F.k))) (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_loopPow P d₂.loops dmid1]
  change P.comp (P.comp (P.comp (elimMap P
      (BrauerDiagram.comp (BrauerDiagram.comp d₁ (BrauerDiagram.ofEquiv F.σ))
        (BrauerDiagram.tensor (BrauerDiagram.id F.t) (SelfDualPROP.caps BrauerPROP.toPROP F.c))))
    (P.tensor (P.id F.t) (SelfDualPROP.loopPow P d₂.loops)))
    (P.tensor (P.id F.t) (SelfDualPROP.cups P F.k))) (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_caps P F.c, elimMap_comp_ofEquiv]
  simp only [interpFactor, stdHom, P.assoc]

theorem stdHom_tensor_id_right (P : PROP.{u}) [SelfDualPROP P] (t c k l r : ℕ) :
    let σ_r : Fin ((t + (c + c)) + r) ≃ Fin ((t + r) + (c + c)) :=
      ((Fin.castOrderIso (Nat.add_assoc t (c + c) r)).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t)) (finEquivBraid (c + c) r))).trans
        (Fin.castOrderIso (Nat.add_assoc t r (c + c)).symm).toEquiv
    let τ_r : Fin ((t + r) + (k + k)) ≃ Fin ((t + (k + k)) + r) :=
      ((Fin.castOrderIso (Nat.add_assoc t r (k + k))).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t)) (finEquivBraid r (k + k)))).trans
        (Fin.castOrderIso (Nat.add_assoc t (k + k) r).symm).toEquiv
    P.tensor (stdHom P t c k l) (P.id r) =
      P.comp (PermPROP.elimMap P σ_r)
        (P.comp (stdHom P (t + r) c k l) (PermPROP.elimMap P τ_r)) := by
  intro σ_r τ_r
  have hb0r : P.braid 0 r = homCast (Nat.zero_add r).symm (Nat.add_zero r).symm (P.id r) := by
    rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
    congr 1; apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => exact i.elim0
    | inr j =>
      rw [BrauerDiagram.finEquivBraid_inr]
      apply Fin.ext
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        Equiv.refl_apply, Nat.zero_add]
  have hbr0 : P.braid r 0 = homCast (Nat.add_zero r).symm (Nat.zero_add r).symm (P.id r) := by
    rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
    congr 1; apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i =>
      rw [BrauerDiagram.finEquivBraid_inl]
      apply Fin.ext
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        Equiv.refl_apply, Nat.zero_add]
    | inr j => exact j.elim0
  have hcaps :
      P.comp (PermPROP.elimMap P σ_r) (P.tensor (P.id (t + r)) (SelfDualPROP.caps P c)) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.caps P c)) (P.id r) := by
    have hbn := P.braid_natural (SelfDualPROP.caps P c) (P.id r)
    rw [hb0r, comp_homCast_id_both] at hbn
    have ha1 := P.tensor_assoc (P.id t) (SelfDualPROP.caps P c) (P.id r)
    have ha2 := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.caps P c)
    rw [P.tensor_id] at ha2
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.caps P c) =
        homCast (Nat.add_assoc t r (c + c)).symm rfl
          (P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.caps P c))) := by
      rw [← ha2, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (PermPROP.elimMap P (Fin.castOrderIso (Nat.add_assoc t r (c + c)).symm).toEquiv)
            (P.tensor (P.id (t + r)) (SelfDualPROP.caps P c)) =
          P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.caps P c)) := by
      rw [elimMap_castOrderIso, homCast_id_comp, h2, homCast_trans, homCast_rfl]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, P.tensor_comp, P.id_comp, ← hbn,
      PermPROP.homCast_tensor_right, elimMap_castOrderIso, homCast_id_comp, homCast_trans,
      ← ha1, homCast_trans, homCast_rfl]
  have hcups :
      P.comp (P.tensor (P.id (t + r)) (SelfDualPROP.cups P k)) (PermPROP.elimMap P τ_r) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (P.id r) := by
    have hbn := P.braid_natural (P.id r) (SelfDualPROP.cups P k)
    rw [hbr0, homCast_id_comp_both] at hbn
    have ha1 := P.tensor_assoc (P.id t) (SelfDualPROP.cups P k) (P.id r)
    have ha2 := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.cups P k)
    rw [P.tensor_id] at ha2
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.cups P k) =
        homCast rfl (Nat.add_assoc t r (k + k)).symm
          (P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.cups P k))) := by
      rw [← ha2, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (P.tensor (P.id (t + r)) (SelfDualPROP.cups P k))
            (PermPROP.elimMap P (Fin.castOrderIso (Nat.add_assoc t r (k + k))).toEquiv) =
          P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.cups P k)) := by
      rw [elimMap_castOrderIso, comp_homCast_id, h2, homCast_trans, homCast_rfl]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, ← P.assoc, ← P.assoc, hinner, P.tensor_comp, P.id_comp, hbn,
      PermPROP.homCast_tensor_right, elimMap_castOrderIso, comp_homCast_id, homCast_trans,
      ← ha1, homCast_trans, homCast_rfl]
  have hloop :
      P.tensor (P.id (t + r)) (SelfDualPROP.loopPow P l) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) (P.id r) := by
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.loopPow P l) =
        P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.loopPow P l)) := by
      have ha := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.loopPow P l)
      rw [P.tensor_id] at ha
      simpa [homCast_rfl] using ha
    have h3 : P.tensor (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) (P.id r) =
        homCast (Nat.add_assoc t 0 r).symm (Nat.add_assoc t 0 r).symm
          (P.tensor (P.id t) (P.tensor (SelfDualPROP.loopPow P l) (P.id r))) := by
      have ha := P.tensor_assoc (P.id t) (SelfDualPROP.loopPow P l) (P.id r)
      rw [← ha, homCast_trans, homCast_rfl]
    have hs := P.braid_natural (SelfDualPROP.loopPow P l) (P.id r)
    rw [hb0r, comp_homCast_id_both, homCast_id_comp_both] at hs
    have hswap : P.tensor (SelfDualPROP.loopPow P l) (P.id r) =
        homCast (Nat.zero_add r).symm (Nat.zero_add r).symm
          (P.tensor (P.id r) (SelfDualPROP.loopPow P l)) := by
      have h' : homCast (Nat.zero_add r) (Nat.zero_add r)
          (P.tensor (SelfDualPROP.loopPow P l) (P.id r)) =
          P.tensor (P.id r) (SelfDualPROP.loopPow P l) := by
        simpa [homCast_trans] using congrArg (homCast (Nat.zero_add r) rfl) hs
      rw [← h', homCast_trans, homCast_rfl]
    rw [h2, h3, hswap, PermPROP.homCast_tensor_right, homCast_trans, homCast_rfl]
  unfold stdHom
  conv_rhs =>
    rw [← P.assoc (PermPROP.elimMap P σ_r), ← P.assoc (PermPROP.elimMap P σ_r), hcaps,
      P.assoc (P.tensor (P.tensor (P.id t) _) _), P.assoc (P.tensor (P.id (t + r)) _),
      hcups, hloop, P.tensor_comp, P.id_comp, P.tensor_comp, P.id_comp]

theorem elimMap_tensor_id_right (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) (r : ℕ) :
    elimMap P (BrauerDiagram.tensor d (BrauerDiagram.id r)) =
      P.tensor (elimMap P d) (P.id r) := by
  obtain ⟨F⟩ := exists_factor d
  rw [elimMap_eq_interpFactor P F]
  conv_lhs => rw [F.eq]
  have htid : BrauerDiagram.tensor
      (BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.ofEquiv F.τ)))
      (BrauerDiagram.id r) =
      BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.σ) (BrauerDiagram.id r))
        (BrauerDiagram.comp
          (BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r))
          (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.τ) (BrauerDiagram.id r))) := by
    rw [BrauerDiagram.tensor_comp, BrauerDiagram.id_comp, BrauerDiagram.tensor_comp,
      BrauerDiagram.id_comp]
  rw [htid]
  let σ_r : Fin ((F.t + (F.c + F.c)) + r) ≃ Fin ((F.t + r) + (F.c + F.c)) :=
    ((Fin.castOrderIso (Nat.add_assoc F.t (F.c + F.c) r)).toEquiv.trans
      (finEquivTensor (Equiv.refl (Fin F.t)) (finEquivBraid (F.c + F.c) r))).trans
      (Fin.castOrderIso (Nat.add_assoc F.t r (F.c + F.c)).symm).toEquiv
  let τ_r : Fin ((F.t + r) + (F.k + F.k)) ≃ Fin ((F.t + (F.k + F.k)) + r) :=
    ((Fin.castOrderIso (Nat.add_assoc F.t r (F.k + F.k))).toEquiv.trans
      (finEquivTensor (Equiv.refl (Fin F.t)) (finEquivBraid r (F.k + F.k)))).trans
      (Fin.castOrderIso (Nat.add_assoc F.t (F.k + F.k) r).symm).toEquiv
  have hB : BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv σ_r)
        (BrauerDiagram.comp (stdDiagram (F.t + r) F.c F.k d.loops)
          (BrauerDiagram.ofEquiv τ_r)) := by
    have h := stdHom_tensor_id_right BrauerPROP.toPROP F.t F.c F.k d.loops r
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
    exact h
  have hP := stdHom_tensor_id_right P F.t F.c F.k d.loops r
  change elimMap P (BrauerDiagram.comp
      (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.ofEquiv (Equiv.refl (Fin r))))
      (BrauerDiagram.comp
        (BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r))
        (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.τ)
          (BrauerDiagram.ofEquiv (Equiv.refl (Fin r)))))) = _
  rw [BrauerDiagram.ofEquiv_tensor, BrauerDiagram.ofEquiv_tensor, hB, elimMap_ofEquiv_comp,
    elimMap_comp_ofEquiv, elimMap_ofEquiv_comp, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP]
  simp only [interpFactor, permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp]

theorem elimMap_tensor_id_left (P : PROP.{u}) [SelfDualPROP P] (r : ℕ) {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.tensor (BrauerDiagram.id r) d) =
      P.tensor (P.id r) (elimMap P d) := by
  have hB : BrauerDiagram.tensor (BrauerDiagram.id r) d =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid r m))
        (BrauerDiagram.comp (BrauerDiagram.tensor d (BrauerDiagram.id r))
          (BrauerDiagram.ofEquiv (finEquivBraid n r))) := by
    have hnat := BrauerDiagram.braid_natural (BrauerDiagram.id r) d
    change BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id r) d)
        (BrauerDiagram.ofEquiv (finEquivBraid r n)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid r m))
        (BrauerDiagram.tensor d (BrauerDiagram.id r)) at hnat
    rw [← BrauerDiagram.comp_assoc, ← hnat, BrauerDiagram.comp_assoc,
      BrauerDiagram.ofEquiv_trans]
    have hbr : (finEquivBraid r n).trans (finEquivBraid n r) = Equiv.refl (Fin (r + n)) :=
      PermPROP.braid_symm r n
    rw [hbr]
    exact (BrauerDiagram.comp_id _).symm
  rw [hB, elimMap_ofEquiv_comp, elimMap_comp_ofEquiv, elimMap_tensor_id_right,
    permElimMap_braid, permElimMap_braid, ← P.assoc, ← P.braid_natural, P.assoc, P.braid_symm,
    P.comp_id]

theorem elimMap_tensor (P : PROP.{u}) [SelfDualPROP P] {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    elimMap P (BrauerDiagram.tensor d₁ d₂) = P.tensor (elimMap P d₁) (elimMap P d₂) := by
  have hB : BrauerDiagram.tensor d₁ d₂ =
      BrauerDiagram.comp (BrauerDiagram.tensor d₁ (BrauerDiagram.id m₂))
        (BrauerDiagram.tensor (BrauerDiagram.id n₁) d₂) := by
    rw [BrauerDiagram.tensor_comp, BrauerDiagram.comp_id, BrauerDiagram.id_comp]
  rw [hB, elimMap_comp, elimMap_tensor_id_right, elimMap_tensor_id_left, P.tensor_comp,
    P.comp_id, P.id_comp]

/-! #### Main Coherence Theorems (`BrauerPROP.elim`, `elim_unique`, `elimDagger`) -/

/-- The unique `PROPFunctor` out of `BrauerPROP` into any `SelfDualPROP P` preserving `cup`
and `cap`. -/
noncomputable def elim (P : PROP.{u}) [SelfDualPROP P] : PROPFunctor BrauerPROP.toPROP P where
  map d := elimMap P d
  map_id n := by
    change elimMap P (BrauerDiagram.ofEquiv (Equiv.refl (Fin n))) = P.id n
    rw [elimMap_ofEquiv, permElimMap_refl]
  map_comp d₁ d₂ := elimMap_comp P d₁ d₂
  map_tensor d₁ d₂ := elimMap_tensor P d₁ d₂
  map_braid m n := by
    change elimMap P (BrauerDiagram.ofEquiv (finEquivBraid m n)) = P.braid m n
    rw [elimMap_ofEquiv, permElimMap_braid]

theorem elim_cup (P : PROP.{u}) [SelfDualPROP P] :
    (elim P).map BrauerDiagram.cup = SelfDualPROP.cup (P := P) := by
  have h1 : BrauerDiagram.cup = BrauerDiagram.comp (BrauerDiagram.ofEquiv (Equiv.refl (Fin 0)))
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cup) := by
    change BrauerDiagram.cup = BrauerDiagram.comp (BrauerDiagram.id 0)
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cup)
    rw [BrauerDiagram.id_comp]
    simpa [homCast_rfl] using (BrauerDiagram.tensor_zero_left BrauerDiagram.cup).symm
  change elimMap P BrauerDiagram.cup = _
  rw [h1, elimMap_comp_id_tensor_cup, elimMap_ofEquiv, permElimMap_refl, P.id_comp]
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cup (P := P))

theorem elim_cap (P : PROP.{u}) [SelfDualPROP P] :
    (elim P).map BrauerDiagram.cap = SelfDualPROP.cap (P := P) := by
  have h1 : BrauerDiagram.cap = BrauerDiagram.comp (BrauerDiagram.ofEquiv (Equiv.refl (Fin 2)))
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cap) := by
    change BrauerDiagram.cap = BrauerDiagram.comp (BrauerDiagram.id 2)
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cap)
    rw [BrauerDiagram.id_comp]
    simpa [homCast_rfl] using (BrauerDiagram.tensor_zero_left BrauerDiagram.cap).symm
  change elimMap P BrauerDiagram.cap = _
  rw [h1, elimMap_comp_id_tensor_cap, elimMap_ofEquiv, permElimMap_refl, P.id_comp]
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cap (P := P))

/-- **Uniqueness of Brauer Coherence**: any `PROPFunctor` `F : BrauerPROP ⟶ P` preserving `cup`
and `cap` is equal to `BrauerPROP.elim P`. -/
theorem elim_unique (P : PROP.{u}) [SelfDualPROP P] (F : PROPFunctor BrauerPROP.toPROP P)
    (hcup : F.map BrauerDiagram.cup = SelfDualPROP.cup (P := P))
    (hcap : F.map BrauerDiagram.cap = SelfDualPROP.cap (P := P)) :
    F = elim P := by
  have hcup' : F.map (SelfDualPROP.cup (P := BrauerPROP.toPROP)) = SelfDualPROP.cup (P := P) :=
    hcup
  have hcap' : F.map (SelfDualPROP.cap (P := BrauerPROP.toPROP)) = SelfDualPROP.cap (P := P) :=
    hcap
  have hofEquiv : ∀ {a b : ℕ} (e : Fin a ≃ Fin b),
      F.map (BrauerDiagram.ofEquiv e : BrauerPROP.toPROP.Hom a b) = PermPROP.elimMap P e := by
    let G : PROPFunctor PermPROP P :=
      { map := fun {a b} e => F.map (BrauerDiagram.ofEquiv e)
        map_id := fun n => F.map_id n
        map_comp := fun {a b c} (f : Fin a ≃ Fin b) (g : Fin b ≃ Fin c) => by
          change F.map (BrauerDiagram.ofEquiv (f.trans g)) = _
          rw [← BrauerDiagram.ofEquiv_trans]
          exact F.map_comp (BrauerDiagram.ofEquiv f) (BrauerDiagram.ofEquiv g)
        map_tensor := fun {a₁ b₁ a₂ b₂} (f : Fin a₁ ≃ Fin b₁) (g : Fin a₂ ≃ Fin b₂) => by
          change F.map (BrauerDiagram.ofEquiv (finEquivTensor f g)) = _
          rw [← BrauerDiagram.ofEquiv_tensor]
          exact F.map_tensor (BrauerDiagram.ofEquiv f) (BrauerDiagram.ofEquiv g)
        map_braid := fun m n => F.map_braid m n }
    have hG : G = PermPROP.elim P := PermPROP.elim_unique P G
    intro a b e
    exact congrArg (fun H : PROPFunctor PermPROP P => H.map e) hG
  have hloop : F.map (SelfDualPROP.loop BrauerPROP.toPROP) = SelfDualPROP.loop P := by
    unfold SelfDualPROP.loop
    rw [F.map_comp, hcup', hcap']
  have hloopPow : ∀ l : ℕ,
      F.map (SelfDualPROP.loopPow BrauerPROP.toPROP l) = SelfDualPROP.loopPow P l := by
    intro l
    induction l with
    | zero => exact F.map_id 0
    | succ l ih =>
      change F.map (BrauerPROP.toPROP.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
        (SelfDualPROP.loop BrauerPROP.toPROP)) = _
      rw [F.map_comp, ih, hloop]; rfl
  have hcups : ∀ k : ℕ,
      F.map (SelfDualPROP.cups BrauerPROP.toPROP k) = SelfDualPROP.cups P k := by
    intro k
    induction k with
    | zero => exact F.map_id 0
    | succ k ih =>
      change F.map (homCast (Hom := BrauerPROP.toPROP.Hom) (Nat.add_zero 0) (by omega)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.cups BrauerPROP.toPROP k)
          (SelfDualPROP.cup (P := BrauerPROP.toPROP)))) = _
      rw [F.map_homCast, F.map_tensor, ih, hcup']; rfl
  have hcaps : ∀ c : ℕ,
      F.map (SelfDualPROP.caps BrauerPROP.toPROP c) = SelfDualPROP.caps P c := by
    intro c
    induction c with
    | zero => exact F.map_id 0
    | succ c ih =>
      change F.map (homCast (Hom := BrauerPROP.toPROP.Hom) (by omega) (Nat.add_zero 0)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.caps BrauerPROP.toPROP c)
          (SelfDualPROP.cap (P := BrauerPROP.toPROP)))) = _
      rw [F.map_homCast, F.map_tensor, ih, hcap']; rfl
  apply PROPFunctor.ext
  intro m n (d : BrauerDiagram m n)
  obtain ⟨fac⟩ := exists_factor d
  change F.map d = elimMap P d
  rw [elimMap_eq_interpFactor P fac]
  let σB : BrauerPROP.toPROP.Hom m (fac.t + (fac.c + fac.c)) := BrauerDiagram.ofEquiv fac.σ
  let τB : BrauerPROP.toPROP.Hom (fac.t + (fac.k + fac.k)) n := BrauerDiagram.ofEquiv fac.τ
  have hfd : (d : BrauerPROP.toPROP.Hom m n) = BrauerPROP.toPROP.comp σB
      (BrauerPROP.toPROP.comp (stdHom BrauerPROP.toPROP fac.t fac.c fac.k d.loops) τB) := by
    conv_lhs => rw [fac.eq, stdDiagram_eq_stdHom]
    rfl
  conv_lhs => rw [hfd]
  simp only [stdHom, interpFactor]
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_tensor, F.map_tensor, F.map_tensor,
    F.map_id, hofEquiv fac.σ, hofEquiv fac.τ, hcaps, hloopPow, hcups]

/-- **Dagger Brauer Coherence**: for any `SelfDualDaggerPROP D`, `BrauerPROP.elim D.toPROP`
automatically preserves `†`, yielding the unique `DaggerPROPFunctor BrauerPROP D` preserving
`cup` and `cap`. -/
noncomputable def elimDagger (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D] :
    DaggerPROPFunctor BrauerPROP D where
  toPROPFunctor := elim D.toPROP
  map_dagger {m n} d := by
    let G : PROPFunctor BrauerPROP.toPROP D.toPROP :=
      { map := fun {a b} f => D.dagger ((elim D.toPROP).map (BrauerPROP.dagger f))
        map_id := fun k => by
          rw [BrauerPROP.dagger_id, (elim D.toPROP).map_id, D.dagger_id]
        map_comp := fun f g => by
          rw [BrauerPROP.dagger_comp, (elim D.toPROP).map_comp, D.dagger_comp]
        map_tensor := fun f g => by
          rw [BrauerPROP.dagger_tensor, (elim D.toPROP).map_tensor, D.dagger_tensor]
        map_braid := fun a b => by
          rw [BrauerPROP.dagger_braid, (elim D.toPROP).map_braid, D.dagger_braid] }
    have hG : G = elim D.toPROP := by
      apply elim_unique D.toPROP G
      · change D.dagger ((elim D.toPROP).map BrauerDiagram.cup.dagger) =
          SelfDualPROP.cup (P := D.toPROP)
        rw [BrauerDiagram.dagger_cup, elim_cap, SelfDualDaggerPROP.dagger_cap_eq]
      · change D.dagger ((elim D.toPROP).map BrauerDiagram.cap.dagger) =
          SelfDualPROP.cap (P := D.toPROP)
        have hcap_dag : BrauerDiagram.cap.dagger = BrauerDiagram.cup :=
          SelfDualDaggerPROP.dagger_cap_eq (D := BrauerPROP)
        rw [hcap_dag, elim_cup, SelfDualDaggerPROP.dagger_cup_eq]
    have hGd := congrArg (fun H : PROPFunctor BrauerPROP.toPROP D.toPROP => H.map d) hG
    change D.dagger ((elim D.toPROP).map (BrauerPROP.dagger d)) = (elim D.toPROP).map d at hGd
    have hdag := congrArg D.dagger hGd
    rw [D.dagger_dagger] at hdag
    exact hdag

end BrauerPROP

end CoherenceTheorems
