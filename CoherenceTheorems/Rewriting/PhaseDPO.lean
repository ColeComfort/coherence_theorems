/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Phase
public import CoherenceTheorems.Rewriting.DPO

/-!
# Phase-Decorated DPOI Rewriting

Formalizes Double Pushout Rewriting with Interfaces on phase-decorated open hypergraphs
(`PhaseDPORule`, `PhaseDPOIStep`, `PhaseDPOIStepOnSet`, `PhaseDPOIStar`), where vertex phases
combine additively across both pushout squares, and proves single-step and multi-step semantic
soundness (`phase_dpoi_sound`, `phase_dpoiStar_sound`) by lifting through the canonical
state-attachment reduction `PhaseRawOpenHypergraph.toPlain` and `DPORewriting.dpoi_sound`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

namespace PhaseDPORewriting

variable {G : Type} {S : PROPSignature.{0}}

/-! ### Phase-Decorated DPOI Rules, Steps, and Multi-Step Rewriting -/

/-- A phase-decorated DPO rewrite rule `(lhs, rhs)` of open hypergraphs with common boundary
arity `(m, n)`. -/
structure PhaseDPORule (G : Type) (S : PROPSignature.{0}) where
  /-- Number of input boundary ports. -/
  m : ℕ
  /-- Number of output boundary ports. -/
  n : ℕ
  /-- Left-hand side phase-decorated open hypergraph. -/
  lhs : PhaseRawOpenHypergraph G S m n
  /-- Right-hand side phase-decorated open hypergraph. -/
  rhs : PhaseRawOpenHypergraph G S m n

/-- An interface-preserving double pushout (DPOI) rewrite step on phase-decorated open hypergraphs:
an underlying unphased `DPOIStep` together with context vertex phases `phaseC` such that vertex
phases in `A` and `B` are the fiberwise sums of their preimages from `r.lhs` / `r.rhs` and `C`. -/
structure PhaseDPOIStep [AddCommMonoid G] (r : PhaseDPORule G S) {p q : ℕ}
    (A B : PhaseRawOpenHypergraph G S p q) where
  /-- Underlying unphased DPOI rewrite step. -/
  toDPOIStep : DPORewriting.DPOIStep
    ⟨r.m, r.n, r.lhs.toRawOpenHypergraph, r.rhs.toRawOpenHypergraph⟩
    A.toRawOpenHypergraph B.toRawOpenHypergraph
  /-- Vertex phases on the context (pushout complement) hypergraph `C`. -/
  phaseC : Fin toDPOIStep.C.V → G
  /-- Left pushout phase additivity: every vertex phase in `A` is the sum of its preimage phases
  in `r.lhs` and `C`. -/
  left_phase : ∀ v : Fin A.G.V,
    A.phase v = fiberSum toDPOIStep.mL.vMap r.lhs.phase v + fiberSum toDPOIStep.cL.vMap phaseC v
  /-- Right pushout phase additivity: every vertex phase in `B` is the sum of its preimage phases
  in `r.rhs` and `C`. -/
  right_phase : ∀ v : Fin B.G.V,
    B.phase v = fiberSum toDPOIStep.mR.vMap r.rhs.phase v + fiberSum toDPOIStep.cR.vMap phaseC v

/-- Single-step phase-decorated DPOI rewriting relation over a set of rules `rules`. -/
def PhaseDPOIStepOnSet [AddCommMonoid G] (rules : Set (PhaseDPORule G S)) {p q : ℕ}
    (A B : PhaseRawOpenHypergraph G S p q) : Prop :=
  ∃ r ∈ rules, Nonempty (PhaseDPOIStep r A B)

/-- Multi-step phase-decorated DPOI rewriting (`PhaseDPOIStar`) as the reflexive-transitive closure
of `PhaseDPOIStepOnSet rules`. -/
def PhaseDPOIStar [AddCommMonoid G] (rules : Set (PhaseDPORule G S)) {p q : ℕ} :
    PhaseRawOpenHypergraph G S p q → PhaseRawOpenHypergraph G S p q → Prop :=
  Relation.ReflTransGen (PhaseDPOIStepOnSet rules)

/-! ### Lifting Pushout Squares Through State Attachment -/

/-- Transport `attachPhaseStatesGraph` along a hypergraph isomorphism `ψ : Q ≃ P`. -/
def attachPhaseStatesGraphIso {Q P : FinHypergraph S} {k : ℕ}
    (ψ : HypergraphIso Q P) (f : Fin k → Fin Q.V) (f' : Fin k → Fin P.V)
    (hf : ∀ x : Fin k, ψ.vEquiv (f x) = f' x) (φ : Fin k → G) :
    HypergraphIso (attachPhaseStatesGraph Q f φ) (attachPhaseStatesGraph P f' φ) where
  vEquiv := ψ.vEquiv
  eEquiv := finEquivTensor ψ.eEquiv (Equiv.refl (Fin k))
  lbl_eq e := by
    refine Fin.addCases (m := Q.E) (n := k) (fun e₁ => ?_) (fun x => ?_) e
    · rw [finEquivTensor_apply_castAdd, attachPhaseStatesGraph_lbl_castAdd,
        attachPhaseStatesGraph_lbl_castAdd]
      exact congrArg (SigLabel.liftPhase G) (ψ.lbl_eq e₁)
    · rw [finEquivTensor_apply_natAdd, attachPhaseStatesGraph_lbl_natAdd,
        attachPhaseStatesGraph_lbl_natAdd]
      rfl
  src_eq e i := by
    revert i
    refine Fin.addCases (m := Q.E) (n := k) (fun e₁ i => ?_) (fun x i => ?_) e
    · rw [attachPhaseStatesGraph_src_castAdd]
      have hs := FinHypergraph.src_congr (G := attachPhaseStatesGraph P f' φ)
        (finEquivTensor_apply_castAdd ψ.eEquiv (Equiv.refl (Fin k)) e₁)
        (by
          rw [finEquivTensor_apply_castAdd, attachPhaseStatesGraph_lbl_castAdd,
            attachPhaseStatesGraph_lbl_castAdd]
          exact congrArg (SigLabel.dom (S := S.withPhaseStates G))
            (congrArg (SigLabel.liftPhase G) (ψ.lbl_eq e₁)).symm)
        (by
          rw [attachPhaseStatesGraph_lbl_castAdd, attachPhaseStatesGraph_lbl_castAdd]
          exact congrArg (SigLabel.dom (S := S.withPhaseStates G))
            (congrArg (SigLabel.liftPhase G) (ψ.lbl_eq e₁)).symm) i
      rw [hs, attachPhaseStatesGraph_src_castAdd, ← ψ.src_eq e₁]
      congr 1
    · exact attachPhaseStatesGraph_src_natAdd_elim0 Q f φ x i
  tgt_eq e j := by
    revert j
    refine Fin.addCases (m := Q.E) (n := k) (fun e₁ j => ?_) (fun x j => ?_) e
    · rw [attachPhaseStatesGraph_tgt_castAdd]
      have ht := FinHypergraph.tgt_congr (G := attachPhaseStatesGraph P f' φ)
        (finEquivTensor_apply_castAdd ψ.eEquiv (Equiv.refl (Fin k)) e₁)
        (by
          rw [finEquivTensor_apply_castAdd, attachPhaseStatesGraph_lbl_castAdd,
            attachPhaseStatesGraph_lbl_castAdd]
          exact congrArg (SigLabel.cod (S := S.withPhaseStates G))
            (congrArg (SigLabel.liftPhase G) (ψ.lbl_eq e₁)).symm)
        (by
          rw [attachPhaseStatesGraph_lbl_castAdd, attachPhaseStatesGraph_lbl_castAdd]
          exact congrArg (SigLabel.cod (S := S.withPhaseStates G))
            (congrArg (SigLabel.liftPhase G) (ψ.lbl_eq e₁)).symm) j
      rw [ht, attachPhaseStatesGraph_tgt_castAdd, ← ψ.tgt_eq e₁]
      congr 1
    · rw [attachPhaseStatesGraph_tgt_natAdd]
      have ht := FinHypergraph.tgt_congr (G := attachPhaseStatesGraph P f' φ)
        (finEquivTensor_apply_natAdd ψ.eEquiv (Equiv.refl (Fin k)) x)
        (by
          rw [finEquivTensor_apply_natAdd, attachPhaseStatesGraph_lbl_natAdd,
            attachPhaseStatesGraph_lbl_natAdd])
        (by
          rw [attachPhaseStatesGraph_lbl_natAdd, attachPhaseStatesGraph_lbl_natAdd]) j
      rw [ht, attachPhaseStatesGraph_tgt_natAdd]
      exact (hf x).symm

/-- Lift any pushout square along a discrete interface in `FinHypergraph S` to a pushout square
in `FinHypergraph (S.withPhaseStates G)` on state-attached hypergraphs, preserving vertex maps. -/
noncomputable def liftPushoutAttachPhaseStates [AddCommMonoid G] {k : ℕ}
    {G₁ G₂ P : FinHypergraph S}
    {f₁ : Fin k → Fin G₁.V} {f₂ : Fin k → Fin G₂.V}
    {g₁ : HypergraphHom G₁ P} {g₂ : HypergraphHom G₂ P}
    (hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom f₁) (FinHypergraph.discreteHom f₂) g₁ g₂)
    (φ₁ : Fin G₁.V → G) (φ₂ : Fin G₂.V → G) :
    { p : HypergraphHom (attachPhaseStatesGraph G₁ _root_.id φ₁)
            (attachPhaseStatesGraph P (Fin.addCases g₁.vMap g₂.vMap) (Fin.addCases φ₁ φ₂)) ×
          HypergraphHom (attachPhaseStatesGraph G₂ _root_.id φ₂)
            (attachPhaseStatesGraph P (Fin.addCases g₁.vMap g₂.vMap) (Fin.addCases φ₁ φ₂)) //
      (∀ v, p.1.vMap v = g₁.vMap v) ∧
      (∀ w, p.2.vMap w = g₂.vMap w) ∧
      FinHypergraph.IsPushoutSquare
        (FinHypergraph.discreteHom (G := attachPhaseStatesGraph G₁ _root_.id φ₁) f₁)
        (FinHypergraph.discreteHom (G := attachPhaseStatesGraph G₂ _root_.id φ₂) f₂)
        p.1 p.2 } := by
  obtain ⟨ψ, hψ₁, hψ₂⟩ := DPORewriting.isoPushoutDiscrete hpo
  have hf : ∀ x : Fin (G₁.V + G₂.V),
      ψ.vEquiv
        (Fin.addCases
          (FinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂).vMap
          (FinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂).vMap x) =
      Fin.addCases g₁.vMap g₂.vMap x := by
    intro x
    refine Fin.addCases (fun v => ?_) (fun w => ?_) x
    · rw [Fin.addCases_left, Fin.addCases_left]
      exact congrArg (fun h => h.vMap v) hψ₁
    · rw [Fin.addCases_right, Fin.addCases_right]
      exact congrArg (fun h => h.vMap w) hψ₂
  let iso := (pushoutAttachPhaseStatesIso G₁ G₂ f₁ f₂ φ₁ φ₂).trans
    (attachPhaseStatesGraphIso ψ _ _ hf (Fin.addCases φ₁ φ₂))
  let G₁' := attachPhaseStatesGraph G₁ _root_.id φ₁
  let G₂' := attachPhaseStatesGraph G₂ _root_.id φ₂
  let p₁ := (FinHypergraph.pushoutInlHom G₁' G₂' f₁ f₂).comp iso.toHom
  let p₂ := (FinHypergraph.pushoutInrHom G₁' G₂' f₁ f₂).comp iso.toHom
  have hsq := (FinHypergraph.isPushoutSquare_pushoutDiscrete G₁' G₂' f₁ f₂).postIso iso
  refine ⟨(p₁, p₂), ?_, ?_, hsq⟩
  · intro v
    have h1 := congrArg (fun h => h.vMap v) hψ₁
    dsimp only [p₁, iso, HypergraphHom.comp, HypergraphIso.toHom, HypergraphIso.trans,
      pushoutAttachPhaseStatesIso, attachPhaseStatesGraphIso, Function.comp_apply,
      Equiv.trans_apply, Equiv.refl_apply] at h1 ⊢
    rw [FinHypergraph.pushoutInlHom_vMap] at h1 ⊢
    exact h1
  · intro w
    have h2 := congrArg (fun h => h.vMap w) hψ₂
    dsimp only [p₂, iso, HypergraphHom.comp, HypergraphIso.toHom, HypergraphIso.trans,
      pushoutAttachPhaseStatesIso, attachPhaseStatesGraphIso, Function.comp_apply,
      Equiv.trans_apply, Equiv.refl_apply] at h2 ⊢
    rw [FinHypergraph.pushoutInrHom_vMap] at h2 ⊢
    exact h2

/-! ### Main Soundness Theorems -/

/-- **Phase DPOI Single-Step Soundness**: if a phase-decorated DPOI rewrite step
`step : PhaseDPOIStep r A B` applies rule `r`, and `(P, F, interp)` validates `r` under
`evalPhase`, then `evalPhase F interp A = evalPhase F interp B`. -/
theorem phase_dpoi_sound [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {r : PhaseDPORule G S} {p q : ℕ} {A B : PhaseRawOpenHypergraph G S p q}
    (step : PhaseDPOIStep r A B)
    (hrule : evalPhase F interp r.lhs = evalPhase F interp r.rhs) :
    evalPhase F interp A = evalPhase F interp B := by
  let S' := S.withPhaseStates G
  let E := OpenHypergraphPROP.elim (S := S') F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  let rPlain : DPORewriting.DPORule S' := ⟨r.m, r.n, r.lhs.toPlain, r.rhs.toPlain⟩
  let A' : RawOpenHypergraph S' p q :=
    A.toRawOpenHypergraph.attachPhaseStates
      (Fin.addCases step.toDPOIStep.mL.vMap step.toDPOIStep.cL.vMap)
      (Fin.addCases r.lhs.phase step.phaseC)
  let B' : RawOpenHypergraph S' p q :=
    B.toRawOpenHypergraph.attachPhaseStates
      (Fin.addCases step.toDPOIStep.mR.vMap step.toDPOIStep.cR.vMap)
      (Fin.addCases r.rhs.phase step.phaseC)
  obtain ⟨⟨mL', cL'⟩, hmL', hcL', hpoL'⟩ :=
    liftPushoutAttachPhaseStates step.toDPOIStep.leftPushout r.lhs.phase step.phaseC
  obtain ⟨⟨mR', cR'⟩, hmR', hcR', hpoR'⟩ :=
    liftPushoutAttachPhaseStates step.toDPOIStep.rightPushout r.rhs.phase step.phaseC
  let stepPlain : DPORewriting.DPOIStep rPlain A' B' :=
    { C := attachPhaseStatesGraph step.toDPOIStep.C _root_.id step.phaseC
      iC := step.toDPOIStep.iC
      jC_left := step.toDPOIStep.jC_left
      jC_right := step.toDPOIStep.jC_right
      mL := mL'
      cL := cL'
      mR := mR'
      cR := cR'
      leftPushout := hpoL'
      rightPushout := hpoR'
      left_outer_L := fun x => (hcL' _).trans (step.toDPOIStep.left_outer_L x)
      right_outer_L := fun y => (hcL' _).trans (step.toDPOIStep.right_outer_L y)
      left_outer_R := fun x => (hcR' _).trans (step.toDPOIStep.left_outer_R x)
      right_outer_R := fun y => (hcR' _).trans (step.toDPOIStep.right_outer_R y) }
  have hA : E.map (OpenHypergraph.mk A') = evalPhase F interp A := by
    have hEq := eval_attachPhaseStates_eq F interp A.toRawOpenHypergraph
      (Fin.addCases step.toDPOIStep.mL.vMap step.toDPOIStep.cL.vMap)
      (Fin.addCases r.lhs.phase step.phaseC)
    have hph : fiberSum (Fin.addCases step.toDPOIStep.mL.vMap step.toDPOIStep.cL.vMap)
        (Fin.addCases r.lhs.phase step.phaseC) = A.phase := by
      funext v
      rw [fiberSum_addCases, ← step.left_phase v]
    have hAeq : (⟨A.toRawOpenHypergraph,
        fiberSum (Fin.addCases step.toDPOIStep.mL.vMap step.toDPOIStep.cL.vMap)
          (Fin.addCases r.lhs.phase step.phaseC)⟩ : PhaseRawOpenHypergraph G S p q) = A := by
      cases A with | mk raw ph =>
      simp only [PhaseRawOpenHypergraph.mk.injEq, true_and]
      exact heq_of_eq hph
    exact hEq.trans (congrArg (evalPhase F interp) hAeq)
  have hB : E.map (OpenHypergraph.mk B') = evalPhase F interp B := by
    have hEq := eval_attachPhaseStates_eq F interp B.toRawOpenHypergraph
      (Fin.addCases step.toDPOIStep.mR.vMap step.toDPOIStep.cR.vMap)
      (Fin.addCases r.rhs.phase step.phaseC)
    have hph : fiberSum (Fin.addCases step.toDPOIStep.mR.vMap step.toDPOIStep.cR.vMap)
        (Fin.addCases r.rhs.phase step.phaseC) = B.phase := by
      funext v
      rw [fiberSum_addCases, ← step.right_phase v]
    have hBeq : (⟨B.toRawOpenHypergraph,
        fiberSum (Fin.addCases step.toDPOIStep.mR.vMap step.toDPOIStep.cR.vMap)
          (Fin.addCases r.rhs.phase step.phaseC)⟩ : PhaseRawOpenHypergraph G S p q) = B := by
      cases B with | mk raw ph =>
      simp only [PhaseRawOpenHypergraph.mk.injEq, true_and]
      exact heq_of_eq hph
    exact hEq.trans (congrArg (evalPhase F interp) hBeq)
  rw [← hA, ← hB]
  exact DPORewriting.dpoi_sound F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
    stepPlain hrule

/-- **Phase DPOI Multi-Step Soundness**: if `(P, F, interp)` validates every rule in `rules`
under `evalPhase`, then multi-step phase-decorated DPOI rewriting `PhaseDPOIStar rules A B`
preserves semantics `evalPhase F interp A = evalPhase F interp B`. -/
theorem phase_dpoiStar_sound [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (PhaseDPORule G S))
    (hrules : ∀ r ∈ rules, evalPhase F interp r.lhs = evalPhase F interp r.rhs)
    {p q : ℕ} {A B : PhaseRawOpenHypergraph G S p q}
    (hstar : PhaseDPOIStar rules A B) :
    evalPhase F interp A = evalPhase F interp B := by
  induction hstar with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, ⟨step⟩⟩
    exact ih.trans (phase_dpoi_sound F interp step (hrules r hr))

end PhaseDPORewriting

end CoherenceTheorems
