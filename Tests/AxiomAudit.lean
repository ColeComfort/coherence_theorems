/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

import CoherenceTheorems
import Tests.TacticBenchmarks
import Tests.DPOTests
import Lean

/-!
# Automated Axiom Audit

Verifies at compile time that all exported theorems in `CoherenceTheorems` depend ONLY on Lean's
standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) — specifically rejecting
`sorryAx` and `Lean.ofReduceBool` (no `native_decide`).
-/

open Lean Elab Command

set_option linter.hashCommand false
set_option linter.privateModule false

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def checkNoForbiddenAxioms (declName : Name) : CommandElabM Unit := do
  let axioms ← Lean.collectAxioms declName
  for ax in axioms do
    if ax ∉ allowedAxioms then
      throwError "Declaration `{declName}` uses forbidden axiom `{ax}`"

#eval checkNoForbiddenAxioms ``CoherenceTheorems.CompactClosed.trace_id_unit
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CompactClosed.trace_comp_left
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CompactClosed.trace_comp_right
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CompactClosed.mapStateEquiv_apply
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CompactClosed.comp_name
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DaggerCompactClosed.dagger_rightAdjointMate
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SelfDualCompactCategory.cap_symm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SelfDualCompactCategory.transpose_transpose
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SelfDualDaggerCompactCategory.dagger_transpose
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SelfDualDaggerCompactCategory.teleportation_id
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PresentedPROP.hom_ext
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.SmokeTests.gate_teleportation
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.SmokeTests.cnot_sq
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PermPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PermDaggerPROP.elim
#eval checkNoForbiddenAxioms ``CoherenceTheorems.WireExpr.sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.WireExpr.sound_forall
#eval checkNoForbiddenAxioms ``CoherenceTheorems.WireExpr.dagger_denote
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_eq_of_perm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_perm_conj
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_tensor
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_disjoint_comm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_relabel
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_dagger
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_map
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.yang_baxter_raw
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.yang_baxter_obj
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.braid_hexagon_symbolic
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.dagger_braid_circuit
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.CNOTCircuit.three_cnot_eq_swap_on
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.CNOTCircuit.hh_cnot_hh_on
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Examples.Circuits.CNOTCircuit.disjoint_cnots_comm_4
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.Benchmarks.bench_4_rev_eq_bubble6
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.Benchmarks.bench_8_faro_order3
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.Benchmarks.bench_16_rev_sq
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.Benchmarks.bench_16_rev_dagger
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FinSetPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FinSetOpPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ComposePROP.lift_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CospanFinSetPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CospanFinSetPROP.spider_fusion
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpanFinSetPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DecoratedCospanPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DecoratedCospanPROP.phase_spider_fusion
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FreeTracedBij.instDaggerTracedPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.IntObj.embedCoreMonoidal
#eval checkNoForbiddenAxioms ``CoherenceTheorems.qudit_loop_eq_dim
#eval checkNoForbiddenAxioms ``CoherenceTheorems.three_CNOT_eq_swap
#eval checkNoForbiddenAxioms ``CoherenceTheorems.graphFunctor_isFaithful
#eval checkNoForbiddenAxioms ``CoherenceTheorems.cographFunctor_isFaithful
#eval checkNoForbiddenAxioms ``CoherenceTheorems.completeness_of_normalForm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PresentedPROP.completeness_of_normalForm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PresentedDaggerPROP.completeness_of_normalForm
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Strictify.daggerEquiv
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.scalableDaggerEquiv
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.scalable_conservative
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.matArrow_comp
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.thickSpider_comp
#eval checkNoForbiddenAxioms ``CoherenceTheorems.OpenHypergraphPROP.elim
#eval checkNoForbiddenAxioms ``CoherenceTheorems.OpenHypergraphPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DPORewriting.dpoi_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DPORewriting.dpoi_of_context
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DPORewriting.dpoiStar_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DPORewriting.ofFree_isMonogamousAcyclic
#eval checkNoForbiddenAxioms
  ``CoherenceTheorems.DPORewriting.dpoi_convex_preserves_monogamous_acyclic
#eval checkNoForbiddenAxioms ``CoherenceTheorems.BrauerPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.BrauerPROP.elimDagger
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpiderExpr.sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpiderExpr.sound_symbolic
#eval checkNoForbiddenAxioms ``CoherenceTheorems.BrauerExpr.sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpecialCommFrobInPROP.toSelfDualPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpecialCommDaggerFrobInPROP.toSelfDualDaggerPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.MatAddPROP.commBialg
#eval checkNoForbiddenAxioms ``CoherenceTheorems.QuditMatPROP.instSelfDualPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.QuditMatDaggerPROP.instSelfDualDaggerPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.LinRelDaggerPROP.instSelfDualDaggerPROP
#eval checkNoForbiddenAxioms ``CoherenceTheorems.LinRelDaggerPROP.copyFrob
#eval checkNoForbiddenAxioms ``CoherenceTheorems.LinRelDaggerPROP.addFrob
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.matArrowOf_mul
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Scalable.matArrowOf_fromBlocks_diag
#eval checkNoForbiddenAxioms ``CoherenceTheorems.completeness_of_lack_factorization
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PROPFunctor.isComplete_iff_scalable_faithful
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HopfAlgInPROP.antipode_comp_antipode
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CommBialgInPROP.toRingBialgZMod2
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HopfAlgInPROP.toRingBialgInt
#eval checkNoForbiddenAxioms ``CoherenceTheorems.MatAddPROP.elim
#eval checkNoForbiddenAxioms ``CoherenceTheorems.MatAddPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CommBialgInPROP.elimZMod2
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HopfAlgInPROP.elimInt
#eval checkNoForbiddenAxioms ``CoherenceTheorems.QuotPROP.lift_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DaggerQuotPROP.lift_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CoprodPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.DaggerCoprodPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.isComplete_of_translation
#eval checkNoForbiddenAxioms ``CoherenceTheorems.QuotPROP.isComplete_lift_iff
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ARS.confluent_iff_churchRosser
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ARS.newman_lemma
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ARS.hindley_rosen_lemma
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ARS.prop_faithful_of_rewriting
#eval checkNoForbiddenAxioms ``CoherenceTheorems.ARS.dpoi_complete_of_rewriting
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CPM.CPMProp
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CPM.cpmOf_eq_ofPure_comp_discard
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CPM.cpmOf_comp_isometry
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CPM.mapFunctor_isComplete_of_isComplete
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CPM.isComplete_of_purification
#eval checkNoForbiddenAxioms ``CoherenceTheorems.BialgExpr.sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_nest
#eval checkNoForbiddenAxioms ``CoherenceTheorems.onWires_comp_sub_eq
#eval checkNoForbiddenAxioms ``CoherenceTheorems.matAddEquivFGFreeMod
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FGFreeMod.isPullback
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FGFreeMod.imageSplit
#eval checkNoForbiddenAxioms ``Matrix.pidKernelSplit
#eval checkNoForbiddenAxioms ``Matrix.pidPullback
#eval checkNoForbiddenAxioms ``CoherenceTheorems.spanMatDaggerEquivLinSpanFGFree
#eval checkNoForbiddenAxioms ``CoherenceTheorems.linRelPROPDaggerEquivFGFree
#eval checkNoForbiddenAxioms ``CoherenceTheorems.spanMatToLinRel_isFull
#eval checkNoForbiddenAxioms ``CoherenceTheorems.SpanMatPROP.spanMatToLinRel_eq_iff_bone
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.HAPROP.equivMatAdd
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.HAPROP.toMatAdd_isComplete
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.HAPROP.equivFGFreeMod
#eval checkNoForbiddenAxioms ``CoherenceTheorems.InteractingHopf.IHSpMat.det_ne_zero_cancel
#eval checkNoForbiddenAxioms ``CoherenceTheorems.InteractingHopf.IHSpMat.isUnit_cograph_eq_inv
#eval checkNoForbiddenAxioms ``CoherenceTheorems.InteractingHopf.IHSpMat.pullback_eq
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHSp.equivIHSpMat
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHSp.equivSpanMat
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHSp.toSpanMat_isComplete
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHSp.daggerEquivLinSpanFGFree
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHRel.equivLinRel
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHRel.toLinRel_isComplete
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IHRel.daggerEquivLinRelFGFree
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IH.equivIHRelFrac
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IH.equivLinRelFrac
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IH.toLinRelFrac_isComplete
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IH.daggerEquivLinRelFGFreeFrac
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Syntax.IH.equivLinRel_of_field
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CommMonInPROP.toCommMon
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CommComonInPROP.toCommComon
#eval checkNoForbiddenAxioms ``CoherenceTheorems.CommBialgInPROP.toBimon
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HopfAlgInPROP.toHopf
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FinSetPROP.equivFintypeCat
#eval checkNoForbiddenAxioms ``CoherenceTheorems.FGFreeMod.toFGModuleCat
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HypExpr.sound_iso
#eval checkNoForbiddenAxioms ``CoherenceTheorems.HypExpr.sound_dpoiChain
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_braid_natural
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_gen_snake
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_obj_syntax
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_contextual_cancel
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_two_step
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_three_step
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.ihsp_g_bδ_cap_eq_c
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.ihsp_blackCup_slide_scale
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.ihsp_c_wμ_eq
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.ihsp_g_wη_eq_cup_c
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_native_dagger
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_dagger_cup_bend
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_native_dagger
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_rw_interactive_chain
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_rw_backward_step
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_oriented_with_distractors
#eval checkNoForbiddenAxioms ``CoherenceTheorems.OpenHypergraphDaggerPROP.elim
#eval checkNoForbiddenAxioms ``CoherenceTheorems.OpenHypergraphDaggerPROP.elim_unique
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PhaseDPORewriting.phase_dpoi_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PhaseDPORewriting.phase_dpoiStar_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.colored_dpoi_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.colored_dpoiStar_sound
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PhaseHypExpr.sound_iso
#eval checkNoForbiddenAxioms ``CoherenceTheorems.PhaseHypExpr.sound_dpoiChain
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_phase_fuse
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_phase_zero
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_phase_slide_spider_cup
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_phase_split_zx
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_phase_split_multi_wire
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_phase_obj_syntax
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_matches_phase_smoke
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tactics.DPO.ColoredFlat.ColoredHypExpr.sound_iso
#eval checkNoForbiddenAxioms
  ``CoherenceTheorems.Tactics.DPO.ColoredFlat.ColoredHypExpr.sound_dpoiChain
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_symbolic_braid_natural
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_symbolic_thick_frob_spider
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_symbolic_cupN_capN_snake
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_symbolic_obj_syntax
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_symbolic_thick_rewrite
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_prove_symbolic_cupN_cancel
#eval checkNoForbiddenAxioms ``CoherenceTheorems.Tests.DPO.dpo_iso_mixed_concrete_symbolic
