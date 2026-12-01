/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

import CoherenceTheorems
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
