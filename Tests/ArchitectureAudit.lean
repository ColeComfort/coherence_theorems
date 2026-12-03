/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

import CoherenceTheorems
import Lean

/-!
# Automated Layered-Architecture Import-DAG Audit

Verifies at compile time over Lean's `Environment` module import graph that every module in
`CoherenceTheorems` strictly respects the 8-layer acyclic architecture:

* `CategoryTheory` imports only Mathlib / Init / Std and `CategoryTheory` (zero `Lean` meta).
* `Algebra` imports only `CategoryTheory`, `Algebra`, and non-`Lean` Mathlib.
* `Coherence` imports only `CategoryTheory`, `Algebra`, `Coherence`, and non-`Lean` Mathlib.
* `Rewriting.ARS` imports only non-`Lean` Mathlib (zero `CoherenceTheorems` imports).
* `Rewriting` (other than `ARS`) imports only `Coherence.OpenHypergraph`, `Rewriting`, and
  non-`Lean` Mathlib — zero `Lean` meta, `Tactics`, `Syntax`, `Semantics`, `Completeness`,
  or `Examples`.
* `Tactics` imports only `CategoryTheory`, `Algebra`, `Coherence`, `Rewriting`, `Tactics`, `Lean`,
  and Mathlib — zero `Syntax`, `Semantics`, `Completeness`, `Examples`.
* `Syntax` never imports `Semantics`, `Completeness`, or `Examples`.
* `Semantics` imports only `CategoryTheory`, `Algebra`, `Semantics`, and non-`Lean` Mathlib.
* Nothing outside `Completeness`, `Examples`, `Tests`, and root `CoherenceTheorems` imports
  `Completeness`.
-/

open Lean Elab Command

set_option linter.hashCommand false
set_option linter.privateModule false

private def hasPrefix (m p : Name) : Bool :=
  p.isPrefixOf m

private def isCTLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.CategoryTheory

private def isAlgLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Algebra

private def isCohLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Coherence

private def isRewLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Rewriting

private def isTacLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Tactics

private def isSynLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Syntax

private def isSemLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Semantics

private def isCompLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Completeness

private def isExLayer (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems.Examples

private def isProjectMod (m : Name) : Bool :=
  hasPrefix m `CoherenceTheorems

private def isLeanMeta (m : Name) : Bool :=
  hasPrefix m `Lean

private def checkImportAllowed (modName imp : Name) : Option String :=
  if isCTLayer modName then
    if isLeanMeta imp then
      some "CategoryTheory must not import Lean metaprogramming"
    else if isProjectMod imp && !isCTLayer imp then
      some "CategoryTheory may only import CategoryTheory within CoherenceTheorems"
    else none
  else if isAlgLayer modName then
    if isLeanMeta imp then
      some "Algebra must not import Lean metaprogramming"
    else if isProjectMod imp && !(isCTLayer imp || isAlgLayer imp) then
      some "Algebra may only import CategoryTheory and Algebra within CoherenceTheorems"
    else none
  else if isCohLayer modName then
    if isLeanMeta imp then
      some "Coherence must not import Lean metaprogramming"
    else if isProjectMod imp && !(isCTLayer imp || isAlgLayer imp || isCohLayer imp) then
      some "Coherence may only import CategoryTheory, Algebra, and Coherence"
    else none
  else if modName == `CoherenceTheorems.Rewriting.ARS then
    if isLeanMeta imp then
      some "Rewriting.ARS must not import Lean metaprogramming"
    else if isProjectMod imp then
      some "Rewriting.ARS must import only Mathlib (zero CoherenceTheorems imports)"
    else none
  else if isRewLayer modName then
    if isLeanMeta imp then
      some "Rewriting must not import Lean metaprogramming"
    else if isProjectMod imp &&
        !(hasPrefix imp `CoherenceTheorems.Coherence.OpenHypergraph || isRewLayer imp) then
      some "Rewriting may only import Coherence.OpenHypergraph and Rewriting"
    else none
  else if isTacLayer modName then
    if isSynLayer imp || isSemLayer imp || isCompLayer imp || isExLayer imp then
      some "Tactics may not import Syntax, Semantics, Completeness, or Examples"
    else none
  else if isSynLayer modName then
    if isSemLayer imp || isCompLayer imp || isExLayer imp then
      some "Syntax may not import Semantics, Completeness, or Examples"
    else none
  else if isSemLayer modName then
    if isLeanMeta imp then
      some "Semantics must not import Lean metaprogramming"
    else if isProjectMod imp && !(isCTLayer imp || isAlgLayer imp || isSemLayer imp) then
      some "Semantics may only import CategoryTheory, Algebra, and Semantics"
    else none
  else if isCompLayer modName then
    if isExLayer imp then
      some "Completeness may not import Examples"
    else none
  else
    none

private def auditArchitecture : CommandElabM Unit := do
  let env ← getEnv
  let modNames := env.header.moduleNames
  let modData := env.header.moduleData
  let mut checkedCount : Nat := 0
  let mut violations : Array String := #[]
  for i in [:modNames.size] do
    let modName := modNames[i]!
    if isProjectMod modName && modName != `CoherenceTheorems then
      checkedCount := checkedCount + 1
      let data := modData[i]!
      for impObj in data.imports do
        let imp := impObj.module
        if let some reason := checkImportAllowed modName imp then
          violations := violations.push s!"{modName} imports {imp}: {reason}"
        if isCompLayer imp && !(isCompLayer modName || isExLayer modName) then
          violations := violations.push
            s!"{modName} imports {imp}: only Completeness/Examples/Tests may import Completeness"
  if checkedCount < 70 then
    throwError "Expected at least 70 CoherenceTheorems modules in audit, found {checkedCount}"
  if !violations.isEmpty then
    throwError ("Architecture boundary violations detected:\n" ++
      String.intercalate "\n" violations.toList)

#eval auditArchitecture
