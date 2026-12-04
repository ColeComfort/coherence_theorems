/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public meta import CoherenceTheorems.Tactics.DPO.Matcher
public meta import CoherenceTheorems.Tactics.DPO.Extract
public meta import CoherenceTheorems.Tactics.DPO.Reify
public meta import CoherenceTheorems.Tactics.DPO.PhaseReify
public meta import CoherenceTheorems.Tactics.DPO.ColoredReify

/-!
# Reflective BGKSZ DPOI Tactic Front-Ends (`dpo_iso`, `dpo_matches`, `dpo_prove`, `dpo_rw`)

Provides four reflective tactics backed by `OpenHypergraphPROP.elim`, `DPORewriting.dpoi_sound`,
and `DPORewriting.dpoiStar_sound` (all verification reduced purely in the kernel via `rfl`;
zero `native_decide`, standard axioms only):

* `dpo_iso` / `dpo_iso using F`: closes `lhs = rhs` when two multi-generator PROP diagrams are
  equal modulo SMC wiring + cup/cap bending + special commutative Frobenius (0-step hypergraph
  isomorphism), pushing `D.dagger` natively when `F : SpecialCommDaggerFrobInPROP D`, fusing and
  sliding symbolic phases natively when `F : PhaseFrobInPROP M P`, and automatically lifting to
  colored thick-wire hypergraphs for symbolic arities `∀ m n k : ℕ`.
* `dpo_matches [r1, → r2, ← r3]` / `... using F`: reifies the current goal and prints which
  axioms have valid BGKSZ DPOI matches, matched generator edges/vertices, and convexity flags.
* `dpo_prove [r1, → r2, ← r3]` / `... using F`: searches via tiered bidirectional best-first
  search (with structural fingerprinting and pure-wire pruning) for a DPOI rewrite chain
  `G₁ ⇒* G₂` and certifies the goal in Lean's kernel via `HypExpr.sound_dpoiChain_of_eq`
  (or `PhaseHypExpr.sound_dpoiChain_of_eq` / `ColoredHypExpr.sound_dpoiChain_of_eq`).
* `dpo_rw [r1, ← r2, ...]` / `... using F`: applies one verified BGKSZ DPOI rewrite step to
  `lhs` modulo SMC + cup/cap + Frobenius, extracts a clean PROP term via constructive BGKSZ
  decomposition (`DPOExtract.extractHypExpr`), and replaces `lhs` in the goal (no depth limit).
-/

public meta section

open Lean Meta Elab Tactic
open CoherenceTheorems CoherenceTheorems.DPOMatcher CoherenceTheorems.DPOExtract
  CoherenceTheorems.DPOTactic CoherenceTheorems.DPOPhaseTactic CoherenceTheorems.DPOColoredTactic

namespace CoherenceTheorems.DPOTactic

/-- Syntax category for an optionally oriented rule item (`→ r`, `← r`, or `r`). -/
declare_syntax_cat dpoRuleItem
syntax "→ " term : dpoRuleItem
syntax "← " term : dpoRuleItem
syntax term : dpoRuleItem

/-- Parse a `dpoRuleItem` syntax node into `(RuleDir, Term)`, using `defaultDir` when no arrow
is given. -/
def parseRuleItem (defaultDir : RuleDir) (stx : TSyntax `dpoRuleItem) :
    TacticM (RuleDir × Term) :=
  match stx with
  | `(dpoRuleItem| → $t:term) => return (.fwd, t)
  | `(dpoRuleItem| ← $t:term) => return (.bwd, t)
  | `(dpoRuleItem| $t:term) => return (defaultDir, t)
  | _ => throwError "dpo: invalid rule item `{stx}`"

/-- Extract `(u, P, lhs, rhs)` from the main equality goal. -/
def extractGoalEq : TacticM (Level × Expr × Expr × Expr) := do
  let goalTy ← whnf (← getMainTarget)
  let some (eqTy, lhs, rhs) := goalTy.eq?
    | throwError "dpo: expected an equality goal `lhs = rhs`, got `{goalTy}`"
  let (u, P, _, _) ← extractPROPAndEndpoints eqTy
  return (u, P, lhs, rhs)

/-- Close the goal `lhs = rhs` using a verified `FlatIsoWitness` via `HypExpr.sound_iso_of_eq`
and kernel `rfl` (zero `native_decide`). -/
def closeWithIso (ctx : DPOCtx) (rL rR : ReifyResult) (lhs rhs : Expr)
    (w : FlatIsoWitness) : TacticM Unit := do
  let wExpr := quoteFlatIsoWitness w
  let hIso ← mkEqRefl (mkConst ``Bool.true)
  let pf ← mkAppOptM ``HypExpr.sound_iso_of_eq
    #[some ctx.frob.P, some ctx.frob.F, some ctx.sigExpr, some ctx.envFnExpr,
      some rL.mExpr, some rL.nExpr, some lhs, some rhs,
      some rL.ast, some rR.ast, some rL.pf, some rR.pf, some wExpr, some hIso]
  closeMainGoal `dpo_iso pf

/-- Format a list of matched edge indices (or matched vertex indices for pure wire/spider
patterns) in `G` with their pretty-printed generator labels. -/
def formatMatchedEdges (ctx : DPOCtx) (G : FlatOpenHyp) (m : FlatHomWitness) : String :=
  if m.eMap.isEmpty then
    let vs := m.vMap.map fun v => s!"v#{v}"
    s!"(wire/spider at [{String.intercalate ", " vs}])"
  else
    let parts := m.eMap.map fun j =>
      let e := G.edges.getD j default
      let lbl := if h : e.label < ctx.gens.size then ctx.gens[e.label].ppName else s!"gen#{e.label}"
      s!"edge#{j}[{lbl}]"
    String.intercalate ", " parts

/-- Format diagnostic match report for one side (`lhs` or `rhs`) of the goal. -/
def formatSideMatches (sideLabel : String) (ctx : DPOCtx) (G : FlatOpenHyp)
    (elabRules : List ElaboratedRule) (ms : List FoundMatch) : String :=
  if ms.isEmpty then
    s!"{sideLabel} ({G.numV} verts, {G.edges.length} edges): no valid DPOI matches"
  else
    let lines := ms.map fun fm =>
      let rName := match elabRules[fm.ruleIdx]? with
        | some er => er.name
        | none => s!"rule#{fm.ruleIdx}"
      let dir := if fm.rev then "←" else "→"
      let cvx := if fm.isConvex then "convex" else "non-convex"
      let edgesStr := formatMatchedEdges ctx G fm.step.m
      s!"  • {rName} ({dir}, {cvx}): matches {edgesStr} " ++
      s!"(result: {fm.step.next.numV} verts, {fm.step.next.edges.length} edges)"
    s!"{sideLabel} ({G.numV} verts, {G.edges.length} edges): {ms.length} DPOI match(es):\n" ++
      String.intercalate "\n" lines

/-- Core implementation of `dpo_iso`. -/
def runDpoIso (optFStx : Option Term) : TacticM Unit := withMainContext do
  let (u, P, lhs, rhs) ← extractGoalEq
  let optF ← optFStx.mapM (fun stx => Tactic.elabTerm stx none)
  if let some pf ← tryResolvePhaseFrobInfo u P optF [lhs, rhs] then
    runPhaseDpoIso pf lhs rhs
    return
  let frob ← resolveFrobInfo u P optF [lhs, rhs]
  if ← anyHasSymbolicArity [lhs, rhs] then
    runColoredDpoIso frob lhs rhs
    return
  let gens ← collectGens frob lhs #[]
  let gens ← collectGens frob rhs gens
  let ctx := mkDPOCtx frob gens
  let rL ← reifyExpr ctx lhs
  let rR ← reifyExpr ctx rhs
  if rL.m != rR.m || rL.n != rR.n then
    throwError "dpo_iso: endpoint mismatch ({rL.m}→{rL.n} vs {rR.m}→{rR.n})"
  match findIso rL.hyp rR.hyp with
  | some w => closeWithIso ctx rL rR lhs rhs w
  | none =>
    throwError "dpo_iso: diagrams are not isomorphic modulo SMC + Frobenius \
      (lhs: {rL.hyp.numV} verts, {rL.hyp.edges.length} edges; \
       rhs: {rR.hyp.numV} verts, {rR.hyp.edges.length} edges)"

/-- Core implementation of `dpo_matches`. -/
def runDpoMatches (ruleStxs : Array (TSyntax `dpoRuleItem)) (optFStx : Option Term) :
    TacticM Unit := withMainContext do
  let (u, P, lhs, rhs) ← extractGoalEq
  let optF ← optFStx.mapM (fun stx => Tactic.elabTerm stx none)
  let mut rawRules : List RawRule := []
  let mut dirs : List RuleDir := []
  for stx in ruleStxs do
    let (dir, t) ← parseRuleItem .both stx
    rawRules := rawRules ++ [← elabRawRule u P t]
    dirs := dirs ++ [dir]
  let allExprs := lhs :: rhs :: rawRules.flatMap (fun r => [r.lhs, r.rhs])
  if let some pf ← tryResolvePhaseFrobInfo u P optF allExprs then
    runPhaseDpoMatches pf lhs rhs rawRules dirs
    return
  let frob ← resolveFrobInfo u P optF allExprs
  if ← anyHasSymbolicArity allExprs then
    runColoredDpoMatches frob lhs rhs rawRules dirs
    return
  let mut gens : Array GenEntry := #[]
  gens ← collectGens frob lhs gens
  gens ← collectGens frob rhs gens
  for r in rawRules do
    gens ← collectGens frob r.lhs gens
    gens ← collectGens frob r.rhs gens
  let ctx := mkDPOCtx frob gens
  let rL ← reifyExpr ctx lhs
  let rR ← reifyExpr ctx rhs
  let (_, _, ruleHyps, elabRules) ← buildReifiedRules ctx rawRules
  let mL := findAllRuleMatchesDirected ctx.sig ruleHyps dirs rL.hyp
  let mR := findAllRuleMatchesDirected ctx.sig ruleHyps dirs rR.hyp
  let msg :=
    formatSideMatches "LHS" ctx rL.hyp elabRules mL ++ "\n" ++
    formatSideMatches "RHS" ctx rR.hyp elabRules mR
  logInfo msg

/-- Core implementation of `dpo_prove`. -/
def runDpoProve (ruleStxs : Array (TSyntax `dpoRuleItem)) (optFStx : Option Term)
    (maxHalfDepth : Nat := 5) : TacticM Unit := withMainContext do
  let (u, P, lhs, rhs) ← extractGoalEq
  let optF ← optFStx.mapM (fun stx => Tactic.elabTerm stx none)
  let mut rawRules : List RawRule := []
  let mut dirs : List RuleDir := []
  for stx in ruleStxs do
    let (dir, t) ← parseRuleItem .both stx
    rawRules := rawRules ++ [← elabRawRule u P t]
    dirs := dirs ++ [dir]
  let allExprs := lhs :: rhs :: rawRules.flatMap (fun r => [r.lhs, r.rhs])
  if let some pf ← tryResolvePhaseFrobInfo u P optF allExprs then
    runPhaseDpoProve pf lhs rhs rawRules dirs maxHalfDepth
    return
  let frob ← resolveFrobInfo u P optF allExprs
  if ← anyHasSymbolicArity allExprs then
    runColoredDpoProve frob lhs rhs rawRules dirs maxHalfDepth
    return
  let mut gens : Array GenEntry := #[]
  gens ← collectGens frob lhs gens
  gens ← collectGens frob rhs gens
  for r in rawRules do
    gens ← collectGens frob r.lhs gens
    gens ← collectGens frob r.rhs gens
  let ctx := mkDPOCtx frob gens
  let rL ← reifyExpr ctx lhs
  let rR ← reifyExpr ctx rhs
  if rL.m != rR.m || rL.n != rR.n then
    throwError "dpo_prove: endpoint mismatch ({rL.m}→{rL.n} vs {rR.m}→{rR.n})"
  let (rulesListExpr, rulesHoldExpr, ruleHyps, _) ← buildReifiedRules ctx rawRules
  match searchDPOIChainDirected ctx.sig ruleHyps dirs rL.hyp rR.hyp maxHalfDepth with
  | none =>
    throwError "dpo_prove: no DPOI rewrite chain found within half-depth {maxHalfDepth} \
      using {rawRules.length} rule(s)"
  | some (Sum.inl w) =>
    closeWithIso ctx rL rR lhs rhs w
  | some (Sum.inr steps) =>
    let stepsExpr := quoteStepList steps
    let hChk ← mkEqRefl (mkConst ``Bool.true)
    let pf ← mkAppOptM ``HypExpr.sound_dpoiChain_of_eq
      #[some ctx.frob.P, some ctx.frob.F, some ctx.sigExpr, some ctx.envFnExpr,
        some rL.mExpr, some rL.nExpr, some lhs, some rhs,
        some rulesListExpr, some rulesHoldExpr,
        some rL.ast, some rR.ast, some rL.pf, some rR.pf,
        some stepsExpr, some hChk]
    closeMainGoal `dpo_prove pf

/-- Core implementation of interactive single-step `dpo_rw` (rewrites `lhs` by one verified
BGKSZ DPOI step and extracts a clean PROP term via `DPOExtract.extractHypExpr`). -/
def runDpoRw (ruleStxs : Array (TSyntax `dpoRuleItem)) (optFStx : Option Term) :
    TacticM Unit := withMainContext do
  let (u, P, lhs, rhs) ← extractGoalEq
  let optF ← optFStx.mapM (fun stx => Tactic.elabTerm stx none)
  let mut rawRules : List RawRule := []
  let mut dirs : List RuleDir := []
  for stx in ruleStxs do
    let (dir, t) ← parseRuleItem .fwd stx
    rawRules := rawRules ++ [← elabRawRule u P t]
    dirs := dirs ++ [dir]
  let allExprs := lhs :: rhs :: rawRules.flatMap (fun r => [r.lhs, r.rhs])
  let frob ← resolveFrobInfo u P optF allExprs
  let mut gens : Array GenEntry := #[]
  gens ← collectGens frob lhs gens
  for r in rawRules do
    gens ← collectGens frob r.lhs gens
    gens ← collectGens frob r.rhs gens
  let ctx := mkDPOCtx frob gens
  let rL ← reifyExpr ctx lhs
  let (rulesListExpr, rulesHoldExpr, ruleHyps, _) ← buildReifiedRules ctx rawRules
  let ms := findAllRuleMatchesDirected ctx.sig ruleHyps dirs rL.hyp 16 false
  let some fm := ms.head?
    | throwError "dpo_rw: no valid DPOI match found on LHS for the given rule(s)"
  let H := fm.step.next
  let eH := extractHypExpr ctx.sig H
  let some w := findIso H eH.eval
    | throwError "dpo_rw: internal error — extracted HypExpr is not isomorphic to DPOI result"
  let step' := postCompStepIso fm.step eH.eval w
  if !(checkDPOIChain ctx.sig ruleHyps rL.hyp eH.eval [step']) then
    throwError "dpo_rw: internal error — extracted DPOI step failed self-check"
  let (astHExpr, newLhsExpr) ← quoteHypExprAndDenote ctx eH
  let pfH ← mkEqRefl newLhsExpr
  let stepsExpr := quoteStepList [step']
  let hChk ← mkEqRefl (mkConst ``Bool.true)
  let hStep ← mkAppOptM ``HypExpr.sound_dpoiChain_of_eq
    #[some ctx.frob.P, some ctx.frob.F, some ctx.sigExpr, some ctx.envFnExpr,
      some rL.mExpr, some rL.nExpr, some lhs, some newLhsExpr,
      some rulesListExpr, some rulesHoldExpr,
      some rL.ast, some astHExpr, some rL.pf, some pfH,
      some stepsExpr, some hChk]
  let newGoalTy ← mkEq newLhsExpr rhs
  let newMVar ← mkFreshExprSyntheticOpaqueMVar newGoalTy
  let fullPf ← mkEqTrans hStep newMVar
  let goal ← getMainGoal
  goal.assign fullPf
  replaceMainGoal [newMVar.mvarId!]

/-! ### Tactic Syntax & Elaborators -/

/-- Close an equality `lhs = rhs` of fixed-arity PROP diagrams (raw `P.Hom m n` or `P.Obj`)
when both sides represent isomorphic open hypergraphs modulo SMC wiring, compact-closed
cup/cap bending, special commutative Frobenius, and (when `F : SpecialCommDaggerFrobInPROP D`)
native `D.dagger` pushing. -/
syntax (name := dpoIsoTactic) "dpo_iso" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| dpo_iso $[using $f]?) => runDpoIso f

/-- Reify the current equality goal and report all valid BGKSZ DPOI matches of the listed
(optionally oriented `→ r` / `← r`) axioms on `LHS` and `RHS`. -/
syntax (name := dpoMatchesTactic)
  "dpo_matches" " [" dpoRuleItem,* "]" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| dpo_matches [$rs,*] $[using $f]?) => runDpoMatches rs.getElems f

/-- Prove an equality `lhs = rhs` of fixed-arity PROP diagrams by tiered bidirectional best-first
search over the listed (optionally oriented `→ r` / `← r`) axioms modulo SMC + cup/cap +
Frobenius (+ native `D.dagger`), certified purely in Lean's kernel via `rfl`
(zero `native_decide`). -/
syntax (name := dpoProveTactic)
  "dpo_prove" " [" dpoRuleItem,* "]" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| dpo_prove [$rs,*] $[using $f]?) => runDpoProve rs.getElems f

/-- Apply a single verified BGKSZ DPOI rewrite step (default forward `→`, or `← r` for backward)
to `lhs` modulo SMC + cup/cap + Frobenius and extract the resulting diagram back into clean PROP
syntax, leaving the rewritten equality as the new goal. -/
syntax (name := dpoRwTactic)
  "dpo_rw" " [" dpoRuleItem,* "]" (" using " term)? : tactic

elab_rules : tactic
  | `(tactic| dpo_rw [$rs,*] $[using $f]?) => runDpoRw rs.getElems f

end CoherenceTheorems.DPOTactic
