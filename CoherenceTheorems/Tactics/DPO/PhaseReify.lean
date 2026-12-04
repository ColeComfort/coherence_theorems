/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public meta import CoherenceTheorems.Tactics.DPO.PhaseFlat
public meta import CoherenceTheorems.Tactics.DPO.PhaseMatcher
public meta import CoherenceTheorems.Tactics.DPO.Reify

/-!
# `MetaM` Reifier and Runners for Phase-Decorated BGKSZ DPOI Tactics

Automatic `PhaseFrobInPROP M P` support for `dpo_iso`, `dpo_matches`, and `dpo_prove` over any
`[AddCommMonoid M]` (zero `[DecidableEq M]`, zero `native_decide`, kernel `rfl` only):

* Collects both opaque generators (`FlatSig`) and symbolic phase atoms (`PhaseEnv M k`) in Pass 1.
* Splits additive phase expressions `0` and `α + β` into canonical sorted `PhaseBag`s so phase
  spider fusion (`F.phase α ≫ F.phase β = F.phase (α + β)`), `F.phase 0 = id 1`, and phase sliding
  across cups/caps/spiders all become 0-step `dpo_iso`, and `dpo_prove` performs automatic spider
  phase splitting via `bagSub?`.
-/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems CoherenceTheorems.DPOMatcher CoherenceTheorems.DPOTactic

namespace CoherenceTheorems.DPOPhaseTactic

/-! ### Quoting Phase Witnesses -/

/-- Quote a `List PhaseBag` (`List (List ℕ)`) to `Expr`. -/
def quotePhaseBagList (bags : List PhaseBag) : Expr :=
  let bagTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Nat)
  quoteList bagTy quoteNatList bags

/-- Quote a `FlatPhaseDPOIStepWitness` to `Expr`. -/
def quoteFlatPhaseDPOIStepWitness (w : FlatPhaseDPOIStepWitness) : Expr :=
  mkApp3 (mkConst ``FlatPhaseDPOIStepWitness.mk)
    (quoteFlatDPOIStepWitness w.step)
    (quotePhaseBagList w.phasesC)
    (quotePhaseBagList w.phasesNext)

/-- Quote a `List FlatPhaseDPOIStepWitness` to `Expr`. -/
def quotePhaseStepList (steps : List FlatPhaseDPOIStepWitness) : Expr :=
  quoteList (mkConst ``FlatPhaseDPOIStepWitness) quoteFlatPhaseDPOIStepWitness steps

/-! ### Phase Frobenius Discovery -/

/-- Cached `PhaseFrobInPROP M P` context for phase-aware reification. -/
structure PhaseFrobInfo where
  u : Level
  M : Expr
  instAdd : Expr
  P : Expr
  F : Expr
  frobInfo : FrobInfo

/-- Build `PhaseFrobInfo` from `(M, instAdd, P, F : PhaseFrobInPROP M P)`. -/
def mkPhaseFrobInfo (u : Level) (M instAdd P F : Expr) : MetaM PhaseFrobInfo := do
  let baseF := mkApp4 (mkConst ``PhaseFrobInPROP.toSpecialCommFrobInPROP [u]) M instAdd P F
  let frobInfo ← mkFrobInfo u P baseF none
  return { u, M, instAdd, P, F, frobInfo }

/-- Try to recognize `e` as a `PhaseFrobInPROP M P`. -/
def coerceToPhaseFrob? (u : Level) (P e : Expr) : MetaM (Option PhaseFrobInfo) := do
  let ty ← try whnfR (← inferType e) catch _ => return none
  match ty.getAppFnArgs with
  | (``PhaseFrobInPROP, #[M, instAdd, P']) =>
    if ← isDefEq P P' then return some (← mkPhaseFrobInfo u M instAdd P e) else return none
  | _ => return none

/-- Scan an expression `e` to discover a `PhaseFrobInPROP M P`. -/
partial def findPhaseFrobInExpr (u : Level) (P e : Expr) : MetaM (Option PhaseFrobInfo) := do
  let e := e.consumeMData
  if let some res ← coerceToPhaseFrob? u P e then
    return some res
  match e with
  | .app f a =>
    if let some res ← findPhaseFrobInExpr u P f then return some res
    findPhaseFrobInExpr u P a
  | _ => return none

/-- Search local context for a `PhaseFrobInPROP M P`. -/
def findPhaseFrobInLocalCtx (u : Level) (P : Expr) : MetaM (Option PhaseFrobInfo) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    if let some res ← coerceToPhaseFrob? u P ldecl.toExpr then
      return some res
  return none

/-- Try to resolve a `PhaseFrobInfo` from optional `using F`, goal/rule expressions, or context.
Returns `none` if the explicit `using F` is not a `PhaseFrobInPROP` (so callers fall back to
standard unphased `dpo_*`). -/
def tryResolvePhaseFrobInfo (u : Level) (P : Expr) (optF : Option Expr) (exprs : List Expr) :
    MetaM (Option PhaseFrobInfo) := do
  if let some fRaw := optF then
    return ← coerceToPhaseFrob? u P fRaw
  for e in exprs do
    if let some pf ← findPhaseFrobInExpr u P e then
      return some pf
  findPhaseFrobInLocalCtx u P

/-! ### Pass 1: Collecting Generators & Symbolic Phase Atoms -/

/-- State collected during Pass 1 for phase-decorated reification. -/
structure PhaseCollectState where
  gens : Array GenEntry := #[]
  atoms : Array Expr := #[]

/-- Intern a symbolic phase atom `g : M` into `atoms`, deduplicating by `isDefEq`. -/
def internPhaseAtom (atoms : Array Expr) (g : Expr) : MetaM (Nat × Array Expr) := do
  for h : i in [:atoms.size] do
    if ← isDefEq g atoms[i] then
      return (i, atoms)
  let idx := atoms.size
  return (idx, atoms.push g)

/-- Pass 1 for a phase term `g : M`: split `0` and `g₁ + g₂`, interning atomic leaves. -/
partial def collectPhaseAtoms (g : Expr) (atoms : Array Expr) (depth : Nat := 64) :
    MetaM (Array Expr) := do
  if depth == 0 then return (← internPhaseAtom atoms g).2
  let g ← instantiateMVars g
  let g := g.consumeMData
  match g.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) =>
    if n.rawNatLit? == some 0 then return atoms
  | (``Zero.zero, #[_, _]) => return atoms
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``Add.add, #[_, _, a, b]) =>
    let atoms ← collectPhaseAtoms a atoms (depth - 1)
    return ← collectPhaseAtoms b atoms (depth - 1)
  | _ => pure ()
  return (← internPhaseAtom atoms g).2

/-- Pass 1: Traverse morphism `e` collecting both opaque generators and symbolic phase atoms. -/
partial def collectPhaseGens (pf : PhaseFrobInfo) (e : Expr) (st : PhaseCollectState)
    (depth : Nat := 128) : MetaM PhaseCollectState := do
  if depth == 0 then
    throwError "dpo (phase): reification depth exceeded while scanning `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← collectPhaseGens pf (body.instantiate1 val) st (depth - 1)
  if e.isHeadBetaTarget then
    return ← collectPhaseGens pf e.headBeta st (depth - 1)
  -- Structural Iso projections.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso])
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, _, _])
    | (``MonoidalCategoryStruct.associator, #[_, _, _, _, _, _])
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, _])
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, _]) => return st
    | _ => pure ()
  | _ => pure ()
  -- PROP / Monoidal / PhaseFrob constructors.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, _])
  | (``CategoryStruct.id, #[_, _, _])
  | (``PROP.braid, #[_, _, _])
  | (``CategoryTheory.eqToHom, #[_, _, _, _, _]) => return st
  | (``PROP.comp, #[_, _, _, _, f, g])
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g])
  | (``PROP.tensor, #[_, _, _, _, _, f, g])
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let st ← collectPhaseGens pf f st (depth - 1)
    return ← collectPhaseGens pf g st (depth - 1)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, _, _, _, f])
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, _])
  | (``CoherenceTheorems.homCast, #[_, _, _, _, _, _, _, f]) =>
    return ← collectPhaseGens pf f st (depth - 1)
  | (``PhaseFrobInPROP.phase, #[_, _, _, F', g]) =>
    if ← isDefEq F' pf.F then
      return { st with atoms := ← collectPhaseAtoms g st.atoms }
  | (``PhaseFrobInPROP.spider, #[_, _, _, F', g, _, _]) =>
    if ← isDefEq F' pf.F then
      return { st with atoms := ← collectPhaseAtoms g st.atoms }
  | (``PhaseFrobInPROP.bone, #[_, _, _, F', g]) =>
    if ← isDefEq F' pf.F then
      return { st with atoms := ← collectPhaseAtoms g st.atoms }
  | (``SpecialCommFrobInPROP.spider, #[_, F', _, _]) =>
    if ← isDefEq F' pf.frobInfo.F then return st
  | (``SpecialCommFrobInPROP.bone, #[_, F']) =>
    if ← isDefEq F' pf.frobInfo.F then return st
  | (``CommMonInPROP.mergeN, #[_, M', _]) =>
    if ← isDefEq M' pf.frobInfo.fMon then return st
  | (``SpecialCommFrobInPROP.splitN, #[_, C', _]) =>
    if ← isDefEq C' pf.frobInfo.fComon then return st
  | _ => pure ()
  -- Arity-gated Frobenius constants `(μ, η, δ, ε, cup, cap)` or opaque generator leaf.
  let ty ← inferType e
  let (_, P', mE, nE) ← extractPROPAndEndpoints ty
  if !(← isDefEq P' pf.P) then
    throwError "dpo (phase): subexpression `{e}` belongs to `{P'}` rather than `{pf.P}`"
  let some m ← evalNatExpr mE |
    throwError "dpo (phase): non-concrete input arity `{mE}` on `{e}`"
  let some n ← evalNatExpr nE |
    throwError "dpo (phase): non-concrete output arity `{nE}` on `{e}`"
  if (← matchFrobConst? pf.frobInfo e m n).isSome then
    return st
  let (_, gens') ← internGen st.gens m n e
  return { st with gens := gens' }

/-! ### Fixed Phase Context & Pass 2 Reification -/

/-- Fixed context built after Pass 1 finishes collecting all generators and phase atoms. -/
structure PhaseDPOCtx where
  pf : PhaseFrobInfo
  gens : Array GenEntry
  atoms : Array Expr
  sig : FlatSig
  sigExpr : Expr
  envFnExpr : Expr
  pEnvFnExpr : Expr

/-- Build `PhaseEnv M k` expression from collected phase atoms. -/
def buildPhaseEnvExpr (M : Expr) (atoms : Array Expr) : Expr :=
  let rec go (idx : Nat) : Nat × Expr :=
    if h : idx < atoms.size then
      let (k, rest) := go (idx + 1)
      (k + 1, mkApp4 (mkConst ``PhaseEnv.cons) M (mkNatLit k) atoms[idx] rest)
    else
      (0, mkApp (mkConst ``PhaseEnv.nil) M)
  (go 0).2

/-- Assemble a fixed `PhaseDPOCtx` from `PhaseFrobInfo` and Pass-1 state. -/
def mkPhaseDPOCtx (pf : PhaseFrobInfo) (st : PhaseCollectState) : MetaM PhaseDPOCtx := do
  let sig : FlatSig := st.gens.toList.map fun g => (g.m, g.n)
  let sigExpr := quoteFlatSig sig
  let envExpr := buildGenEnvExpr pf.u pf.P st.gens
  let envFnExpr := mkApp3 (mkConst ``GenEnv.get [pf.u]) pf.P sigExpr envExpr
  let pEnvExpr := buildPhaseEnvExpr pf.M st.atoms
  let zeroInst ← synthInstance (mkApp (mkConst ``Zero [Level.zero]) pf.M)
  let pEnvFnExpr := mkApp4 (mkConst ``PhaseEnv.get)
    pf.M zeroInst (mkNatLit st.atoms.size) pEnvExpr
  return { pf, gens := st.gens, atoms := st.atoms, sig, sigExpr, envFnExpr, pEnvFnExpr }

/-- Lookup phase atom `g` in `ctx.atoms`. -/
def lookupPhaseAtomIdx (ctx : PhaseDPOCtx) (g : Expr) : MetaM Nat := do
  for h : i in [:ctx.atoms.size] do
    if ← isDefEq g ctx.atoms[i] then
      return i
  throwError "dpo (phase): internal error — phase atom `{g}` not found in Pass-1 table"

/-- Pass 2 for a phase expression `g : M`, returning
`(bag, bagExpr, pf : g = evalPhaseBag ...)`. -/
partial def reifyPhaseTerm (ctx : PhaseDPOCtx) (g : Expr) (depth : Nat := 64) :
    MetaM (PhaseBag × Expr × Expr) := do
  let g ← instantiateMVars g
  let g := g.consumeMData
  let M := ctx.pf.M
  let instAdd := ctx.pf.instAdd
  let pEnv := ctx.pEnvFnExpr
  if depth > 0 then
    match g.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) =>
      if n.rawNatLit? == some 0 then
        let pf := mkApp3 (mkConst ``PhaseHypExpr.phaseBag_zero) M instAdd pEnv
        return ([], quoteNatList [], pf)
    | (``Zero.zero, #[_, _]) =>
      let pf := mkApp3 (mkConst ``PhaseHypExpr.phaseBag_zero) M instAdd pEnv
      return ([], quoteNatList [], pf)
    | (``HAdd.hAdd, #[_, _, _, _, a, b])
    | (``Add.add, #[_, _, a, b]) =>
      let (b1, b1E, pf1) ← reifyPhaseTerm ctx a (depth - 1)
      let (b2, b2E, pf2) ← reifyPhaseTerm ctx b (depth - 1)
      let merged := mergeSorted b1 b2
      let pf ← mkAppOptM ``PhaseHypExpr.phaseBag_add
        #[some M, some instAdd, some pEnv, some a, some b, some b1E, some b2E, some pf1, some pf2]
      return (merged, quoteNatList merged, pf)
    | _ => pure ()
  let idx ← lookupPhaseAtomIdx ctx g
  let pf := mkApp4 (mkConst ``PhaseHypExpr.phaseBag_atom) M instAdd pEnv (mkNatLit idx)
  return ([idx], quoteNatList [idx], pf)

/-- Result of Pass-2 phase-decorated reification. -/
structure PhaseReifyResult where
  m : ℕ
  n : ℕ
  mExpr : Expr
  nExpr : Expr
  ast : Expr
  pf : Expr
  hyp : FlatPhaseHyp

/-- Lookup a generator `e` of concrete arity `(m, n)` in `ctx.gens`. -/
def lookupPhaseGenIdx (ctx : PhaseDPOCtx) (m n : ℕ) (e : Expr) : MetaM Nat := do
  for h : i in [:ctx.gens.size] do
    let entry := ctx.gens[i]
    if entry.m == m && entry.n == n then
      if ← isDefEq e entry.expr then
        return i
  throwError "dpo (phase): internal error — generator `{e}` not found in Pass-1 signature"

/-- Pass 2: Reify `e` into `PhaseHypExpr ctx.sigExpr m n` with proof and `FlatPhaseHyp`. -/
partial def reifyPhaseExpr (ctx : PhaseDPOCtx) (e : Expr) (depth : Nat := 128) :
    MetaM PhaseReifyResult := do
  if depth == 0 then
    throwError "dpo (phase): reification depth exceeded on `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifyPhaseExpr ctx (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifyPhaseExpr ctx e.headBeta (depth - 1)
  let u := ctx.pf.u
  let M := ctx.pf.M
  let instAdd := ctx.pf.instAdd
  let P := ctx.pf.P
  let F := ctx.pf.F
  let sigE := ctx.sigExpr
  let pEnv := ctx.pEnvFnExpr
  let envFn := ctx.envFnExpr
  let getNat (x : Expr) : MetaM Nat := do
    match ← evalNatExpr x with
    | some k => return k
    | none => throwError "dpo (phase): expected concrete `ℕ` arity, got `{x}`"
  -- 1. `Iso.hom` / `Iso.inv` projections.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let mx ← objValExpr X; let my ← objValExpr Y
      let m ← getNat mx; let n ← getNat my
      let ast := mkApp3 (mkConst ``PhaseHypExpr.braid) sigE (mkNatLit m) (mkNatLit n)
      return { m := m + n, n := n + m, mExpr := mkNatLit (m + n), nExpr := mkNatLit (n + m),
               ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.braidHyp m n }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X; let my ← objValExpr Y; let mz ← objValExpr Z
      let nx ← getNat mx; let ny ← getNat my; let nz ← getNat mz
      let mL ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[mx, my], mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, ← mkAppM ``HAdd.hAdd #[my, mz]]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mR mL mR mR
        (← mkAppM ``Eq.symm #[hAssoc]) (← mkEqRefl mR)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mR)
      let pf ← mkAppOptM ``PhaseHypExpr.associator_hom_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some X, some Y, some Z]
      let tot := nx + ny + nz
      return { m := tot, n := tot, mExpr := mL, nExpr := mR,
               ast, pf, hyp := FlatPhaseHyp.idHyp tot }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mx mL mx mx
        (← mkAppM ``Eq.symm #[hZero]) (← mkEqRefl mx)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mx)
      let pf ← mkAppOptM ``PhaseHypExpr.leftUnitor_hom_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some X]
      return { m := nx, n := nx, mExpr := mL, nExpr := mx,
               ast, pf, hyp := FlatPhaseHyp.idHyp nx }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mx mL mx mx
        (← mkAppM ``Eq.symm #[hZero]) (← mkEqRefl mx)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mx)
      let pf ← mkAppOptM ``PhaseHypExpr.rightUnitor_hom_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some X]
      return { m := nx, n := nx, mExpr := mL, nExpr := mx,
               ast, pf, hyp := FlatPhaseHyp.idHyp nx }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let mx ← objValExpr X; let my ← objValExpr Y
      let m ← getNat mx; let n ← getNat my
      let ast := mkApp3 (mkConst ``PhaseHypExpr.braid) sigE (mkNatLit n) (mkNatLit m)
      return { m := n + m, n := m + n, mExpr := mkNatLit (n + m), nExpr := mkNatLit (m + n),
               ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.braidHyp n m }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X; let my ← objValExpr Y; let mz ← objValExpr Z
      let nx ← getNat mx; let ny ← getNat my; let nz ← getNat mz
      let mL ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[mx, my], mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, ← mkAppM ``HAdd.hAdd #[my, mz]]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mL mR mL mL hAssoc (← mkEqRefl mL)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mL)
      let pf ← mkAppOptM ``PhaseHypExpr.associator_inv_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some X, some Y, some Z]
      let tot := nx + ny + nz
      return { m := tot, n := tot, mExpr := mR, nExpr := mL,
               ast, pf, hyp := FlatPhaseHyp.idHyp tot }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mL mx mL mL hZero (← mkEqRefl mL)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mL)
      let pf ← mkAppOptM ``PhaseHypExpr.leftUnitor_inv_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some X]
      return { m := nx, n := nx, mExpr := mx, nExpr := mL,
               ast, pf, hyp := FlatPhaseHyp.idHyp nx }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE mL mx mL mL hZero (← mkEqRefl mL)
        (mkApp2 (mkConst ``PhaseHypExpr.id) sigE mL)
      let pf ← mkAppOptM ``PhaseHypExpr.rightUnitor_inv_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some X]
      return { m := nx, n := nx, mExpr := mx, nExpr := mL,
               ast, pf, hyp := FlatPhaseHyp.idHyp nx }
    | _ => pure ()
  | _ => pure ()
  -- 2. Structural PROP / Monoidal / PhaseFrob constructors.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, nE]) =>
    let n ← getNat nE
    let ast := mkApp2 (mkConst ``PhaseHypExpr.id) sigE (mkNatLit n)
    return { m := n, n := n, mExpr := mkNatLit n, nExpr := mkNatLit n,
             ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.idHyp n }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let mx ← objValExpr X; let n ← getNat mx
    let ast := mkApp2 (mkConst ``PhaseHypExpr.id) sigE (mkNatLit n)
    return { m := n, n := n, mExpr := mkNatLit n, nExpr := mkNatLit n,
             ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.idHyp n }
  | (``PROP.braid, #[_, mE, nE]) =>
    let m ← getNat mE; let n ← getNat nE
    let ast := mkApp3 (mkConst ``PhaseHypExpr.braid) sigE (mkNatLit m) (mkNatLit n)
    return { m := m + n, n := n + m, mExpr := mkNatLit (m + n), nExpr := mkNatLit (n + m),
             ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.braidHyp m n }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, hEq]) =>
    let mx ← objValExpr X; let my ← objValExpr Y
    let m ← getNat mx; let n ← getNat my
    let valProj := mkApp (mkConst ``PROP.Obj.val [u]) P
    let hVal ← mkAppM ``congrArg #[valProj, hEq]
    let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE my mx my my
      (← mkAppM ``Eq.symm #[hVal]) (← mkEqRefl my)
      (mkApp2 (mkConst ``PhaseHypExpr.id) sigE my)
    let pf ← mkAppOptM ``PhaseHypExpr.eqToHom_eq_denote
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some X, some Y, some hEq]
    return { m, n, mExpr := mx, nExpr := my, ast, pf, hyp := FlatPhaseHyp.idHyp n }
  | (``PROP.comp, #[_, _, _, _, f, g])
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyPhaseExpr ctx f (depth - 1)
    let rg ← reifyPhaseExpr ctx g (depth - 1)
    let ast := mkApp6 (mkConst ``PhaseHypExpr.comp) sigE rf.mExpr rf.nExpr rg.nExpr rf.ast rg.ast
    let pf ← mkAppOptM ``PhaseHypExpr.comp_congr
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some rf.mExpr, some rf.nExpr, some rg.nExpr,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, mExpr := rf.mExpr, nExpr := rg.nExpr,
             ast, pf, hyp := FlatPhaseHyp.compHyp rf.hyp rg.hyp }
  | (``PROP.tensor, #[_, _, _, _, _, f, g])
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let rf ← reifyPhaseExpr ctx f (depth - 1)
    let rg ← reifyPhaseExpr ctx g (depth - 1)
    let mOut ← mkAppM ``HAdd.hAdd #[rf.mExpr, rg.mExpr]
    let nOut ← mkAppM ``HAdd.hAdd #[rf.nExpr, rg.nExpr]
    let ast := mkApp7 (mkConst ``PhaseHypExpr.tensor) sigE
      rf.mExpr rf.nExpr rg.mExpr rg.nExpr rf.ast rg.ast
    let pf ← mkAppOptM ``PhaseHypExpr.tensor_congr
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some rf.mExpr, some rf.nExpr, some rg.mExpr, some rg.nExpr,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m + rg.m, n := rf.n + rg.n, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatPhaseHyp.tensorHyp rf.hyp rg.hyp }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X; let nx ← getNat mx
    let rf ← reifyPhaseExpr ctx f (depth - 1)
    let idAst := mkApp2 (mkConst ``PhaseHypExpr.id) sigE mx
    let mOut ← mkAppM ``HAdd.hAdd #[mx, rf.mExpr]
    let nOut ← mkAppM ``HAdd.hAdd #[mx, rf.nExpr]
    let ast := mkApp7 (mkConst ``PhaseHypExpr.tensor) sigE mx mx rf.mExpr rf.nExpr idAst rf.ast
    let pf ← mkAppOptM ``PhaseHypExpr.whiskerLeft_congr
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some X, some Y, some Z, some f, some rf.ast, some rf.pf]
    return { m := nx + rf.m, n := nx + rf.n, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatPhaseHyp.tensorHyp (FlatPhaseHyp.idHyp nx) rf.hyp }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mz ← objValExpr Z; let nz ← getNat mz
    let rf ← reifyPhaseExpr ctx f (depth - 1)
    let idAst := mkApp2 (mkConst ``PhaseHypExpr.id) sigE mz
    let mOut ← mkAppM ``HAdd.hAdd #[rf.mExpr, mz]
    let nOut ← mkAppM ``HAdd.hAdd #[rf.nExpr, mz]
    let ast := mkApp7 (mkConst ``PhaseHypExpr.tensor) sigE rf.mExpr rf.nExpr mz mz rf.ast idAst
    let pf ← mkAppOptM ``PhaseHypExpr.whiskerRight_congr
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some X, some Y, some f, some Z, some rf.ast, some rf.pf]
    return { m := rf.m + nz, n := rf.n + nz, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatPhaseHyp.tensorHyp rf.hyp (FlatPhaseHyp.idHyp nz) }
  | (``CoherenceTheorems.homCast, #[_, m₁, m₂, n₁, n₂, hm, hn, f]) =>
    let rf ← reifyPhaseExpr ctx f (depth - 1)
    let m2 ← getNat m₂; let n2 ← getNat n₂
    let ast := mkApp8 (mkConst ``PhaseHypExpr.cast) sigE m₁ m₂ n₁ n₂ hm hn rf.ast
    let pf ← mkAppOptM ``PhaseHypExpr.cast_congr
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some m₁, some m₂, some n₁, some n₂, some hm, some hn,
        some f, some rf.ast, some rf.pf]
    return { m := m2, n := n2, mExpr := m₂, nExpr := n₂, ast, pf, hyp := rf.hyp }
  | (``PhaseFrobInPROP.phase, #[_, _, _, F', g]) =>
    if ← isDefEq F' F then
      let (bag, bagE, pfG) ← reifyPhaseTerm ctx g
      let ast := mkApp2 (mkConst ``PhaseHypExpr.phase) sigE bagE
      let pf ← mkAppOptM ``PhaseHypExpr.phase_congr
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some g, some bagE, some pfG]
      return { m := 1, n := 1, mExpr := mkNatLit 1, nExpr := mkNatLit 1,
               ast, pf, hyp := FlatPhaseHyp.phaseHyp bag }
  | (``PhaseFrobInPROP.spider, #[_, _, _, F', g, mE, nE]) =>
    if ← isDefEq F' F then
      let m ← getNat mE; let n ← getNat nE
      let (bag, bagE, pfG) ← reifyPhaseTerm ctx g
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE bagE (mkNatLit m) (mkNatLit n)
      let pf ← mkAppOptM ``PhaseHypExpr.spider_congr
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some g, some bagE, some (mkNatLit m), some (mkNatLit n), some pfG]
      return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp bag m n }
  | (``PhaseFrobInPROP.bone, #[_, _, _, F', g]) =>
    if ← isDefEq F' F then
      let (bag, bagE, pfG) ← reifyPhaseTerm ctx g
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE bagE (mkNatLit 0) (mkNatLit 0)
      let pf ← mkAppOptM ``PhaseHypExpr.phaseBone_congr
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some g, some bagE, some pfG]
      return { m := 0, n := 0, mExpr := mkNatLit 0, nExpr := mkNatLit 0,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp bag 0 0 }
  | (``SpecialCommFrobInPROP.spider, #[_, F', mE, nE]) =>
    if ← isDefEq F' ctx.pf.frobInfo.F then
      let m ← getNat mE; let n ← getNat nE
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE (quoteNatList [])
        (mkNatLit m) (mkNatLit n)
      let pf ← mkAppOptM ``PhaseHypExpr.unphased_spider_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
          some (mkNatLit m), some (mkNatLit n)]
      return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp [] m n }
  | (``SpecialCommFrobInPROP.bone, #[_, F']) =>
    if ← isDefEq F' ctx.pf.frobInfo.F then
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE (quoteNatList [])
        (mkNatLit 0) (mkNatLit 0)
      let pf ← mkAppOptM ``PhaseHypExpr.bone_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn]
      return { m := 0, n := 0, mExpr := mkNatLit 0, nExpr := mkNatLit 0,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp [] 0 0 }
  | (``CommMonInPROP.mergeN, #[_, M', mE]) =>
    if ← isDefEq M' ctx.pf.frobInfo.fMon then
      let m ← getNat mE
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE (quoteNatList [])
        (mkNatLit m) (mkNatLit 1)
      let pf ← mkAppOptM ``PhaseHypExpr.mergeN_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some (mkNatLit m)]
      return { m, n := 1, mExpr := mkNatLit m, nExpr := mkNatLit 1,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp [] m 1 }
  | (``SpecialCommFrobInPROP.splitN, #[_, C', nE]) =>
    if ← isDefEq C' ctx.pf.frobInfo.fComon then
      let n ← getNat nE
      let ast := mkApp4 (mkConst ``PhaseHypExpr.spider) sigE (quoteNatList [])
        (mkNatLit 1) (mkNatLit n)
      let pf ← mkAppOptM ``PhaseHypExpr.splitN_eq_denote
        #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn, some (mkNatLit n)]
      return { m := 1, n, mExpr := mkNatLit 1, nExpr := mkNatLit n,
               ast, pf, hyp := FlatPhaseHyp.spiderHyp [] 1 n }
  | _ => pure ()
  -- 3. Arity-gated Frobenius constants `(μ, η, δ, ε, cup, cap)` or opaque generator leaf.
  let ty ← inferType e
  let (_, _, mE, nE) ← extractPROPAndEndpoints ty
  let m ← getNat mE; let n ← getNat nE
  if let some frobName ← matchFrobConst? ctx.pf.frobInfo e m n then
    let (pName, hyp) :=
      if frobName == ``HypExpr.μ then (``PhaseHypExpr.μ, FlatPhaseHyp.frobMulHyp)
      else if frobName == ``HypExpr.η then (``PhaseHypExpr.η, FlatPhaseHyp.frobUnitHyp)
      else if frobName == ``HypExpr.δ then (``PhaseHypExpr.δ, FlatPhaseHyp.frobComulHyp)
      else if frobName == ``HypExpr.ε then (``PhaseHypExpr.ε, FlatPhaseHyp.frobCounitHyp)
      else if frobName == ``HypExpr.cup then (``PhaseHypExpr.cup, FlatPhaseHyp.cupHyp)
      else (``PhaseHypExpr.cap, FlatPhaseHyp.capHyp)
    let ast := mkApp (mkConst pName) sigE
    return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n, ast, pf := ← mkEqRefl e, hyp }
  let idx ← lookupPhaseGenIdx ctx m n e
  let finIdx ← mkFinLit idx ctx.sig.length
  let ast := mkApp2 (mkConst ``PhaseHypExpr.gen) sigE finIdx
  return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n,
           ast, pf := ← mkEqRefl e, hyp := FlatPhaseHyp.genHyp ctx.sig idx }

/-! ### Phase Tactic Runners -/

/-- Build `(rulesListExpr, rulesHoldExpr, ruleHyps)` for phase-decorated rules. -/
def buildReifiedPhaseRules (ctx : PhaseDPOCtx) (rawRules : List RawRule) :
    MetaM (Expr × Expr × List (FlatPhaseHyp × FlatPhaseHyp) × List String) := do
  let M := ctx.pf.M
  let instAdd := ctx.pf.instAdd
  let P := ctx.pf.P
  let F := ctx.pf.F
  let sigE := ctx.sigExpr
  let pEnv := ctx.pEnvFnExpr
  let envFn := ctx.envFnExpr
  let rrTy := mkApp (mkConst ``ReifiedPhaseRule) sigE
  let mut items : List (Expr × Expr × (FlatPhaseHyp × FlatPhaseHyp) × String) := []
  for r in rawRules do
    let rl ← reifyPhaseExpr ctx r.lhs
    let rr ← reifyPhaseExpr ctx r.rhs
    if rl.m != rr.m || rl.n != rr.n then
      throwError "dpo (phase): rule `{r.name}` has mismatched endpoints"
    let rrExpr := mkApp5 (mkConst ``ReifiedPhaseRule.mk) sigE rl.mExpr rl.nExpr rl.ast rr.ast
    let holdPf ← mkAppOptM ``PhaseHypExpr.rule_eq_of_reify
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some rl.mExpr, some rl.nExpr,
        some r.lhs, some r.rhs, some rl.ast, some rr.ast,
        some rl.pf, some rr.pf, some r.proof]
    items := items ++ [(rrExpr, holdPf, (rl.hyp, rr.hyp), r.name)]
  let mut rulesListExpr := mkApp (mkConst ``List.nil [Level.zero]) rrTy
  let mut rulesHoldExpr ← mkAppOptM ``PhaseHypExpr.PhaseRulesHold.nil
    #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn]
  for (rrE, holdPf, _, _) in items.reverse do
    let newList := mkApp3 (mkConst ``List.cons [Level.zero]) rrTy rrE rulesListExpr
    let newHold ← mkAppOptM ``PhaseHypExpr.PhaseRulesHold.cons
      #[some M, some instAdd, some P, some F, some sigE, some pEnv, some envFn,
        some rrE, some rulesListExpr, some holdPf, some rulesHoldExpr]
    rulesListExpr := newList
    rulesHoldExpr := newHold
  return (rulesListExpr, rulesHoldExpr, items.map (·.2.2.1), items.map (·.2.2.2))

/-- Close goal via `PhaseHypExpr.sound_iso_of_eq` and kernel `rfl`. -/
def closeWithPhaseIso (ctx : PhaseDPOCtx) (rL rR : PhaseReifyResult) (lhs rhs : Expr)
    (w : FlatIsoWitness) : TacticM Unit := do
  let wExpr := quoteFlatIsoWitness w
  let hIso ← mkEqRefl (mkConst ``Bool.true)
  let pf ← mkAppOptM ``PhaseHypExpr.sound_iso_of_eq
    #[some ctx.pf.M, some ctx.pf.instAdd, some ctx.pf.P, some ctx.pf.F,
      some ctx.sigExpr, some ctx.pEnvFnExpr, some ctx.envFnExpr,
      some rL.mExpr, some rL.nExpr, some lhs, some rhs,
      some rL.ast, some rR.ast, some rL.pf, some rR.pf, some wExpr, some hIso]
  closeMainGoal `dpo_iso pf

/-- Run phase-aware `dpo_iso` given resolved `PhaseFrobInfo`. -/
def runPhaseDpoIso (pf : PhaseFrobInfo) (lhs rhs : Expr) : TacticM Unit := do
  let st ← collectPhaseGens pf lhs {}
  let st ← collectPhaseGens pf rhs st
  let ctx ← mkPhaseDPOCtx pf st
  let rL ← reifyPhaseExpr ctx lhs
  let rR ← reifyPhaseExpr ctx rhs
  if rL.m != rR.m || rL.n != rR.n then
    throwError "dpo_iso (phase): endpoint mismatch ({rL.m}→{rL.n} vs {rR.m}→{rR.n})"
  match findPhaseIso rL.hyp rR.hyp with
  | some w => closeWithPhaseIso ctx rL rR lhs rhs w
  | none =>
    throwError "dpo_iso (phase): diagrams are not isomorphic modulo SMC + phase Frobenius \
      (lhs: {rL.hyp.numV} verts, {rL.hyp.edges.length} edges; \
       rhs: {rR.hyp.numV} verts, {rR.hyp.edges.length} edges)"

/-- Run phase-aware `dpo_prove` given resolved `PhaseFrobInfo`, rules, and orientations. -/
def runPhaseDpoProve (pf : PhaseFrobInfo) (lhs rhs : Expr) (rawRules : List RawRule)
    (dirs : List RuleDir) (maxHalfDepth : Nat := 5) : TacticM Unit := do
  let mut st : PhaseCollectState := {}
  st ← collectPhaseGens pf lhs st
  st ← collectPhaseGens pf rhs st
  for r in rawRules do
    st ← collectPhaseGens pf r.lhs st
    st ← collectPhaseGens pf r.rhs st
  let ctx ← mkPhaseDPOCtx pf st
  let rL ← reifyPhaseExpr ctx lhs
  let rR ← reifyPhaseExpr ctx rhs
  if rL.m != rR.m || rL.n != rR.n then
    throwError "dpo_prove (phase): endpoint mismatch ({rL.m}→{rL.n} vs {rR.m}→{rR.n})"
  let (rulesListExpr, rulesHoldExpr, ruleHyps, _) ← buildReifiedPhaseRules ctx rawRules
  match searchPhaseDPOIChainDirected ctx.sig ruleHyps dirs rL.hyp rR.hyp maxHalfDepth with
  | none =>
    throwError "dpo_prove (phase): no phase DPOI chain found within half-depth {maxHalfDepth} \
      using {rawRules.length} rule(s)"
  | some (Sum.inl w) =>
    closeWithPhaseIso ctx rL rR lhs rhs w
  | some (Sum.inr steps) =>
    let stepsExpr := quotePhaseStepList steps
    let hChk ← mkEqRefl (mkConst ``Bool.true)
    let prf ← mkAppOptM ``PhaseHypExpr.sound_dpoiChain_of_eq
      #[some ctx.pf.M, some ctx.pf.instAdd, some ctx.pf.P, some ctx.pf.F,
        some ctx.sigExpr, some ctx.pEnvFnExpr, some ctx.envFnExpr,
        some rL.mExpr, some rL.nExpr, some lhs, some rhs,
        some rulesListExpr, some rulesHoldExpr,
        some rL.ast, some rR.ast, some rL.pf, some rR.pf,
        some stepsExpr, some hChk]
    closeMainGoal `dpo_prove prf

/-- Run phase-aware `dpo_matches` given resolved `PhaseFrobInfo`, rules, and orientations. -/
def runPhaseDpoMatches (pf : PhaseFrobInfo) (lhs rhs : Expr) (rawRules : List RawRule)
    (dirs : List RuleDir) : TacticM Unit := do
  let mut st : PhaseCollectState := {}
  st ← collectPhaseGens pf lhs st
  st ← collectPhaseGens pf rhs st
  for r in rawRules do
    st ← collectPhaseGens pf r.lhs st
    st ← collectPhaseGens pf r.rhs st
  let ctx ← mkPhaseDPOCtx pf st
  let rL ← reifyPhaseExpr ctx lhs
  let rR ← reifyPhaseExpr ctx rhs
  let (_, _, ruleHyps, names) ← buildReifiedPhaseRules ctx rawRules
  let mL := findAllPhaseMatchesDirected ctx.sig ruleHyps dirs rL.hyp
  let mR := findAllPhaseMatchesDirected ctx.sig ruleHyps dirs rR.hyp
  let fmtSide (lbl : String) (G : FlatPhaseHyp) (ms : List FoundPhaseMatch) : String :=
    if ms.isEmpty then
      s!"{lbl} (phased: {G.numV} verts, {G.edges.length} edges): no valid phase DPOI matches"
    else
      let lines := ms.map fun fm =>
        let rName := names[fm.ruleIdx]?.getD s!"rule#{fm.ruleIdx}"
        let dir := if fm.rev then "←" else "→"
        let cvx := if fm.isConvex then "convex" else "non-convex"
        let m := fm.step.step.m
        let loc :=
          if m.eMap.isEmpty then
            s!"(wire/spider at [{String.intercalate ", " (m.vMap.map (s!"v#{·}"))}])"
          else
            String.intercalate ", " (m.eMap.map fun j =>
              let e := G.edges.getD j default
              let l := if h : e.label < ctx.gens.size then ctx.gens[e.label].ppName
                       else s!"gen#{e.label}"
              s!"edge#{j}[{l}]")
        let nextH := fm.step.nextHyp
        s!"  • {rName} ({dir}, {cvx}): matches {loc} " ++
        s!"(result: {nextH.numV} verts, {nextH.edges.length} edges)"
      s!"{lbl} (phased: {G.numV} verts, {G.edges.length} edges): {ms.length} match(es):\n" ++
        String.intercalate "\n" lines
  logInfo (fmtSide "LHS" rL.hyp mL ++ "\n" ++ fmtSide "RHS" rR.hyp mR)

end CoherenceTheorems.DPOPhaseTactic
