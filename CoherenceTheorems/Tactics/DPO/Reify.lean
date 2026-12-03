/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public meta import CoherenceTheorems.Tactics.DPO.FlatHypergraph

/-!
# `MetaM` Reifier and Witness Quoting for BGKSZ DPOI Tactics

Two-pass `MetaM` reifier mapping fixed-arity PROP expressions (both raw `P.Hom m n` and Mathlib
categorical morphisms on `P.Obj`) plus a list of equational axiom terms into:

* a shared dynamic signature `sig : FlatSig` and generator environment `GenEnv P sig`,
* `HypExpr sig m n` ASTs with equality proofs `e = ast.denote F env`,
* meta-level `FlatOpenHyp` values computed identically to `ast.eval` (zero `evalExpr`),
* `ReifiedRule` / `RulesHold` proof terms for `HypExpr.sound_dpoiChain_of_eq`, and
* pure `Expr` quoters for `FlatIsoWitness` and `List FlatDPOIStepWitness`.
-/

public meta section

open Lean Meta Elab
open CategoryTheory CoherenceTheorems

namespace CoherenceTheorems.DPOTactic

/-! ### Quoting Pure Flat Data to Kernel `Expr` -/

/-- Quote a `Bool` literal to `Expr`. -/
def quoteBool (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

/-- Quote a `List α` given its element type `ty` and element quoter `q`. -/
def quoteList {α : Type} (ty : Expr) (q : α → Expr) (xs : List α) : Expr :=
  xs.foldr
    (fun a acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty (q a) acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

/-- Quote a `List ℕ` to `Expr`. -/
def quoteNatList (xs : List ℕ) : Expr :=
  quoteList (mkConst ``Nat) mkNatLit xs

/-- Quote a `FlatSig` (`List (ℕ × ℕ)`) to `Expr`. -/
def quoteFlatSig (sig : FlatSig) : Expr :=
  let natTy := mkConst ``Nat
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natTy natTy
  quoteList pairTy (fun p =>
    mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) natTy natTy
      (mkNatLit p.1) (mkNatLit p.2)) sig

/-- Quote a `FlatEdge` to `Expr`. -/
def quoteFlatEdge (e : FlatEdge) : Expr :=
  mkApp3 (mkConst ``FlatEdge.mk) (mkNatLit e.label) (quoteNatList e.src) (quoteNatList e.tgt)

/-- Quote a `FlatOpenHyp` to `Expr`. -/
def quoteFlatOpenHyp (G : FlatOpenHyp) : Expr :=
  mkApp6 (mkConst ``FlatOpenHyp.mk)
    (mkNatLit G.inArity)
    (mkNatLit G.outArity)
    (mkNatLit G.numV)
    (quoteList (mkConst ``FlatEdge) quoteFlatEdge G.edges)
    (quoteNatList G.inMap)
    (quoteNatList G.outMap)

/-- Quote a `FlatIsoWitness` to `Expr`. -/
def quoteFlatIsoWitness (w : FlatIsoWitness) : Expr :=
  mkApp4 (mkConst ``FlatIsoWitness.mk)
    (quoteNatList w.vFwd) (quoteNatList w.vInv) (quoteNatList w.eFwd) (quoteNatList w.eInv)

/-- Quote a `FlatHomWitness` to `Expr`. -/
def quoteFlatHomWitness (w : FlatHomWitness) : Expr :=
  mkApp2 (mkConst ``FlatHomWitness.mk) (quoteNatList w.vMap) (quoteNatList w.eMap)

/-- Quote a `FlatDPOIStepWitness` to `Expr`. -/
def quoteFlatDPOIStepWitness (s : FlatDPOIStepWitness) : Expr :=
  mkApp9 (mkConst ``FlatDPOIStepWitness.mk)
    (mkNatLit s.ruleIdx)
    (quoteBool s.rev)
    (quoteFlatOpenHyp s.C)
    (quoteNatList s.iC)
    (quoteFlatHomWitness s.m)
    (quoteFlatHomWitness s.cG)
    (quoteFlatHomWitness s.n)
    (quoteFlatHomWitness s.cH)
    (quoteFlatOpenHyp s.next)

/-- Quote a `List FlatDPOIStepWitness` to `Expr`. -/
def quoteStepList (steps : List FlatDPOIStepWitness) : Expr :=
  quoteList (mkConst ``FlatDPOIStepWitness) quoteFlatDPOIStepWitness steps

/-! ### Arity & PROP Context Extraction -/

/-- Evaluate a closed `ℕ` expression (handling numerals, addition, multiplication, subtraction,
and `PROP.Obj.val`) to a concrete `Nat`. -/
partial def evalNatExpr (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let some n := e.rawNatLit? then
    return some n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => evalNatExpr n
  | (``Nat.zero, #[]) => return some 0
  | (``Nat.succ, #[a]) => return (← evalNatExpr a).map (· + 1)
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``Nat.add, #[a, b]) =>
    match ← evalNatExpr a, ← evalNatExpr b with
    | some na, some nb => return some (na + nb)
    | _, _ => return none
  | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``Nat.mul, #[a, b]) =>
    match ← evalNatExpr a, ← evalNatExpr b with
    | some na, some nb => return some (na * nb)
    | _, _ => return none
  | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``Nat.sub, #[a, b]) =>
    match ← evalNatExpr a, ← evalNatExpr b with
    | some na, some nb => return some (na - nb)
    | _, _ => return none
  | (``PROP.Obj.val, #[_, x]) => objValNat x
  | _ =>
    let e' ← whnf e
    if e' == e then return none
    else evalNatExpr e'
where
  /-- Extract concrete `Nat` from a `P.Obj` expression `x`. -/
  objValNat (x : Expr) : MetaM (Option Nat) := do
    let x ← whnfR x
    match x.getAppFnArgs with
    | (``PROP.Obj.mk, #[_, n]) => evalNatExpr n
    | (``MonoidalCategoryStruct.tensorUnit, #[_, _, _]) => return some 0
    | (``MonoidalCategoryStruct.tensorObj, #[_, _, _, a, b]) =>
      match ← objValNat a, ← objValNat b with
      | some na, some nb => return some (na + nb)
      | _, _ => return none
    | _ =>
      let valE ← mkAppM ``PROP.Obj.val #[x]
      let valW ← whnf valE
      if valW == valE then return none
      else evalNatExpr valW

/-- Extract the underlying `ℕ` arity `Expr` from `x : P.Obj`. -/
partial def objValExpr (x : Expr) : MetaM Expr := do
  let x ← whnfR x
  match x.getAppFnArgs with
  | (``PROP.Obj.mk, #[_, n]) => return n
  | (``MonoidalCategoryStruct.tensorUnit, #[_, _, _]) => return mkNatLit 0
  | (``MonoidalCategoryStruct.tensorObj, #[_, _, _, a, b]) => do
    let na ← objValExpr a
    let nb ← objValExpr b
    mkAppM ``HAdd.hAdd #[na, nb]
  | _ => mkAppM ``PROP.Obj.val #[x]

/-- Extract the universe level `u` from `P : PROP.{u}`. -/
def extractPROPLevel (P : Expr) : MetaM Level := do
  let pTy ← whnf (← inferType P)
  match pTy.getAppFn with
  | .const ``PROP [u] => pure u
  | _ =>
    let l ← getLevel pTy
    match l with
    | .succ (.succ u') => pure u'
    | .succ u' => pure u'
    | _ => pure Level.zero

/-- Extract `(u, P, m, n)` from a morphism type `P.Hom m n` or `(X ⟶ Y)` with `X Y : P.Obj`. -/
def extractPROPAndEndpoints (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let ty ← instantiateMVars ty
  let tryMatch (e : Expr) : MetaM (Option (Level × Expr × Expr × Expr)) := do
    let e := e.consumeMData
    match e.getAppFnArgs with
    | (``PROP.Hom, #[P, m, n]) =>
      return some (← extractPROPLevel P, P, m, n)
    | (``Quiver.Hom, #[objTy, _, X, Y]) =>
      let objTy ← whnfR objTy
      match objTy.getAppFnArgs with
      | (``PROP.Obj, #[P]) =>
        return some (← extractPROPLevel P, P, ← objValExpr X, ← objValExpr Y)
      | _ => return none
    | _ =>
      match e with
      | .app (.app (.proj ``PROP 0 P) m) n =>
        return some (← extractPROPLevel P, P, m, n)
      | _ => return none
  if let some res ← tryMatch ty then
    return res
  let ty' ← whnfR ty
  if let some res ← tryMatch ty' then
    return res
  throwError "dpo: expected equality of `P.Hom m n` or `P.Obj` morphisms, got type `{ty}`"

/-! ### Frobenius Structure Discovery -/

/-- Cached target PROP `P` and `SpecialCommFrobInPROP P` together with its 6 canonical
Frobenius morphisms (`μ, η, δ, ε, cup, cap`) for arity-gated `isDefEq` recognition. -/
structure FrobInfo where
  u : Level
  P : Expr
  F : Expr
  fMon : Expr
  fComon : Expr
  fSelfDual : Expr
  fμ : Expr
  fη : Expr
  fδ : Expr
  fε : Expr
  fCup : Expr
  fCap : Expr

/-- Build `FrobInfo` from a `SpecialCommFrobInPROP P` term `F`. -/
def mkFrobInfo (u : Level) (P F : Expr) : MetaM FrobInfo := do
  let fMon := mkApp2 (mkConst ``SpecialCommFrobInPROP.toCommMonInPROP [u]) P F
  let fComon := mkApp2 (mkConst ``SpecialCommFrobInPROP.toCommComonInPROP [u]) P F
  let fSelfDual := mkApp2 (mkConst ``SpecialCommFrobInPROP.toSelfDualPROP [u]) P F
  let fμ := mkApp2 (mkConst ``CommMonInPROP.μ [u]) P fMon
  let fη := mkApp2 (mkConst ``CommMonInPROP.η [u]) P fMon
  let fδ := mkApp2 (mkConst ``CommComonInPROP.δ [u]) P fComon
  let fε := mkApp2 (mkConst ``CommComonInPROP.ε [u]) P fComon
  let fCup := mkApp2 (mkConst ``SelfDualPROP.cup [u]) P fSelfDual
  let fCap := mkApp2 (mkConst ``SelfDualPROP.cap [u]) P fSelfDual
  return { u, P, F, fMon, fComon, fSelfDual, fμ, fη, fδ, fε, fCup, fCap }

/-- Try to coerce an expression `e` to a `SpecialCommFrobInPROP P` (accepting
`SpecialCommFrobInPROP P`, `SpecialCommDaggerFrobInPROP D`, or `PhaseFrobInPROP G P`). -/
def coerceToFrob? (u : Level) (P e : Expr) : MetaM (Option Expr) := do
  let ty ← try whnfR (← inferType e) catch _ => return none
  match ty.getAppFnArgs with
  | (``SpecialCommFrobInPROP, #[P']) =>
    if ← isDefEq P P' then return some e else return none
  | (``SpecialCommDaggerFrobInPROP, #[D]) =>
    let pD := mkApp (mkConst ``DaggerPROP.toPROP [u]) D
    if ← isDefEq P pD then
      return some (mkApp2 (mkConst ``SpecialCommDaggerFrobInPROP.toSpecialCommFrobInPROP [u]) D e)
    else return none
  | (``PhaseFrobInPROP, #[G, instAdd, P']) =>
    if ← isDefEq P P' then
      return some (mkApp4 (mkConst ``PhaseFrobInPROP.toSpecialCommFrobInPROP [u]) G instAdd P e)
    else return none
  | _ => return none

/-- Scan an expression `e` to discover a `SpecialCommFrobInPROP P`. -/
partial def findFrobInExpr (u : Level) (P e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if let some f ← coerceToFrob? u P e then
    return some f
  match e with
  | .app f a =>
    if let some res ← findFrobInExpr u P f then return some res
    findFrobInExpr u P a
  | _ => return none

/-- Search local context for a `SpecialCommFrobInPROP P` (or dagger/phase Frobenius). -/
def findFrobInLocalCtx (u : Level) (P : Expr) : MetaM (Option Expr) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    if let some f ← coerceToFrob? u P ldecl.toExpr then
      return some f
  return none

/-- Discover `FrobInfo` from an optional explicit `using F` term, the goal expressions,
the rule expressions, or the local context. -/
def resolveFrobInfo (u : Level) (P : Expr) (optF : Option Expr) (exprs : List Expr) :
    MetaM FrobInfo := do
  if let some fRaw := optF then
    if let some f ← coerceToFrob? u P fRaw then
      return ← mkFrobInfo u P f
    throwError "dpo: term `{fRaw}` is not a `SpecialCommFrobInPROP` (or dagger/phase Frobenius) \
      for `{P}`"
  for e in exprs do
    if let some f ← findFrobInExpr u P e then
      return ← mkFrobInfo u P f
  if let some f ← findFrobInLocalCtx u P then
    return ← mkFrobInfo u P f
  throwError "dpo: could not find a `SpecialCommFrobInPROP` for `{P}`; \
    pass one explicitly with `using F`"

/-! ### Dynamic Generator Table (Pass 1) -/

/-- A single opaque generator collected during Pass 1. -/
structure GenEntry where
  m : ℕ
  n : ℕ
  expr : Expr
  ppName : String

/-- Fixed reification context built after Pass 1 finishes collecting all generators. -/
structure DPOCtx where
  frob : FrobInfo
  gens : Array GenEntry
  sig : FlatSig
  sigExpr : Expr
  envExpr : Expr
  envFnExpr : Expr

/-- Check if `e` of concrete arity `(m, n)` matches one of the 6 Frobenius constants
`(μ, η, δ, ε, cup, cap)` of `frob` via arity-gated `isDefEq`. -/
def matchFrobConst? (frob : FrobInfo) (e : Expr) (m n : ℕ) : MetaM (Option Name) := do
  match m, n with
  | 2, 1 => if ← isDefEq e frob.fμ then return some ``HypExpr.μ else return none
  | 0, 1 => if ← isDefEq e frob.fη then return some ``HypExpr.η else return none
  | 1, 2 => if ← isDefEq e frob.fδ then return some ``HypExpr.δ else return none
  | 1, 0 => if ← isDefEq e frob.fε then return some ``HypExpr.ε else return none
  | 0, 2 => if ← isDefEq e frob.fCup then return some ``HypExpr.cup else return none
  | 2, 0 => if ← isDefEq e frob.fCap then return some ``HypExpr.cap else return none
  | _, _ => return none

/-- Intern a generator `e : P.Hom m n` into the dynamic table, deduplicating by `isDefEq`. -/
def internGen (gens : Array GenEntry) (m n : ℕ) (e : Expr) :
    MetaM (Nat × Array GenEntry) := do
  for h : i in [:gens.size] do
    let entry := gens[i]
    if entry.m == m && entry.n == n then
      if ← isDefEq e entry.expr then
        return (i, gens)
  let fmt ← ppExpr e
  let idx := gens.size
  return (idx, gens.push { m, n, expr := e, ppName := fmt.pretty })

/-- Pass 1: Traverse `e` and collect all non-Frobenius / non-SMC leaf generators into `gens`. -/
partial def collectGens (frob : FrobInfo) (e : Expr) (gens : Array GenEntry)
    (depth : Nat := 128) : MetaM (Array GenEntry) := do
  if depth == 0 then
    throwError "dpo: reification depth exceeded while scanning `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← collectGens frob (body.instantiate1 val) gens (depth - 1)
  if e.isHeadBetaTarget then
    return ← collectGens frob e.headBeta gens (depth - 1)
  -- Structural Iso projections (`braiding`, `associator`, `leftUnitor`, `rightUnitor`).
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso])
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, _, _])
    | (``MonoidalCategoryStruct.associator, #[_, _, _, _, _, _])
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, _])
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, _]) => return gens
    | _ => pure ()
  | _ => pure ()
  -- Recursive PROP / Monoidal / Frobenius constructors.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, _])
  | (``CategoryStruct.id, #[_, _, _])
  | (``PROP.braid, #[_, _, _])
  | (``CategoryTheory.eqToHom, #[_, _, _, _, _]) => return gens
  | (``PROP.comp, #[_, _, _, _, f, g])
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g])
  | (``PROP.tensor, #[_, _, _, _, _, f, g])
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let gens ← collectGens frob f gens (depth - 1)
    return ← collectGens frob g gens (depth - 1)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, _, _, _, f])
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, _])
  | (``CoherenceTheorems.homCast, #[_, _, _, _, _, _, _, f]) =>
    return ← collectGens frob f gens (depth - 1)
  | (``SpecialCommFrobInPROP.spider, #[_, F', _, _]) =>
    if ← isDefEq F' frob.F then return gens
  | (``SpecialCommFrobInPROP.bone, #[_, F']) =>
    if ← isDefEq F' frob.F then return gens
  | (``CommMonInPROP.mergeN, #[_, M', _]) =>
    if ← isDefEq M' frob.fMon then return gens
  | (``SpecialCommFrobInPROP.splitN, #[_, C', _]) =>
    if ← isDefEq C' frob.fComon then return gens
  | _ => pure ()
  -- Otherwise check concrete arities and see if it is one of the 6 Frobenius constants.
  let ty ← inferType e
  let (_, P', mE, nE) ← extractPROPAndEndpoints ty
  if !(← isDefEq P' frob.P) then
    throwError "dpo: subexpression `{e}` belongs to PROP `{P'}` rather than `{frob.P}`"
  let some m ← evalNatExpr mE |
    throwError "dpo: non-concrete input arity `{mE}` on `{e}` (DPO requires fixed arities)"
  let some n ← evalNatExpr nE |
    throwError "dpo: non-concrete output arity `{nE}` on `{e}` (DPO requires fixed arities)"
  if (← matchFrobConst? frob e m n).isSome then
    return gens
  let (_, gens') ← internGen gens m n e
  return gens'

/-- Build the `GenEnv P sig` expression from collected `GenEntry` values. -/
def buildGenEnvExpr (u : Level) (P : Expr) (gens : Array GenEntry) : Expr :=
  let rec go (idx : Nat) : Expr × Expr :=
    if h : idx < gens.size then
      let entry := gens[idx]
      let (restSig, restEnv) := go (idx + 1)
      let natTy := mkConst ``Nat
      let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natTy natTy
      let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) natTy natTy
        (mkNatLit entry.m) (mkNatLit entry.n)
      let sig' := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pairE restSig
      let env' := mkApp6 (mkConst ``GenEnv.cons [u]) P
        (mkNatLit entry.m) (mkNatLit entry.n) restSig entry.expr restEnv
      (sig', env')
    else
      let natTy := mkConst ``Nat
      let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natTy natTy
      (mkApp (mkConst ``List.nil [Level.zero]) pairTy,
       mkApp (mkConst ``GenEnv.nil [u]) P)
  (go 0).2

/-- Assemble a fixed `DPOCtx` from `FrobInfo` and the generators collected in Pass 1. -/
def mkDPOCtx (frob : FrobInfo) (gens : Array GenEntry) : DPOCtx :=
  let sig : FlatSig := gens.toList.map fun g => (g.m, g.n)
  let sigExpr := quoteFlatSig sig
  let envExpr := buildGenEnvExpr frob.u frob.P gens
  let envFnExpr := mkApp3 (mkConst ``GenEnv.get [frob.u]) frob.P sigExpr envExpr
  { frob, gens, sig, sigExpr, envExpr, envFnExpr }

/-! ### Pass 2: Proof-Producing Reification into `HypExpr` and `FlatOpenHyp` -/

/-- Result of Pass-2 reification of a morphism `e : P.Hom m n`. -/
structure ReifyResult where
  m : ℕ
  n : ℕ
  mExpr : Expr
  nExpr : Expr
  ast : Expr
  pf : Expr
  hyp : FlatOpenHyp

/-- Build a kernel `Fin len` literal `⟨idx, h⟩` via `Fin.mk` and `of_decide_eq_true`. -/
def mkFinLit (idx len : Nat) : MetaM Expr := do
  let idxE := mkNatLit idx
  let lenE := mkNatLit len
  let ltProp ← mkAppM ``LT.lt #[idxE, lenE]
  let decInst ← synthInstance (mkApp (mkConst ``Decidable) ltProp)
  let hTrue ← mkEqRefl (mkConst ``Bool.true)
  let hLt := mkApp3 (mkConst ``of_decide_eq_true) ltProp decInst hTrue
  return mkApp3 (mkConst ``Fin.mk) lenE idxE hLt

/-- Lookup a generator `e` of concrete arity `(m, n)` in `ctx.gens`. -/
def lookupGenIdx (ctx : DPOCtx) (m n : ℕ) (e : Expr) : MetaM Nat := do
  for h : i in [:ctx.gens.size] do
    let entry := ctx.gens[i]
    if entry.m == m && entry.n == n then
      if ← isDefEq e entry.expr then
        return i
  throwError "dpo: internal error — generator `{e}` not found in Pass-1 signature"

/-- Pass 2: Reify `e` against fixed `ctx`, returning `ast : HypExpr ctx.sigExpr m n`,
proof `pf : e = ast.denote ctx.frob.F ctx.envFnExpr`, and meta-level `hyp : FlatOpenHyp`. -/
partial def reifyExpr (ctx : DPOCtx) (e : Expr) (depth : Nat := 128) :
    MetaM ReifyResult := do
  if depth == 0 then
    throwError "dpo: reification depth exceeded on `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifyExpr ctx (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifyExpr ctx e.headBeta (depth - 1)
  let u := ctx.frob.u
  let P := ctx.frob.P
  let F := ctx.frob.F
  let sigE := ctx.sigExpr
  let envFn := ctx.envFnExpr
  -- Helper for concrete Nat extraction with clear error.
  let getNat (x : Expr) : MetaM Nat := do
    match ← evalNatExpr x with
    | some k => return k
    | none => throwError "dpo: expected concrete `ℕ` arity, got `{x}`"
  -- 1. `Iso.hom` / `Iso.inv` for braiding, associator, and unitors.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let mx ← objValExpr X; let my ← objValExpr Y
      let m ← getNat mx; let n ← getNat my
      let ast := mkApp3 (mkConst ``HypExpr.braid) sigE (mkNatLit m) (mkNatLit n)
      let pf ← mkEqRefl e
      return { m := m + n, n := n + m, mExpr := mkNatLit (m + n), nExpr := mkNatLit (n + m),
               ast, pf, hyp := FlatOpenHyp.braidHyp m n }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X; let my ← objValExpr Y; let mz ← objValExpr Z
      let nx ← getNat mx; let ny ← getNat my; let nz ← getNat mz
      let mL ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[mx, my], mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, ← mkAppM ``HAdd.hAdd #[my, mz]]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let hSymm ← mkAppM ``Eq.symm #[hAssoc]
      let hRefl ← mkEqRefl mR
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mR mL mR mR hSymm hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mR)
      let pf := mkApp7 (mkConst ``HypExpr.associator_hom_eq_denote [u]) P F sigE envFn X Y Z
      let tot := nx + ny + nz
      return { m := tot, n := tot, mExpr := mL, nExpr := mR,
               ast, pf, hyp := FlatOpenHyp.idHyp tot }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mx mL mx mx hSymm hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mx)
      let pf := mkApp5 (mkConst ``HypExpr.leftUnitor_hom_eq_denote [u]) P F sigE envFn X
      return { m := nx, n := nx, mExpr := mL, nExpr := mx,
               ast, pf, hyp := FlatOpenHyp.idHyp nx }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mx mL mx mx hSymm hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mx)
      let pf := mkApp5 (mkConst ``HypExpr.rightUnitor_hom_eq_denote [u]) P F sigE envFn X
      return { m := nx, n := nx, mExpr := mL, nExpr := mx,
               ast, pf, hyp := FlatOpenHyp.idHyp nx }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let mx ← objValExpr X; let my ← objValExpr Y
      let m ← getNat mx; let n ← getNat my
      let ast := mkApp3 (mkConst ``HypExpr.braid) sigE (mkNatLit n) (mkNatLit m)
      let pf ← mkEqRefl e
      return { m := n + m, n := m + n, mExpr := mkNatLit (n + m), nExpr := mkNatLit (m + n),
               ast, pf, hyp := FlatOpenHyp.braidHyp n m }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X; let my ← objValExpr Y; let mz ← objValExpr Z
      let nx ← getNat mx; let ny ← getNat my; let nz ← getNat mz
      let mL ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[mx, my], mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, ← mkAppM ``HAdd.hAdd #[my, mz]]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let hRefl ← mkEqRefl mL
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mL mR mL mL hAssoc hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mL)
      let pf := mkApp7 (mkConst ``HypExpr.associator_inv_eq_denote [u]) P F sigE envFn X Y Z
      let tot := nx + ny + nz
      return { m := tot, n := tot, mExpr := mR, nExpr := mL,
               ast, pf, hyp := FlatOpenHyp.idHyp tot }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hRefl ← mkEqRefl mL
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mL mx mL mL hZero hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mL)
      let pf := mkApp5 (mkConst ``HypExpr.leftUnitor_inv_eq_denote [u]) P F sigE envFn X
      return { m := nx, n := nx, mExpr := mx, nExpr := mL,
               ast, pf, hyp := FlatOpenHyp.idHyp nx }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X; let nx ← getNat mx
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hRefl ← mkEqRefl mL
      let ast := mkApp8 (mkConst ``HypExpr.cast) sigE mL mx mL mL hZero hRefl
        (mkApp2 (mkConst ``HypExpr.id) sigE mL)
      let pf := mkApp5 (mkConst ``HypExpr.rightUnitor_inv_eq_denote [u]) P F sigE envFn X
      return { m := nx, n := nx, mExpr := mx, nExpr := mL,
               ast, pf, hyp := FlatOpenHyp.idHyp nx }
    | _ => pure ()
  | _ => pure ()
  -- 2. Structural PROP / Monoidal / Frobenius constructors.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, nE]) =>
    let n ← getNat nE
    let ast := mkApp2 (mkConst ``HypExpr.id) sigE (mkNatLit n)
    let pf ← mkEqRefl e
    return { m := n, n := n, mExpr := mkNatLit n, nExpr := mkNatLit n,
             ast, pf, hyp := FlatOpenHyp.idHyp n }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let mx ← objValExpr X; let n ← getNat mx
    let ast := mkApp2 (mkConst ``HypExpr.id) sigE (mkNatLit n)
    let pf ← mkEqRefl e
    return { m := n, n := n, mExpr := mkNatLit n, nExpr := mkNatLit n,
             ast, pf, hyp := FlatOpenHyp.idHyp n }
  | (``PROP.braid, #[_, mE, nE]) =>
    let m ← getNat mE; let n ← getNat nE
    let ast := mkApp3 (mkConst ``HypExpr.braid) sigE (mkNatLit m) (mkNatLit n)
    let pf ← mkEqRefl e
    return { m := m + n, n := n + m, mExpr := mkNatLit (m + n), nExpr := mkNatLit (n + m),
             ast, pf, hyp := FlatOpenHyp.braidHyp m n }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, hEq]) =>
    let mx ← objValExpr X; let my ← objValExpr Y
    let m ← getNat mx; let n ← getNat my
    let valProj := mkApp (mkConst ``PROP.Obj.val [u]) P
    let hVal ← mkAppM ``congrArg #[valProj, hEq]
    let hSymm ← mkAppM ``Eq.symm #[hVal]
    let hRefl ← mkEqRefl my
    let ast := mkApp8 (mkConst ``HypExpr.cast) sigE my mx my my hSymm hRefl
      (mkApp2 (mkConst ``HypExpr.id) sigE my)
    let pf := mkApp7 (mkConst ``HypExpr.eqToHom_eq_denote [u]) P F sigE envFn X Y hEq
    return { m, n, mExpr := mx, nExpr := my, ast, pf, hyp := FlatOpenHyp.idHyp n }
  | (``PROP.comp, #[_, _, _, _, f, g])
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyExpr ctx f (depth - 1)
    let rg ← reifyExpr ctx g (depth - 1)
    let ast := mkApp6 (mkConst ``HypExpr.comp) sigE rf.mExpr rf.nExpr rg.nExpr rf.ast rg.ast
    let pf ← mkAppOptM ``HypExpr.comp_congr
      #[some P, some F, some sigE, some envFn,
        some rf.mExpr, some rf.nExpr, some rg.nExpr,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, mExpr := rf.mExpr, nExpr := rg.nExpr,
             ast, pf, hyp := FlatOpenHyp.compHyp rf.hyp rg.hyp }
  | (``PROP.tensor, #[_, _, _, _, _, f, g])
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let rf ← reifyExpr ctx f (depth - 1)
    let rg ← reifyExpr ctx g (depth - 1)
    let mOut ← mkAppM ``HAdd.hAdd #[rf.mExpr, rg.mExpr]
    let nOut ← mkAppM ``HAdd.hAdd #[rf.nExpr, rg.nExpr]
    let ast := mkApp7 (mkConst ``HypExpr.tensor) sigE
      rf.mExpr rf.nExpr rg.mExpr rg.nExpr rf.ast rg.ast
    let pf ← mkAppOptM ``HypExpr.tensor_congr
      #[some P, some F, some sigE, some envFn,
        some rf.mExpr, some rf.nExpr, some rg.mExpr, some rg.nExpr,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m + rg.m, n := rf.n + rg.n, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatOpenHyp.tensorHyp rf.hyp rg.hyp }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X; let nx ← getNat mx
    let rf ← reifyExpr ctx f (depth - 1)
    let idAst := mkApp2 (mkConst ``HypExpr.id) sigE mx
    let mOut ← mkAppM ``HAdd.hAdd #[mx, rf.mExpr]
    let nOut ← mkAppM ``HAdd.hAdd #[mx, rf.nExpr]
    let ast := mkApp7 (mkConst ``HypExpr.tensor) sigE mx mx rf.mExpr rf.nExpr idAst rf.ast
    let pf ← mkAppOptM ``HypExpr.whiskerLeft_congr
      #[some P, some F, some sigE, some envFn, some X, some Y, some Z, some f, some rf.ast,
        some rf.pf]
    return { m := nx + rf.m, n := nx + rf.n, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatOpenHyp.tensorHyp (FlatOpenHyp.idHyp nx) rf.hyp }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mz ← objValExpr Z; let nz ← getNat mz
    let rf ← reifyExpr ctx f (depth - 1)
    let idAst := mkApp2 (mkConst ``HypExpr.id) sigE mz
    let mOut ← mkAppM ``HAdd.hAdd #[rf.mExpr, mz]
    let nOut ← mkAppM ``HAdd.hAdd #[rf.nExpr, mz]
    let ast := mkApp7 (mkConst ``HypExpr.tensor) sigE rf.mExpr rf.nExpr mz mz rf.ast idAst
    let pf ← mkAppOptM ``HypExpr.whiskerRight_congr
      #[some P, some F, some sigE, some envFn, some X, some Y, some f, some Z, some rf.ast,
        some rf.pf]
    return { m := rf.m + nz, n := rf.n + nz, mExpr := mOut, nExpr := nOut,
             ast, pf, hyp := FlatOpenHyp.tensorHyp rf.hyp (FlatOpenHyp.idHyp nz) }
  | (``CoherenceTheorems.homCast, #[_, m₁, m₂, n₁, n₂, hm, hn, f]) =>
    let rf ← reifyExpr ctx f (depth - 1)
    let m2 ← getNat m₂; let n2 ← getNat n₂
    let ast := mkApp8 (mkConst ``HypExpr.cast) sigE m₁ m₂ n₁ n₂ hm hn rf.ast
    let pf ← mkAppOptM ``HypExpr.cast_congr
      #[some P, some F, some sigE, some envFn,
        some m₁, some m₂, some n₁, some n₂, some hm, some hn,
        some f, some rf.ast, some rf.pf]
    return { m := m2, n := n2, mExpr := m₂, nExpr := n₂, ast, pf, hyp := rf.hyp }
  | (``SpecialCommFrobInPROP.spider, #[_, F', mE, nE]) =>
    if ← isDefEq F' F then
      let m ← getNat mE; let n ← getNat nE
      let ast := mkApp3 (mkConst ``HypExpr.spider) sigE (mkNatLit m) (mkNatLit n)
      let pf ← mkEqRefl e
      return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n,
               ast, pf, hyp := FlatOpenHyp.spiderHyp m n }
  | (``SpecialCommFrobInPROP.bone, #[_, F']) =>
    if ← isDefEq F' F then
      let ast := mkApp3 (mkConst ``HypExpr.spider) sigE (mkNatLit 0) (mkNatLit 0)
      let pf := mkApp4 (mkConst ``HypExpr.bone_eq_denote [u]) P F sigE envFn
      return { m := 0, n := 0, mExpr := mkNatLit 0, nExpr := mkNatLit 0,
               ast, pf, hyp := FlatOpenHyp.spiderHyp 0 0 }
  | (``CommMonInPROP.mergeN, #[_, M', mE]) =>
    if ← isDefEq M' ctx.frob.fMon then
      let m ← getNat mE
      let ast := mkApp3 (mkConst ``HypExpr.spider) sigE (mkNatLit m) (mkNatLit 1)
      let pf := mkApp5 (mkConst ``HypExpr.mergeN_eq_denote [u]) P F sigE envFn (mkNatLit m)
      return { m, n := 1, mExpr := mkNatLit m, nExpr := mkNatLit 1,
               ast, pf, hyp := FlatOpenHyp.spiderHyp m 1 }
  | (``SpecialCommFrobInPROP.splitN, #[_, C', nE]) =>
    if ← isDefEq C' ctx.frob.fComon then
      let n ← getNat nE
      let ast := mkApp3 (mkConst ``HypExpr.spider) sigE (mkNatLit 1) (mkNatLit n)
      let pf := mkApp5 (mkConst ``HypExpr.splitN_eq_denote [u]) P F sigE envFn (mkNatLit n)
      return { m := 1, n, mExpr := mkNatLit 1, nExpr := mkNatLit n,
               ast, pf, hyp := FlatOpenHyp.spiderHyp 1 n }
  | _ => pure ()
  -- 3. Arity-gated Frobenius constants `(μ, η, δ, ε, cup, cap)` or opaque generator leaf.
  let ty ← inferType e
  let (_, _, mE, nE) ← extractPROPAndEndpoints ty
  let m ← getNat mE; let n ← getNat nE
  if let some frobName ← matchFrobConst? ctx.frob e m n then
    let ast := mkApp (mkConst frobName) sigE
    let pf ← mkEqRefl e
    let hyp :=
      if frobName == ``HypExpr.μ then FlatOpenHyp.frobMulHyp
      else if frobName == ``HypExpr.η then FlatOpenHyp.frobUnitHyp
      else if frobName == ``HypExpr.δ then FlatOpenHyp.frobComulHyp
      else if frobName == ``HypExpr.ε then FlatOpenHyp.frobCounitHyp
      else if frobName == ``HypExpr.cup then FlatOpenHyp.cupHyp
      else FlatOpenHyp.capHyp
    return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n, ast, pf, hyp }
  let idx ← lookupGenIdx ctx m n e
  let finIdx ← mkFinLit idx ctx.sig.length
  let ast := mkApp2 (mkConst ``HypExpr.gen) sigE finIdx
  let pf ← mkEqRefl e
  return { m, n, mExpr := mkNatLit m, nExpr := mkNatLit n,
           ast, pf, hyp := FlatOpenHyp.genHyp ctx.sig idx }

/-! ### Rule Elaboration and Reification -/

/-- Raw elaborated equational rule `lhs = rhs` in `P`. -/
structure RawRule where
  name : String
  proof : Expr
  lhs : Expr
  rhs : Expr

/-- Reified rule with ASTs, meta-level `FlatOpenHyp`s, and `ReifiedRule` / equality proof. -/
structure ElaboratedRule where
  name : String
  m : ℕ
  n : ℕ
  lhsHyp : FlatOpenHyp
  rhsHyp : FlatOpenHyp
  reifiedRuleExpr : Expr
  holdProof : Expr

/-- Elaborate a rule term `stx` into an equational `RawRule` in `P`.
First tries guiding elaboration with an expected equality `@Eq (P.Hom ?m ?n) ?lhs ?rhs` so
polymorphic PROP axioms (e.g. `IHSp.w3`) automatically infer `{R}` / `[CommRing R]` / `{P}` from
the goal's `P`; falls back to unconstrained elaboration for `P.Obj` equalities or `∀`-rules. -/
def elabRawRule (u : Level) (P : Expr) (stx : Term) : Tactic.TacticM RawRule := do
  let elabGuided : Tactic.TacticM Expr := do
    let mMVar ← mkFreshExprMVar (some (mkConst ``Nat))
    let nMVar ← mkFreshExprMVar (some (mkConst ``Nat))
    let homTy := mkApp3 (mkConst ``PROP.Hom [u]) P mMVar nMVar
    let lhsMVar ← mkFreshExprMVar (some homTy)
    let rhsMVar ← mkFreshExprMVar (some homTy)
    let eqTy := mkApp3 (mkConst ``Eq [Level.succ u]) homTy lhsMVar rhsMVar
    Tactic.elabTerm stx (some eqTy)
  let pf ← try
      elabGuided
    catch _ =>
      Tactic.elabTerm stx none
  let pf ← instantiateMVars pf
  let pfTy ← whnf (← inferType pf)
  let (mvars, _, bodyTy) ← forallMetaTelescopeReducing pfTy
  let pfApp := mkAppN pf mvars
  let bodyTy ← whnf bodyTy
  let some (eqTy, lhs, rhs) := bodyTy.eq?
    | throwError "dpo: rule `{stx}` has type `{bodyTy}`, expected an equality `lhs = rhs`"
  let (_, P', _, _) ← extractPROPAndEndpoints eqTy
  if !(← isDefEq P P') then
    throwError "dpo: rule `{stx}` is an equality in `{P'}` rather than `{P}`"
  let name := stx.raw.prettyPrint.pretty
  return { name, proof := pfApp, lhs, rhs }

/-- Build `(rulesListExpr, rulesHoldExpr, ruleHyps)` from Pass-2 reified rules. -/
def buildReifiedRules (ctx : DPOCtx) (rawRules : List RawRule) :
    MetaM (Expr × Expr × List (FlatOpenHyp × FlatOpenHyp) × List ElaboratedRule) := do
  let u := ctx.frob.u
  let P := ctx.frob.P
  let F := ctx.frob.F
  let sigE := ctx.sigExpr
  let envFn := ctx.envFnExpr
  let rrTy := mkApp (mkConst ``ReifiedRule) sigE
  let mut elabRules : List ElaboratedRule := []
  for r in rawRules do
    let rl ← reifyExpr ctx r.lhs
    let rr ← reifyExpr ctx r.rhs
    if rl.m != rr.m || rl.n != rr.n then
      throwError "dpo: rule `{r.name}` has mismatched endpoints"
    let rrExpr := mkApp5 (mkConst ``ReifiedRule.mk) sigE rl.mExpr rl.nExpr rl.ast rr.ast
    let holdPf ← mkAppOptM ``HypExpr.rule_eq_of_reify
      #[some P, some F, some sigE, some envFn,
        some rl.mExpr, some rl.nExpr,
        some r.lhs, some r.rhs, some rl.ast, some rr.ast,
        some rl.pf, some rr.pf, some r.proof]
    elabRules := elabRules ++ [{
      name := r.name
      m := rl.m
      n := rl.n
      lhsHyp := rl.hyp
      rhsHyp := rr.hyp
      reifiedRuleExpr := rrExpr
      holdProof := holdPf
    }]
  let mut rulesListExpr := mkApp (mkConst ``List.nil [Level.zero]) rrTy
  let mut rulesHoldExpr := mkApp4 (mkConst ``HypExpr.RulesHold.nil [u]) P F sigE envFn
  for er in elabRules.reverse do
    let newList := mkApp3 (mkConst ``List.cons [Level.zero]) rrTy er.reifiedRuleExpr rulesListExpr
    let newHold := mkApp8 (mkConst ``HypExpr.RulesHold.cons [u])
      P F sigE envFn er.reifiedRuleExpr rulesListExpr er.holdProof rulesHoldExpr
    rulesListExpr := newList
    rulesHoldExpr := newHold
  let ruleHyps := elabRules.map fun er => (er.lhsHyp, er.rhsHyp)
  return (rulesListExpr, rulesHoldExpr, ruleHyps, elabRules)

end CoherenceTheorems.DPOTactic
