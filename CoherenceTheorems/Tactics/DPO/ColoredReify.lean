/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public meta import CoherenceTheorems.Tactics.DPO.ColoredFlat
public meta import CoherenceTheorems.Tactics.DPO.ColoredMatcher
public meta import CoherenceTheorems.Tactics.DPO.Reify

/-!
# `MetaM` Reifier and Runners for Colored (Symbolic-Arity) BGKSZ DPOI Tactics

Automatic symbolic-arity / thick-wire (`∀ m n k : ℕ`) support for `dpo_iso`, `dpo_matches`, and
`dpo_prove`, backed by `ColoredHypExpr.sound_iso_of_eq`, `ColoredHypExpr.sound_dpoiChain_of_eq`,
and kernel `rfl` (zero `native_decide`):

* Detects symbolic `ℕ` wire widths or thick-wire Frobenius combinators (`thickMul`, `thickUnit`,
  `thickComul`, `thickCounit`, `cupN`, `capN`) via `hasSymbolicArity`.
* Pass 1 collects symbolic width atoms (`WidthEnv C`) and opaque colored generators
  (`ColoredGenEnv P W gs`), splitting `0`, `a + b`, and small concrete numerals into color lists.
* Pass 2 builds `ColoredHypExpr cs dom cod` ASTs together with `homCast` equality proofs
  `e = homCast hm hn (ast.denote F W interp)` for both raw `P.Hom` and Mathlib `P.Obj` morphisms.
-/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems CoherenceTheorems.DPOMatcher CoherenceTheorems.DPOTactic
  CoherenceTheorems.Tactics.DPO.ColoredFlat CoherenceTheorems.Tactics.DPO.ColoredMatcher

namespace CoherenceTheorems.DPOColoredTactic

/-! ### Quoting Pure Colored Flat Data to Kernel `Expr` -/

/-- Build a kernel `Fin n` term for `i < n` via `DPOTactic.mkFinLit`. -/
def mkColoredFinLit (n i : ℕ) : MetaM Expr :=
  mkFinLit i n

/-- Quote a `List (Fin C)` given `C` and indices `< C`. -/
def quoteFinList (C : ℕ) (xs : List ℕ) : MetaM Expr := do
  let finTy := mkApp (mkConst ``Fin) (mkNatLit C)
  let mut acc := mkApp (mkConst ``List.nil [Level.zero]) finTy
  for x in xs.reverse do
    let fx ← mkColoredFinLit C x
    acc := mkApp3 (mkConst ``List.cons [Level.zero]) finTy fx acc
  return acc

/-- Quote a `FlatColoredEdge` to `Expr`. -/
def quoteFlatColoredEdge (e : FlatColoredEdge) : Expr :=
  mkApp3 (mkConst ``FlatColoredEdge.mk)
    (mkNatLit e.label) (quoteNatList e.src) (quoteNatList e.tgt)

/-- Quote a `FlatColoredHyp` to `Expr`. -/
def quoteFlatColoredHyp (G : FlatColoredHyp) : Expr :=
  mkApp5 (mkConst ``FlatColoredHyp.mk)
    (mkNatLit G.numV)
    (quoteNatList G.vColor)
    (quoteList (mkConst ``FlatColoredEdge) quoteFlatColoredEdge G.edges)
    (quoteNatList G.inL)
    (quoteNatList G.outL)

/-- Quote a `FlatColoredIsoWitness` to `Expr`. -/
def quoteFlatColoredIsoWitness (w : FlatColoredIsoWitness) : Expr :=
  mkApp4 (mkConst ``FlatColoredIsoWitness.mk)
    (quoteNatList w.vFwd) (quoteNatList w.vInv)
    (quoteNatList w.eFwd) (quoteNatList w.eInv)

/-- Quote a `FlatColoredHomWitness` to `Expr`. -/
def quoteFlatColoredHomWitness (w : FlatColoredHomWitness) : Expr :=
  mkApp2 (mkConst ``FlatColoredHomWitness.mk)
    (quoteNatList w.vMap) (quoteNatList w.eMap)

/-- Quote a `FlatColoredDPOIStepWitness` to `Expr`. -/
def quoteFlatColoredDPOIStepWitness (s : FlatColoredDPOIStepWitness) : Expr :=
  mkApp9 (mkConst ``FlatColoredDPOIStepWitness.mk)
    (mkNatLit s.ruleIdx)
    (quoteBool s.rev)
    (quoteFlatColoredHyp s.C)
    (quoteNatList s.iC)
    (quoteFlatColoredHomWitness s.m)
    (quoteFlatColoredHomWitness s.cG)
    (quoteFlatColoredHomWitness s.n)
    (quoteFlatColoredHomWitness s.cH)
    (quoteFlatColoredHyp s.next)

/-- Quote a `List FlatColoredDPOIStepWitness` to `Expr`. -/
def quoteColoredStepList (steps : List FlatColoredDPOIStepWitness) : Expr :=
  quoteList (mkConst ``FlatColoredDPOIStepWitness) quoteFlatColoredDPOIStepWitness steps

/-! ### Symbolic-Arity Detection -/

/-- Return `true` if morphism expression `e` has any non-concrete `ℕ` wire width or explicitly uses
thick-wire Frobenius / `cupN` / `capN` combinators. -/
partial def hasSymbolicArityExpr (e : Expr) (depth : Nat := 48) : MetaM Bool := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if depth == 0 then return false
  let ty ← try inferType e catch _ => return false
  let endpointsSymbolic ← try
    let (_, _, mE, nE) ← extractPROPAndEndpoints ty
    return (← evalNatExpr mE).isNone || (← evalNatExpr nE).isNone
  catch _ => pure false
  if endpointsSymbolic then return true
  match e.getAppFnArgs with
  | (``SpecialCommFrobInPROP.thickMul, _)
  | (``SpecialCommFrobInPROP.thickUnit, _)
  | (``SpecialCommFrobInPROP.thickComul, _)
  | (``SpecialCommFrobInPROP.thickCounit, _)
  | (``SelfDualPROP.cupN, _)
  | (``SelfDualPROP.capN, _) => return true
  | (``PROP.id, #[_, n]) => return (← evalNatExpr n).isNone
  | (``PROP.braid, #[_, m, n]) =>
    return (← evalNatExpr m).isNone || (← evalNatExpr n).isNone
  | (``PROP.comp, #[_, m, n, k, f, g]) =>
    if (← evalNatExpr m).isNone || (← evalNatExpr n).isNone || (← evalNatExpr k).isNone then
      return true
    if ← hasSymbolicArityExpr f (depth - 1) then return true
    hasSymbolicArityExpr g (depth - 1)
  | (``PROP.tensor, #[_, m₁, n₁, m₂, n₂, f, g]) =>
    if (← evalNatExpr m₁).isNone || (← evalNatExpr n₁).isNone ||
       (← evalNatExpr m₂).isNone || (← evalNatExpr n₂).isNone then
      return true
    if ← hasSymbolicArityExpr f (depth - 1) then return true
    hasSymbolicArityExpr g (depth - 1)
  | (``homCast, #[_, _, _, _, _, _, _, f]) =>
    hasSymbolicArityExpr f (depth - 1)
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    if ← hasSymbolicArityExpr f (depth - 1) then return true
    hasSymbolicArityExpr g (depth - 1)
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    if ← hasSymbolicArityExpr f (depth - 1) then return true
    hasSymbolicArityExpr g (depth - 1)
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, _, _, _, f]) =>
    hasSymbolicArityExpr f (depth - 1)
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, _]) =>
    hasSymbolicArityExpr f (depth - 1)
  | _ => return false

/-- Return `true` if any expression in `exprs` has symbolic arities or thick-wire combinators. -/
def anyHasSymbolicArity (exprs : List Expr) : MetaM Bool := do
  for e in exprs do
    if ← hasSymbolicArityExpr e then return true
  return false

/-! ### Pass 1: Collecting Symbolic Width Atoms & Colored Generators -/

/-- One interned opaque colored generator collected during Pass 1. -/
structure ColoredGenEntry where
  dom : List ℕ
  cod : List ℕ
  mExpr : Expr
  nExpr : Expr
  expr : Expr
  ppName : String

/-- State collected during Pass 1 for colored reification. -/
structure ColoredCollectState where
  widths : Array Expr := #[]
  gens : Array ColoredGenEntry := #[]

/-- Intern a width atom `w : ℕ` into `widths`, deduplicating by `isDefEq`. -/
def internWidthAtom (widths : Array Expr) (w : Expr) : MetaM (ℕ × Array Expr) := do
  for h : i in [:widths.size] do
    if ← isDefEq w widths[i] then
      return (i, widths)
  let idx := widths.size
  return (idx, widths.push w)

/-- Split a `ℕ` width expression into a list of width-atom color indices (Pass 1), interning
atomic widths and expanding `0`, `a + b`, and small concrete numerals (`≤ 8`) into `1`-atoms. -/
partial def collectWidthColors (w : Expr) (widths : Array Expr) (depth : Nat := 48) :
    MetaM (List ℕ × Array Expr) := do
  let w ← instantiateMVars w
  let w := w.consumeMData
  if depth == 0 then
    let (c, ws) ← internWidthAtom widths w
    return ([c], ws)
  if let some k ← evalNatExpr w then
    if k == 0 then return ([], widths)
    else if k ≤ 8 then
      let (c1, ws) ← internWidthAtom widths (mkNatLit 1)
      return (List.replicate k c1, ws)
    else
      let (ck, ws) ← internWidthAtom widths (mkNatLit k)
      return ([ck], ws)
  match w.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``Nat.add, #[a, b]) =>
    let (ca, ws) ← collectWidthColors a widths (depth - 1)
    let (cb, ws) ← collectWidthColors b ws (depth - 1)
    return (ca ++ cb, ws)
  | (``PROP.Obj.val, #[_, x]) =>
    collectWidthColors (← objValExpr x) widths (depth - 1)
  | _ =>
    let (c, ws) ← internWidthAtom widths w
    return ([c], ws)

/-- Intern an opaque colored generator `(dom, cod, mExpr, nExpr, expr)` in `st`. -/
def internColoredGen (st : ColoredCollectState) (dom cod : List ℕ) (mExpr nExpr e : Expr) :
    MetaM ColoredCollectState := do
  for g in st.gens do
    if g.dom == dom && g.cod == cod then
      if ← isDefEq e g.expr then
        return st
  let ppName := toString (← ppExpr e)
  return { st with gens := st.gens.push { dom, cod, mExpr, nExpr, expr := e, ppName } }

/-- Check if `sd` is defeq to `frob.F.toSelfDualPROP`. -/
def isFrobSelfDual (frob : FrobInfo) (sd : Expr) : MetaM Bool := do
  let frobSD := mkApp2 (mkConst ``SpecialCommFrobInPROP.toSelfDualPROP [frob.u]) frob.P frob.F
  isDefEq sd frobSD

/-- Pass 1: Traverse morphism `e` collecting width atoms and opaque colored generators. -/
partial def collectColored (frob : FrobInfo) (e : Expr) (st : ColoredCollectState)
    (depth : Nat := 64) : MetaM ColoredCollectState := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  if depth > 0 then
    match e.getAppFnArgs with
    | (``PROP.id, #[P', w]) =>
      if ← isDefEq frob.P P' then
        let (_, ws) ← collectWidthColors w st.widths
        return { st with widths := ws }
    | (``PROP.braid, #[P', m, n]) =>
      if ← isDefEq frob.P P' then
        let (_, ws) ← collectWidthColors m st.widths
        let (_, ws) ← collectWidthColors n ws
        return { st with widths := ws }
    | (``PROP.comp, #[P', _, _, _, f, g]) =>
      if ← isDefEq frob.P P' then
        let st ← collectColored frob f st (depth - 1)
        return ← collectColored frob g st (depth - 1)
    | (``PROP.tensor, #[P', _, _, _, _, f, g]) =>
      if ← isDefEq frob.P P' then
        let st ← collectColored frob f st (depth - 1)
        return ← collectColored frob g st (depth - 1)
    | (``homCast, #[_, _, _, _, _, _, _, f]) =>
      return ← collectColored frob f st (depth - 1)
    | (``SpecialCommFrobInPROP.thickMul, #[P', F', w])
    | (``SpecialCommFrobInPROP.thickUnit, #[P', F', w])
    | (``SpecialCommFrobInPROP.thickComul, #[P', F', w])
    | (``SpecialCommFrobInPROP.thickCounit, #[P', F', w]) =>
      if (← isDefEq frob.P P') && (← isDefEq frob.F F') then
        let (cols, ws) ← collectWidthColors w st.widths
        if cols.length == 1 then
          return { st with widths := ws }
    | (``SelfDualPROP.cupN, #[P', sd, w])
    | (``SelfDualPROP.capN, #[P', sd, w]) =>
      if (← isDefEq frob.P P') && (← isFrobSelfDual frob sd) then
        let (cols, ws) ← collectWidthColors w st.widths
        if cols.length == 1 then
          return { st with widths := ws }
    | (``CategoryStruct.id, #[_, _, X]) =>
      let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
      return { st with widths := ws }
    | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
      let st ← collectColored frob f st (depth - 1)
      return ← collectColored frob g st (depth - 1)
    | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
      let st ← collectColored frob f st (depth - 1)
      return ← collectColored frob g st (depth - 1)
    | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, _, _, f]) =>
      let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
      return ← collectColored frob f { st with widths := ws } (depth - 1)
    | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, _, _, f, Z]) =>
      let (_, ws) ← collectWidthColors (← objValExpr Z) st.widths
      return ← collectColored frob f { st with widths := ws } (depth - 1)
    | (``Iso.hom, #[_, _, _, _, iso])
    | (``Iso.inv, #[_, _, _, _, iso]) =>
      match iso.getAppFnArgs with
      | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
        let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
        let (_, ws) ← collectWidthColors (← objValExpr Y) ws
        return { st with widths := ws }
      | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
        let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
        let (_, ws) ← collectWidthColors (← objValExpr Y) ws
        let (_, ws) ← collectWidthColors (← objValExpr Z) ws
        return { st with widths := ws }
      | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X])
      | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
        let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
        return { st with widths := ws }
      | _ => pure ()
    | (``eqToHom, #[_, _, X, _, _]) =>
      let (_, ws) ← collectWidthColors (← objValExpr X) st.widths
      return { st with widths := ws }
    | _ => pure ()
  let ty ← inferType e
  let (_, P', mE, nE) ← extractPROPAndEndpoints ty
  if !(← isDefEq frob.P P') then
    throwError "dpo (colored): expression `{e}` belongs to a different PROP"
  if let (some 2, some 1) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fμ then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  if let (some 0, some 1) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fη then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  if let (some 1, some 2) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fδ then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  if let (some 1, some 0) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fε then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  if let (some 0, some 2) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fCup then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  if let (some 2, some 0) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e frob.fCap then
      let (_, ws) ← internWidthAtom st.widths (mkNatLit 1)
      return { st with widths := ws }
  let (dom, ws) ← collectWidthColors mE st.widths
  let (cod, ws) ← collectWidthColors nE ws
  internColoredGen { st with widths := ws } dom cod mE nE e

/-! ### Pass 2: Building `ColoredDPOCtx`, Reifying Widths & Expressions -/

/-- Shared context built after Pass 1 for colored reification and proof synthesis. -/
structure ColoredDPOCtx where
  frob : FrobInfo
  widths : Array Expr
  gens : Array ColoredGenEntry
  numColors : ℕ
  cs : ColoredFlatSig
  gsExpr : Expr
  csExpr : Expr
  WExpr : Expr
  interpExpr : Expr

/-- Look up width atom `w : ℕ` in `widths`. -/
def lookupWidthAtomIdx (widths : Array Expr) (w : Expr) : MetaM ℕ := do
  for h : i in [:widths.size] do
    if ← isDefEq w widths[i] then
      return i
  throwError "dpo (colored): internal error — width atom `{w}` not found in Pass-1 table"

/-- Reify a `ℕ` width expression `w` into `(cols, colsExpr, pf : sumWidths W cols = w)`. -/
partial def reifyWidthTerm (numColors : ℕ) (widths : Array Expr) (WExpr : Expr)
    (w : Expr) (depth : Nat := 48) : MetaM (List ℕ × Expr × Expr) := do
  let w ← instantiateMVars w
  let w := w.consumeMData
  let CExpr := mkNatLit numColors
  if depth > 0 then
    if let some k ← evalNatExpr w then
      if k == 0 then
        let colsE ← quoteFinList numColors []
        let pf ← mkEqRefl w
        return ([], colsE, pf)
      else if k ≤ 8 then
        let c1 ← lookupWidthAtomIdx widths (mkNatLit 1)
        let cols := List.replicate k c1
        let colsE ← quoteFinList numColors cols
        let pf ← mkEqRefl w
        return (cols, colsE, pf)
      else
        let ck ← lookupWidthAtomIdx widths (mkNatLit k)
        let colsE ← quoteFinList numColors [ck]
        let pf ← mkEqRefl w
        return ([ck], colsE, pf)
    match w.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b])
    | (``Nat.add, #[a, b]) =>
      let (ca, caE, pfa) ← reifyWidthTerm numColors widths WExpr a (depth - 1)
      let (cb, cbE, pfb) ← reifyWidthTerm numColors widths WExpr b (depth - 1)
      let cols := ca ++ cb
      let colsE ← quoteFinList numColors cols
      let hApp := mkApp4 (mkConst ``sumWidths_append) CExpr WExpr caE cbE
      let hAdd ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, pfa, pfb]
      let pf ← mkEqTrans hApp hAdd
      return (cols, colsE, pf)
    | (``PROP.Obj.val, #[_, x]) =>
      return ← reifyWidthTerm numColors widths WExpr (← objValExpr x) (depth - 1)
    | _ => pure ()
  let c ← lookupWidthAtomIdx widths w
  let colsE ← quoteFinList numColors [c]
  let pf ← mkEqRefl w
  return ([c], colsE, pf)

/-- Build `ColoredDPOCtx` from Pass-1 `ColoredCollectState`. -/
def mkColoredDPOCtx (frob : FrobInfo) (st : ColoredCollectState) : MetaM ColoredDPOCtx := do
  let C := st.widths.size
  let CExpr := mkNatLit C
  let mut wEnvExpr := mkConst ``WidthEnv.nil
  let mut wLen : ℕ := 0
  for w in st.widths.reverse do
    wEnvExpr := mkApp3 (mkConst ``WidthEnv.cons) (mkNatLit wLen) w wEnvExpr
    wLen := wLen + 1
  let WExpr := mkApp2 (mkConst ``WidthEnv.getFin) CExpr wEnvExpr
  let finTy := mkApp (mkConst ``Fin) CExpr
  let listFinTy := mkApp (mkConst ``List [Level.zero]) finTy
  let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) listFinTy listFinTy
  let mut gsExpr := mkApp (mkConst ``List.nil [Level.zero]) pairTy
  let mut envExpr := mkApp3 (mkConst ``ColoredGenEnv.nil [frob.u]) CExpr frob.P WExpr
  for g in st.gens.reverse do
    let (_, domE, hm) ← reifyWidthTerm C st.widths WExpr g.mExpr
    let (_, codE, hn) ← reifyWidthTerm C st.widths WExpr g.nExpr
    let hmSym ← mkEqSymm hm
    let hnSym ← mkEqSymm hn
    let gCast ← mkAppOptM ``homCast
      #[some (mkApp (mkConst ``PROP.Hom [frob.u]) frob.P),
        some g.mExpr, none, some g.nExpr, none, some hmSym, some hnSym, some g.expr]
    envExpr := mkApp8 (mkConst ``ColoredGenEnv.cons [frob.u])
      CExpr frob.P WExpr domE codE gsExpr gCast envExpr
    let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      listFinTy listFinTy domE codE
    gsExpr := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy pairE gsExpr
  let cs : ColoredFlatSig :=
    { numColors := C, gens := st.gens.toList.map fun g => (g.dom, g.cod) }
  let csExpr := mkApp2 (mkConst ``ColoredFlatSig.ofFinGens) CExpr gsExpr
  let interpExpr := mkApp5 (mkConst ``ColoredGenEnv.toInterp [frob.u])
    CExpr frob.P WExpr gsExpr envExpr
  return {
    frob, widths := st.widths, gens := st.gens, numColors := C,
    cs, gsExpr, csExpr, WExpr, interpExpr
  }

/-- Result of Pass-2 colored reification on a morphism `e`. -/
structure ColoredReifyResult where
  mExpr : Expr
  nExpr : Expr
  dom : List ℕ
  cod : List ℕ
  domExpr : Expr
  codExpr : Expr
  hm : Expr
  hn : Expr
  ast : Expr
  pf : Expr
  hyp : FlatColoredHyp

/-- Look up opaque generator `e` with color boundaries `(dom, cod)` in `ctx.gens`. -/
def lookupColoredGenIdx (ctx : ColoredDPOCtx) (dom cod : List ℕ) (e : Expr) : MetaM ℕ := do
  for h : i in [:ctx.gens.size] do
    let g := ctx.gens[i]
    if g.dom == dom && g.cod == cod then
      if ← isDefEq e g.expr then
        return i
  throwError "dpo (colored): internal error — generator `{e}` not found in Pass-1 table"

/-- Build a proof `f = homCast hm hn (homCast hm.symm hn.symm f)`. -/
def mkHomCastCancelSymm (P mExpr nExpr hm hn f : Expr) (u : Level) : MetaM Expr := do
  let hmSym ← mkEqSymm hm
  let hnSym ← mkEqSymm hn
  let hTrans ← mkAppOptM ``homCast_trans
    #[some (mkApp (mkConst ``PROP.Hom [u]) P),
      some mExpr, none, some mExpr, some nExpr, none, some nExpr,
      some hmSym, some hm, some hnSym, some hn, some f]
  mkEqSymm hTrans

/-- Pass 2: Reify a morphism `e` (raw `P.Hom` or categorical `P.Obj`) into a `ColoredHypExpr`
and `FlatColoredHyp` with proof `e = homCast hm hn (ast.denote F W interp)`. -/
partial def reifyColoredExpr (ctx : ColoredDPOCtx) (e : Expr) (depth : Nat := 64) :
    MetaM ColoredReifyResult := do
  let e ← instantiateMVars e
  let e := e.consumeMData
  let P := ctx.frob.P
  let F := ctx.frob.F
  let C := ctx.numColors
  let csE := ctx.csExpr
  let WE := ctx.WExpr
  let intE := ctx.interpExpr
  if depth > 0 then
    match e.getAppFnArgs with
    | (``PROP.id, #[P', w]) =>
      if ← isDefEq P P' then
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE w
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.raw_idList
          #[some csE, some P, some F, some WE, some intE, some colsE, some w, some hm]
        return { mExpr := w, nExpr := w, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn := hm,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
    | (``PROP.braid, #[P', m, n]) =>
      if ← isDefEq P P' then
        let (c1, c1E, hm) ← reifyWidthTerm C ctx.widths WE m
        let (c2, c2E, hn) ← reifyWidthTerm C ctx.widths WE n
        let ast := mkApp3 (mkConst ``ColoredHypExpr.braidList) csE c1E c2E
        let pf ← mkAppOptM ``ColoredHypExpr.raw_braidList
          #[some csE, some P, some F, some WE, some intE,
            some c1E, some c2E, some m, some n, some hm, some hn]
        let dom := c1 ++ c2
        let cod := c2 ++ c1
        let domE ← quoteFinList C dom
        let codE ← quoteFinList C cod
        let mPlusN ← mkAppM ``HAdd.hAdd #[m, n]
        let nPlusM ← mkAppM ``HAdd.hAdd #[n, m]
        let hDom ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE c1E c2E)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hm, hn])
        let hCod ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE c2E c1E)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hn, hm])
        return { mExpr := mPlusN, nExpr := nPlusM, dom, cod,
                 domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
                 ast, pf, hyp := FlatColoredHyp.braidListHyp c1 c2 }
    | (``PROP.comp, #[P', _, _, _, f, g]) =>
      if ← isDefEq P P' then
        let rf ← reifyColoredExpr ctx f (depth - 1)
        let rg ← reifyColoredExpr ctx g (depth - 1)
        if rf.cod != rg.dom then
          throwError "dpo (colored): composition color mismatch ({rf.cod} vs {rg.dom})"
        let ast := mkApp6 (mkConst ``ColoredHypExpr.comp)
          csE rf.domExpr rf.codExpr rg.codExpr rf.ast rg.ast
        let pf ← mkAppOptM ``ColoredHypExpr.raw_comp
          #[some csE, some P, some F, some WE, some intE,
            some rf.mExpr, some rf.nExpr, some rg.nExpr,
            some rf.domExpr, some rf.codExpr, some rg.codExpr,
            some rf.hm, some rf.hn, some rg.hn,
            some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
        return { mExpr := rf.mExpr, nExpr := rg.nExpr, dom := rf.dom, cod := rg.cod,
                 domExpr := rf.domExpr, codExpr := rg.codExpr, hm := rf.hm, hn := rg.hn,
                 ast, pf, hyp := FlatColoredHyp.compHyp rf.hyp rg.hyp }
    | (``PROP.tensor, #[P', _, _, _, _, f, g]) =>
      if ← isDefEq P P' then
        let rf ← reifyColoredExpr ctx f (depth - 1)
        let rg ← reifyColoredExpr ctx g (depth - 1)
        let ast := mkApp7 (mkConst ``ColoredHypExpr.tensor)
          csE rf.domExpr rf.codExpr rg.domExpr rg.codExpr rf.ast rg.ast
        let pf ← mkAppOptM ``ColoredHypExpr.raw_tensor
          #[some csE, some P, some F, some WE, some intE,
            some rf.mExpr, some rf.nExpr, some rg.mExpr, some rg.nExpr,
            some rf.domExpr, some rf.codExpr, some rg.domExpr, some rg.codExpr,
            some rf.hm, some rf.hn, some rg.hm, some rg.hn,
            some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
        let dom := rf.dom ++ rg.dom
        let cod := rf.cod ++ rg.cod
        let domE ← quoteFinList C dom
        let codE ← quoteFinList C cod
        let mE ← mkAppM ``HAdd.hAdd #[rf.mExpr, rg.mExpr]
        let nE ← mkAppM ``HAdd.hAdd #[rf.nExpr, rg.nExpr]
        let hDom ← mkEqTrans
          (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.domExpr rg.domExpr)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hm, rg.hm])
        let hCod ← mkEqTrans
          (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.codExpr rg.codExpr)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hn, rg.hn])
        return { mExpr := mE, nExpr := nE, dom, cod,
                 domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
                 ast, pf, hyp := FlatColoredHyp.tensorHyp rf.hyp rg.hyp }
    | (``homCast, #[_, _, m₂, _, n₂, hmC, hnC, f]) =>
      let rf ← reifyColoredExpr ctx f (depth - 1)
      let pf ← mkAppOptM ``ColoredHypExpr.raw_homCast
        #[some csE, some P, some F, some WE, some intE,
          some rf.mExpr, some m₂, some rf.nExpr, some n₂,
          some rf.domExpr, some rf.codExpr, some rf.hm, some rf.hn,
          some hmC, some hnC, some f, some rf.ast, some rf.pf]
      let hDom ← mkEqTrans rf.hm hmC
      let hCod ← mkEqTrans rf.hn hnC
      return { mExpr := m₂, nExpr := n₂, dom := rf.dom, cod := rf.cod,
               domExpr := rf.domExpr, codExpr := rf.codExpr, hm := hDom, hn := hCod,
               ast := rf.ast, pf, hyp := rf.hyp }
    | (``SpecialCommFrobInPROP.thickMul, #[P', F', w]) =>
      if (← isDefEq P P') && (← isDefEq F F') then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.thickMul) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_thickMul
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C [c, c]
          let codE ← quoteFinList C [c]
          let ww ← mkAppM ``HAdd.hAdd #[w, w]
          let hDom ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
          return { mExpr := ww, nExpr := w, dom := [c, c], cod := [c],
                   domExpr := domE, codExpr := codE, hm := hDom, hn := hw,
                   ast, pf, hyp := FlatColoredHyp.thickMulHyp c }
    | (``SpecialCommFrobInPROP.thickUnit, #[P', F', w]) =>
      if (← isDefEq P P') && (← isDefEq F F') then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.thickUnit) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_thickUnit
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C []
          let codE ← quoteFinList C [c]
          return { mExpr := mkNatLit 0, nExpr := w, dom := [], cod := [c],
                   domExpr := domE, codExpr := codE, hm := ← mkEqRefl (mkNatLit 0), hn := hw,
                   ast, pf, hyp := FlatColoredHyp.thickUnitHyp c }
    | (``SpecialCommFrobInPROP.thickComul, #[P', F', w]) =>
      if (← isDefEq P P') && (← isDefEq F F') then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.thickComul) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_thickComul
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C [c]
          let codE ← quoteFinList C [c, c]
          let ww ← mkAppM ``HAdd.hAdd #[w, w]
          let hCod ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
          return { mExpr := w, nExpr := ww, dom := [c], cod := [c, c],
                   domExpr := domE, codExpr := codE, hm := hw, hn := hCod,
                   ast, pf, hyp := FlatColoredHyp.thickComulHyp c }
    | (``SpecialCommFrobInPROP.thickCounit, #[P', F', w]) =>
      if (← isDefEq P P') && (← isDefEq F F') then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.thickCounit) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_thickCounit
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C [c]
          let codE ← quoteFinList C []
          return { mExpr := w, nExpr := mkNatLit 0, dom := [c], cod := [],
                   domExpr := domE, codExpr := codE, hm := hw, hn := ← mkEqRefl (mkNatLit 0),
                   ast, pf, hyp := FlatColoredHyp.thickCounitHyp c }
    | (``SelfDualPROP.cupN, #[P', sd, w]) =>
      if (← isDefEq P P') && (← isFrobSelfDual ctx.frob sd) then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.cup) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_cup
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C []
          let codE ← quoteFinList C [c, c]
          let ww ← mkAppM ``HAdd.hAdd #[w, w]
          let hCod ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
          return { mExpr := mkNatLit 0, nExpr := ww, dom := [], cod := [c, c],
                   domExpr := domE, codExpr := codE, hm := ← mkEqRefl (mkNatLit 0), hn := hCod,
                   ast, pf, hyp := FlatColoredHyp.cupHyp c }
    | (``SelfDualPROP.capN, #[P', sd, w]) =>
      if (← isDefEq P P') && (← isFrobSelfDual ctx.frob sd) then
        let (cols, _, hw) ← reifyWidthTerm C ctx.widths WE w
        if let [c] := cols then
          let cE ← mkColoredFinLit C c
          let ast := mkApp2 (mkConst ``ColoredHypExpr.cap) csE cE
          let pf ← mkAppOptM ``ColoredHypExpr.raw_cap
            #[some csE, some P, some F, some WE, some intE, some cE, some w, some hw]
          let domE ← quoteFinList C [c, c]
          let codE ← quoteFinList C []
          let ww ← mkAppM ``HAdd.hAdd #[w, w]
          let hDom ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
          return { mExpr := ww, nExpr := mkNatLit 0, dom := [c, c], cod := [],
                   domExpr := domE, codExpr := codE, hm := hDom, hn := ← mkEqRefl (mkNatLit 0),
                   ast, pf, hyp := FlatColoredHyp.capHyp c }
    | (``CategoryStruct.id, #[_, _, X]) =>
      let w ← objValExpr X
      let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE w
      let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
      let pf ← mkAppOptM ``ColoredHypExpr.obj_id
        #[some csE, some P, some F, some WE, some intE, some X, some colsE, some hm]
      return { mExpr := w, nExpr := w, dom := cols, cod := cols,
               domExpr := colsE, codExpr := colsE, hm, hn := hm,
               ast, pf, hyp := FlatColoredHyp.idListHyp cols }
    | (``CategoryStruct.comp, #[_, _, X, Y, Z, f, g]) =>
      let rf ← reifyColoredExpr ctx f (depth - 1)
      let rg ← reifyColoredExpr ctx g (depth - 1)
      if rf.cod != rg.dom then
        throwError "dpo (colored): obj composition color mismatch ({rf.cod} vs {rg.dom})"
      let ast := mkApp6 (mkConst ``ColoredHypExpr.comp)
        csE rf.domExpr rf.codExpr rg.codExpr rf.ast rg.ast
      let pf ← mkAppOptM ``ColoredHypExpr.obj_comp
        #[some csE, some P, some F, some WE, some intE,
          some X, some Y, some Z,
          some rf.domExpr, some rf.codExpr, some rg.codExpr,
          some rf.hm, some rf.hn, some rg.hn,
          some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
      return { mExpr := ← objValExpr X, nExpr := ← objValExpr Z,
               dom := rf.dom, cod := rg.cod,
               domExpr := rf.domExpr, codExpr := rg.codExpr, hm := rf.hm, hn := rg.hn,
               ast, pf, hyp := FlatColoredHyp.compHyp rf.hyp rg.hyp }
    | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, X₁, Y₁, X₂, Y₂, f, g]) =>
      let rf ← reifyColoredExpr ctx f (depth - 1)
      let rg ← reifyColoredExpr ctx g (depth - 1)
      let ast := mkApp7 (mkConst ``ColoredHypExpr.tensor)
        csE rf.domExpr rf.codExpr rg.domExpr rg.codExpr rf.ast rg.ast
      let pf ← mkAppOptM ``ColoredHypExpr.obj_tensor
        #[some csE, some P, some F, some WE, some intE,
          some X₁, some Y₁, some X₂, some Y₂,
          some rf.domExpr, some rf.codExpr, some rg.domExpr, some rg.codExpr,
          some rf.hm, some rf.hn, some rg.hm, some rg.hn,
          some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
      let dom := rf.dom ++ rg.dom
      let cod := rf.cod ++ rg.cod
      let domE ← quoteFinList C dom
      let codE ← quoteFinList C cod
      let mE ← mkAppM ``HAdd.hAdd #[rf.mExpr, rg.mExpr]
      let nE ← mkAppM ``HAdd.hAdd #[rf.nExpr, rg.nExpr]
      let hDom ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.domExpr rg.domExpr)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hm, rg.hm])
      let hCod ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.codExpr rg.codExpr)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hn, rg.hn])
      return { mExpr := mE, nExpr := nE, dom, cod,
               domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
               ast, pf, hyp := FlatColoredHyp.tensorHyp rf.hyp rg.hyp }
    | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
      let wX ← objValExpr X
      let (cX, cXE, hX) ← reifyWidthTerm C ctx.widths WE wX
      let rf ← reifyColoredExpr ctx f (depth - 1)
      let idAst := mkApp2 (mkConst ``ColoredHypExpr.idList) csE cXE
      let ast := mkApp7 (mkConst ``ColoredHypExpr.tensor)
        csE cXE cXE rf.domExpr rf.codExpr idAst rf.ast
      let pf ← mkAppOptM ``ColoredHypExpr.obj_whiskerLeft
        #[some csE, some P, some F, some WE, some intE,
          some X, some Y, some Z, some cXE, some rf.domExpr, some rf.codExpr,
          some hX, some rf.hm, some rf.hn, some f, some rf.ast, some rf.pf]
      let dom := cX ++ rf.dom
      let cod := cX ++ rf.cod
      let domE ← quoteFinList C dom
      let codE ← quoteFinList C cod
      let mE ← mkAppM ``HAdd.hAdd #[wX, rf.mExpr]
      let nE ← mkAppM ``HAdd.hAdd #[wX, rf.nExpr]
      let hDom ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cXE rf.domExpr)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hX, rf.hm])
      let hCod ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cXE rf.codExpr)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hX, rf.hn])
      return { mExpr := mE, nExpr := nE, dom, cod,
               domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
               ast, pf, hyp := FlatColoredHyp.tensorHyp (FlatColoredHyp.idListHyp cX) rf.hyp }
    | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
      let wZ ← objValExpr Z
      let (cZ, cZE, hZ) ← reifyWidthTerm C ctx.widths WE wZ
      let rf ← reifyColoredExpr ctx f (depth - 1)
      let idAst := mkApp2 (mkConst ``ColoredHypExpr.idList) csE cZE
      let ast := mkApp7 (mkConst ``ColoredHypExpr.tensor)
        csE rf.domExpr rf.codExpr cZE cZE rf.ast idAst
      let pf ← mkAppOptM ``ColoredHypExpr.obj_whiskerRight
        #[some csE, some P, some F, some WE, some intE,
          some X, some Y, some Z, some cZE, some rf.domExpr, some rf.codExpr,
          some rf.hm, some rf.hn, some hZ, some f, some rf.ast, some rf.pf]
      let dom := rf.dom ++ cZ
      let cod := rf.cod ++ cZ
      let domE ← quoteFinList C dom
      let codE ← quoteFinList C cod
      let mE ← mkAppM ``HAdd.hAdd #[rf.mExpr, wZ]
      let nE ← mkAppM ``HAdd.hAdd #[rf.nExpr, wZ]
      let hDom ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.domExpr cZE)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hm, hZ])
      let hCod ← mkEqTrans
        (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE rf.codExpr cZE)
        (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, rf.hn, hZ])
      return { mExpr := mE, nExpr := nE, dom, cod,
               domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
               ast, pf, hyp := FlatColoredHyp.tensorHyp rf.hyp (FlatColoredHyp.idListHyp cZ) }
    | (``Iso.hom, #[_, _, _, _, iso]) =>
      match iso.getAppFnArgs with
      | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
        let wX ← objValExpr X
        let wY ← objValExpr Y
        let (cX, cXE, hX) ← reifyWidthTerm C ctx.widths WE wX
        let (cY, cYE, hY) ← reifyWidthTerm C ctx.widths WE wY
        let ast := mkApp3 (mkConst ``ColoredHypExpr.braidList) csE cXE cYE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_braid
          #[some csE, some P, some F, some WE, some intE,
            some X, some Y, some cXE, some cYE, some hX, some hY]
        let dom := cX ++ cY
        let cod := cY ++ cX
        let domE ← quoteFinList C dom
        let codE ← quoteFinList C cod
        let mE ← mkAppM ``HAdd.hAdd #[wX, wY]
        let nE ← mkAppM ``HAdd.hAdd #[wY, wX]
        let hDom ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cXE cYE)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hX, hY])
        let hCod ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cYE cXE)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hY, hX])
        return { mExpr := mE, nExpr := nE, dom, cod,
                 domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
                 ast, pf, hyp := FlatColoredHyp.braidListHyp cX cY }
      | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
        let wX ← objValExpr X
        let wY ← objValExpr Y
        let wZ ← objValExpr Z
        let mE ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[wX, wY], wZ]
        let nE ← mkAppM ``HAdd.hAdd #[wX, ← mkAppM ``HAdd.hAdd #[wY, wZ]]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE mE
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_associator_hom
          #[some csE, some P, some F, some WE, some intE,
            some X, some Y, some Z, some colsE, some hm]
        let hAssoc := mkApp3 (mkConst ``Nat.add_assoc) wX wY wZ
        let hn ← mkEqTrans hm hAssoc
        return { mExpr := mE, nExpr := nE, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
        let wX ← objValExpr X
        let mE ← mkAppM ``HAdd.hAdd #[mkNatLit 0, wX]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE mE
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_leftUnitor_hom
          #[some csE, some P, some F, some WE, some intE, some X, some colsE, some hm]
        let hn ← mkEqTrans hm (mkApp (mkConst ``Nat.zero_add) wX)
        return { mExpr := mE, nExpr := wX, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
        let wX ← objValExpr X
        let mE ← mkAppM ``HAdd.hAdd #[wX, mkNatLit 0]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE mE
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_rightUnitor_hom
          #[some csE, some P, some F, some WE, some intE, some X, some colsE, some hm]
        let hn ← mkEqTrans hm (mkApp (mkConst ``Nat.add_zero) wX)
        return { mExpr := mE, nExpr := wX, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | _ => pure ()
    | (``Iso.inv, #[_, _, _, _, iso]) =>
      match iso.getAppFnArgs with
      | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
        let wX ← objValExpr X
        let wY ← objValExpr Y
        let (cX, cXE, hX) ← reifyWidthTerm C ctx.widths WE wX
        let (cY, cYE, hY) ← reifyWidthTerm C ctx.widths WE wY
        let ast := mkApp3 (mkConst ``ColoredHypExpr.braidList) csE cYE cXE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_braid_inv
          #[some csE, some P, some F, some WE, some intE,
            some X, some Y, some cXE, some cYE, some hX, some hY]
        let dom := cY ++ cX
        let cod := cX ++ cY
        let domE ← quoteFinList C dom
        let codE ← quoteFinList C cod
        let mE ← mkAppM ``HAdd.hAdd #[wY, wX]
        let nE ← mkAppM ``HAdd.hAdd #[wX, wY]
        let hDom ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cYE cXE)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hY, hX])
        let hCod ← mkEqTrans (mkApp4 (mkConst ``sumWidths_append) (mkNatLit C) WE cXE cYE)
          (← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hX, hY])
        return { mExpr := mE, nExpr := nE, dom, cod,
                 domExpr := domE, codExpr := codE, hm := hDom, hn := hCod,
                 ast, pf, hyp := FlatColoredHyp.braidListHyp cY cX }
      | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
        let wX ← objValExpr X
        let wY ← objValExpr Y
        let wZ ← objValExpr Z
        let mE ← mkAppM ``HAdd.hAdd #[wX, ← mkAppM ``HAdd.hAdd #[wY, wZ]]
        let nE ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[wX, wY], wZ]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE mE
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_associator_inv
          #[some csE, some P, some F, some WE, some intE,
            some X, some Y, some Z, some colsE, some hm]
        let hAssocSym ← mkEqSymm (mkApp3 (mkConst ``Nat.add_assoc) wX wY wZ)
        let hn ← mkEqTrans hm hAssocSym
        return { mExpr := mE, nExpr := nE, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
        let wX ← objValExpr X
        let nE ← mkAppM ``HAdd.hAdd #[mkNatLit 0, wX]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE wX
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_leftUnitor_inv
          #[some csE, some P, some F, some WE, some intE, some X, some colsE, some hm]
        let hn ← mkEqTrans hm (← mkEqSymm (mkApp (mkConst ``Nat.zero_add) wX))
        return { mExpr := wX, nExpr := nE, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
        let wX ← objValExpr X
        let nE ← mkAppM ``HAdd.hAdd #[wX, mkNatLit 0]
        let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE wX
        let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
        let pf ← mkAppOptM ``ColoredHypExpr.obj_rightUnitor_inv
          #[some csE, some P, some F, some WE, some intE, some X, some colsE, some hm]
        let hn ← mkEqTrans hm (← mkEqSymm (mkApp (mkConst ``Nat.add_zero) wX))
        return { mExpr := wX, nExpr := nE, dom := cols, cod := cols,
                 domExpr := colsE, codExpr := colsE, hm, hn,
                 ast, pf, hyp := FlatColoredHyp.idListHyp cols }
      | _ => pure ()
    | (``eqToHom, #[_, _, X, Y, hEq]) =>
      let wX ← objValExpr X
      let wY ← objValExpr Y
      let (cols, colsE, hm) ← reifyWidthTerm C ctx.widths WE wX
      let ast := mkApp2 (mkConst ``ColoredHypExpr.idList) csE colsE
      let pf ← mkAppOptM ``ColoredHypExpr.obj_eqToHom
        #[some csE, some P, some F, some WE, some intE,
          some X, some Y, some hEq, some colsE, some hm]
      let hVal ← mkAppM ``congrArg #[mkApp (mkConst ``PROP.Obj.val [ctx.frob.u]) P, hEq]
      let hn ← mkEqTrans hm hVal
      return { mExpr := wX, nExpr := wY, dom := cols, cod := cols,
               domExpr := colsE, codExpr := colsE, hm, hn,
               ast, pf, hyp := FlatColoredHyp.idListHyp cols }
    | _ => pure ()
  let ty ← inferType e
  let (_, _, mE, nE) ← extractPROPAndEndpoints ty
  -- Recognize monochrome width-1 Frobenius primitives (`μ, η, δ, ε, cup, cap`) as color-`1` spiders
  if let (some 2, some 1) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fμ then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.thickMul) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_μ
        #[some csE, some P, some F, some WE, some intE, some c1E, some hw]
      let domE ← quoteFinList C [c1, c1]
      let codE ← quoteFinList C [c1]
      let hDom ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
      return { mExpr := mE, nExpr := nE, dom := [c1, c1], cod := [c1],
               domExpr := domE, codExpr := codE, hm := hDom, hn := hw,
               ast, pf, hyp := FlatColoredHyp.thickMulHyp c1 }
  if let (some 0, some 1) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fη then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.thickUnit) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_η
        #[some csE, some P, some F, some WE, some intE, some c1E, some hw]
      let domE ← quoteFinList C []
      let codE ← quoteFinList C [c1]
      return { mExpr := mE, nExpr := nE, dom := [], cod := [c1],
               domExpr := domE, codExpr := codE, hm := ← mkEqRefl (mkNatLit 0), hn := hw,
               ast, pf, hyp := FlatColoredHyp.thickUnitHyp c1 }
  if let (some 1, some 2) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fδ then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.thickComul) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_δ
        #[some csE, some P, some F, some WE, some intE, some c1E, some hw]
      let domE ← quoteFinList C [c1]
      let codE ← quoteFinList C [c1, c1]
      let hCod ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
      return { mExpr := mE, nExpr := nE, dom := [c1], cod := [c1, c1],
               domExpr := domE, codExpr := codE, hm := hw, hn := hCod,
               ast, pf, hyp := FlatColoredHyp.thickComulHyp c1 }
  if let (some 1, some 0) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fε then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.thickCounit) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_ε
        #[some csE, some P, some F, some WE, some intE, some c1E, some hw]
      let domE ← quoteFinList C [c1]
      let codE ← quoteFinList C []
      return { mExpr := mE, nExpr := nE, dom := [c1], cod := [],
               domExpr := domE, codExpr := codE, hm := hw, hn := ← mkEqRefl (mkNatLit 0),
               ast, pf, hyp := FlatColoredHyp.thickCounitHyp c1 }
  if let (some 0, some 2) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fCup then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.cup) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_cup
        #[some csE, some P, some F, some WE, some intE, some c1E, some (mkNatLit 1), some hw]
      let domE ← quoteFinList C []
      let codE ← quoteFinList C [c1, c1]
      let hCod ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
      return { mExpr := mE, nExpr := nE, dom := [], cod := [c1, c1],
               domExpr := domE, codExpr := codE, hm := ← mkEqRefl (mkNatLit 0), hn := hCod,
               ast, pf, hyp := FlatColoredHyp.cupHyp c1 }
  if let (some 2, some 0) := (← evalNatExpr mE, ← evalNatExpr nE) then
    if ← isDefEq e ctx.frob.fCap then
      let c1 ← lookupWidthAtomIdx ctx.widths (mkNatLit 1)
      let c1E ← mkColoredFinLit C c1
      let hw ← mkEqRefl (mkNatLit 1)
      let ast := mkApp2 (mkConst ``ColoredHypExpr.cap) csE c1E
      let pf ← mkAppOptM ``ColoredHypExpr.raw_cap
        #[some csE, some P, some F, some WE, some intE, some c1E, some (mkNatLit 1), some hw]
      let domE ← quoteFinList C [c1, c1]
      let codE ← quoteFinList C []
      let hDom ← mkAppM ``congrArg₂ #[mkConst ``Nat.add, hw, hw]
      return { mExpr := mE, nExpr := nE, dom := [c1, c1], cod := [],
               domExpr := domE, codExpr := codE, hm := hDom, hn := ← mkEqRefl (mkNatLit 0),
               ast, pf, hyp := FlatColoredHyp.capHyp c1 }
  -- Fallback: opaque colored generator
  let (dom, domE, hm) ← reifyWidthTerm C ctx.widths WE mE
  let (cod, codE, hn) ← reifyWidthTerm C ctx.widths WE nE
  let idx ← lookupColoredGenIdx ctx dom cod e
  let finIdx ← mkColoredFinLit ctx.gens.size idx
  let genElem := mkApp3 (mkConst ``ColoredFlatSig.genOfFin) (mkNatLit C) ctx.gsExpr finIdx
  let ast := mkApp4 (mkConst ``ColoredHypExpr.gen) csE domE codE genElem
  let hf ← mkHomCastCancelSymm P mE nE hm hn e ctx.frob.u
  let pf ← mkAppOptM ``ColoredHypExpr.raw_gen_cast
    #[some csE, some P, some F, some WE, some intE,
      some domE, some codE, some mE, some nE,
      some genElem, some hm, some hn, some e, some hf]
  return { mExpr := mE, nExpr := nE, dom, cod,
           domExpr := domE, codExpr := codE, hm, hn,
           ast, pf, hyp := FlatColoredHyp.genHyp ctx.cs idx }

/-! ### Colored Tactic Runners -/

/-- Build `(rulesListExpr, rulesHoldExpr, ruleHyps, ruleNames)` for colored rules. -/
def buildReifiedColoredRules (ctx : ColoredDPOCtx) (rawRules : List RawRule) :
    MetaM (Expr × Expr × List (FlatColoredHyp × FlatColoredHyp) × List String) := do
  let P := ctx.frob.P
  let F := ctx.frob.F
  let csE := ctx.csExpr
  let WE := ctx.WExpr
  let intE := ctx.interpExpr
  let rrTy := mkApp (mkConst ``ReifiedColoredRule) csE
  let mut items : List (Expr × Expr × (FlatColoredHyp × FlatColoredHyp) × String) := []
  for r in rawRules do
    let rl ← reifyColoredExpr ctx r.lhs
    let rr ← reifyColoredExpr ctx r.rhs
    if rl.dom != rr.dom || rl.cod != rr.cod then
      throwError "dpo (colored): rule `{r.name}` has mismatched colored boundaries \
        ({rl.dom}→{rl.cod} vs {rr.dom}→{rr.cod})"
    let rrExpr := mkApp5 (mkConst ``ReifiedColoredRule.mk)
      csE rl.domExpr rl.codExpr rl.ast rr.ast
    let holdPf ← mkAppOptM ``ColoredHypExpr.rule_eq_of_reify
      #[some csE, some P, some F, some WE, some intE,
        some rl.mExpr, some rl.nExpr, some r.lhs, some r.rhs,
        some rl.domExpr, some rl.codExpr, some rl.ast, some rr.ast,
        some rl.hm, some rl.hn, some rl.pf, some rr.pf, some r.proof]
    items := items ++ [(rrExpr, holdPf, (rl.hyp, rr.hyp), r.name)]
  let mut rulesListExpr := mkApp (mkConst ``List.nil [Level.zero]) rrTy
  let mut rulesHoldExpr ← mkAppOptM ``ColoredHypExpr.ColoredRulesHold.nil
    #[some csE, some P, some F, some WE, some intE]
  for (rrE, holdPf, _, _) in items.reverse do
    let newList := mkApp3 (mkConst ``List.cons [Level.zero]) rrTy rrE rulesListExpr
    let newHold ← mkAppOptM ``ColoredHypExpr.ColoredRulesHold.cons
      #[some csE, some P, some F, some WE, some intE,
        some rrE, some rulesListExpr, some holdPf, some rulesHoldExpr]
    rulesListExpr := newList
    rulesHoldExpr := newHold
  return (rulesListExpr, rulesHoldExpr, items.map (·.2.2.1), items.map (·.2.2.2))

/-- Close goal via `ColoredHypExpr.sound_iso_of_eq` and kernel `rfl`. -/
def closeWithColoredIso (ctx : ColoredDPOCtx) (rL rR : ColoredReifyResult) (lhs rhs : Expr)
    (w : FlatColoredIsoWitness) : TacticM Unit := do
  let wExpr := quoteFlatColoredIsoWitness w
  let hIso ← mkEqRefl (mkConst ``Bool.true)
  let pf ← mkAppOptM ``ColoredHypExpr.sound_iso_of_eq
    #[some ctx.csExpr, some ctx.frob.P, some ctx.frob.F, some ctx.WExpr, some ctx.interpExpr,
      some rL.mExpr, some rL.nExpr, some lhs, some rhs,
      some rL.domExpr, some rL.codExpr, some rR.domExpr, some rR.codExpr,
      some rL.ast, some rR.ast,
      some rL.hm, some rL.hn, some rR.hm, some rR.hn,
      some rL.pf, some rR.pf, some wExpr, some hIso]
  closeMainGoal `dpo_iso pf

/-- Run colored (symbolic-arity) `dpo_iso`. -/
def runColoredDpoIso (frob : FrobInfo) (lhs rhs : Expr) : TacticM Unit := do
  let st ← collectColored frob lhs {}
  let st ← collectColored frob rhs st
  let ctx ← mkColoredDPOCtx frob st
  let rL ← reifyColoredExpr ctx lhs
  let rR ← reifyColoredExpr ctx rhs
  if rL.dom != rR.dom || rL.cod != rR.cod then
    throwError "dpo_iso (colored): colored boundary mismatch \
      ({rL.dom}→{rL.cod} vs {rR.dom}→{rR.cod})"
  match findColoredIso ctx.cs rL.hyp rR.hyp with
  | some w => closeWithColoredIso ctx rL rR lhs rhs w
  | none =>
    throwError "dpo_iso (colored): diagrams are not isomorphic modulo thick-wire SMC + Frobenius \
      (lhs: {rL.hyp.numV} verts, {rL.hyp.edges.length} edges; \
       rhs: {rR.hyp.numV} verts, {rR.hyp.edges.length} edges)"

/-- Run colored (symbolic-arity) `dpo_prove`. -/
def runColoredDpoProve (frob : FrobInfo) (lhs rhs : Expr) (rawRules : List RawRule)
    (dirs : List RuleDir) (maxHalfDepth : Nat := 5) : TacticM Unit := do
  let mut st : ColoredCollectState := {}
  st ← collectColored frob lhs st
  st ← collectColored frob rhs st
  for r in rawRules do
    st ← collectColored frob r.lhs st
    st ← collectColored frob r.rhs st
  let ctx ← mkColoredDPOCtx frob st
  let rL ← reifyColoredExpr ctx lhs
  let rR ← reifyColoredExpr ctx rhs
  if rL.dom != rR.dom || rL.cod != rR.cod then
    throwError "dpo_prove (colored): colored boundary mismatch \
      ({rL.dom}→{rL.cod} vs {rR.dom}→{rR.cod})"
  let (rulesListExpr, rulesHoldExpr, ruleHyps, _) ← buildReifiedColoredRules ctx rawRules
  match searchColoredDPOIChainDirected ctx.cs ruleHyps dirs rL.hyp rR.hyp maxHalfDepth with
  | none =>
    throwError "dpo_prove (colored): no colored DPOI chain found within half-depth {maxHalfDepth} \
      using {rawRules.length} rule(s)"
  | some (Sum.inl w) =>
    closeWithColoredIso ctx rL rR lhs rhs w
  | some (Sum.inr steps) =>
    let stepsExpr := quoteColoredStepList steps
    let hChk ← mkEqRefl (mkConst ``Bool.true)
    let prf ← mkAppOptM ``ColoredHypExpr.sound_dpoiChain_of_eq
      #[some ctx.csExpr, some ctx.frob.P, some ctx.frob.F, some ctx.WExpr, some ctx.interpExpr,
        some rL.mExpr, some rL.nExpr, some lhs, some rhs,
        some rulesListExpr, some rulesHoldExpr,
        some rL.domExpr, some rL.codExpr, some rR.domExpr, some rR.codExpr,
        some rL.ast, some rR.ast,
        some rL.hm, some rL.hn, some rR.hm, some rR.hn,
        some rL.pf, some rR.pf, some stepsExpr, some hChk]
    closeMainGoal `dpo_prove prf

/-- Run colored (symbolic-arity) `dpo_matches`. -/
def runColoredDpoMatches (frob : FrobInfo) (lhs rhs : Expr) (rawRules : List RawRule)
    (dirs : List RuleDir) : TacticM Unit := do
  let mut st : ColoredCollectState := {}
  st ← collectColored frob lhs st
  st ← collectColored frob rhs st
  for r in rawRules do
    st ← collectColored frob r.lhs st
    st ← collectColored frob r.rhs st
  let ctx ← mkColoredDPOCtx frob st
  let rL ← reifyColoredExpr ctx lhs
  let rR ← reifyColoredExpr ctx rhs
  let (_, _, ruleHyps, names) ← buildReifiedColoredRules ctx rawRules
  let mL := findAllColoredMatchesDirected ctx.cs ruleHyps dirs rL.hyp
  let mR := findAllColoredMatchesDirected ctx.cs ruleHyps dirs rR.hyp
  let fmtSide (lbl : String) (G : FlatColoredHyp) (ms : List FoundColoredMatch) : String :=
    if ms.isEmpty then
      s!"{lbl} (colored: {G.numV} verts, {G.edges.length} edges): no valid colored DPOI matches"
    else
      let lines := ms.map fun fm =>
        let rName := names[fm.ruleIdx]?.getD s!"rule#{fm.ruleIdx}"
        let dir := if fm.rev then "←" else "→"
        let cvx := if fm.isConvex then "convex" else "non-convex"
        let m := fm.step.m
        let loc :=
          if m.eMap.isEmpty then
            s!"(wire/spider at [{String.intercalate ", " (m.vMap.map (s!"v#{·}"))}])"
          else
            String.intercalate ", " (m.eMap.map fun j =>
              let e := G.edges.getD j default
              let l := if h : e.label < ctx.gens.size then ctx.gens[e.label].ppName
                       else s!"gen#{e.label}"
              s!"edge#{j}[{l}]")
        let nextH := fm.step.next
        s!"  • {rName} ({dir}, {cvx}): matches {loc} " ++
        s!"(result: {nextH.numV} verts, {nextH.edges.length} edges)"
      s!"{lbl} (colored: {G.numV} verts, {G.edges.length} edges): {ms.length} match(es):\n" ++
        String.intercalate "\n" lines
  logInfo (fmtSide "LHS" rL.hyp mL ++ "\n" ++ fmtSide "RHS" rR.hyp mR)

end CoherenceTheorems.DPOColoredTactic
