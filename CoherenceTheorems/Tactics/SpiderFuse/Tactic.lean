/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public import CoherenceTheorems.Tactics.SpiderFuse.FlatCospan

/-!
# `MetaM` Reifier and `spider_fuse` Tactic

Provides the `MetaM` reifier and verified reflective decision procedure `spider_fuse` for
spider-fusion, Frobenius, bone-preserving, and phase-spider equalities in any `PROP` equipped with
either a `PhaseFrobInPROP G P` or an unphased `SpecialCommFrobInPROP P`.

Supports both raw `P.Hom m n` expressions (`P.id`, `P.comp`, `P.tensor`, `P.braid`, `homCast`) and
Mathlib `CategoryTheory` / `MonoidalCategory` / `BraidedCategory` expressions on `P.Obj` (`𝟙`,
`≫`, `⊗ₘ`, `◁`, `▷`, `(β_ _ _).hom`/`.inv`, `(α_ _ _ _).hom`/`.inv`, `(λ_ _).hom`/`.inv`,
`(ρ_ _).hom`/`.inv`, `eqToHom`).
-/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems

namespace CoherenceTheorems.SpiderFuse

/-- Context describing the target PROP `P`, phase monoid `G`, and `PhaseFrobInPROP G P` instance
discovered from the goal. -/
structure FrobCtx where
  u : Level
  P : Expr
  G : Expr
  instAdd : Expr
  F : Expr

/-- Result of reifying a morphism expression into `SpiderExpr G m n`. -/
structure ReifyResult where
  m : Expr
  n : Expr
  ast : Expr
  pf : Expr

/-- Extract the underlying `ℕ` arity of an expression `x : P.Obj`, simplifying `⟨n⟩`, `𝟙_ _`,
and `X ⊗ Y` into clean `ℕ` arithmetic so `SpiderExpr.eval` reduces smoothly. -/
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
  throwError "spider_fuse: expected equality of `P.Hom m n` or `P.Obj` morphisms, got type `{ty}`"

/-- Scan an expression to discover a `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P` term. -/
partial def findFrobInExpr (u : Level) (P : Expr) (e : Expr) : MetaM (Option FrobCtx) := do
  let e := e.consumeMData
  let fnArgs := e.getAppFnArgs
  match fnArgs with
  | (``PhaseFrobInPROP.phase, #[G, instAdd, _, F, _])
  | (``PhaseFrobInPROP.spider, #[G, instAdd, _, F, _, _, _])
  | (``PhaseFrobInPROP.bone, #[G, instAdd, _, F, _]) =>
    return some { u, P, G, instAdd, F }
  | (``PhaseFrobInPROP.toSpecialCommFrobInPROP, #[G, instAdd, _, F]) =>
    return some { u, P, G, instAdd, F }
  | _ =>
    -- Check if `e` itself has type `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P`.
    let eTy ← try inferType e catch _ => pure (mkSort Level.zero)
    let eTy ← whnfR eTy
    match eTy.getAppFnArgs with
    | (``PhaseFrobInPROP, #[G, instAdd, _]) =>
      return some { u, P, G, instAdd, F := e }
    | (``SpecialCommFrobInPROP, #[_]) =>
      let unitTy := mkConst ``PUnit [Level.succ Level.zero]
      let unitInst ← synthInstance (mkApp (mkConst ``AddCommMonoid [Level.zero]) unitTy)
      let liftedF := mkApp2 (mkConst ``SpecialCommFrobInPROP.toPhaseFrobUnit [u]) P e
      return some { u, P, G := unitTy, instAdd := unitInst, F := liftedF }
    | _ =>
      -- Recurse into subexpressions.
      match e with
      | .app f a =>
        if let some ctx ← findFrobInExpr u P f then return some ctx
        findFrobInExpr u P a
      | _ => return none

/-- Search local context for a `PhaseFrobInPROP G P` or `SpecialCommFrobInPROP P` if not directly
found inside the goal terms. -/
def findFrobInLocalCtx (u : Level) (P : Expr) : MetaM (Option FrobCtx) := do
  let lctx ← getLCtx
  -- Prefer `PhaseFrobInPROP` over `SpecialCommFrobInPROP`.
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    match ty.getAppFnArgs with
    | (``PhaseFrobInPROP, #[G, instAdd, P']) =>
      if ← isDefEq P P' then
        return some { u, P, G, instAdd, F := ldecl.toExpr }
    | _ => pure ()
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    match ty.getAppFnArgs with
    | (``SpecialCommFrobInPROP, #[P']) =>
      if ← isDefEq P P' then
        let unitTy := mkConst ``PUnit [Level.succ Level.zero]
        let unitInst ← synthInstance (mkApp (mkConst ``AddCommMonoid [Level.zero]) unitTy)
        let liftedF := mkApp2 (mkConst ``SpecialCommFrobInPROP.toPhaseFrobUnit [u]) P ldecl.toExpr
        return some { u, P, G := unitTy, instAdd := unitInst, F := liftedF }
    | _ => pure ()
  return none

/-- Reify a morphism expression `e` (in raw `P.Hom m n` or `P.Obj` categorical syntax) into
`SpiderExpr ctx.G m n` with an equality proof `e = ast.denote ctx.F`. -/
partial def reifySpider (ctx : FrobCtx) (e : Expr) (depth : Nat := 128) : MetaM ReifyResult := do
  if depth == 0 then
    throwError "spider_fuse: reification depth exceeded on `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifySpider ctx (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifySpider ctx e.headBeta (depth - 1)
  -- Handle `Iso.hom` / `Iso.inv` projections on braiding, associator, and unitors first.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp3 (mkConst ``SpiderExpr.braid) ctx.G m n
      let pf ← mkEqRefl e
      let mn ← mkAppM ``HAdd.hAdd #[m, n]
      let nm ← mkAppM ``HAdd.hAdd #[n, m]
      return { m := mn, n := nm, ast, pf }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X
      let my ← objValExpr Y
      let mz ← objValExpr Z
      let mxy ← mkAppM ``HAdd.hAdd #[mx, my]
      let myz ← mkAppM ``HAdd.hAdd #[my, mz]
      let mL ← mkAppM ``HAdd.hAdd #[mxy, mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, myz]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let hSymm ← mkAppM ``Eq.symm #[hAssoc]
      let hRefl ← mkEqRefl mR
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mR mL mR mR hSymm hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mR)
      let pf ← mkAppOptM ``SpiderExpr.associator_hom_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X, some Y, some Z]
      return { m := mL, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mx mL mx mx hSymm hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mx)
      let pf ← mkAppOptM ``SpiderExpr.leftUnitor_hom_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X]
      return { m := mL, n := mx, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mx mL mx mx hSymm hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mx)
      let pf ← mkAppOptM ``SpiderExpr.rightUnitor_hom_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X]
      return { m := mL, n := mx, ast, pf }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp3 (mkConst ``SpiderExpr.braid) ctx.G n m
      let pf ← mkEqRefl e
      let nm ← mkAppM ``HAdd.hAdd #[n, m]
      let mn ← mkAppM ``HAdd.hAdd #[m, n]
      return { m := nm, n := mn, ast, pf }
    | (``MonoidalCategoryStruct.associator, #[_, _, _, X, Y, Z]) =>
      let mx ← objValExpr X
      let my ← objValExpr Y
      let mz ← objValExpr Z
      let mxy ← mkAppM ``HAdd.hAdd #[mx, my]
      let myz ← mkAppM ``HAdd.hAdd #[my, mz]
      let mL ← mkAppM ``HAdd.hAdd #[mxy, mz]
      let mR ← mkAppM ``HAdd.hAdd #[mx, myz]
      let hAssoc ← mkAppM ``Nat.add_assoc #[mx, my, mz]
      let hRefl ← mkEqRefl mL
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mL mR mL mL hAssoc hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mL)
      let pf ← mkAppOptM ``SpiderExpr.associator_inv_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X, some Y, some Z]
      return { m := mR, n := mL, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mR mx mR mR hZero hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mR)
      let pf ← mkAppOptM ``SpiderExpr.leftUnitor_inv_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X]
      return { m := mx, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G mR mx mR mR hZero hRefl
        (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mR)
      let pf ← mkAppOptM ``SpiderExpr.rightUnitor_inv_eq_denote
        #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X]
      return { m := mx, n := mR, ast, pf }
    | _ => pure ()
  | _ => pure ()
  -- Handle core PROP, CategoryTheory / MonoidalCategory, and Frobenius primitives.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, n]) =>
    let ast := mkApp2 (mkConst ``SpiderExpr.id) ctx.G n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp2 (mkConst ``SpiderExpr.id) ctx.G n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``PROP.comp, #[_, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let ast := mkApp6 (mkConst ``SpiderExpr.comp) ctx.G rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.comp_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let ast := mkApp6 (mkConst ``SpiderExpr.comp) ctx.G rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.comp_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``PROP.tensor, #[_, _, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp7 (mkConst ``SpiderExpr.tensor) ctx.G rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.tensor_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.m,
        some rg.n, some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let rg ← reifySpider ctx g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp7 (mkConst ``SpiderExpr.tensor) ctx.G rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``SpiderExpr.tensor_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some rf.n, some rg.m,
        some rg.n, some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X
    let rf ← reifySpider ctx f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[mx, rf.m]
    let n ← mkAppM ``HAdd.hAdd #[mx, rf.n]
    let ast := mkApp7 (mkConst ``SpiderExpr.tensor) ctx.G mx mx rf.m rf.n
      (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mx) rf.ast
    let pf ← mkAppOptM ``SpiderExpr.whiskerLeft_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X, some Y, some Z, some f,
        some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mz ← objValExpr Z
    let rf ← reifySpider ctx f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, mz]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, mz]
    let ast := mkApp7 (mkConst ``SpiderExpr.tensor) ctx.G rf.m rf.n mz mz
      rf.ast (mkApp2 (mkConst ``SpiderExpr.id) ctx.G mz)
    let pf ← mkAppOptM ``SpiderExpr.whiskerRight_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X, some Y, some f, some Z,
        some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``PROP.braid, #[_, m, n]) =>
    let ast := mkApp3 (mkConst ``SpiderExpr.braid) ctx.G m n
    let pf ← mkEqRefl e
    let mn ← mkAppM ``HAdd.hAdd #[m, n]
    let nm ← mkAppM ``HAdd.hAdd #[n, m]
    return { m := mn, n := nm, ast, pf }
  | (``homCast, #[_, _, m₂, _, n₂, hm, hn, f]) =>
    let rf ← reifySpider ctx f (depth - 1)
    let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G rf.m m₂ rf.n n₂ hm hn rf.ast
    let pf ← mkAppOptM ``SpiderExpr.cast_congr
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some rf.m, some m₂, some rf.n,
        some n₂, some hm, some hn, some f, some rf.ast, some rf.pf]
    return { m := m₂, n := n₂, ast, pf }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, h]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let hVal ← mkAppM ``congrArg #[mkApp (mkConst ``PROP.Obj.val [ctx.u]) ctx.P, h]
    let hSymm ← mkAppM ``Eq.symm #[hVal]
    let hRefl ← mkEqRefl my
    let ast := mkApp8 (mkConst ``SpiderExpr.cast) ctx.G my mx my my hSymm hRefl
      (mkApp2 (mkConst ``SpiderExpr.id) ctx.G my)
    let pf ← mkAppOptM ``SpiderExpr.eqToHom_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some X, some Y, some h]
    return { m := mx, n := my, ast, pf }
  | (``CommMonInPROP.μ, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.merge) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 2, n := mkNatLit 1, ast, pf }
  | (``CommMonInPROP.η, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.unit) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 0, n := mkNatLit 1, ast, pf }
  | (``CommComonInPROP.δ, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.split) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 2, ast, pf }
  | (``CommComonInPROP.ε, #[_, _]) =>
    let ast := mkApp (mkConst ``SpiderExpr.counit) ctx.G
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 0, ast, pf }
  | (``PhaseFrobInPROP.phase, #[_, _, _, _, g]) =>
    let ast := mkApp2 (mkConst ``SpiderExpr.phase) ctx.G g
    let pf ← mkEqRefl e
    return { m := mkNatLit 1, n := mkNatLit 1, ast, pf }
  | (``PhaseFrobInPROP.spider, #[_, _, _, _, g, m, n]) =>
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G g m n
    let pf ← mkEqRefl e
    return { m, n, ast, pf }
  | (``PhaseFrobInPROP.bone, #[_, _, _, _, g]) =>
    let z := mkNatLit 0
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G g z z
    let pf ← mkEqRefl e
    return { m := z, n := z, ast, pf }
  | (``SpecialCommFrobInPROP.spider, #[_, _, m, n]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG m n
    let pf ← mkAppOptM ``SpiderExpr.unphased_spider_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some m, some n]
    return { m, n, ast, pf }
  | (``SpecialCommFrobInPROP.bone, #[_, _]) =>
    let z := mkNatLit 0
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG z z
    let pf ← mkAppOptM ``SpiderExpr.unphased_bone_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F]
    return { m := z, n := z, ast, pf }
  | (``CommMonInPROP.mergeN, #[_, _, m]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG m (mkNatLit 1)
    let pf ← mkAppOptM ``SpiderExpr.mergeN_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some m]
    return { m, n := mkNatLit 1, ast, pf }
  | (``SpecialCommFrobInPROP.splitN, #[_, _, n]) =>
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let ast := mkApp4 (mkConst ``SpiderExpr.spider) ctx.G zeroG (mkNatLit 1) n
    let pf ← mkAppOptM ``SpiderExpr.splitN_eq_denote
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F, some n]
    return { m := mkNatLit 1, n, ast, pf }
  | _ =>
    if let some e' ← unfoldDefinition? e then
      reifySpider ctx e' (depth - 1)
    else
      throwError "spider_fuse: cannot reify `{e}` as a spider/Frobenius PROP morphism"

/-- Evaluate a closed `ℕ` expression to a `Nat` value by weak head reduction. -/
partial def exprToNat? (e : Expr) : MetaM (Option ℕ) := do
  let e' ← whnf e
  match e' with
  | .lit (.natVal k) => return some k
  | .const ``Nat.zero _ => return some 0
  | .app (.const ``Nat.succ _) a =>
    match ← exprToNat? a with
    | some k => return some (k + 1)
    | none => return none
  | _ => return none

/-- Reduce a concrete vertex phase lookup into an explicit sum of `G` expressions (`+` and `0`)
without unfolding abstract `AddCommMonoid G` operations or duplicating `if` branches. -/
partial def reducePhaseSum (G : Expr) (e : Expr) : MetaM Expr := do
  if e.isAppOfArity ``HAdd.hAdd 6 then
    let args := e.getAppArgs
    let a' ← reducePhaseSum G args[4]!
    let b' ← reducePhaseSum G args[5]!
    return mkAppN e.getAppFn ((args.set! 4 a').set! 5 b')
  if e.isAppOfArity ``OfNat.ofNat 3 || e.isFVar then
    return e
  if e.isAppOfArity ``Zero.zero 2 then
    return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
  let e' ← whnf e
  match e' with
  | .app (.app (.proj ``Add 0 _) a) b =>
    let a' ← reducePhaseSum G a
    let b' ← reducePhaseSum G b
    return ← mkAppM ``HAdd.hAdd #[a', b']
  | .proj ``Zero 0 _ =>
    return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
  | _ =>
    if e'.isAppOfArity ``Add.add 4 then
      let args := e'.getAppArgs
      let a' ← reducePhaseSum G args[2]!
      let b' ← reducePhaseSum G args[3]!
      return ← mkAppM ``HAdd.hAdd #[a', b']
    if e'.isAppOfArity ``HAdd.hAdd 6 then
      let args := e'.getAppArgs
      let a' ← reducePhaseSum G args[4]!
      let b' ← reducePhaseSum G args[5]!
      return mkAppN e'.getAppFn ((args.set! 4 a').set! 5 b')
    if e'.isAppOfArity ``Zero.zero 2 then
      return ← mkAppOptM ``OfNat.ofNat #[some G, some (mkNatLit 0), none]
    return e'

/-- Core `TacticM` implementation of `spider_fuse`. -/
def spiderFuseTac : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (ty, lhs, rhs) := target.eq?
      | throwError "spider_fuse: goal must be an equality of PROP morphisms, got `{target}`"
    let (u, P, m, n) ← extractPROPAndEndpoints ty
    let ctx? ← match ← findFrobInExpr u P lhs with
      | some ctx => pure (some ctx)
      | none =>
        match ← findFrobInExpr u P rhs with
        | some ctx => pure (some ctx)
        | none => findFrobInLocalCtx u P
    let some ctx := ctx?
      | throwError "spider_fuse: could not find a `PhaseFrobInPROP` or \
          `SpecialCommFrobInPROP` for `{P}`"
    let r₁ ← reifySpider ctx lhs
    let r₂ ← reifySpider ctx rhs
    let e₁ := r₁.ast
    let e₂ := r₂.ast
    let trueExpr := mkConst ``Bool.true
    -- Try concrete `[DecidableEq G]` kernel `rfl` path first (zero `native_decide`).
    let decInst? ← synthInstance? (mkApp (mkConst ``DecidableEq [Level.succ Level.zero]) ctx.G)
    let eval₁ ← mkAppOptM ``SpiderExpr.eval
      #[some ctx.G, some ctx.instAdd, some m, some n, some e₁]
    let eval₂ ← mkAppOptM ``SpiderExpr.eval
      #[some ctx.G, some ctx.instAdd, some m, some n, some e₂]
    if let some decInst := decInst? then
      let checkExpr ← mkAppOptM ``FlatCospan.checkEq
        #[some ctx.G, some ctx.instAdd, some decInst, some eval₁, some eval₂]
      if ← isDefEq checkExpr trueExpr then
        let reflTrue ← mkEqRefl trueExpr
        let proof ← mkAppOptM ``SpiderExpr.sound_of_eq
          #[some ctx.G, some ctx.instAdd, some decInst, some ctx.P, some ctx.F,
            some m, some n, some lhs, some rhs, some e₁, some e₂,
            some r₁.pf, some r₂.pf, some reflTrue]
        goal.assign proof
        return
    -- Symbolic path: check topology by kernel `rfl`, then discharge vertex phase sums.
    let topoExpr ← mkAppOptM ``FlatCospan.checkTopoEq #[some ctx.G, some eval₁, some eval₂]
    if !(← isDefEq topoExpr trueExpr) then
      throwError "spider_fuse: diagrams are not topologically equivalent \
        (check connectivity and bones)"
    let reflTrue ← mkEqRefl trueExpr
    let apex₁ ← mkAppM ``FlatCospan.apex #[eval₁]
    let wit ← mkAppM ``FlatCospan.findTopoWitness #[eval₁, eval₂]
    let fwd ← mkAppM ``Prod.fst #[wit]
    let lbl₁ ← mkAppM ``FlatCospan.label #[eval₁]
    let lbl₂ ← mkAppM ``FlatCospan.label #[eval₂]
    let zeroG ← mkAppOptM ``OfNat.ofNat #[some ctx.G, some (mkNatLit 0), none]
    let mkPhaseEq (x : Expr) : MetaM Expr := do
      let xVal ← mkAppM ``Fin.val #[x]
      let idx ← mkAppM ``List.getD #[fwd, xVal, mkNatLit 0]
      let lhsPh ← mkAppM ``List.getD #[lbl₂, idx, zeroG]
      let rhsPh ← mkAppM ``List.getD #[lbl₁, xVal, zeroG]
      mkEq lhsPh rhsPh
    let finApex₁ := mkApp (mkConst ``Fin) apex₁
    let phaseGoalTy ← withLocalDeclD `x finApex₁ fun x => do
      mkForallFVars #[x] (← mkPhaseEq x)
    let phaseMVar ← mkFreshExprMVar phaseGoalTy
    let proof ← mkAppOptM ``SpiderExpr.sound_symbolic_of_eq
      #[some ctx.G, some ctx.instAdd, some ctx.P, some ctx.F,
        some m, some n, some lhs, some rhs, some e₁, some e₂,
        some r₁.pf, some r₂.pf, some reflTrue, some phaseMVar]
    goal.assign proof
    let some nApex ← exprToNat? apex₁
      | throwError "spider_fuse: could not reduce apex count `{apex₁}` to a numeral"
    let finApexLit := mkApp (mkConst ``Fin) (mkNatLit nApex)
    let phaseGoalLit ← withLocalDeclD `x finApexLit fun x => do
      mkForallFVars #[x] (← mkPhaseEq x)
    let phaseMVarId ← phaseMVar.mvarId!.change phaseGoalLit
    let mut cur := phaseMVarId
    let mut leafGoals : List MVarId := []
    for _ in [:nApex] do
      setGoals [cur]
      evalTactic (← `(tactic| apply Fin.cases))
      let gs ← getUnsolvedGoals
      match gs with
      | [g0, gRest] =>
        leafGoals := leafGoals ++ [g0]
        cur := gRest
      | _ => throwError "spider_fuse: unexpected subgoals from `Fin.cases`"
    setGoals [cur]
    evalTactic (← `(tactic| (intro x; exact x.elim0)))
    for sg in leafGoals do
      let sg' ← sg.withContext do
        let ty ← instantiateMVars (← sg.getType)
        let some (_, lhsPh, rhsPh) := ty.eq?
          | throwError "spider_fuse: internal error: expected phase equality, got `{ty}`"
        let lhsNorm ← reducePhaseSum ctx.G lhsPh
        let rhsNorm ← reducePhaseSum ctx.G rhsPh
        sg.change (← mkEq lhsNorm rhsNorm)
      setGoals [sg']
      evalTactic (← `(tactic| simp only [add_zero, zero_add, add_assoc, add_comm, add_left_comm]))
      let rem ← getUnsolvedGoals
      if !rem.isEmpty then
        throwError "spider_fuse: could not close phase equation `{← rem.head!.getType}`"

/-- Reflective decision procedure for special commutative Frobenius and phase-spider equalities
in any `PROP`.

Closes goals built from raw PROP operations (`P.id`, `P.comp`, `P.tensor`, `P.braid`, `homCast`),
Mathlib `P.Obj` categorical operations (`𝟙`, `≫`, `⊗ₘ`, `◁`, `▷`, `(β_ _ _).hom`/`.inv`,
`(α_ _ _ _).hom`/`.inv`, `(λ_ _).hom`/`.inv`, `(ρ_ _).hom`/`.inv`, `eqToHom`), and Frobenius
generators (`F.μ`, `F.η`, `F.δ`, `F.ε`, `F.phase`, `F.spider`, `F.bone`, `mergeN`, `splitN`).
Concrete phase monoids with `DecidableEq G` (including unphased Frobenius algebras via `G = PUnit`)
are verified completely in the kernel via `rfl` (never `native_decide`); symbolic
`AddCommMonoid G` phase equations are verified topologically in the kernel via `rfl` and
algebraically via commutative-monoid normalization. -/
elab "spider_fuse" : tactic => spiderFuseTac

end CoherenceTheorems.SpiderFuse

end

/-! ### Self-Contained Verification Examples -/

section Examples

universe u

open CategoryTheory MonoidalCategory BraidedCategory CoherenceTheorems

/-- Example 1: Unphased Frobenius law + commutativity proved automatically by `spider_fuse`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2) =
      P.comp F.μ F.δ := by
  spider_fuse

/-- Example 2: Unphased 2-wire spider fusion `(3, 2) ≫ (2, 3) = (3, 3)`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (F.spider 3 2) (F.spider 2 3) = F.spider 3 3 := by
  spider_fuse

/-- Example 3: Unphased loop elimination (specialness + associativity). -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.comp F.δ (P.tensor F.δ (P.id 1)) : P.Hom 1 3)
      (P.comp (P.tensor (P.id 1) F.μ) F.μ : P.Hom 3 1) = P.id 1 := by
  spider_fuse

/-- Example 4: Concrete phased spider fusion in `ℕ`
(`spider 2 2 2 ≫ spider 5 2 1 = spider 7 2 1`). -/
example {P : PROP.{u}} (F : PhaseFrobInPROP ℕ P) :
    P.comp (F.spider 2 2 2) (F.spider 5 2 1) = F.spider 7 2 1 := by
  spider_fuse

/-- Example 5: Concrete phased spider fusion with disconnected bone preservation in `ℕ`. -/
example {P : PROP.{u}} (F : PhaseFrobInPROP ℕ P) :
    P.tensor (P.comp (F.spider 1 1 2) (F.spider 3 2 1)) (F.bone 4) =
      P.tensor (F.phase 4) (P.comp F.η (P.comp (F.phase 4) F.ε)) := by
  spider_fuse

/-- Example 6: Symbolic `AddCommMonoid G` phase-spider fusion with braiding and phase sliding. -/
example {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) (a b c : G) :
    P.comp (P.tensor (F.phase a) (F.phase b))
      (P.comp F.μ (P.comp (F.phase c) F.δ)) =
    F.spider (c + (a + b)) 2 2 := by
  spider_fuse

/-- Example 7: Unphased Frobenius law in `P.Obj` notation using `◁`, `▷`, `≫`, and
`(α_ _ _ _).inv`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    ((⟨1⟩ : P.Obj) ◁ (F.δ : (⟨1⟩ : P.Obj) ⟶ (⟨1⟩ ⊗ ⟨1⟩))) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv ≫
      ((F.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ▷ (⟨1⟩ : P.Obj)) =
    (F.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ≫ (F.δ : (⟨1⟩ : P.Obj) ⟶ (⟨1⟩ ⊗ ⟨1⟩)) := by
  spider_fuse

/-- Example 8: Symbolic phased spider fusion in `P.Obj` notation using `⊗ₘ`, `(β_ _ _).hom`,
and `≫`. -/
example {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) (a b c : G) :
    (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫
      ((F.phase a : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ⊗ₘ (F.phase b : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩)) ≫
      (F.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ≫ (F.phase c : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) =
    (F.spider (a + b + c) 2 1 : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) := by
  spider_fuse

/-- Example 9: Unphased unit/counit absorption in `P.Obj` notation using `𝟙`, `(λ_ _).inv`,
`(ρ_ _).hom`, and `eqToHom`. -/
example {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    (λ_ (⟨1⟩ : P.Obj)).inv ≫
      ((F.η : (𝟙_ P.Obj) ⟶ ⟨1⟩) ⊗ₘ 𝟙 (⟨1⟩ : P.Obj)) ≫
      (F.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ≫
      eqToHom (rfl : (⟨1⟩ : P.Obj) = ⟨1⟩) =
    (ρ_ (⟨1⟩ : P.Obj)).inv ≫
      (𝟙 (⟨1⟩ : P.Obj) ⊗ₘ (F.η : (𝟙_ P.Obj) ⟶ ⟨1⟩)) ≫
      (F.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) := by
  spider_fuse

end Examples
