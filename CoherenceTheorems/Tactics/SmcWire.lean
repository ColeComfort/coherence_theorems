/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public import CoherenceTheorems.CategoryTheory.PROP.Perm

/-!
# Reflective `smc_wire` Tactic for Symmetric Monoidal PROPs

Provides a verified reflective decision procedure `smc_wire` for pure wiring equalities in any
`PROP` (and `DaggerPROP`), working seamlessly on both raw `P.Hom m n` expressions and Mathlib
`CategoryTheory` / `MonoidalCategory` / `BraidedCategory` / `DaggerCategory` expressions on `P.Obj`.

## Architecture
1. `WireExpr m n`: inductive syntax tree for pure PROP wiring (`id`, `comp`, `tensor`, `braid`,
   `cast`), plus structural inversion `WireExpr.inv` for `†` / `(β_ _ _).inv`.
2. `WireExpr.denote P`: interpretation into any `P : PROP`. By `PermPROP.elim`, every
   `e.denote P` factors through `(PermPROP.elim P).map e.evalPerm`.
3. `WireExpr.evalNat`: pure `ℕ → ℕ` evaluator with zero dependent proof terms, proved equal to
   `(e.evalPerm x).val` on `x : Fin m`.
4. `WireExpr.sound`: checks `eqOnPrefix e₁.evalNat e₂.evalNat m = true` purely by kernel `rfl`
   (zero `native_decide`, zero extra axioms).
5. `WireExpr.sound_forall`: fallback for symbolic wire widths (`m n k : ℕ`), discharging
   `∀ x < m, e₁.evalNat x = e₂.evalNat x` via `split_ifs <;> omega`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

universe u

/-! ### Reflective Wiring AST and Soundness Theorems -/

/-- Reified syntax tree for pure wiring morphisms in a symmetric monoidal PROP. -/
inductive WireExpr : ℕ → ℕ → Type
  | id (n : ℕ) : WireExpr n n
  | comp {m n k : ℕ} (f : WireExpr m n) (g : WireExpr n k) : WireExpr m k
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : WireExpr m₁ n₁) (g : WireExpr m₂ n₂) :
      WireExpr (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : WireExpr (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : WireExpr m₁ n₁) :
      WireExpr m₂ n₂

namespace WireExpr

/-- Structural inverse of a wiring expression (used for `†` in `DaggerPROP`s). -/
def inv : {m n : ℕ} → WireExpr m n → WireExpr n m
  | _, _, .id n => .id n
  | _, _, .comp f g => .comp g.inv f.inv
  | _, _, .tensor f g => .tensor f.inv g.inv
  | _, _, .braid m n => .braid n m
  | _, _, .cast hm hn f => .cast hn hm f.inv

/-- Interpretation of a `WireExpr` into an arbitrary PROP `P`. -/
def denote (P : PROP.{u}) : {m n : ℕ} → WireExpr m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote P) (g.denote P)
  | _, _, .tensor f g => P.tensor (f.denote P) (g.denote P)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote P)

/-- Semantic permutation denoted by a `WireExpr` (its interpretation in `PermPROP`). -/
abbrev evalPerm {m n : ℕ} (e : WireExpr m n) : Fin m ≃ Fin n :=
  e.denote PermPROP

/-- Pure `ℕ → ℕ` evaluator with zero dependent types or proof terms, for fast kernel reduction. -/
def evalNat : {m n : ℕ} → WireExpr m n → ℕ → ℕ
  | _, _, .id _ => fun x => x
  | _, _, .comp f g => fun x => g.evalNat (f.evalNat x)
  | _, _, .tensor (m₁ := m₁) (n₁ := n₁) f g => fun x =>
      if x < m₁ then f.evalNat x else n₁ + g.evalNat (x - m₁)
  | _, _, .braid m n => fun x =>
      if x < m then n + x else x - m
  | _, _, .cast _ _ f => fun x => f.evalNat x

/-- Computable Boolean check that `f` and `g` agree on `{0, 1, ..., m - 1}`. -/
def eqOnPrefix (f g : ℕ → ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (f k == g k) && eqOnPrefix f g k

theorem eqOnPrefix_sound {f g : ℕ → ℕ} :
    ∀ {m : ℕ}, eqOnPrefix f g m = true → ∀ x : ℕ, x < m → f x = g x
  | 0, _, _, hx => (Nat.not_lt_zero _ hx).elim
  | k + 1, h, x, hx => by
    simp only [eqOnPrefix, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hlt | rfl
    · exact eqOnPrefix_sound h.2 x hlt
    · exact h.1

/-- `evalNat` computes the exact `Fin.val` of `evalPerm`. -/
theorem evalNat_eq_evalPerm_val :
    ∀ {m n : ℕ} (e : WireExpr m n) (x : Fin m), e.evalNat x.val = (e.evalPerm x).val
  | _, _, .id _, _ => rfl
  | _, _, .comp f g, x => by
    change g.evalNat (f.evalNat x.val) = (g.evalPerm (f.evalPerm x)).val
    rw [evalNat_eq_evalPerm_val f x, evalNat_eq_evalPerm_val g (f.evalPerm x)]
  | _, _, .tensor f g, x => by
    change (if x.val < _ then f.evalNat x.val else _ + g.evalNat (x.val - _)) =
      (finEquivTensor f.evalPerm g.evalPerm x).val
    rw [finEquivTensor_apply_val]
    split_ifs with h
    · exact evalNat_eq_evalPerm_val f ⟨x.val, h⟩
    · congr 1
      exact evalNat_eq_evalPerm_val g ⟨x.val - _, by omega⟩
  | _, _, .braid m n, x => by
    change (if x.val < m then n + x.val else x.val - m) = (finEquivBraid m n x).val
    rw [finEquivBraid_apply_val]
  | _, _, .cast hm hn f, x => by
    change f.evalNat x.val = (homCast (Hom := fun a b => Fin a ≃ Fin b) hm hn f.evalPerm x).val
    rw [homCast_finEquiv, Fin.val_cast]
    exact evalNat_eq_evalPerm_val f (Fin.cast hm.symm x)

/-- Every `WireExpr.denote P` factors through the canonical functor `PermPROP.elim P`. -/
theorem denote_eq_elim (P : PROP.{u}) :
    ∀ {m n : ℕ} (e : WireExpr m n), e.denote P = (PermPROP.elim P).map e.evalPerm
  | _, _, .id n => ((PermPROP.elim P).map_id n).symm
  | _, _, .comp f g => by
    change P.comp (f.denote P) (g.denote P) =
      (PermPROP.elim P).map (PermPROP.comp f.evalPerm g.evalPerm)
    rw [(PermPROP.elim P).map_comp, denote_eq_elim P f, denote_eq_elim P g]
  | _, _, .tensor f g => by
    change P.tensor (f.denote P) (g.denote P) =
      (PermPROP.elim P).map (PermPROP.tensor f.evalPerm g.evalPerm)
    rw [(PermPROP.elim P).map_tensor, denote_eq_elim P f, denote_eq_elim P g]
  | _, _, .braid m n => ((PermPROP.elim P).map_braid m n).symm
  | _, _, .cast hm hn f => by
    change homCast hm hn (f.denote P) =
      (PermPROP.elim P).map (homCast (Hom := PermPROP.Hom) hm hn f.evalPerm)
    rw [(PermPROP.elim P).map_homCast, denote_eq_elim P f]

/-- In any `DaggerPROP`, `†` on a pure wiring expression equals the denotation of `e.inv`. -/
theorem dagger_denote (D : DaggerPROP.{u}) :
    ∀ {m n : ℕ} (e : WireExpr m n),
      D.dagger (e.denote D.toPROP) = e.inv.denote D.toPROP
  | _, _, .id n => D.dagger_id n
  | _, _, .comp f g => by
    change D.dagger (D.comp (f.denote D.toPROP) (g.denote D.toPROP)) =
      D.comp (g.inv.denote D.toPROP) (f.inv.denote D.toPROP)
    rw [D.dagger_comp, dagger_denote D f, dagger_denote D g]
  | _, _, .tensor f g => by
    change D.dagger (D.tensor (f.denote D.toPROP) (g.denote D.toPROP)) =
      D.tensor (f.inv.denote D.toPROP) (g.inv.denote D.toPROP)
    rw [D.dagger_tensor, dagger_denote D f, dagger_denote D g]
  | _, _, .braid m n => D.dagger_braid m n
  | _, _, .cast hm hn f => by
    subst hm; subst hn
    exact dagger_denote D f

/-- **Symbolic soundness**: two wiring expressions with pointwise-equal `evalNat` on `< m`
denote the same morphism in every PROP `P`. -/
theorem sound_forall (P : PROP.{u}) {m n : ℕ} (e₁ e₂ : WireExpr m n)
    (h : ∀ x : ℕ, x < m → e₁.evalNat x = e₂.evalNat x) :
    e₁.denote P = e₂.denote P := by
  rw [denote_eq_elim P e₁, denote_eq_elim P e₂]
  congr 1
  apply Equiv.ext; intro x
  apply Fin.ext
  rw [← evalNat_eq_evalPerm_val e₁ x, ← evalNat_eq_evalPerm_val e₂ x]
  exact h x.val x.isLt

/-- **Computable reflective soundness**: if `eqOnPrefix e₁.evalNat e₂.evalNat m = true` (proved
by pure kernel `rfl`), then `e₁.denote P = e₂.denote P` in every PROP `P`. -/
theorem sound (P : PROP.{u}) {m n : ℕ} (e₁ e₂ : WireExpr m n)
    (h : eqOnPrefix e₁.evalNat e₂.evalNat m = true) :
    e₁.denote P = e₂.denote P :=
  sound_forall P e₁ e₂ (eqOnPrefix_sound h)

/-! ### Reification Proof Combinators -/

theorem sound_of_eq (P : PROP.{u}) {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : WireExpr m n) (h₁ : lhs = e₁.denote P) (h₂ : rhs = e₂.denote P)
    (heq : eqOnPrefix e₁.evalNat e₂.evalNat m = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound P e₁ e₂ heq

theorem sound_forall_of_eq (P : PROP.{u}) {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : WireExpr m n) (h₁ : lhs = e₁.denote P) (h₂ : rhs = e₂.denote P)
    (heq : ∀ x : ℕ, x < m → e₁.evalNat x = e₂.evalNat x) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound_forall P e₁ e₂ heq

theorem comp_congr (P : PROP.{u}) {m n k : ℕ} {f : P.Hom m n} {g : P.Hom n k}
    {ef : WireExpr m n} {eg : WireExpr n k}
    (hf : f = ef.denote P) (hg : g = eg.denote P) :
    P.comp f g = (WireExpr.comp ef eg).denote P := by
  rw [hf, hg]; rfl

theorem tensor_congr (P : PROP.{u}) {m₁ n₁ m₂ n₂ : ℕ} {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : WireExpr m₁ n₁} {eg : WireExpr m₂ n₂}
    (hf : f = ef.denote P) (hg : g = eg.denote P) :
    P.tensor f g = (WireExpr.tensor ef eg).denote P := by
  rw [hf, hg]; rfl

theorem cast_congr (P : PROP.{u}) {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : WireExpr m₁ n₁} (hf : f = ef.denote P) :
    homCast hm hn f = (WireExpr.cast hm hn ef).denote P := by
  rw [hf]; rfl

theorem dagger_congr (D : DaggerPROP.{u}) {m n : ℕ} {f : D.Hom m n} {ef : WireExpr m n}
    (hf : f = ef.denote D.toPROP) :
    D.dagger f = ef.inv.denote D.toPROP := by
  rw [hf, dagger_denote]

theorem eqToHom_eq_denote {P : PROP.{u}} {X Y : P.Obj} (h : X = Y) :
    (eqToHom h : P.Hom X.val Y.val) =
      (WireExpr.cast (congrArg PROP.Obj.val h).symm rfl (WireExpr.id Y.val)).denote P := by
  subst h; rfl

theorem associator_hom_eq_denote {P : PROP.{u}} (X Y Z : P.Obj) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      (WireExpr.cast (Nat.add_assoc X.val Y.val Z.val).symm rfl
        (WireExpr.id (X.val + (Y.val + Z.val)))).denote P := by
  rw [PROP.associator_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val))

theorem associator_inv_eq_denote {P : PROP.{u}} (X Y Z : P.Obj) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      (WireExpr.cast (Nat.add_assoc X.val Y.val Z.val) rfl
        (WireExpr.id (X.val + Y.val + Z.val))).denote P := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm

theorem leftUnitor_hom_eq_denote {P : PROP.{u}} (X : P.Obj) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      (WireExpr.cast (Nat.zero_add X.val).symm rfl (WireExpr.id X.val)).denote P := by
  rw [PROP.leftUnitor_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.zero_add X.val))

theorem leftUnitor_inv_eq_denote {P : PROP.{u}} (X : P.Obj) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      (WireExpr.cast (Nat.zero_add X.val) rfl (WireExpr.id (0 + X.val))).denote P := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.zero_add X.val)).symm

theorem rightUnitor_hom_eq_denote {P : PROP.{u}} (X : P.Obj) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      (WireExpr.cast (Nat.add_zero X.val).symm rfl (WireExpr.id X.val)).denote P := by
  rw [PROP.rightUnitor_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_zero X.val))

theorem rightUnitor_inv_eq_denote {P : PROP.{u}} (X : P.Obj) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      (WireExpr.cast (Nat.add_zero X.val) rfl (WireExpr.id (X.val + 0))).denote P := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_zero X.val)).symm

theorem whiskerLeft_congr {P : PROP.{u}} (X : P.Obj) {Y Z : P.Obj}
    {f : Y ⟶ Z} {ef : WireExpr Y.val Z.val}
    (hf : (f : P.Hom Y.val Z.val) = ef.denote P) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) =
      (WireExpr.tensor (WireExpr.id X.val) ef).denote P := by
  change P.tensor (P.id X.val) f = P.tensor (P.id X.val) (ef.denote P)
  rw [hf]

theorem whiskerRight_congr {P : PROP.{u}} {X Y : P.Obj}
    {f : X ⟶ Y} (Z : P.Obj) {ef : WireExpr X.val Y.val}
    (hf : (f : P.Hom X.val Y.val) = ef.denote P) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) =
      (WireExpr.tensor ef (WireExpr.id Z.val)).denote P := by
  change P.tensor f (P.id Z.val) = P.tensor (ef.denote P) (P.id Z.val)
  rw [hf]

end WireExpr

end CoherenceTheorems

end

/-! ### `MetaM` Reifier and `smc_wire` Tactic -/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems

namespace CoherenceTheorems.SmcWire

/-- Extract the underlying `ℕ` arity of an expression `x : P.Obj`, simplifying `⟨n⟩`, `𝟙_ _`,
and `X ⊗ Y` into clean `ℕ` arithmetic so `WireExpr.evalNat` reduces smoothly. -/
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
  match pTy with
  | .const ``PROP [lvl] => return lvl
  | _ => return Level.zero

/-- Extract `(u, P, m, n)` from a morphism type `P.Hom m n` or `(X ⟶ Y)` with `X Y : P.Obj`. -/
def extractPROPAndEndpoints (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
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
  throwError "smc_wire: target morphism type `{ty}` is not in a PROP"

/-- Result of reifying a PROP morphism `e : P.Hom m n`: endpoints `m, n`, `ast : WireExpr m n`,
and proof `pf : e = ast.denote P`. -/
structure ReifyResult where
  m : Expr
  n : Expr
  ast : Expr
  pf : Expr

/-- Reify a pure wiring morphism `e` in PROP `P : PROP.{u}` into a `WireExpr` and proof. -/
partial def reifyWire (P : Expr) (u : Level) (e : Expr) (depth : ℕ := 32) :
    MetaM ReifyResult := do
  if depth == 0 then
    throwError "smc_wire: recursion limit reached while reifying `{e}`"
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifyWire P u (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifyWire P u e.headBeta (depth - 1)
  -- Handle `Iso.hom` / `Iso.inv` projections on braiding, associator, and unitors first.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``WireExpr.braid) m n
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
      let ast := mkApp7 (mkConst ``WireExpr.cast) mR mL mR mR hSymm hRefl
        (mkApp (mkConst ``WireExpr.id) mR)
      let pf ← mkAppOptM ``WireExpr.associator_hom_eq_denote #[some P, some X, some Y, some Z]
      return { m := mL, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``WireExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``WireExpr.id) mx)
      let pf ← mkAppOptM ``WireExpr.leftUnitor_hom_eq_denote #[some P, some X]
      return { m := mL, n := mx, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``WireExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``WireExpr.id) mx)
      let pf ← mkAppOptM ``WireExpr.rightUnitor_hom_eq_denote #[some P, some X]
      return { m := mL, n := mx, ast, pf }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``WireExpr.braid) n m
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
      let ast := mkApp7 (mkConst ``WireExpr.cast) mL mR mL mL hAssoc hRefl
        (mkApp (mkConst ``WireExpr.id) mL)
      let pf ← mkAppOptM ``WireExpr.associator_inv_eq_denote #[some P, some X, some Y, some Z]
      return { m := mR, n := mL, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``WireExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``WireExpr.id) mR)
      let pf ← mkAppOptM ``WireExpr.leftUnitor_inv_eq_denote #[some P, some X]
      return { m := mx, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``WireExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``WireExpr.id) mR)
      let pf ← mkAppOptM ``WireExpr.rightUnitor_inv_eq_denote #[some P, some X]
      return { m := mx, n := mR, ast, pf }
    | _ => pure ()
  | _ => pure ()
  -- Handle core PROP and CategoryTheory / MonoidalCategory / Dagger primitives.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, n]) =>
    let ast := mkApp (mkConst ``WireExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp (mkConst ``WireExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``PROP.comp, #[_, _, _, _, f, g]) =>
    let rf ← reifyWire P u f (depth - 1)
    let rg ← reifyWire P u g (depth - 1)
    let ast := mkApp5 (mkConst ``WireExpr.comp) rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``WireExpr.comp_congr
      #[some P, some rf.m, some rf.n, some rg.n, some f, some g, some rf.ast, some rg.ast,
        some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyWire P u f (depth - 1)
    let rg ← reifyWire P u g (depth - 1)
    let ast := mkApp5 (mkConst ``WireExpr.comp) rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``WireExpr.comp_congr
      #[some P, some rf.m, some rf.n, some rg.n, some f, some g, some rf.ast, some rg.ast,
        some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``PROP.tensor, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyWire P u f (depth - 1)
    let rg ← reifyWire P u g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp6 (mkConst ``WireExpr.tensor) rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``WireExpr.tensor_congr
      #[some P, some rf.m, some rf.n, some rg.m, some rg.n, some f, some g, some rf.ast,
        some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, _, f, g]) =>
    let rf ← reifyWire P u f (depth - 1)
    let rg ← reifyWire P u g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp6 (mkConst ``WireExpr.tensor) rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``WireExpr.tensor_congr
      #[some P, some rf.m, some rf.n, some rg.m, some rg.n, some f, some g, some rf.ast,
        some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X
    let rf ← reifyWire P u f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[mx, rf.m]
    let n ← mkAppM ``HAdd.hAdd #[mx, rf.n]
    let ast := mkApp6 (mkConst ``WireExpr.tensor) mx mx rf.m rf.n
      (mkApp (mkConst ``WireExpr.id) mx) rf.ast
    let pf ← mkAppOptM ``WireExpr.whiskerLeft_congr
      #[some P, some X, some Y, some Z, some f, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mz ← objValExpr Z
    let rf ← reifyWire P u f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, mz]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, mz]
    let ast := mkApp6 (mkConst ``WireExpr.tensor) rf.m rf.n mz mz
      rf.ast (mkApp (mkConst ``WireExpr.id) mz)
    let pf ← mkAppOptM ``WireExpr.whiskerRight_congr
      #[some P, some X, some Y, some f, some Z, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``PROP.braid, #[_, m, n]) =>
    let ast := mkApp2 (mkConst ``WireExpr.braid) m n
    let pf ← mkEqRefl e
    let mn ← mkAppM ``HAdd.hAdd #[m, n]
    let nm ← mkAppM ``HAdd.hAdd #[n, m]
    return { m := mn, n := nm, ast, pf }
  | (``homCast, #[_, _, m₂, _, n₂, hm, hn, f]) =>
    let rf ← reifyWire P u f (depth - 1)
    let ast := mkApp7 (mkConst ``WireExpr.cast) rf.m m₂ rf.n n₂ hm hn rf.ast
    let pf ← mkAppOptM ``WireExpr.cast_congr
      #[some P, some rf.m, some m₂, some rf.n, some n₂, some hm, some hn, some f, some rf.ast,
        some rf.pf]
    return { m := m₂, n := n₂, ast, pf }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, h]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let hVal ← mkAppM ``congrArg #[mkApp (mkConst ``PROP.Obj.val [u]) P, h]
    let hSymm ← mkAppM ``Eq.symm #[hVal]
    let hRefl ← mkEqRefl my
    let ast := mkApp7 (mkConst ``WireExpr.cast) my mx my my hSymm hRefl
      (mkApp (mkConst ``WireExpr.id) my)
    let pf ← mkAppOptM ``WireExpr.eqToHom_eq_denote #[some P, some X, some Y, some h]
    return { m := mx, n := my, ast, pf }
  | (``DaggerPROP.dagger, #[D, _, _, f]) =>
    let rf ← reifyWire P u f (depth - 1)
    let ast := mkApp3 (mkConst ``WireExpr.inv) rf.m rf.n rf.ast
    let pf ← mkAppOptM ``WireExpr.dagger_congr
      #[some D, some rf.m, some rf.n, some f, some rf.ast, some rf.pf]
    return { m := rf.n, n := rf.m, ast, pf }
  | (``DaggerCategory.dagger, #[_, _, inst, _, _, f]) =>
    -- If `inst` comes from `DaggerPROP.instDaggerCategoryObj D`, extract `D`.
    let instWhnf ← whnfR inst
    match instWhnf.getAppFnArgs with
    | (``DaggerPROP.instDaggerCategoryObj, #[D]) =>
      let rf ← reifyWire P u f (depth - 1)
      let ast := mkApp3 (mkConst ``WireExpr.inv) rf.m rf.n rf.ast
      let pf ← mkAppOptM ``WireExpr.dagger_congr
        #[some D, some rf.m, some rf.n, some f, some rf.ast, some rf.pf]
      return { m := rf.n, n := rf.m, ast, pf }
    | _ =>
      -- Try unfolding `e` one step.
      if let some e' ← unfoldDefinition? e then
        reifyWire P u e' (depth - 1)
      else
        throwError "smc_wire: unsupported dagger instance `{inst}` in `{e}`"
  | _ =>
    -- Controlled delta-unfold fallback for user-defined wire macros
    -- (e.g. `adjSwap`, `moveWire0To`).
    if let some e' ← unfoldDefinition? e then
      reifyWire P u e' (depth - 1)
    else
      throwError "smc_wire: cannot reify `{e}` as a pure PROP wiring morphism"

/-- Core `TacticM` implementation of `smc_wire`. -/
def smcWireTac : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← goal.getType
    let target ← instantiateMVars target
    let some (ty, lhs, rhs) := target.eq?
      | throwError "smc_wire: goal must be an equality of PROP wiring morphisms, got `{target}`"
    let (u, P, m, n) ← extractPROPAndEndpoints ty
    let r₁ ← reifyWire P u lhs
    let r₂ ← reifyWire P u rhs
    -- Ensure endpoints match `m, n`.
    let e₁ := r₁.ast
    let e₂ := r₂.ast
    let eval₁ := mkApp3 (mkConst ``WireExpr.evalNat) m n e₁
    let eval₂ := mkApp3 (mkConst ``WireExpr.evalNat) m n e₂
    let checkExpr := mkApp3 (mkConst ``WireExpr.eqOnPrefix) eval₁ eval₂ m
    let trueExpr := mkConst ``Bool.true
    if ← isDefEq checkExpr trueExpr then
      let reflTrue ← mkEqRefl trueExpr
      let proof ← mkAppOptM ``WireExpr.sound_of_eq
        #[some P, some m, some n, some lhs, some rhs, some e₁, some e₂,
          some r₁.pf, some r₂.pf, some reflTrue]
      goal.assign proof
    else
      -- Symbolic fallback: reduce to `∀ x < m, e₁.evalNat x = e₂.evalNat x` and solve via `omega`.
      let subgoalTy ← withLocalDeclD `x (mkConst ``Nat) fun x => do
        let hlt ← mkAppM ``LT.lt #[x, m]
        withLocalDeclD `hx hlt fun hx => do
          let lhsN := mkApp eval₁ x
          let rhsN := mkApp eval₂ x
          let eqN ← mkEq lhsN rhsN
          mkForallFVars #[x, hx] eqN
      let subgoal ← mkFreshExprMVar subgoalTy
      let proof ← mkAppOptM ``WireExpr.sound_forall_of_eq
        #[some P, some m, some n, some lhs, some rhs, some e₁, some e₂,
          some r₁.pf, some r₂.pf, some subgoal]
      goal.assign proof
      replaceMainGoal [subgoal.mvarId!]
      evalTactic (← `(tactic| (
        intro x hx
        dsimp only [WireExpr.evalNat, WireExpr.inv]
        split_ifs <;> omega)))

/-- Reflective decision procedure for pure wiring equalities in any `PROP` or `DaggerPROP`.

Closes goals built from identities, compositions, tensor products, whiskering, braidings,
associators, unitors, `homCast`/`eqToHom`, and `†` (for `DaggerPROP`s).
Concrete wire counts are decided in the kernel via `rfl` on `WireExpr.eqOnPrefix` (never
`native_decide`); symbolic wire counts fall back to `split_ifs <;> omega` on `WireExpr.evalNat`. -/
elab "smc_wire" : tactic => smcWireTac

end CoherenceTheorems.SmcWire

end
