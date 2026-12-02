/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public import CoherenceTheorems.Coherence.Brauer

/-!
# Reflective `brauer_wire` and `bend_wires` Tactics for Self-Dual PROPs

Provides verified reflective decision procedures `brauer_wire` (and alias `bend_wires`) for
pure Brauer wiring equalities (identities, compositions, tensor products, braidings, cups,
caps, scalar loops, transposes, and daggers) in any `SelfDualPROP` (or `SelfDualDaggerPROP`),
working seamlessly on both raw `P.Hom m n` expressions and Mathlib `CategoryTheory` /
`MonoidalCategory` / `BraidedCategory` / `SelfDualCompactCategory` / `DaggerCategory`
expressions on `P.Obj`.

## Architecture
1. `BrauerExpr m n`: inductive syntax tree for pure Brauer wiring (`id`, `comp`, `tensor`,
   `braid`, `cast`, `cup`, `cap`, `cupN`, `capN`), plus structural inversion `BrauerExpr.inv`
   for `†`.
2. `BrauerExpr.denote P`: interpretation into any `SelfDualPROP P`. By `BrauerPROP.elim`,
   every `e.denote P` factors through `(BrauerPROP.elim P).map e.evalDiagram`.
3. `FlatBrauer` & `BrauerExpr.evalBrauer`: pure computable evaluator using flat `List ℕ`
   pairing tables and loop counts `ℕ` with zero dependent proof terms, proved sound against
   `BrauerDiagram` (`evalBrauer_represents`).
4. `BrauerExpr.sound`: checks `eqBrauer e₁ e₂ = true` purely by kernel `rfl`
   (zero `native_decide`, zero extra axioms).
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

universe u

/-! ### Reflective Brauer AST and Universal-Property Factorization -/

/-- Reified syntax tree for pure Brauer wiring morphisms in a self-dual compact closed PROP. -/
inductive BrauerExpr : ℕ → ℕ → Type
  | id (n : ℕ) : BrauerExpr n n
  | comp {m k n : ℕ} (f : BrauerExpr m k) (g : BrauerExpr k n) : BrauerExpr m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : BrauerExpr m₁ n₁) (g : BrauerExpr m₂ n₂) :
      BrauerExpr (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : BrauerExpr (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : BrauerExpr m₁ n₁) :
      BrauerExpr m₂ n₂
  | cup : BrauerExpr 0 2
  | cap : BrauerExpr 2 0
  | cupN (n : ℕ) : BrauerExpr 0 (n + n)
  | capN (n : ℕ) : BrauerExpr (n + n) 0

namespace BrauerExpr

/-- Structural dagger (vertical reflection) of a Brauer expression. -/
def inv : {m n : ℕ} → BrauerExpr m n → BrauerExpr n m
  | _, _, .id n => .id n
  | _, _, .comp f g => .comp g.inv f.inv
  | _, _, .tensor f g => .tensor f.inv g.inv
  | _, _, .braid m n => .braid n m
  | _, _, .cast hm hn f => .cast hn hm f.inv
  | _, _, .cup => .cap
  | _, _, .cap => .cup
  | _, _, .cupN n => .capN n
  | _, _, .capN n => .cupN n

/-- Interpretation of a `BrauerExpr` into any `SelfDualPROP P`. -/
def denote (P : PROP.{u}) [SelfDualPROP P] : {m n : ℕ} → BrauerExpr m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote P) (g.denote P)
  | _, _, .tensor f g => P.tensor (f.denote P) (g.denote P)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote P)
  | _, _, .cup => SelfDualPROP.cup
  | _, _, .cap => SelfDualPROP.cap
  | _, _, .cupN n => SelfDualPROP.cupN P n
  | _, _, .capN n => SelfDualPROP.capN P n

/-- Semantic Brauer diagram denoted by a `BrauerExpr` (its interpretation in `BrauerPROP`). -/
abbrev evalDiagram {m n : ℕ} (e : BrauerExpr m n) : BrauerDiagram m n :=
  e.denote BrauerPROP.toPROP

private theorem elim_cups (P : PROP.{u}) [SelfDualPROP P] (n : ℕ) :
    (BrauerPROP.elim P).map (SelfDualPROP.cups BrauerPROP.toPROP n) = SelfDualPROP.cups P n := by
  induction n with
  | zero => exact (BrauerPROP.elim P).map_id 0
  | succ k ih =>
    change (BrauerPROP.elim P).map
      (homCast (Hom := BrauerPROP.toPROP.Hom) (Nat.add_zero 0) (by omega)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.cups BrauerPROP.toPROP k)
          (SelfDualPROP.cup (P := BrauerPROP.toPROP)))) = _
    rw [(BrauerPROP.elim P).map_homCast, (BrauerPROP.elim P).map_tensor, ih]
    have hcup : (BrauerPROP.elim P).map (SelfDualPROP.cup (P := BrauerPROP.toPROP)) =
        SelfDualPROP.cup (P := P) := BrauerPROP.elim_cup P
    rw [hcup]; rfl

private theorem elim_caps (P : PROP.{u}) [SelfDualPROP P] (n : ℕ) :
    (BrauerPROP.elim P).map (SelfDualPROP.caps BrauerPROP.toPROP n) = SelfDualPROP.caps P n := by
  induction n with
  | zero => exact (BrauerPROP.elim P).map_id 0
  | succ k ih =>
    change (BrauerPROP.elim P).map
      (homCast (Hom := BrauerPROP.toPROP.Hom) (by omega) (Nat.add_zero 0)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.caps BrauerPROP.toPROP k)
          (SelfDualPROP.cap (P := BrauerPROP.toPROP)))) = _
    rw [(BrauerPROP.elim P).map_homCast, (BrauerPROP.elim P).map_tensor, ih]
    have hcap : (BrauerPROP.elim P).map (SelfDualPROP.cap (P := BrauerPROP.toPROP)) =
        SelfDualPROP.cap (P := P) := BrauerPROP.elim_cap P
    rw [hcap]; rfl

private theorem elim_cupN (P : PROP.{u}) [SelfDualPROP P] (n : ℕ) :
    (BrauerPROP.elim P).map (SelfDualPROP.cupN BrauerPROP.toPROP n) = SelfDualPROP.cupN P n := by
  unfold SelfDualPROP.cupN
  rw [(BrauerPROP.elim P).map_comp, elim_cups]
  congr 1
  rw [← PermPROP.elimMap_eq_permHom BrauerPROP.toPROP, ← BrauerPROP.ofEquiv_eq_permElimMap]
  exact BrauerPROP.elimMap_ofEquiv P (SelfDualPROP.interleavePerm n)

private theorem elim_capN (P : PROP.{u}) [SelfDualPROP P] (n : ℕ) :
    (BrauerPROP.elim P).map (SelfDualPROP.capN BrauerPROP.toPROP n) = SelfDualPROP.capN P n := by
  unfold SelfDualPROP.capN
  rw [(BrauerPROP.elim P).map_comp, elim_caps]
  congr 1
  rw [← PermPROP.elimMap_eq_permHom BrauerPROP.toPROP, ← BrauerPROP.ofEquiv_eq_permElimMap]
  exact BrauerPROP.elimMap_ofEquiv P (SelfDualPROP.interleavePerm n).symm

/-- Every `BrauerExpr.denote P` factors through the canonical functor `BrauerPROP.elim P`. -/
theorem denote_eq_elim (P : PROP.{u}) [SelfDualPROP P] :
    ∀ {m n : ℕ} (e : BrauerExpr m n), e.denote P = (BrauerPROP.elim P).map e.evalDiagram
  | _, _, .id n => ((BrauerPROP.elim P).map_id n).symm
  | _, _, .comp f g => by
    change P.comp (f.denote P) (g.denote P) =
      (BrauerPROP.elim P).map (BrauerPROP.toPROP.comp f.evalDiagram g.evalDiagram)
    rw [(BrauerPROP.elim P).map_comp, denote_eq_elim P f, denote_eq_elim P g]
  | _, _, .tensor f g => by
    change P.tensor (f.denote P) (g.denote P) =
      (BrauerPROP.elim P).map (BrauerPROP.toPROP.tensor f.evalDiagram g.evalDiagram)
    rw [(BrauerPROP.elim P).map_tensor, denote_eq_elim P f, denote_eq_elim P g]
  | _, _, .braid m n => ((BrauerPROP.elim P).map_braid m n).symm
  | _, _, .cast hm hn f => by
    change homCast hm hn (f.denote P) =
      (BrauerPROP.elim P).map (homCast (Hom := BrauerPROP.toPROP.Hom) hm hn f.evalDiagram)
    rw [(BrauerPROP.elim P).map_homCast, denote_eq_elim P f]
  | _, _, .cup => (BrauerPROP.elim_cup P).symm
  | _, _, .cap => (BrauerPROP.elim_cap P).symm
  | _, _, .cupN n => (elim_cupN P n).symm
  | _, _, .capN n => (elim_capN P n).symm

/-- In any `SelfDualDaggerPROP`, `†` on a pure Brauer expression equals the denotation
of `e.inv`. -/
theorem dagger_denote (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D] :
    ∀ {m n : ℕ} (e : BrauerExpr m n),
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
  | _, _, .cup => SelfDualDaggerPROP.dagger_cup_eq D
  | _, _, .cap => SelfDualDaggerPROP.dagger_cap_eq D
  | _, _, .cupN n => SelfDualDaggerPROP.dagger_cupN D n
  | _, _, .capN n => by
    change D.dagger (SelfDualPROP.capN D.toPROP n) = SelfDualPROP.cupN D.toPROP n
    rw [← SelfDualDaggerPROP.dagger_cupN D n, D.dagger_dagger]

end BrauerExpr

/-! ### Pure Computable Evaluator (`FlatBrauer`) — Zero Dependent Proof Terms -/

/-- Flat, proof-free representation of a Brauer diagram:
`pairing` lists the partner index (in `0 .. m + n - 1`) of each boundary port, and `loops`
records the closed scalar loop count. -/
structure FlatBrauer where
  pairing : List ℕ
  loops : ℕ
  deriving DecidableEq

namespace FlatBrauer

/-- Specification linking a `FlatBrauer` to a semantic `BrauerDiagram m n`. -/
structure Represents {m n : ℕ} (b : FlatBrauer) (d : BrauerDiagram m n) : Prop where
  len : b.pairing.length = m + n
  loops : b.loops = d.loops
  entry : ∀ x : Fin (m + n),
    b.pairing.getD x.val 0 = (finSumFinEquiv (d.inv (finSumFinEquiv.symm x))).val

theorem Represents.eq_of_eq {m n : ℕ} {b₁ b₂ : FlatBrauer} {d₁ d₂ : BrauerDiagram m n}
    (h₁ : b₁.Represents d₁) (h₂ : b₂.Represents d₂) (heq : b₁ = b₂) :
    d₁ = d₂ := by
  subst heq
  apply BrauerDiagram.ext
  · apply Equiv.ext; intro z
    apply finSumFinEquiv.injective
    apply Fin.ext
    have e1 := h₁.entry (finSumFinEquiv z)
    have e2 := h₂.entry (finSumFinEquiv z)
    simp only [Equiv.symm_apply_apply] at e1 e2
    exact e1.symm.trans e2
  · exact h₁.loops.symm.trans h₂.loops

/-- Helper: indexing into `(List.range k).map f` at `i < k`. -/
private theorem getD_map_range {f : ℕ → ℕ} {k i : ℕ} (hi : i < k) :
    ((List.range k).map f).getD i 0 = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Flat pairing swapping the two halves of `n + n` (`i ↔ n + i`), with `0` loops.
Used for `id n`, `cupN n`, and `capN n`. -/
def halfSwap (n : ℕ) : FlatBrauer where
  pairing := (List.range (n + n)).map fun i => if i < n then n + i else i - n
  loops := 0

/-- Flat braiding diagram `m + n ⟶ n + m`. -/
def braid (m n : ℕ) : FlatBrauer where
  pairing := (List.range ((m + n) + (n + m))).map fun x =>
    if x < m then (m + n) + n + x
    else if x < m + n then (m + n) + (x - m)
    else if x < (m + n) + n then m + (x - (m + n))
    else x - ((m + n) + n)
  loops := 0

/-- Flat tensor product of two `FlatBrauer` diagrams. -/
def tensor (m₁ n₁ m₂ n₂ : ℕ) (b₁ b₂ : FlatBrauer) : FlatBrauer where
  pairing := (List.range ((m₁ + m₂) + (n₁ + n₂))).map fun x =>
    if x < m₁ then
      let p := b₁.pairing.getD x 0
      if p < m₁ then p else (m₁ + m₂) + (p - m₁)
    else if x < m₁ + m₂ then
      let p := b₂.pairing.getD (x - m₁) 0
      if p < m₂ then m₁ + p else (m₁ + m₂) + n₁ + (p - m₂)
    else if x < (m₁ + m₂) + n₁ then
      let p := b₁.pairing.getD (m₁ + (x - (m₁ + m₂))) 0
      if p < m₁ then p else (m₁ + m₂) + (p - m₁)
    else
      let p := b₂.pairing.getD (m₂ + (x - ((m₁ + m₂) + n₁))) 0
      if p < m₂ then m₁ + p else (m₁ + m₂) + n₁ + (p - m₂)
  loops := b₁.loops + b₂.loops

/-- Proof-free `ℕ ⊕ ℕ` mirror of `BrauerDiagram.glueEquiv`. -/
def glueNat (m k : ℕ) (p₁ p₂ : List ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ
  | Sum.inl x =>
    if x < m then
      let p := p₁.getD x 0
      if p < m then Sum.inl p else Sum.inr (k + (p - m))
    else
      let p := p₂.getD (k + (x - m)) 0
      if p < k then Sum.inr p else Sum.inl (m + (p - k))
  | Sum.inr v =>
    if v < k then
      let p := p₁.getD (m + v) 0
      if p < m then Sum.inl p else Sum.inr (k + (p - m))
    else
      let p := p₂.getD (v - k) 0
      if p < k then Sum.inr p else Sum.inl (m + (p - k))

/-- Proof-free bounded-fuel mirror of `FreeTracedBij.followAux`. -/
def followAuxNat (g : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ → ℕ ⊕ ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, x =>
    match g x with
    | Sum.inl y => some y
    | Sum.inr v => followAuxNat g fuel (Sum.inr v)

/-- Proof-free bounded-fuel mirror of `FreeTracedBij.iterU`. -/
def iterUNat (g : ℕ ⊕ ℕ → ℕ ⊕ ℕ) : ℕ → ℕ → Option ℕ
  | 0, v => some v
  | fuel + 1, v =>
    match g (Sum.inr v) with
    | Sum.inl _ => none
    | Sum.inr w => iterUNat g fuel w

/-- Proof-free mirror of `FreeTracedBij.isCycleVertex`. -/
def isCycleVertexNat (g : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (u v : ℕ) : Bool :=
  (iterUNat g u v).isSome

/-- Proof-free mirror of `FreeTracedBij.isCycleMin`. -/
def isCycleMinNat (g : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (u v : ℕ) : Bool :=
  isCycleVertexNat g u v &&
    (List.range u).all fun k =>
      match iterUNat g k v with
      | some w => decide (v ≤ w)
      | none => false

/-- Proof-free mirror of `FreeTracedBij.countCycles`. -/
def countCyclesNat (g : ℕ ⊕ ℕ → ℕ ⊕ ℕ) (u : ℕ) : ℕ :=
  ((List.range u).filter fun v => isCycleMinNat g u v).length

/-- Materialized flat composition of two `FlatBrauer` diagrams. -/
def comp (m k l : ℕ) (b₁ b₂ : FlatBrauer) : FlatBrauer :=
  let g := glueNat m k b₁.pairing b₂.pairing
  { pairing := (List.range (m + l)).map fun i => (followAuxNat g (k + k + 1) (Sum.inl i)).getD 0
    loops := b₁.loops + b₂.loops + countCyclesNat g (k + k) / 2 }

/-! #### Soundness Proofs for `FlatBrauer` Operations -/

private theorem id_represents (n : ℕ) : (halfSwap n).Represents (BrauerDiagram.id n) where
  len := by simp [halfSwap]
  loops := rfl
  entry x := by
    simp only [halfSwap, getD_map_range x.isLt]
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective x
    rw [← hz, Equiv.symm_apply_apply]
    cases z with
    | inl i =>
      have hx : (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin n)).val = i.val := by
        simp [finSumFinEquiv_apply_left]
      rw [hx]
      simp only [BrauerDiagram.id, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
        Equiv.refl_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, i.isLt, ↓reduceIte]
    | inr j =>
      have hx : (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin n)).val = n + j.val := by
        simp [finSumFinEquiv_apply_right]; omega
      rw [hx]
      simp only [BrauerDiagram.id, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
        Equiv.refl_symm, Equiv.refl_apply, finSumFinEquiv_apply_left, Fin.val_castAdd]
      split_ifs <;> omega

private theorem braid_represents (m n : ℕ) :
    (braid m n).Represents (BrauerDiagram.braid m n) where
  len := by simp [braid]
  loops := rfl
  entry x := by
    simp only [braid, getD_map_range x.isLt]
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective x
    rw [← hz, Equiv.symm_apply_apply]
    cases z with
    | inl i =>
      obtain ⟨w, hw⟩ := finSumFinEquiv.surjective i
      rw [← hw]
      cases w with
      | inl a =>
        have hx : (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)) :
            Fin (m + n) ⊕ Fin (n + m))).val = a.val := by
          simp [finSumFinEquiv_apply_left]
        rw [hx]
        simp only [BrauerDiagram.braid, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          BrauerDiagram.finEquivBraid_inl, finSumFinEquiv_apply_right, Fin.val_natAdd]
        have ha := a.isLt
        simp only [ha, ↓reduceIte]
        omega
      | inr b =>
        have hx : (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr b)) :
            Fin (m + n) ⊕ Fin (n + m))).val = m + b.val := by
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [hx]
        simp only [BrauerDiagram.braid, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inl,
          finSumFinEquiv_apply_right, Fin.val_natAdd, finEquivBraid_apply_val]
        have hb := b.isLt
        split_ifs <;> omega
    | inr j =>
      obtain ⟨w, hw⟩ := finSumFinEquiv.surjective j
      rw [← hw]
      have hsymm : (finEquivBraid m n).symm = finEquivBraid n m := by
        apply Equiv.ext; intro u
        obtain ⟨v, rfl⟩ := finSumFinEquiv.surjective u
        apply (finEquivBraid m n).injective
        rw [Equiv.apply_symm_apply]
        cases v with
        | inl b => rw [BrauerDiagram.finEquivBraid_inl, BrauerDiagram.finEquivBraid_inr]
        | inr a => rw [BrauerDiagram.finEquivBraid_inr, BrauerDiagram.finEquivBraid_inl]
      cases w with
      | inl b =>
        have hx : (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl b)) :
            Fin (m + n) ⊕ Fin (n + m))).val = (m + n) + b.val := by
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        rw [hx]
        simp only [BrauerDiagram.braid, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
          hsymm, finSumFinEquiv_apply_left, Fin.val_castAdd, finEquivBraid_apply_val]
        have hb := b.isLt
        split_ifs <;> omega
      | inr a =>
        have hx : (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr a)) :
            Fin (m + n) ⊕ Fin (n + m))).val = (m + n) + (n + a.val) := by
          simp [finSumFinEquiv_apply_right]
        rw [hx]
        simp only [BrauerDiagram.braid, BrauerDiagram.ofEquiv, Equiv.coe_fn_mk, Sum.elim_inr,
          hsymm, BrauerDiagram.finEquivBraid_inr, finSumFinEquiv_apply_left, Fin.val_castAdd]
        have ha := a.isLt
        split_ifs <;> omega

private theorem cup_represents : (halfSwap 1).Represents BrauerDiagram.cup where
  len := rfl
  loops := rfl
  entry x := by
    rcases x with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

private theorem cap_represents : (halfSwap 1).Represents BrauerDiagram.cap where
  len := rfl
  loops := rfl
  entry x := by
    rcases x with ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl

private theorem cupN_brauer (n : ℕ) :
    (∀ j : Fin (n + n),
        (SelfDualPROP.cupN BrauerPROP.toPROP n).inv (Sum.inr j) =
          Sum.inr (finEquivBraid n n j)) ∧
      (SelfDualPROP.cupN BrauerPROP.toPROP n).loops = 0 := by
  unfold SelfDualPROP.cupN
  change (∀ j, (BrauerDiagram.comp (SelfDualPROP.cups BrauerPROP.toPROP n)
      (PermPROP.permHom BrauerPROP.toPROP (SelfDualPROP.interleavePerm n))).inv (Sum.inr j) = _) ∧
    (BrauerDiagram.comp (SelfDualPROP.cups BrauerPROP.toPROP n)
      (PermPROP.permHom BrauerPROP.toPROP (SelfDualPROP.interleavePerm n))).loops = 0
  rw [BrauerPROP.cups_brauer, ← PermPROP.elimMap_eq_permHom BrauerPROP.toPROP,
    ← BrauerPROP.ofEquiv_eq_permElimMap, BrauerDiagram.comp_ofEquiv]
  refine ⟨fun j => ?_, rfl⟩
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, BrauerPROP.cupsDiagram]
  congr 1
  apply Fin.ext
  simp only [SelfDualPROP.interleavePerm, SelfDualPROP.pairFlip, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, finEquivBraid_apply_val]
  have hj := j.isLt
  split_ifs <;> omega

private theorem capN_brauer (n : ℕ) :
    (∀ i : Fin (n + n),
        (SelfDualPROP.capN BrauerPROP.toPROP n).inv (Sum.inl i) =
          Sum.inl (finEquivBraid n n i)) ∧
      (SelfDualPROP.capN BrauerPROP.toPROP n).loops = 0 := by
  unfold SelfDualPROP.capN
  change (∀ i, (BrauerDiagram.comp
      (PermPROP.permHom BrauerPROP.toPROP (SelfDualPROP.interleavePerm n).symm)
      (SelfDualPROP.caps BrauerPROP.toPROP n)).inv (Sum.inl i) = _) ∧
    (BrauerDiagram.comp
      (PermPROP.permHom BrauerPROP.toPROP (SelfDualPROP.interleavePerm n).symm)
      (SelfDualPROP.caps BrauerPROP.toPROP n)).loops = 0
  rw [BrauerPROP.caps_brauer, ← PermPROP.elimMap_eq_permHom BrauerPROP.toPROP,
    ← BrauerPROP.ofEquiv_eq_permElimMap, BrauerDiagram.ofEquiv_comp]
  refine ⟨fun i => ?_, rfl⟩
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_symm,
    BrauerPROP.capsDiagram]
  congr 1
  apply Fin.ext
  simp only [SelfDualPROP.interleavePerm, SelfDualPROP.pairFlip, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, finEquivBraid_apply_val]
  have hi := i.isLt
  split_ifs <;> omega

private theorem cupN_represents (n : ℕ) :
    (halfSwap n).Represents (SelfDualPROP.cupN BrauerPROP.toPROP n) where
  len := by simp [halfSwap]
  loops := (cupN_brauer n).2.symm
  entry x := by
    simp only [halfSwap, getD_map_range (by omega : x.val < n + n)]
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective x
    rw [← hz, Equiv.symm_apply_apply]
    cases z with
    | inl i => exact i.elim0
    | inr j =>
      rw [(cupN_brauer n).1 j]
      simp only [finSumFinEquiv_apply_right, Fin.val_natAdd, Nat.zero_add,
        finEquivBraid_apply_val]

private theorem capN_represents (n : ℕ) :
    (halfSwap n).Represents (SelfDualPROP.capN BrauerPROP.toPROP n) where
  len := by simp [halfSwap]
  loops := (capN_brauer n).2.symm
  entry x := by
    simp only [halfSwap, getD_map_range (by omega : x.val < n + n)]
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective x
    rw [← hz, Equiv.symm_apply_apply]
    cases z with
    | inl i =>
      rw [(capN_brauer n).1 i]
      simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, finEquivBraid_apply_val]
      rfl
    | inr j => exact j.elim0

private theorem tensor_represents {m₁ n₁ m₂ n₂ : ℕ} {b₁ b₂ : FlatBrauer}
    {d₁ : BrauerDiagram m₁ n₁} {d₂ : BrauerDiagram m₂ n₂}
    (h₁ : b₁.Represents d₁) (h₂ : b₂.Represents d₂) :
    (tensor m₁ n₁ m₂ n₂ b₁ b₂).Represents (BrauerDiagram.tensor d₁ d₂) where
  len := by simp [tensor]
  loops := by simp [tensor, BrauerDiagram.tensor, h₁.loops, h₂.loops]
  entry x := by
    simp only [tensor, getD_map_range x.isLt]
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective x
    rw [← hz, Equiv.symm_apply_apply]
    have hsplit : ∀ (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂),
        (BrauerDiagram.tensor d₁ d₂).inv =
          ((BrauerDiagram.sumSplit m₁ m₂ n₁ n₂).trans (Equiv.sumCongr d₁.inv d₂.inv)).trans
            (BrauerDiagram.sumSplit m₁ m₂ n₁ n₂).symm := fun _ _ => rfl
    cases z with
    | inl m12 =>
      obtain ⟨w, hw⟩ := finSumFinEquiv.surjective m12
      rw [← hw]
      cases w with
      | inl i₁ =>
        have hi₁ := i₁.isLt
        have hxval : (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl i₁)) :
            Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂))).val = i₁.val := by
          simp [finSumFinEquiv_apply_left]
        rw [hxval]
        simp only [hi₁, ↓reduceIte]
        have he1 := h₁.entry (finSumFinEquiv (Sum.inl i₁))
        rw [Equiv.symm_apply_apply] at he1
        have he1_val : (finSumFinEquiv (Sum.inl i₁ : Fin m₁ ⊕ Fin n₁)).val = i₁.val := by
          simp [finSumFinEquiv_apply_left]
        rw [he1_val] at he1
        cases hdi : d₁.inv (Sum.inl i₁) with
        | inl i₁' =>
          have hi₁' := i₁'.isLt
          have hp : b₁.pairing.getD i₁.val 0 = i₁'.val := by
            rw [he1, hdi]; simp [finSumFinEquiv_apply_left]
          rw [hp]
          simp only [hi₁', ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdi]
          simp [finSumFinEquiv_apply_left]
        | inr j₁' =>
          have hp : b₁.pairing.getD i₁.val 0 = m₁ + j₁'.val := by
            rw [he1, hdi]; simp [finSumFinEquiv_apply_right]
          have hnot : ¬ (m₁ + j₁'.val < m₁) := by omega
          rw [hp]
          simp only [hnot, ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdi]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr i₂ =>
        have hi₂ := i₂.isLt
        have hxval : (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr i₂)) :
            Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂))).val = m₁ + i₂.val := by
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have hc1 : ¬ (m₁ + i₂.val < m₁) := by omega
        have hc2 : m₁ + i₂.val < m₁ + m₂ := by omega
        have hsub : m₁ + i₂.val - m₁ = i₂.val := by omega
        rw [hxval]
        simp only [hc1, hc2, hsub, ↓reduceIte]
        have he2 := h₂.entry (finSumFinEquiv (Sum.inl i₂))
        rw [Equiv.symm_apply_apply] at he2
        have he2_val : (finSumFinEquiv (Sum.inl i₂ : Fin m₂ ⊕ Fin n₂)).val = i₂.val := by
          simp [finSumFinEquiv_apply_left]
        rw [he2_val] at he2
        cases hdi : d₂.inv (Sum.inl i₂) with
        | inl i₂' =>
          have hi₂' := i₂'.isLt
          have hp : b₂.pairing.getD i₂.val 0 = i₂'.val := by
            rw [he2, hdi]; simp [finSumFinEquiv_apply_left]
          rw [hp]
          simp only [hi₂', ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdi]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        | inr j₂' =>
          have hp : b₂.pairing.getD i₂.val 0 = m₂ + j₂'.val := by
            rw [he2, hdi]; simp [finSumFinEquiv_apply_right]
          have hnot : ¬ (m₂ + j₂'.val < m₂) := by omega
          rw [hp]
          simp only [hnot, ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdi]
          simp [finSumFinEquiv_apply_right]; omega
    | inr n12 =>
      obtain ⟨w, hw⟩ := finSumFinEquiv.surjective n12
      rw [← hw]
      cases w with
      | inl j₁ =>
        have hj₁ := j₁.isLt
        have hxval : (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl j₁)) :
            Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂))).val = (m₁ + m₂) + j₁.val := by
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        have hc1 : ¬ ((m₁ + m₂) + j₁.val < m₁) := by omega
        have hc2 : ¬ ((m₁ + m₂) + j₁.val < m₁ + m₂) := by omega
        have hc3 : (m₁ + m₂) + j₁.val < (m₁ + m₂) + n₁ := by omega
        have hsub : m₁ + ((m₁ + m₂) + j₁.val - (m₁ + m₂)) = m₁ + j₁.val := by omega
        rw [hxval]
        simp only [hc1, hc2, hc3, hsub, ↓reduceIte]
        have he1 := h₁.entry (finSumFinEquiv (Sum.inr j₁))
        rw [Equiv.symm_apply_apply] at he1
        have he1_val : (finSumFinEquiv (Sum.inr j₁ : Fin m₁ ⊕ Fin n₁)).val = m₁ + j₁.val := by
          simp [finSumFinEquiv_apply_right]
        rw [he1_val] at he1
        cases hdj : d₁.inv (Sum.inr j₁) with
        | inl i₁' =>
          have hi₁' := i₁'.isLt
          have hp : b₁.pairing.getD (m₁ + j₁.val) 0 = i₁'.val := by
            rw [he1, hdj]; simp [finSumFinEquiv_apply_left]
          rw [hp]
          simp only [hi₁', ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdj]
          simp [finSumFinEquiv_apply_left]
        | inr j₁' =>
          have hp : b₁.pairing.getD (m₁ + j₁.val) 0 = m₁ + j₁'.val := by
            rw [he1, hdj]; simp [finSumFinEquiv_apply_right]
          have hnot : ¬ (m₁ + j₁'.val < m₁) := by omega
          rw [hp]
          simp only [hnot, ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdj]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
      | inr j₂ =>
        have hxval : (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j₂)) :
            Fin (m₁ + m₂) ⊕ Fin (n₁ + n₂))).val = (m₁ + m₂) + (n₁ + j₂.val) := by
          simp [finSumFinEquiv_apply_right]
        have hc1 : ¬ ((m₁ + m₂) + (n₁ + j₂.val) < m₁) := by omega
        have hc2 : ¬ ((m₁ + m₂) + (n₁ + j₂.val) < m₁ + m₂) := by omega
        have hc3 : ¬ ((m₁ + m₂) + (n₁ + j₂.val) < (m₁ + m₂) + n₁) := by omega
        have hsub : m₂ + ((m₁ + m₂) + (n₁ + j₂.val) - ((m₁ + m₂) + n₁)) = m₂ + j₂.val := by omega
        rw [hxval]
        simp only [hc1, hc2, hc3, hsub, ↓reduceIte]
        have he2 := h₂.entry (finSumFinEquiv (Sum.inr j₂))
        rw [Equiv.symm_apply_apply] at he2
        have he2_val : (finSumFinEquiv (Sum.inr j₂ : Fin m₂ ⊕ Fin n₂)).val = m₂ + j₂.val := by
          simp [finSumFinEquiv_apply_right]
        rw [he2_val] at he2
        cases hdj : d₂.inv (Sum.inr j₂) with
        | inl i₂' =>
          have hi₂' := i₂'.isLt
          have hp : b₂.pairing.getD (m₂ + j₂.val) 0 = i₂'.val := by
            rw [he2, hdj]; simp [finSumFinEquiv_apply_left]
          rw [hp]
          simp only [hi₂', ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdj]
          simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
        | inr j₂' =>
          have hp : b₂.pairing.getD (m₂ + j₂.val) 0 = m₂ + j₂'.val := by
            rw [he2, hdj]; simp [finSumFinEquiv_apply_right]
          have hnot : ¬ (m₂ + j₂'.val < m₂) := by omega
          rw [hp]
          simp only [hnot, ↓reduceIte]
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, hsplit,
            BrauerDiagram.sumSplit, hdj]
          simp [finSumFinEquiv_apply_right]; omega

private theorem glueNat_eq {m k l : ℕ} {b₁ b₂ : FlatBrauer}
    {d₁ : BrauerDiagram m k} {d₂ : BrauerDiagram k l}
    (h₁ : b₁.Represents d₁) (h₂ : b₂.Represents d₂)
    (x : Fin (m + l) ⊕ Fin (k + k)) :
    glueNat m k b₁.pairing b₂.pairing (Sum.map Fin.val Fin.val x) =
      Sum.map Fin.val Fin.val (BrauerDiagram.glueEquiv d₁ d₂ x) := by
  cases x with
  | inl ml =>
    obtain ⟨w, hw⟩ := finSumFinEquiv.surjective ml
    rw [← hw]
    cases w with
    | inl i =>
      have hi := i.isLt
      simp only [Sum.map_inl, glueNat, finSumFinEquiv_apply_left, Fin.val_castAdd, hi, ↓reduceIte]
      have he1 := h₁.entry (finSumFinEquiv (Sum.inl i))
      rw [Equiv.symm_apply_apply] at he1
      have he1_v : (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin k)).val = i.val := by
        simp [finSumFinEquiv_apply_left]
      rw [he1_v] at he1
      cases hdi : d₁.inv (Sum.inl i) with
      | inl i' =>
        have hi' := i'.isLt
        have hp : b₁.pairing.getD i.val 0 = i'.val := by
          rw [he1, hdi]; simp [finSumFinEquiv_apply_left]
        rw [hp]
        simp only [hi', ↓reduceIte]
        have hfl : (Fin.castAdd l i : Fin (m + l)) = finSumFinEquiv (Sum.inl i) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdi]
        simp [finSumFinEquiv_apply_left]
      | inr a =>
        have hp : b₁.pairing.getD i.val 0 = m + a.val := by
          rw [he1, hdi]; simp [finSumFinEquiv_apply_right]
        have hnot : ¬ (m + a.val < m) := by omega
        rw [hp]
        simp only [hnot, ↓reduceIte]
        have hfl : (Fin.castAdd l i : Fin (m + l)) = finSumFinEquiv (Sum.inl i) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, BrauerDiagram.flipU_inl, hdi]
        simp [finSumFinEquiv_apply_right]; omega
    | inr j =>
      have hc : ¬ (m + j.val < m) := by omega
      have hsub : k + (m + j.val - m) = k + j.val := by omega
      simp only [Sum.map_inl, glueNat, finSumFinEquiv_apply_right, Fin.val_natAdd, hc, hsub,
        ↓reduceIte]
      have he2 := h₂.entry (finSumFinEquiv (Sum.inr j))
      rw [Equiv.symm_apply_apply] at he2
      have he2_v : (finSumFinEquiv (Sum.inr j : Fin k ⊕ Fin l)).val = k + j.val := by
        simp [finSumFinEquiv_apply_right]
      rw [he2_v] at he2
      cases hdj : d₂.inv (Sum.inr j) with
      | inl b =>
        have hb := b.isLt
        have hp : b₂.pairing.getD (k + j.val) 0 = b.val := by
          rw [he2, hdj]; simp [finSumFinEquiv_apply_left]
        rw [hp]
        simp only [hb, ↓reduceIte]
        have hfl : (Fin.natAdd m j : Fin (m + l)) = finSumFinEquiv (Sum.inr j) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, BrauerDiagram.flipU_inr, hdj]
        simp [finSumFinEquiv_apply_left]
      | inr j' =>
        have hp : b₂.pairing.getD (k + j.val) 0 = k + j'.val := by
          rw [he2, hdj]; simp [finSumFinEquiv_apply_right]
        have hnot : ¬ (k + j'.val < k) := by omega
        rw [hp]
        simp only [hnot, ↓reduceIte]
        have hfl : (Fin.natAdd m j : Fin (m + l)) = finSumFinEquiv (Sum.inr j) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdj]
        simp [finSumFinEquiv_apply_right]
  | inr kk =>
    obtain ⟨w, hw⟩ := finSumFinEquiv.surjective kk
    rw [← hw]
    cases w with
    | inl a =>
      have ha := a.isLt
      simp only [Sum.map_inr, glueNat, finSumFinEquiv_apply_left, Fin.val_castAdd, ha, ↓reduceIte]
      have he1 := h₁.entry (finSumFinEquiv (Sum.inr a))
      rw [Equiv.symm_apply_apply] at he1
      have he1_v : (finSumFinEquiv (Sum.inr a : Fin m ⊕ Fin k)).val = m + a.val := by
        simp [finSumFinEquiv_apply_right]
      rw [he1_v] at he1
      cases hda : d₁.inv (Sum.inr a) with
      | inl i' =>
        have hi' := i'.isLt
        have hp : b₁.pairing.getD (m + a.val) 0 = i'.val := by
          rw [he1, hda]; simp [finSumFinEquiv_apply_left]
        rw [hp]
        simp only [hi', ↓reduceIte]
        have hfl : (Fin.castAdd k a : Fin (k + k)) = finSumFinEquiv (Sum.inl a) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hda]
        simp [finSumFinEquiv_apply_left]
      | inr a' =>
        have hp : b₁.pairing.getD (m + a.val) 0 = m + a'.val := by
          rw [he1, hda]; simp [finSumFinEquiv_apply_right]
        have hnot : ¬ (m + a'.val < m) := by omega
        rw [hp]
        simp only [hnot, ↓reduceIte]
        have hfl : (Fin.castAdd k a : Fin (k + k)) = finSumFinEquiv (Sum.inl a) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, BrauerDiagram.flipU_inl, hda]
        simp [finSumFinEquiv_apply_right]; omega
    | inr b =>
      have hc : ¬ (k + b.val < k) := by omega
      have hsub : k + b.val - k = b.val := by omega
      simp only [Sum.map_inr, glueNat, finSumFinEquiv_apply_right, Fin.val_natAdd, hc, hsub,
        ↓reduceIte]
      have he2 := h₂.entry (finSumFinEquiv (Sum.inl b))
      rw [Equiv.symm_apply_apply] at he2
      have he2_v : (finSumFinEquiv (Sum.inl b : Fin k ⊕ Fin l)).val = b.val := by
        simp [finSumFinEquiv_apply_left]
      rw [he2_v] at he2
      cases hdb : d₂.inv (Sum.inl b) with
      | inl b' =>
        have hb' := b'.isLt
        have hp : b₂.pairing.getD b.val 0 = b'.val := by
          rw [he2, hdb]; simp [finSumFinEquiv_apply_left]
        rw [hp]
        simp only [hb', ↓reduceIte]
        have hfl : (Fin.natAdd k b : Fin (k + k)) = finSumFinEquiv (Sum.inr b) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, BrauerDiagram.flipU_inr, hdb]
        simp [finSumFinEquiv_apply_left]
      | inr j' =>
        have hp : b₂.pairing.getD b.val 0 = k + j'.val := by
          rw [he2, hdb]; simp [finSumFinEquiv_apply_right]
        have hnot : ¬ (k + j'.val < k) := by omega
        rw [hp]
        simp only [hnot, ↓reduceIte]
        have hfl : (Fin.natAdd k b : Fin (k + k)) = finSumFinEquiv (Sum.inr b) := rfl
        rw [hfl]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdb]
        simp [finSumFinEquiv_apply_right]

private theorem followAuxNat_eq {m n u : ℕ} {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    (hg : ∀ x, g (Sum.map Fin.val Fin.val x) = Sum.map Fin.val Fin.val (e x)) :
    ∀ (fuel : ℕ) (x : Fin m ⊕ Fin u),
      followAuxNat g fuel (Sum.map Fin.val Fin.val x) =
        (FreeTracedBij.followAux e fuel x).map Fin.val
  | 0, _ => rfl
  | fuel + 1, x => by
    simp only [followAuxNat, FreeTracedBij.followAux, hg x]
    cases e x with
    | inl y => rfl
    | inr v => exact followAuxNat_eq hg fuel (Sum.inr v)

private theorem iterUNat_eq {m n u : ℕ} {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    (hg : ∀ x, g (Sum.map Fin.val Fin.val x) = Sum.map Fin.val Fin.val (e x)) :
    ∀ (fuel : ℕ) (v : Fin u),
      iterUNat g fuel v.val = (FreeTracedBij.iterU e fuel v).map Fin.val
  | 0, _ => rfl
  | fuel + 1, v => by
    simp only [iterUNat, FreeTracedBij.iterU]
    have hgv := hg (Sum.inr v)
    simp only [Sum.map_inr] at hgv
    rw [hgv]
    cases e (Sum.inr v) with
    | inl _ => rfl
    | inr w => exact iterUNat_eq hg fuel w

private theorem isCycleVertexNat_eq {m n u : ℕ} {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    (hg : ∀ x, g (Sum.map Fin.val Fin.val x) = Sum.map Fin.val Fin.val (e x)) (v : Fin u) :
    isCycleVertexNat g u v.val = FreeTracedBij.isCycleVertex e v := by
  simp [isCycleVertexNat, FreeTracedBij.isCycleVertex, iterUNat_eq hg u v]

private theorem isCycleMinNat_eq {m n u : ℕ} {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    (hg : ∀ x, g (Sum.map Fin.val Fin.val x) = Sum.map Fin.val Fin.val (e x)) (v : Fin u) :
    isCycleMinNat g u v.val = FreeTracedBij.isCycleMin e v := by
  simp only [isCycleMinNat, FreeTracedBij.isCycleMin, isCycleVertexNat_eq hg v]
  congr 1
  have hrange : List.range u = (List.finRange u).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hrange, List.all_map]
  congr 1
  funext k
  simp only [Function.comp_apply, iterUNat_eq hg k.val v]
  cases FreeTracedBij.iterU e k.val v <;> rfl

private theorem countCyclesNat_eq {m n u : ℕ} {g : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    {e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u}
    (hg : ∀ x, g (Sum.map Fin.val Fin.val x) = Sum.map Fin.val Fin.val (e x)) :
    countCyclesNat g u = FreeTracedBij.countCycles e := by
  unfold countCyclesNat FreeTracedBij.countCycles
  have hrange : List.range u = (List.finRange u).map Fin.val := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  rw [hrange, List.filter_map, List.length_map]
  have hfn : ((fun v => isCycleMinNat g u v) ∘ Fin.val) = FreeTracedBij.isCycleMin e := by
    funext v; exact isCycleMinNat_eq hg v
  rw [hfn]
  have hcard :
      (Finset.univ.filter (fun v : Fin u => FreeTracedBij.isCycleMin e v = true)).card =
        ((List.finRange u).filter (FreeTracedBij.isCycleMin e)).length := by
    have huniv : (Finset.univ : Finset (Fin u)) = (List.finRange u).toFinset := by
      ext v; simp
    rw [huniv, ← List.toFinset_filter, List.toFinset_card_of_nodup]
    exact (List.nodup_finRange u).filter _
  exact hcard.symm

private theorem comp_represents {m k l : ℕ} {b₁ b₂ : FlatBrauer}
    {d₁ : BrauerDiagram m k} {d₂ : BrauerDiagram k l}
    (h₁ : b₁.Represents d₁) (h₂ : b₂.Represents d₂) :
    (comp m k l b₁ b₂).Represents (BrauerDiagram.comp d₁ d₂) where
  len := by simp [comp]
  loops := by
    simp only [comp, BrauerDiagram.comp, h₁.loops, h₂.loops]
    rw [countCyclesNat_eq (glueNat_eq h₁ h₂)]
  entry x := by
    simp only [comp, getD_map_range x.isLt, BrauerDiagram.comp, Equiv.trans_apply,
      Equiv.apply_symm_apply]
    have hfol := followAuxNat_eq (glueNat_eq h₁ h₂) (k + k + 1) (Sum.inl x)
    simp only [Sum.map_inl] at hfol
    rw [hfol]
    have hsome : (FreeTracedBij.followAux (BrauerDiagram.glueEquiv d₁ d₂) (k + k + 1)
        (Sum.inl x)).isSome := FreeTracedBij.followAux_isSome _ x
    have hget : FreeTracedBij.followAux (BrauerDiagram.glueEquiv d₁ d₂) (k + k + 1) (Sum.inl x) =
        some (FreeTracedBij.traceEquiv (BrauerDiagram.glueEquiv d₁ d₂) x) :=
      (Option.some_get hsome).symm
    rw [hget]
    rfl

end FlatBrauer

namespace BrauerExpr

/-- Pure computable evaluator for `BrauerExpr`, returning a flat pairing table and loop count
with zero dependent proof terms. -/
def evalBrauer : {m n : ℕ} → BrauerExpr m n → FlatBrauer
  | _, _, .id n => FlatBrauer.halfSwap n
  | _, _, .comp (m := m) (k := k) (n := l) f g =>
      FlatBrauer.comp m k l f.evalBrauer g.evalBrauer
  | _, _, .tensor (m₁ := m₁) (n₁ := n₁) (m₂ := m₂) (n₂ := n₂) f g =>
      FlatBrauer.tensor m₁ n₁ m₂ n₂ f.evalBrauer g.evalBrauer
  | _, _, .braid m n => FlatBrauer.braid m n
  | _, _, .cast _ _ f => f.evalBrauer
  | _, _, .cup => FlatBrauer.halfSwap 1
  | _, _, .cap => FlatBrauer.halfSwap 1
  | _, _, .cupN n => FlatBrauer.halfSwap n
  | _, _, .capN n => FlatBrauer.halfSwap n

/-- `evalBrauer` faithfully computes the semantic `BrauerDiagram` of any `BrauerExpr`. -/
theorem evalBrauer_represents :
    ∀ {m n : ℕ} (e : BrauerExpr m n), e.evalBrauer.Represents e.evalDiagram
  | _, _, .id n => FlatBrauer.id_represents n
  | _, _, .comp f g =>
      FlatBrauer.comp_represents (evalBrauer_represents f) (evalBrauer_represents g)
  | _, _, .tensor f g =>
      FlatBrauer.tensor_represents (evalBrauer_represents f) (evalBrauer_represents g)
  | _, _, .braid m n => FlatBrauer.braid_represents m n
  | _, _, .cast hm hn f => by
      subst hm; subst hn
      exact evalBrauer_represents f
  | _, _, .cup => FlatBrauer.cup_represents
  | _, _, .cap => FlatBrauer.cap_represents
  | _, _, .cupN n => FlatBrauer.cupN_represents n
  | _, _, .capN n => FlatBrauer.capN_represents n

/-- Computable Boolean equality test for `BrauerExpr`s via `evalBrauer`. -/
def eqBrauer {m n : ℕ} (e₁ e₂ : BrauerExpr m n) : Bool :=
  decide (e₁.evalBrauer = e₂.evalBrauer)

/-- **Computable reflective soundness**: if `eqBrauer e₁ e₂ = true` (discharged purely by kernel
`rfl`, never `native_decide`), then `e₁.denote P = e₂.denote P` in every `SelfDualPROP P`. -/
theorem sound (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} (e₁ e₂ : BrauerExpr m n)
    (h : eqBrauer e₁ e₂ = true) :
    e₁.denote P = e₂.denote P := by
  rw [denote_eq_elim P e₁, denote_eq_elim P e₂]
  congr 1
  exact FlatBrauer.Represents.eq_of_eq (evalBrauer_represents e₁) (evalBrauer_represents e₂)
    (of_decide_eq_true h)

/-! ### Reification Proof Combinators -/

theorem sound_of_eq (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : BrauerExpr m n) (h₁ : lhs = e₁.denote P) (h₂ : rhs = e₂.denote P)
    (heq : eqBrauer e₁ e₂ = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound P e₁ e₂ heq

theorem comp_congr (P : PROP.{u}) [SelfDualPROP P] {m k n : ℕ} {f : P.Hom m k} {g : P.Hom k n}
    {ef : BrauerExpr m k} {eg : BrauerExpr k n}
    (hf : f = ef.denote P) (hg : g = eg.denote P) :
    P.comp f g = (BrauerExpr.comp ef eg).denote P := by
  rw [hf, hg]; rfl

theorem tensor_congr (P : PROP.{u}) [SelfDualPROP P] {m₁ n₁ m₂ n₂ : ℕ}
    {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : BrauerExpr m₁ n₁} {eg : BrauerExpr m₂ n₂}
    (hf : f = ef.denote P) (hg : g = eg.denote P) :
    P.tensor f g = (BrauerExpr.tensor ef eg).denote P := by
  rw [hf, hg]; rfl

theorem cast_congr (P : PROP.{u}) [SelfDualPROP P] {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : BrauerExpr m₁ n₁} (hf : f = ef.denote P) :
    homCast hm hn f = (BrauerExpr.cast hm hn ef).denote P := by
  rw [hf]; rfl

theorem dagger_congr (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D]
    {m n : ℕ} {f : D.Hom m n} {ef : BrauerExpr m n}
    (hf : f = ef.denote D.toPROP) :
    D.dagger f = ef.inv.denote D.toPROP := by
  rw [hf, dagger_denote]

theorem eqToHom_eq_denote {P : PROP.{u}} [SelfDualPROP P] {X Y : P.Obj} (h : X = Y) :
    (eqToHom h : P.Hom X.val Y.val) =
      (BrauerExpr.cast (congrArg PROP.Obj.val h).symm rfl (BrauerExpr.id Y.val)).denote P := by
  subst h; rfl

theorem associator_hom_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X Y Z : P.Obj) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      (BrauerExpr.cast (Nat.add_assoc X.val Y.val Z.val).symm rfl
        (BrauerExpr.id (X.val + (Y.val + Z.val)))).denote P := by
  rw [PROP.associator_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val))

theorem associator_inv_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X Y Z : P.Obj) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      (BrauerExpr.cast (Nat.add_assoc X.val Y.val Z.val) rfl
        (BrauerExpr.id (X.val + Y.val + Z.val))).denote P := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm

theorem leftUnitor_hom_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X : P.Obj) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      (BrauerExpr.cast (Nat.zero_add X.val).symm rfl (BrauerExpr.id X.val)).denote P := by
  rw [PROP.leftUnitor_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.zero_add X.val))

theorem leftUnitor_inv_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X : P.Obj) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      (BrauerExpr.cast (Nat.zero_add X.val) rfl (BrauerExpr.id (0 + X.val))).denote P := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.zero_add X.val)).symm

theorem rightUnitor_hom_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X : P.Obj) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      (BrauerExpr.cast (Nat.add_zero X.val).symm rfl (BrauerExpr.id X.val)).denote P := by
  rw [PROP.rightUnitor_eqToIso]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_zero X.val))

theorem rightUnitor_inv_eq_denote {P : PROP.{u}} [SelfDualPROP P] (X : P.Obj) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      (BrauerExpr.cast (Nat.add_zero X.val) rfl (BrauerExpr.id (X.val + 0))).denote P := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote (PROP.obj_ext P (Nat.add_zero X.val)).symm

theorem whiskerLeft_congr {P : PROP.{u}} [SelfDualPROP P] (X : P.Obj) {Y Z : P.Obj}
    {f : Y ⟶ Z} {ef : BrauerExpr Y.val Z.val}
    (hf : (f : P.Hom Y.val Z.val) = ef.denote P) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) =
      (BrauerExpr.tensor (BrauerExpr.id X.val) ef).denote P := by
  change P.tensor (P.id X.val) f = P.tensor (P.id X.val) (ef.denote P)
  rw [hf]

theorem whiskerRight_congr {P : PROP.{u}} [SelfDualPROP P] {X Y : P.Obj}
    {f : X ⟶ Y} (Z : P.Obj) {ef : BrauerExpr X.val Y.val}
    (hf : (f : P.Hom X.val Y.val) = ef.denote P) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) =
      (BrauerExpr.tensor ef (BrauerExpr.id Z.val)).denote P := by
  change P.tensor f (P.id Z.val) = P.tensor (ef.denote P) (P.id Z.val)
  rw [hf]

end BrauerExpr

end CoherenceTheorems

end

/-! ### `MetaM` Reifier and `brauer_wire` / `bend_wires` Tactics -/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems

namespace CoherenceTheorems.BrauerWire

/-- Extract the underlying `ℕ` arity of an expression `x : P.Obj`, simplifying `⟨n⟩`, `𝟙_ _`,
and `X ⊗ Y` into clean `ℕ` arithmetic so `BrauerExpr.evalBrauer` reduces cleanly. -/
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
  throwError "brauer_wire: target morphism type `{ty}` is not in a PROP"

/-- Result of reifying a Brauer morphism `e : P.Hom m n`: endpoints `m, n`,
`ast : BrauerExpr m n`, and proof `pf : e = ast.denote P`. -/
structure ReifyResult where
  m : Expr
  n : Expr
  ast : Expr
  pf : Expr

/-- Reify a pure Brauer wiring morphism `e` in `SelfDualPROP P` into a `BrauerExpr` and proof. -/
partial def reifyBrauer (P instSD : Expr) (u : Level) (e : Expr) (depth : ℕ := 64) :
    MetaM ReifyResult := do
  if depth == 0 then
    throwError "brauer_wire: recursion limit reached while reifying `{e}`"
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifyBrauer P instSD u (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifyBrauer P instSD u e.headBeta (depth - 1)
  -- Handle `Iso.hom` / `Iso.inv` projections on braiding, associator, and unitors first.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``BrauerExpr.braid) m n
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
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mR mL mR mR hSymm hRefl
        (mkApp (mkConst ``BrauerExpr.id) mR)
      let pf ← mkAppOptM ``BrauerExpr.associator_hom_eq_denote
        #[some P, some instSD, some X, some Y, some Z]
      return { m := mL, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``BrauerExpr.id) mx)
      let pf ← mkAppOptM ``BrauerExpr.leftUnitor_hom_eq_denote #[some P, some instSD, some X]
      return { m := mL, n := mx, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``BrauerExpr.id) mx)
      let pf ← mkAppOptM ``BrauerExpr.rightUnitor_hom_eq_denote #[some P, some instSD, some X]
      return { m := mL, n := mx, ast, pf }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``BrauerExpr.braid) n m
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
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mL mR mL mL hAssoc hRefl
        (mkApp (mkConst ``BrauerExpr.id) mL)
      let pf ← mkAppOptM ``BrauerExpr.associator_inv_eq_denote
        #[some P, some instSD, some X, some Y, some Z]
      return { m := mR, n := mL, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``BrauerExpr.id) mR)
      let pf ← mkAppOptM ``BrauerExpr.leftUnitor_inv_eq_denote #[some P, some instSD, some X]
      return { m := mx, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``BrauerExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``BrauerExpr.id) mR)
      let pf ← mkAppOptM ``BrauerExpr.rightUnitor_inv_eq_denote #[some P, some instSD, some X]
      return { m := mx, n := mR, ast, pf }
    | _ => pure ()
  | _ => pure ()
  -- Handle core PROP, SelfDualPROP, CategoryTheory, MonoidalCategory, SelfDualCompact, and Dagger.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, n]) =>
    let ast := mkApp (mkConst ``BrauerExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp (mkConst ``BrauerExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``SelfDualPROP.cup, #[_, _]) =>
    let ast := mkConst ``BrauerExpr.cup
    let pf ← mkEqRefl e
    return { m := mkNatLit 0, n := mkNatLit 2, ast, pf }
  | (``SelfDualPROP.cap, #[_, _]) =>
    let ast := mkConst ``BrauerExpr.cap
    let pf ← mkEqRefl e
    return { m := mkNatLit 2, n := mkNatLit 0, ast, pf }
  | (``SelfDualPROP.cupN, #[_, _, n]) =>
    let ast := mkApp (mkConst ``BrauerExpr.cupN) n
    let pf ← mkEqRefl e
    let nn ← mkAppM ``HAdd.hAdd #[n, n]
    return { m := mkNatLit 0, n := nn, ast, pf }
  | (``SelfDualPROP.capN, #[_, _, n]) =>
    let ast := mkApp (mkConst ``BrauerExpr.capN) n
    let pf ← mkEqRefl e
    let nn ← mkAppM ``HAdd.hAdd #[n, n]
    return { m := nn, n := mkNatLit 0, ast, pf }
  | (``SelfDualCompactCategory.cup, #[_, _, _, _, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp (mkConst ``BrauerExpr.cupN) n
    let pf ← mkEqRefl e
    let nn ← mkAppM ``HAdd.hAdd #[n, n]
    return { m := mkNatLit 0, n := nn, ast, pf }
  | (``SelfDualCompactCategory.cap, #[_, _, _, _, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp (mkConst ``BrauerExpr.capN) n
    let pf ← mkEqRefl e
    let nn ← mkAppM ``HAdd.hAdd #[n, n]
    return { m := nn, n := mkNatLit 0, ast, pf }
  | (``PROP.comp, #[_, m, k, n, f, g]) =>
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let rg ← reifyBrauer P instSD u g (depth - 1)
    let ast := mkApp5 (mkConst ``BrauerExpr.comp) m k n rf.ast rg.ast
    let pf ← mkAppOptM ``BrauerExpr.comp_congr
      #[some P, some instSD, some m, some k, some n, some f, some g, some rf.ast, some rg.ast,
        some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``CategoryStruct.comp, #[_, _, X, Y, Z, f, g]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let mz ← objValExpr Z
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let rg ← reifyBrauer P instSD u g (depth - 1)
    let ast := mkApp5 (mkConst ``BrauerExpr.comp) mx my mz rf.ast rg.ast
    let pf ← mkAppOptM ``BrauerExpr.comp_congr
      #[some P, some instSD, some mx, some my, some mz, some f, some g, some rf.ast, some rg.ast,
        some rf.pf, some rg.pf]
    return { m := mx, n := mz, ast, pf }
  | (``PROP.tensor, #[_, m₁, n₁, m₂, n₂, f, g]) =>
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let rg ← reifyBrauer P instSD u g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[m₁, m₂]
    let n ← mkAppM ``HAdd.hAdd #[n₁, n₂]
    let ast := mkApp6 (mkConst ``BrauerExpr.tensor) m₁ n₁ m₂ n₂ rf.ast rg.ast
    let pf ← mkAppOptM ``BrauerExpr.tensor_congr
      #[some P, some instSD, some m₁, some n₁, some m₂, some n₂, some f, some g, some rf.ast,
        some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, X₁, Y₁, X₂, Y₂, _, f, g]) =>
    let m₁ ← objValExpr X₁
    let n₁ ← objValExpr Y₁
    let m₂ ← objValExpr X₂
    let n₂ ← objValExpr Y₂
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let rg ← reifyBrauer P instSD u g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[m₁, m₂]
    let n ← mkAppM ``HAdd.hAdd #[n₁, n₂]
    let ast := mkApp6 (mkConst ``BrauerExpr.tensor) m₁ n₁ m₂ n₂ rf.ast rg.ast
    let pf ← mkAppOptM ``BrauerExpr.tensor_congr
      #[some P, some instSD, some m₁, some n₁, some m₂, some n₂, some f, some g, some rf.ast,
        some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let mz ← objValExpr Z
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[mx, my]
    let n ← mkAppM ``HAdd.hAdd #[mx, mz]
    let ast := mkApp6 (mkConst ``BrauerExpr.tensor) mx mx my mz
      (mkApp (mkConst ``BrauerExpr.id) mx) rf.ast
    let pf ← mkAppOptM ``BrauerExpr.whiskerLeft_congr
      #[some P, some instSD, some X, some Y, some Z, some f, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let mz ← objValExpr Z
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[mx, mz]
    let n ← mkAppM ``HAdd.hAdd #[my, mz]
    let ast := mkApp6 (mkConst ``BrauerExpr.tensor) mx my mz mz
      rf.ast (mkApp (mkConst ``BrauerExpr.id) mz)
    let pf ← mkAppOptM ``BrauerExpr.whiskerRight_congr
      #[some P, some instSD, some X, some Y, some f, some Z, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``PROP.braid, #[_, m, n]) =>
    let ast := mkApp2 (mkConst ``BrauerExpr.braid) m n
    let pf ← mkEqRefl e
    let mn ← mkAppM ``HAdd.hAdd #[m, n]
    let nm ← mkAppM ``HAdd.hAdd #[n, m]
    return { m := mn, n := nm, ast, pf }
  | (``homCast, #[_, m₁, m₂, n₁, n₂, hm, hn, f]) =>
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let ast := mkApp7 (mkConst ``BrauerExpr.cast) m₁ m₂ n₁ n₂ hm hn rf.ast
    let pf ← mkAppOptM ``BrauerExpr.cast_congr
      #[some P, some instSD, some m₁, some m₂, some n₁, some n₂, some hm, some hn, some f,
        some rf.ast, some rf.pf]
    return { m := m₂, n := n₂, ast, pf }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, h]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let hVal ← mkAppM ``congrArg #[mkApp (mkConst ``PROP.Obj.val [u]) P, h]
    let hSymm ← mkAppM ``Eq.symm #[hVal]
    let hRefl ← mkEqRefl my
    let ast := mkApp7 (mkConst ``BrauerExpr.cast) my mx my my hSymm hRefl
      (mkApp (mkConst ``BrauerExpr.id) my)
    let pf ← mkAppOptM ``BrauerExpr.eqToHom_eq_denote
      #[some P, some instSD, some X, some Y, some h]
    return { m := mx, n := my, ast, pf }
  | (``DaggerPROP.dagger, #[D, m, n, f]) =>
    let instSDD ← synthInstance (mkApp2 (mkConst ``SelfDualDaggerPROP [u]) D instSD)
    let rf ← reifyBrauer P instSD u f (depth - 1)
    let ast := mkApp3 (mkConst ``BrauerExpr.inv) m n rf.ast
    let pf ← mkAppOptM ``BrauerExpr.dagger_congr
      #[some D, some instSD, some instSDD, some m, some n, some f, some rf.ast, some rf.pf]
    return { m := n, n := m, ast, pf }
  | (``DaggerCategory.dagger, #[_, _, inst, X, Y, f]) =>
    let instWhnf ← whnfR inst
    match instWhnf.getAppFnArgs with
    | (``DaggerPROP.instDaggerCategoryObj, #[D]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let instSDD ← synthInstance (mkApp2 (mkConst ``SelfDualDaggerPROP [u]) D instSD)
      let rf ← reifyBrauer P instSD u f (depth - 1)
      let ast := mkApp3 (mkConst ``BrauerExpr.inv) m n rf.ast
      let pf ← mkAppOptM ``BrauerExpr.dagger_congr
        #[some D, some instSD, some instSDD, some m, some n, some f, some rf.ast, some rf.pf]
      return { m := n, n := m, ast, pf }
    | _ =>
      if let some e' ← unfoldDefinition? e then
        reifyBrauer P instSD u e' (depth - 1)
      else
        throwError "brauer_wire: unsupported dagger instance `{inst}` in `{e}`"
  | _ =>
    -- Controlled delta-unfold fallback for Brauer macros such as `SelfDualPROP.loop`,
    -- `SelfDualPROP.loopPow`, `SelfDualPROP.cups`, `SelfDualPROP.caps`, and
    -- `SelfDualCompactCategory.transpose` (`fᵀ`).
    if let some e' ← unfoldDefinition? e then
      reifyBrauer P instSD u e' (depth - 1)
    else
      throwError "brauer_wire: cannot reify `{e}` as a pure Brauer wiring morphism"

/-- Core `TacticM` implementation of `brauer_wire` and `bend_wires`. -/
def brauerWireTac : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← goal.getType
    let target ← instantiateMVars target
    let some (ty, lhs, rhs) := target.eq?
      | throwError "brauer_wire: goal must be an equality of Brauer morphisms, got `{target}`"
    let (u, P, m, n) ← extractPROPAndEndpoints ty
    let instSD ← synthInstance (mkApp (mkConst ``SelfDualPROP [u]) P)
    let r₁ ← reifyBrauer P instSD u lhs
    let r₂ ← reifyBrauer P instSD u rhs
    let e₁ := r₁.ast
    let e₂ := r₂.ast
    let checkExpr := mkApp4 (mkConst ``BrauerExpr.eqBrauer) m n e₁ e₂
    let trueExpr := mkConst ``Bool.true
    if ← isDefEq checkExpr trueExpr then
      let reflTrue ← mkEqRefl trueExpr
      let proof ← mkAppOptM ``BrauerExpr.sound_of_eq
        #[some P, some instSD, some m, some n, some lhs, some rhs, some e₁, some e₂,
          some r₁.pf, some r₂.pf, some reflTrue]
      goal.assign proof
    else
      throwError "brauer_wire: Brauer diagrams are not equal (or wire counts are not concrete)"

/-- Reflective decision procedure for pure Brauer wiring equalities in any `SelfDualPROP`
or `SelfDualDaggerPROP`.

Closes goals built from identities, compositions, tensor products, whiskering, braidings,
associators, unitors, `homCast`/`eqToHom`, cups, caps, scalar loops, transposes (`fᵀ`),
and daggers (`†`). Discharged purely by kernel `rfl` on `BrauerExpr.eqBrauer` (zero
`native_decide`, zero extra axioms). -/
elab "brauer_wire" : tactic => brauerWireTac

/-- Alias for `brauer_wire`: yanks and bends wires in any `SelfDualPROP` or
`SelfDualDaggerPROP`. -/
elab "bend_wires" : tactic => brauerWireTac

end CoherenceTheorems.BrauerWire

end

/-! ### Verification Examples -/

section BrauerWireExamples

open CategoryTheory MonoidalCategory BraidedCategory CoherenceTheorems
open scoped SelfDualCompactCategory

namespace CoherenceTheorems.BrauerWireExamples

universe u

/-- Example 1a: Left and right snake equations in raw `SelfDualPROP` syntax. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.tensor (P.id 1) (SelfDualPROP.cup (P := P)) : P.Hom 1 3)
      (P.tensor (SelfDualPROP.cap (P := P)) (P.id 1) : P.Hom 3 1) = P.id 1 := by
  brauer_wire

/-- Example 1b: Right snake equation in `P.Obj` Mathlib syntax. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    SelfDualCompactCategory.cup (⟨1⟩ : P.Obj) ▷ (⟨1⟩ : P.Obj) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ : P.Obj) ◁ SelfDualCompactCategory.cap (⟨1⟩ : P.Obj) =
      (λ_ (⟨1⟩ : P.Obj)).hom ≫ (ρ_ (⟨1⟩ : P.Obj)).inv := by
  bend_wires

/-- Example 2: Cap symmetry `β_ ≫ cap = cap`. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫ SelfDualCompactCategory.cap (⟨1⟩ : P.Obj) =
      SelfDualCompactCategory.cap (⟨1⟩ : P.Obj) := by
  brauer_wire

/-- Example 3: Double transpose `(fᵀ)ᵀ = f` on a 2-wire braiding morphism. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    (((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom)ᵀ)ᵀ = (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom := by
  brauer_wire

/-- Example 4: Scalar loop counting — two parallel loops equal two sequential loops. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    P.tensor (P.comp (SelfDualPROP.cup (P := P)) SelfDualPROP.cap)
        (P.comp (SelfDualPROP.cup (P := P)) SelfDualPROP.cap) =
      P.comp (P.comp (SelfDualPROP.cup (P := P)) SelfDualPROP.cap)
        (P.comp (SelfDualPROP.cup (P := P)) SelfDualPROP.cap) := by
  brauer_wire

/-- Example 5: 3-wire teleportation / wire yanking across a braiding. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.tensor (P.id 1) (SelfDualPROP.cup (P := P)) : P.Hom 1 3)
      (P.comp (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3)
        (P.tensor (SelfDualPROP.cap (P := P)) (P.id 1) : P.Hom 3 1)) = P.id 1 := by
  bend_wires

/-- Example 6: 4-wire double snake / wire yanking on `⟨2⟩`. -/
example (P : PROP.{u}) [SelfDualPROP P] :
    (⟨2⟩ : P.Obj) ◁ SelfDualCompactCategory.cup (⟨2⟩ : P.Obj) ≫
      (α_ (⟨2⟩ : P.Obj) ⟨2⟩ ⟨2⟩).inv ≫
      SelfDualCompactCategory.cap (⟨2⟩ : P.Obj) ▷ (⟨2⟩ : P.Obj) =
      (ρ_ (⟨2⟩ : P.Obj)).hom ≫ (λ_ (⟨2⟩ : P.Obj)).inv := by
  brauer_wire

/-- Example 7: Dagger of cup/cap circuits in any `SelfDualDaggerPROP`. -/
example (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D] :
    D.dagger (D.comp (D.tensor (D.id 1) (SelfDualPROP.cup (P := D.toPROP)) : D.Hom 1 3)
        (D.tensor (D.braid 1 1) (D.id 1) : D.Hom 3 3)) =
      D.comp (D.tensor (D.braid 1 1) (D.id 1) : D.Hom 3 3)
        (D.tensor (D.id 1) (SelfDualPROP.cap (P := D.toPROP)) : D.Hom 3 1) := by
  brauer_wire

/-- Example 8: Quantum teleportation identity with `†` in `D.toPROP.Obj` syntax. -/
example (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D] :
    (ρ_ (⟨1⟩ : D.toPROP.Obj)).inv ≫
      (⟨1⟩ : D.toPROP.Obj) ◁ SelfDualCompactCategory.cup (⟨1⟩ : D.toPROP.Obj) ≫
      (α_ (⟨1⟩ : D.toPROP.Obj) ⟨1⟩ ⟨1⟩).inv ≫
      (SelfDualCompactCategory.cup (⟨1⟩ : D.toPROP.Obj))† ▷ (⟨1⟩ : D.toPROP.Obj) ≫
      (λ_ (⟨1⟩ : D.toPROP.Obj)).hom = 𝟙 (⟨1⟩ : D.toPROP.Obj) := by
  brauer_wire

end CoherenceTheorems.BrauerWireExamples

end BrauerWireExamples
