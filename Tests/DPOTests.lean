/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO
public import CoherenceTheorems.Syntax.InteractingHopf.Span

/-!
# Dogfood Test Suite for BGKSZ DPOI Tactics (`dpo_iso`, `dpo_matches`, `dpo_prove`, `dpo_rw`)

Validates the reflective BGKSZ DPOI tactic suite across:
1. `dpo_iso` (0-step hypergraph isomorphism modulo SMC + compact-closed cup/cap + special
   commutative Frobenius) on both raw `P.Hom m n` and Mathlib categorical `P.Obj` expressions.
2. `dpo_matches` (axiom match discovery, matched generator labels, and convexity diagnostics).
3. `dpo_prove` (single-step and multi-step bidirectional DPOI rewrite chains certified purely
   in Lean's kernel via `rfl`, zero `native_decide`).
4. Real multi-generator `InteractingHopf` (`Syntax.IHSp R`) diagrammatic identities
   (`g_bδ_cap_eq_c`, `blackCup_slide_scale`, `c_wμ_eq`, `g_wη_eq_cup_c`).
5. Native `DaggerPROP` pushing, interactive single-step `dpo_rw`, and oriented priority search.
6. Phase-decorated open hypergraphs (`PhaseFrobInPROP M P`) over arbitrary `[AddCommMonoid M]`
   with zero `[DecidableEq M]` and automatic ZX-style spider phase splitting.
7. Colored / symbolic-arity (`∀ m n k : ℕ`) thick-wire Frobenius, `cupN`/`capN`, and mixed
   concrete-and-symbolic diagrams.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory
open CoherenceTheorems CoherenceTheorems.Syntax

namespace CoherenceTheorems.Tests.DPO

universe u

/-! ### Section 1: `dpo_iso` — Multi-Generator SMC + Compact-Closed + Frobenius Isomorphisms -/

/-- Naturality of braiding with two arbitrary multi-arity generators `f : 2 → 1` and `g : 1 → 2`. -/
theorem dpo_iso_braid_natural {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f : P.Hom 2 1) (g : P.Hom 1 2) :
    P.comp (P.tensor f g) (P.braid 1 2) =
      P.comp (P.braid 2 1) (P.tensor g f) := by
  dpo_iso

/-- Generator sliding across a Frobenius merge modulo braiding symmetry. -/
theorem dpo_iso_gen_frob_comm {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f : P.Hom 1 1) :
    P.comp (P.tensor (P.id 1) f) F.μ =
      P.comp (P.braid 1 1) (P.comp (P.tensor f (P.id 1)) F.μ) := by
  dpo_iso

/-- Bending an arbitrary generator `f : 1 → 1` through a Frobenius cup/cap snake. -/
theorem dpo_iso_gen_snake {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f : P.Hom 1 1) :
    P.comp (m := 1) (n := 3) (k := 1)
      (P.tensor (m₁ := 1) (n₁ := 1) (m₂ := 0) (n₂ := 2) (P.id 1) F.toSelfDualPROP.cup)
      (P.comp (m := 3) (n := 3) (k := 1)
        (P.tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (P.tensor (P.id 1) f) (P.id 1))
        (P.tensor (m₁ := 2) (n₁ := 0) (m₂ := 1) (n₂ := 1) F.toSelfDualPROP.cap (P.id 1))) =
      P.comp (m := 1) (n := 3) (k := 1)
        (P.tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1) F.toSelfDualPROP.cup (P.id 1))
        (P.comp (m := 3) (n := 3) (k := 1)
          (P.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 2)
            (P.id 1) (P.tensor f (P.id 1)))
          (P.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0) (P.id 1) F.toSelfDualPROP.cap)) := by
  dpo_iso

/-- Multi-generator spider fusion: attaching generators `f, g` to a decomposed Frobenius spider. -/
theorem dpo_iso_multi_gen_spider {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f : P.Hom 1 1) (g : P.Hom 1 1) :
    P.comp (P.tensor f g) (P.comp F.μ F.δ) =
      P.comp (m := 2) (n := 3) (k := 2)
        (P.tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (P.comp f F.δ) g)
        (P.tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) (P.id 1) F.μ) := by
  dpo_iso

/-- Categorical `P.Obj` syntax (`𝟙`, `≫`, `⊗ₘ`, `◁`, `▷`, `(β_ _ _).hom`, associators). -/
theorem dpo_iso_obj_syntax {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) (g : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) :
    ((f ⊗ₘ g) ≫ (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩ ⊗ ⟨1⟩) =
      (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫ (g ⊗ₘ f) := by
  dpo_iso

/-! ### Section 2: `dpo_matches` — Match Discovery & Convexity Diagnostics -/

/-- info:
LHS (3 verts, 2 edges): 4 DPOI match(es):
  • h (→, convex): matches edge#0[f], edge#1[g] (result: 1 verts, 0 edges)
  • h (←, convex): matches (wire/spider at [v#0]) (result: 4 verts, 4 edges)
  • h (←, convex): matches (wire/spider at [v#1]) (result: 4 verts, 4 edges)
  • h (←, convex): matches (wire/spider at [v#2]) (result: 4 verts, 4 edges)
RHS (1 verts, 0 edges): 1 DPOI match(es):
  • h (←, convex): matches (wire/spider at [v#0]) (result: 2 verts, 2 edges)
-/
#guard_msgs in
set_option linter.unusedTactic false in
theorem dpo_matches_and_prove_demo {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f g : P.Hom 1 1) (h : P.comp f g = P.id 1) :
    P.comp F.toSelfDualPROP.cup (P.tensor (P.comp f g) (P.id 1)) =
      F.toSelfDualPROP.cup := by
  dpo_matches [h]
  dpo_prove [h]

/-! ### Section 3: `dpo_prove` — Single-Step and Multi-Step DPOI Rewriting -/

/-- 1-step contextual rewrite buried inside braids, cups, and Frobenius spiders. -/
theorem dpo_prove_contextual_cancel {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f g : P.Hom 1 1) (h : P.comp f g = P.id 1) :
    P.comp
      (P.tensor (P.comp F.η f) (P.id 1))
      (P.comp (P.braid 1 1) (P.comp (P.tensor (P.id 1) g) F.μ)) =
      P.id 1 := by
  dpo_prove [h]

/-- 2-step rewrite chain combining two axioms across a Frobenius merge. -/
theorem dpo_prove_two_step {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f g k h : P.Hom 1 1)
    (h1 : P.comp f g = k) (h2 : P.comp k h = P.id 1) :
    P.comp (P.tensor (P.comp f (P.comp g h)) (P.id 1)) F.μ = F.μ := by
  dpo_prove [h1, h2]

/-- 2-step bidirectional rewrite (one rule forward, one rule backward) with arbitrary
generators and braiding. -/
theorem dpo_prove_bidirectional {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (a b c : P.Hom 1 1)
    (h1 : P.comp a b = c) (h2 : P.comp b a = c) :
    P.comp (P.braid 1 1) (P.tensor (P.comp a b) (P.id 1)) =
      P.comp (P.tensor (P.id 1) (P.comp b a)) (P.braid 1 1) := by
  dpo_prove [h1, h2]

/-- 3-step rewrite chain collapsing nested generators inside a spider context. -/
theorem dpo_prove_three_step {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (a b c d : P.Hom 1 1)
    (h1 : P.comp a b = c) (h2 : P.comp c d = P.id 1) (h3 : P.comp F.η a = F.η) :
    P.comp F.η (P.comp a (P.comp a (P.comp b d))) = F.η := by
  dpo_prove [h1, h2, h3]

/-- Categorical `P.Obj` syntax with `dpo_prove`. -/
theorem dpo_prove_obj_syntax {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f g : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) (h : f ≫ g = 𝟙 (⟨1⟩ : P.Obj)) :
    (((⟨1⟩ : P.Obj) ◁ f) ≫ (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫ (g ▷ (⟨1⟩ : P.Obj)) :
      (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩ ⊗ ⟨1⟩) =
      (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom := by
  dpo_prove [h]

/-! ### Section 4: Real Multi-Generator `InteractingHopf` (`Syntax.IHSp R`) Dogfood Tests -/

/-- The canonical black special commutative Frobenius algebra in `Syntax.IHSp R`. -/
def ihBlackFrob (R : Type u) [CommRing R] : SpecialCommFrobInPROP (IHSp R).toPROP where
  toCommMonInPROP := (HAPROP.ringBialg R).toCommComonInPROP.toOp.map (IHSp.c R)
  toCommComonInPROP := (HAPROP.ringBialg R).toCommComonInPROP.map (IHSp.g R)
  frob_left := IHSp.w4
  special := IHSp.black_special

/-- `IHSp.g_bδ_cap_eq_c` proved in one line as a 0-step black Frobenius hypergraph isomorphism
(zero axioms needed!). -/
theorem ihsp_g_bδ_cap_eq_c (R : Type u) [CommRing R] :
    (IHSp R).comp (m := 2) (n := 3) (k := 1)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((IHSp.g R).map HAPROP.bδ) ((IHSp R).id 1))
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 0)
          ((IHSp R).id 1) (IHSp.blackCap R)) =
      (IHSp.c R).map HAPROP.bδ := by
  dpo_iso using ihBlackFrob R

/-- `IHSp.blackCup_slide_scale` proved in one line via `dpo_prove` modulo black Frobenius. -/
theorem ihsp_blackCup_slide_scale (R : Type u) [CommRing R] (k : R) :
    (IHSp R).comp (IHSp.blackCup R)
        ((IHSp R).tensor ((IHSp.c R).map (HAPROP.sc k)) ((IHSp R).id 1)) =
      (IHSp R).comp (IHSp.blackCup R)
        ((IHSp R).tensor ((IHSp R).id 1) ((IHSp.g R).map (HAPROP.sc k))) := by
  have hsc : (IHSp R).comp ((IHSp.c R).map HAPROP.bε) ((IHSp.c R).map (HAPROP.sc k)) =
      (IHSp.c R).map HAPROP.bε := by
    have h := (IHSp.c R).map_comp (f := (HAPROP.bε : (HAPROP R).op.Hom 0 1))
      (g := (HAPROP.sc k : (HAPROP R).op.Hom 1 1))
    rw [← h]
    exact congrArg (IHSp.c R).map ((HAPROP.ringBialg R).scale_ε k)
  dpo_prove [IHSp.w7 k, hsc] using ihBlackFrob R

/-- `IHSp.c_wμ_eq` (35 lines by hand in `Span.lean`) proved in one line via `dpo_prove`! -/
theorem ihsp_c_wμ_eq (R : Type u) [CommRing R] :
    (IHSp.c R).map HAPROP.wμ =
      (IHSp R).comp (m := 1) (n := 3) (k := 2)
        ((IHSp R).tensor (m₁ := 0) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          (IHSp.blackCup R) ((IHSp R).id 1))
        ((IHSp R).comp (m := 3) (n := 3) (k := 2)
          ((IHSp R).tensor (m₁ := 2) (n₁ := 2) (m₂ := 1) (n₂ := 1)
            ((IHSp R).tensor ((IHSp R).id 1) ((IHSp.g R).map (HAPROP.sc (-1 : R))))
            ((IHSp R).id 1))
          ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
            ((IHSp R).id 1) ((IHSp.g R).map HAPROP.wμ))) := by
  have hunit : (IHSp R).comp
      ((IHSp R).tensor (m₁ := 0) (n₁ := 1) (m₂ := 1) (n₂ := 1)
        ((IHSp.g R).map HAPROP.wη) ((IHSp R).id 1))
      ((IHSp.g R).map HAPROP.wμ) = (IHSp R).id 1 := by
    have h := congrArg (IHSp.g R).map (HAPROP.ringBialg R).unit_left
    change (IHSp.g R).map
      ((HAPROP R).comp ((HAPROP R).tensor HAPROP.wη ((HAPROP R).id 1)) HAPROP.wμ) =
      (IHSp.g R).map ((HAPROP R).id 1) at h
    rw [(IHSp.g R).map_comp, (IHSp.g R).map_tensor, (IHSp.g R).map_id] at h
    exact h
  dpo_prove [IHSp.w3, IHSp.w5, hunit] using ihBlackFrob R

/-- `IHSp.g_wη_eq_cup_c` proved in one line via `dpo_prove`! -/
theorem ihsp_g_wη_eq_cup_c (R : Type u) [CommRing R] :
    (IHSp.g R).map HAPROP.wη =
      (IHSp R).comp (IHSp.blackCup R)
        ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
          ((IHSp R).id 1) ((IHSp.c R).map HAPROP.wη)) := by
  have hunit : (IHSp R).comp ((IHSp.c R).map HAPROP.wμ)
      ((IHSp R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 0)
        ((IHSp R).id 1) ((IHSp.c R).map HAPROP.wη)) = (IHSp R).id 1 :=
    ((HAPROP.ringBialg R).toCommMonInPROP.toOp.map (IHSp.c R)).counit_right
  have hsc : (IHSp R).comp ((IHSp.g R).map (HAPROP.sc (-1 : R))) ((IHSp.c R).map HAPROP.wη) =
      (IHSp.c R).map HAPROP.wη := by
    rw [IHSp.g_scale_neg_one_eq_c]
    have h := (IHSp.c R).map_comp (f := (HAPROP.sc (-1 : R) : (HAPROP R).op.Hom 1 1))
      (g := (HAPROP.wη : (HAPROP R).op.Hom 1 0))
    rw [← h]
    exact congrArg (IHSp.c R).map ((HAPROP.ringBialg R).scale_η (-1 : R))
  dpo_prove [IHSp.w5, hunit, hsc] using ihBlackFrob R

/-! ### Section 5: Native `DaggerPROP`, Interactive `dpo_rw`, and Oriented / Priority Search -/

/-- Native `D.dagger` pushing through `comp`, `tensor`, `μ ↔ δ`, and double-dagger cancellation
with zero manual `dagger_simp`. -/
theorem dpo_iso_native_dagger {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (f : D.Hom 1 1) (g : D.Hom 1 1) :
    D.dagger (D.comp (D.tensor f (D.dagger g)) F.μ) =
      D.comp F.δ (D.tensor (D.dagger f) g) := by
  dpo_iso

/-- Native `D.dagger` through cup/cap bending and braiding (`cup† = cap`, `braid† = braid`). -/
theorem dpo_iso_dagger_cup_bend {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (f : D.Hom 1 1) :
    D.dagger (D.comp F.toSpecialCommFrobInPROP.toSelfDualPROP.cup
        (D.tensor (D.dagger f) (D.id 1))) =
      D.comp (D.braid 1 1)
        (D.comp (D.tensor (D.id 1) f) F.toSpecialCommFrobInPROP.toSelfDualPROP.cap) := by
  dpo_iso

/-- Native `D.dagger` inside `dpo_prove` with a daggered axiom. -/
theorem dpo_prove_native_dagger {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (f g : D.Hom 1 1) (h : D.comp (D.dagger g) (D.dagger f) = D.id 1) :
    D.dagger (D.comp (D.tensor (D.comp f g) (D.id 1)) F.μ) = F.δ := by
  dpo_prove [h]

/-- Interactive multi-step `dpo_rw` chaining two single-step DPOI rewrites (forward + forward)
followed by `dpo_iso` (no search depth limit!). -/
theorem dpo_rw_interactive_chain {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (f g k h : P.Hom 1 1)
    (h1 : P.comp f g = k) (h2 : P.comp k h = P.id 1) :
    P.comp (P.tensor (P.comp f (P.comp g h)) (P.id 1)) F.μ = F.μ := by
  dpo_rw [h1]
  dpo_rw [h2]
  dpo_iso

/-- Interactive backward `dpo_rw [← h]` followed by forward `dpo_rw [h2]` and `dpo_iso`. -/
theorem dpo_rw_backward_step {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (a b c : P.Hom 1 1)
    (h1 : P.comp a b = c) (h2 : P.comp b a = c) :
    P.comp (P.braid 1 1) (P.tensor (P.comp a b) (P.id 1)) =
      P.comp (P.tensor (P.id 1) (P.comp b a)) (P.braid 1 1) := by
  dpo_rw [h1]
  dpo_rw [← h2]
  dpo_iso

/-- Oriented `dpo_prove [→ h1, ← h2]` plus pure-wire `id 1` distractor rules, verifying tiered
priority search and structural fingerprinting avoid search explosion. -/
theorem dpo_prove_oriented_with_distractors {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (a b c d x y z w : P.Hom 1 1)
    (h1 : P.comp a b = c) (h2 : P.comp c d = P.id 1)
    (d1 : P.comp x y = P.id 1) (d2 : P.comp y z = P.id 1)
    (d3 : P.comp z w = P.id 1) (d4 : P.comp w x = P.id 1) :
    P.comp (P.tensor (P.comp a (P.comp b d)) (P.id 1)) F.μ = F.μ := by
  dpo_prove [→ h1, → h2, d1, d2, d3, d4]

/-! ### Section 6: Phase-Decorated Open Hypergraph DPO (`PhaseFrobInPROP`, Symbolic Phase Bags) -/

/-- 0-step `dpo_iso` fuses symbolic phases `F.phase α ≫ F.phase β = F.phase (α + β)` over an
arbitrary `[AddCommMonoid M]` with zero `[DecidableEq M]`. -/
theorem dpo_iso_phase_fuse {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (α β : M) :
    P.comp (F.phase α) (F.phase β) = F.phase (β + α) := by
  dpo_iso

/-- 0-step `dpo_iso` collapses the zero-phase spider `F.phase 0 = P.id 1`. -/
theorem dpo_iso_phase_zero {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) :
    F.phase (0 : M) = P.id 1 := by
  dpo_iso

/-- 0-step `dpo_iso` slides and merges symbolic phases across `F.μ`, `braid`, and `cup` around an
arbitrary generator `f : P.Hom 1 1`. -/
theorem dpo_iso_phase_slide_spider_cup {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (α β : M) (f : P.Hom 1 1) :
    P.comp (P.tensor (F.phase α) (F.phase β))
      (P.comp (P.braid 1 1) (P.comp F.μ f)) =
    P.comp F.μ (P.comp (F.phase (β + α)) f) := by
  dpo_iso

/-- ZX-style automatic spider phase splitting via `dpo_prove`: splits `F.phase (π + α)` into
`F.phase α` and `F.phase π`, pushes `F.phase π` across `X`, fuses `π + π`, and cancels! -/
theorem dpo_prove_phase_split_zx {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (π α : M) (X : P.Hom 1 1)
    (hpi : P.comp (F.phase π) X = P.comp X (F.phase π))
    (h2pi : F.phase (π + π) = P.id 1) :
    P.comp (F.phase (π + α)) (P.comp X (F.phase π)) =
      P.comp (F.phase α) X := by
  dpo_prove [hpi, h2pi]

/-- Multi-wire spider phase split through `F.μ` + cancellation + fusion in one `dpo_prove` call. -/
theorem dpo_prove_phase_split_multi_wire {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (α β γ : M) (g : P.Hom 1 1)
    (hcancel : P.comp (F.phase γ) g = P.id 1) :
    P.comp (P.tensor (P.comp (F.phase (α + γ)) g) (F.phase β)) F.μ =
      P.comp F.μ (F.phase (β + α)) := by
  dpo_prove [hcancel]

/-- Categorical `P.Obj` syntax with `PhaseFrobInPROP`: symbolic phase fusion across braiding. -/
theorem dpo_iso_phase_obj_syntax {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (α β : M) :
    (((F.phase α : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ⊗ₘ (F.phase β : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩)) ≫
      (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩ ⊗ ⟨1⟩) =
      (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫
        ((F.phase β : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ⊗ₘ (F.phase α : (⟨1⟩ : P.Obj) ⟶ ⟨1⟩)) := by
  dpo_iso

/--
info: LHS (phased: 2 verts, 1 edges): 3 match(es):
  • hcancel (→, convex): matches edge#0[g] (result: 1 verts, 0 edges)
  • hcancel (←, convex): matches (wire/spider at [v#0]) (result: 2 verts, 2 edges)
  • hcancel (←, convex): matches (wire/spider at [v#1]) (result: 2 verts, 2 edges)
RHS (phased: 1 verts, 0 edges): 1 match(es):
  • hcancel (←, convex): matches (wire/spider at [v#0]) (result: 1 verts, 1 edges)
-/
#guard_msgs in
set_option linter.unusedTactic false in
theorem dpo_matches_phase_smoke {P : PROP.{u}} {M : Type} [AddCommMonoid M]
    (F : PhaseFrobInPROP M P) (α γ : M) (g : P.Hom 1 1)
    (hcancel : P.comp (F.phase γ) g = P.id 1) :
    P.comp (F.phase (α + γ)) g = F.phase α := by
  dpo_matches [hcancel]
  dpo_prove [hcancel]

/-! ### Section 7: Colored / Symbolic-Arity (`∀ m n k : ℕ`) Thick-Wire DPO -/

/-- Symbolic-arity braid naturality for arbitrary `m n k l : ℕ` and arbitrary multi-wire
generators `f : P.Hom m k`, `g : P.Hom n l` in one line via `dpo_iso`! -/
theorem dpo_iso_symbolic_braid_natural {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (m n k l : ℕ) (f : P.Hom m k) (g : P.Hom n l) :
    P.comp (P.tensor f g) (P.braid k l) =
      P.comp (P.braid m n) (P.tensor g f) := by
  dpo_iso

/-- Symbolic-arity thick-wire Frobenius spider law on arbitrary `n`-wire bundles with generators
`f g : P.Hom n n`. -/
theorem dpo_iso_symbolic_thick_frob_spider {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (n : ℕ) (f g : P.Hom n n) :
    P.comp (P.tensor f g) (P.comp (F.thickMul n) (F.thickComul n)) =
      P.comp (m := n + n) (n := (n + n) + n) (k := n + n)
        (P.tensor (m₁ := n) (n₁ := n + n) (m₂ := n) (n₂ := n)
          (P.comp f (F.thickComul n)) g)
        (P.comp (m := (n + n) + n) (n := n + (n + n)) (k := n + n)
          (homCast (Nat.add_assoc n n n).symm rfl (P.id (n + (n + n))))
          (P.tensor (m₁ := n) (n₁ := n) (m₂ := n + n) (n₂ := n)
            (P.id n) (F.thickMul n))) := by
  dpo_iso

/-- Symbolic-arity `cupN n` / `capN n` snake bending an arbitrary `f : P.Hom n n` in one line. -/
theorem dpo_iso_symbolic_cupN_capN_snake {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (n : ℕ) (f : P.Hom n n) :
    letI := F.toSelfDualPROP
    P.comp (m := n) (n := n + (n + n)) (k := n)
      (homCast (Nat.add_zero n) rfl (P.tensor (P.id n) (SelfDualPROP.cupN P n)))
      (P.comp (m := n + (n + n)) (n := (n + n) + n) (k := n)
        (homCast (Nat.add_assoc n n n) rfl
          (P.tensor (P.tensor (P.id n) f) (P.id n)))
        (homCast rfl (Nat.zero_add n) (P.tensor (SelfDualPROP.capN P n) (P.id n)))) =
    P.comp (m := n) (n := (n + n) + n) (k := n)
      (homCast (Nat.zero_add n) rfl (P.tensor (SelfDualPROP.cupN P n) (P.id n)))
      (P.comp (m := (n + n) + n) (n := n + (n + n)) (k := n)
        (homCast (Nat.add_assoc n n n).symm rfl
          (P.tensor (P.id n) (P.tensor f (P.id n))))
        (homCast rfl (Nat.add_zero n) (P.tensor (P.id n) (SelfDualPROP.capN P n)))) := by
  dpo_iso

/-- Categorical `P.Obj` syntax with symbolic arities `m n k l : ℕ` via `dpo_iso`. -/
theorem dpo_iso_symbolic_obj_syntax {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (m n k l : ℕ) (f : (⟨m⟩ : P.Obj) ⟶ ⟨k⟩) (g : (⟨n⟩ : P.Obj) ⟶ ⟨l⟩) :
    ((f ⊗ₘ g) ≫ (β_ (⟨k⟩ : P.Obj) ⟨l⟩).hom : (⟨m⟩ ⊗ ⟨n⟩ : P.Obj) ⟶ ⟨l⟩ ⊗ ⟨k⟩) =
      (β_ (⟨m⟩ : P.Obj) ⟨n⟩).hom ≫ (g ⊗ₘ f) := by
  dpo_iso

/-- Symbolic-arity DPOI rewriting via `dpo_prove` for arbitrary `m n k : ℕ` in a braided
thick-wire Frobenius context. -/
theorem dpo_prove_symbolic_thick_rewrite {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (m n k : ℕ) (f : P.Hom m n) (g : P.Hom n k) (h : P.Hom m k)
    (hfg : P.comp f g = h) :
    P.comp (P.braid m k)
      (P.comp (P.tensor (P.id k) (P.comp f g)) (F.thickMul k)) =
      P.comp (P.tensor h (P.id k)) (F.thickMul k) := by
  dpo_prove [hfg]

/-- Symbolic-arity `cupN n` contextual cancellation via `dpo_prove` and `dpo_matches`. -/
theorem dpo_prove_symbolic_cupN_cancel {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (n : ℕ) (f g : P.Hom n n) (h : P.comp f g = P.id n) :
    letI := F.toSelfDualPROP
    P.comp (SelfDualPROP.cupN P n) (P.tensor (P.comp f g) (P.id n)) =
      SelfDualPROP.cupN P n := by
  dpo_prove [h]

/-- Mixed concrete 1-wire `F.μ` and symbolic `n`-wire `F.thickMul n` in the same diagram. -/
theorem dpo_iso_mixed_concrete_symbolic {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (n : ℕ) (f : P.Hom 1 1) (g : P.Hom n n) :
    P.comp (P.tensor (P.tensor f (P.id 1)) (P.tensor g (P.id n)))
      (P.comp (P.tensor F.μ (F.thickMul n)) (P.braid 1 n)) =
    P.comp (P.braid 2 (n + n))
      (P.comp (P.tensor (P.tensor g (P.id n)) (P.tensor f (P.id 1)))
        (P.tensor (F.thickMul n) F.μ)) := by
  dpo_iso

end CoherenceTheorems.Tests.DPO
