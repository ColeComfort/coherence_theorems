/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO
public import CoherenceTheorems.Syntax.InteractingHopf.Span

/-!
# Dogfood Test Suite for BGKSZ DPOI Tactics (`dpo_iso`, `dpo_matches`, `dpo_prove`)

Validates the reflective BGKSZ DPOI tactic suite across:
1. `dpo_iso` (0-step hypergraph isomorphism modulo SMC + compact-closed cup/cap + special
   commutative Frobenius) on both raw `P.Hom m n` and Mathlib categorical `P.Obj` expressions.
2. `dpo_matches` (axiom match discovery, matched generator labels, and convexity diagnostics).
3. `dpo_prove` (single-step and multi-step bidirectional DPOI rewrite chains certified purely
   in Lean's kernel via `rfl`, zero `native_decide`).
4. Real multi-generator `InteractingHopf` (`Syntax.IHSp R`) diagrammatic identities
   (`g_bδ_cap_eq_c`, `blackCup_slide_scale`, `c_wμ_eq`, `g_wη_eq_cup_c`).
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

end CoherenceTheorems.Tests.DPO
