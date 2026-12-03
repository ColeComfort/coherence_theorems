/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.OnWires
public import CoherenceTheorems.Tactics.SmcWire

/-!
# The `rewrite_local` Tactic

Provides the `rewrite_local` tactic macros for normalizing and rewriting local gate expressions
(`onWires`) inside arbitrary symmetric monoidal PROP diagrams, discharging residual wiring and
embedding obligations via `decide`, `smc_wire`, and `on_wires_comm`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-- Normalize `onWires` expressions in the goal (`onWires_id`, `onWires_comp`,
`onWires_comp_assoc`, `onWires_dagger`, `onWires_map`, `PROP.id_comp`, `PROP.comp_id`, `PROP.assoc`)
and close trivial, extensional-embedding, disjoint-commutation, or local-wiring goals via
`decide` and `smc_wire`. -/
macro "rewrite_local" : tactic =>
  `(tactic| (
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    try first
      | rfl
      | (apply onWires_eq_id; first | rfl | smc_wire)
      | (apply onWires_congr; first | rfl | smc_wire)
      | (apply onWires_emb_congr; · (intro j; fin_cases j <;> decide); · first | rfl | smc_wire)
      | on_wires_comm))

/-- Apply local gate rewrite rules `[r₁, r₂, ...]` inside arbitrary `onWires` contexts!

First normalizes and fuses adjacent `onWires` terms on matching wire tuples (`onWires_comp`,
`onWires_comp_assoc`, `onWires_id`, `onWires_dagger`, `onWires_map`, `PROP.assoc`, `PROP.id_comp`,
`PROP.comp_id`), rewrites with `[r₁, r₂, ...]` (supporting `← r`), re-normalizes any newly exposed
identities or adjacent gates, and automatically discharges residual extensional-embedding or
local-wiring obligations via `decide` and `smc_wire`. -/
macro "rewrite_local" "[" rules:Lean.Parser.Tactic.simpLemma,+ "]" : tactic =>
  `(tactic| (
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    simp only [$rules,*]
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    try first
      | rfl
      | (apply onWires_eq_id; first | rfl | smc_wire)
      | (apply onWires_congr; first | rfl | smc_wire)
      | (apply onWires_emb_congr; · (intro j; fin_cases j <;> decide); · first | rfl | smc_wire)))

/-! ### Self-Contained `rewrite_local` Verification Examples -/

section Examples

/-- Example 1: Cancel an involutive 2-wire gate inside an arbitrary 5-wire composition chain
using `rewrite_local [hinv]`. -/
example {P : PROP.{u}} (pre : P.Hom 5 5) (post : P.Hom 5 5) (g : P.Hom 2 2)
    (hinv : P.comp g g = P.id 2) :
    P.comp pre
      (P.comp (onWires P (wireEmb2 (0 : Fin 5) 3 (by decide)) g)
        (P.comp (onWires P (wireEmb2 (0 : Fin 5) 3 (by decide)) g) post)) =
      P.comp pre post := by
  rewrite_local [hinv]

/-- Example 2: Multi-step local simplification combining disjoint-wire commutation and
`rewrite_local` with two local gate identities on a 4-wire diagram. -/
example {P : PROP.{u}} (u : P.Hom 1 1) (v : P.Hom 2 2)
    (hu : P.comp u u = P.id 1) (hv : P.comp v v = P.id 2) :
    P.comp (onWires P (wireEmb1 (0 : Fin 4)) u)
      (P.comp (onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) v)
        (P.comp (onWires P (wireEmb1 (0 : Fin 4)) u)
          (onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) v))) = P.id 4 := by
  rw [onWires_disjoint_comm_assoc P (wireEmb2 (1 : Fin 4) 3 (by decide))
    (wireEmb1 (0 : Fin 4)) (by decide)]
  rewrite_local [hu, hv]

/-- Example 3: Overlapping 2-gate local rewrite lifted from a 3-wire window into a 5-wire diagram
via `onWires_comp_sub_eq` and `rewrite_local`. -/
example {P : PROP.{u}} (g₁ g₂ : P.Hom 2 2) (rhs : P.Hom 3 3)
    (hrel : P.comp (onWires P (wireEmb2 (0 : Fin 3) 1 (by decide)) g₁)
      (onWires P (wireEmb2 (1 : Fin 3) 2 (by decide)) g₂) = rhs) :
    P.comp (onWires P (wireEmb2 (2 : Fin 5) 0 (by decide)) g₁)
      (onWires P (wireEmb2 (0 : Fin 5) 4 (by decide)) g₂) =
    onWires P (wireEmb3 (2 : Fin 5) 0 4 (by decide) (by decide) (by decide)) rhs := by
  exact onWires_comp_sub_eq P
    (wireEmb3 (2 : Fin 5) 0 4 (by decide) (by decide) (by decide))
    (wireEmb2 (0 : Fin 3) 1 (by decide))
    (wireEmb2 (1 : Fin 3) 2 (by decide))
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    hrel

/-- Example 4: Local wiring rewrite discharging the wire-permutation identity via `smc_wire`. -/
example {P : PROP.{u}} :
    onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) (P.comp (P.braid 1 1) (P.braid 1 1)) =
      onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) (P.id 2) := by
  rewrite_local

end Examples

end CoherenceTheorems
