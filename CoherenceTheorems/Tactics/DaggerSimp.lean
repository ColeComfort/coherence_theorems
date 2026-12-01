/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Basic.Dagger
public import CoherenceTheorems.Basic.CompactClosed
public import CoherenceTheorems.Basic.SelfDual

/-!
# The `dagger_simp` Tactic

Provides a dedicated simp set and tactic `dagger_simp` for pushing `†` down to generators across
identities, compositions, tensor products, whiskering, associators, unitors, braidings,
cups/caps, mates/transposes, and `eqToHom`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-- `dagger_simp` pushes `†` inward to atomic generators and simplifies categorical associativity
and identities. Optional extra lemmas may be passed as `dagger_simp [h₁, h₂]`. -/
macro "dagger_simp" : tactic =>
  `(tactic| simp only [
    DaggerCategory.dagger_id,
    DaggerCategory.dagger_comp,
    DaggerCategory.dagger_dagger,
    DaggerCategory.dagger_eqToHom,
    DaggerCategory.inv_dagger,
    DaggerMonoidalCategory.dagger_tensorHom,
    DaggerMonoidalCategory.dagger_whiskerLeft,
    DaggerMonoidalCategory.dagger_whiskerRight,
    DaggerMonoidalCategory.associator_isUnitary,
    DaggerMonoidalCategory.leftUnitor_isUnitary,
    DaggerMonoidalCategory.rightUnitor_isUnitary,
    DaggerMonoidalCategory.dagger_associator_inv,
    DaggerMonoidalCategory.dagger_leftUnitor_inv,
    DaggerMonoidalCategory.dagger_rightUnitor_inv,
    DaggerBraidedCategory.braiding_isUnitary,
    DaggerBraidedCategory.dagger_braiding_inv,
    dagger_braiding_symm,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    DaggerCompactClosed.dagger_coevaluation,
    DaggerCompactClosed.dagger_evaluation,
    DaggerCompactClosed.dagger_conj,
    DaggerCompactClosed.dagger_dim,
    SelfDualDaggerCompactCategory.dagger_cup_eq,
    SelfDualDaggerCompactCategory.dagger_cap_eq,
    IsDaggerFunctor.map_dagger,
    Category.id_comp, Category.comp_id, Category.assoc
  ])

macro "dagger_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [
    DaggerCategory.dagger_id,
    DaggerCategory.dagger_comp,
    DaggerCategory.dagger_dagger,
    DaggerCategory.dagger_eqToHom,
    DaggerCategory.inv_dagger,
    DaggerMonoidalCategory.dagger_tensorHom,
    DaggerMonoidalCategory.dagger_whiskerLeft,
    DaggerMonoidalCategory.dagger_whiskerRight,
    DaggerMonoidalCategory.associator_isUnitary,
    DaggerMonoidalCategory.leftUnitor_isUnitary,
    DaggerMonoidalCategory.rightUnitor_isUnitary,
    DaggerMonoidalCategory.dagger_associator_inv,
    DaggerMonoidalCategory.dagger_leftUnitor_inv,
    DaggerMonoidalCategory.dagger_rightUnitor_inv,
    DaggerBraidedCategory.braiding_isUnitary,
    DaggerBraidedCategory.dagger_braiding_inv,
    dagger_braiding_symm,
    ← SymmetricCategory.braiding_swap_eq_inv_braiding,
    DaggerCompactClosed.dagger_coevaluation,
    DaggerCompactClosed.dagger_evaluation,
    DaggerCompactClosed.dagger_conj,
    DaggerCompactClosed.dagger_dim,
    SelfDualDaggerCompactCategory.dagger_cup_eq,
    SelfDualDaggerCompactCategory.dagger_cap_eq,
    IsDaggerFunctor.map_dagger,
    Category.id_comp, Category.comp_id, Category.assoc,
    $hs,*
  ])

end CoherenceTheorems
