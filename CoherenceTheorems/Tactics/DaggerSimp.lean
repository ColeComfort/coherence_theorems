/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Basic.Dagger
public import CoherenceTheorems.Basic.CompactClosed
public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Algebra.SelfDualPROP

/-!
# The `dagger_simp` Tactic

Provides a dedicated simp set and tactic `dagger_simp` for pushing `†` down to generators across
both categorical (`DaggerCategory`, `DaggerMonoidalCategory`, `DaggerBraidedCategory`,
`SelfDualDaggerCompactCategory`) and raw PROP (`DaggerPROP`, `DaggerPROPFunctor`, `homCast`,
`SelfDualDaggerPROP`) expressions: identities, compositions, tensor products, whiskering,
associators, unitors, braidings, cups/caps, mates/transposes, `eqToHom`, and `homCast`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

namespace SelfDualDaggerPROP

variable (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D]

/-- Parallel caps are the dagger of parallel cups in any `SelfDualDaggerPROP`. -/
theorem dagger_caps (k : ℕ) :
    D.dagger (SelfDualPROP.caps D.toPROP k) = SelfDualPROP.cups D.toPROP k := by
  rw [← dagger_cups D k, D.dagger_dagger]

/-- The `n`-wire cap is the dagger of the `n`-wire cup in any `SelfDualDaggerPROP`. -/
theorem dagger_capN (n : ℕ) :
    D.dagger (SelfDualPROP.capN D.toPROP n) = SelfDualPROP.cupN D.toPROP n := by
  rw [← dagger_cupN D n, D.dagger_dagger]

end SelfDualDaggerPROP

/-- `dagger_simp` pushes `†` inward to atomic generators and simplifies categorical and raw-PROP
associativity and identities. Optional extra lemmas may be passed as `dagger_simp [h₁, h₂]`. -/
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
    DaggerPROP.dagger_id,
    DaggerPROP.dagger_comp,
    DaggerPROP.dagger_dagger,
    DaggerPROP.dagger_tensor,
    DaggerPROP.dagger_braid,
    DaggerPROPFunctor.map_dagger,
    homCast_dagger,
    SelfDualDaggerPROP.dagger_cup_eq,
    SelfDualDaggerPROP.dagger_cap_eq,
    SelfDualDaggerPROP.dagger_cups,
    SelfDualDaggerPROP.dagger_caps,
    SelfDualDaggerPROP.dagger_cupN,
    SelfDualDaggerPROP.dagger_capN,
    PROP.id_comp, PROP.comp_id, PROP.assoc,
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
    DaggerPROP.dagger_id,
    DaggerPROP.dagger_comp,
    DaggerPROP.dagger_dagger,
    DaggerPROP.dagger_tensor,
    DaggerPROP.dagger_braid,
    DaggerPROPFunctor.map_dagger,
    homCast_dagger,
    SelfDualDaggerPROP.dagger_cup_eq,
    SelfDualDaggerPROP.dagger_cap_eq,
    SelfDualDaggerPROP.dagger_cups,
    SelfDualDaggerPROP.dagger_caps,
    SelfDualDaggerPROP.dagger_cupN,
    SelfDualDaggerPROP.dagger_capN,
    PROP.id_comp, PROP.comp_id, PROP.assoc,
    Category.id_comp, Category.comp_id, Category.assoc,
    $hs,*
  ])

/-! ### Smoke Tests for Raw `DaggerPROP` & `SelfDualDaggerPROP` Goals -/

section DaggerSimpSmokeTests

example (D : DaggerPROP.{u}) {m n k : ℕ} (f : D.Hom m n) (g : D.Hom n k) :
    D.dagger (D.comp (D.tensor f (D.id 1)) (D.comp (D.braid n 1) (D.tensor (D.id 1) g))) =
      D.comp (D.tensor (D.id 1) (D.dagger g))
        (D.comp (D.braid 1 n) (D.tensor (D.dagger f) (D.id 1))) := by
  dagger_simp

example (D : DaggerPROP.{u}) {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : D.Hom m₁ n₁) :
    D.dagger (homCast hn hm (D.dagger f)) = homCast hm hn f := by
  dagger_simp

example (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D]
    (f : D.Hom 1 1) (hf : D.dagger f = f) :
    D.dagger (D.comp (SelfDualPROP.cup (P := D.toPROP))
        (D.comp (D.tensor f (D.id 1)) (SelfDualPROP.cap (P := D.toPROP)))) =
      D.comp (SelfDualPROP.cup (P := D.toPROP))
        (D.comp (D.tensor f (D.id 1)) (SelfDualPROP.cap (P := D.toPROP))) := by
  dagger_simp [hf]

example (D E : DaggerPROP.{u}) (F : DaggerPROPFunctor D E) {m n : ℕ} (f : D.Hom m n) :
    E.dagger (F.map (D.dagger f)) = F.map f := by
  dagger_simp

end DaggerSimpSmokeTests

end CoherenceTheorems
