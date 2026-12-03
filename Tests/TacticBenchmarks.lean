/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.SmcWire
public import CoherenceTheorems.Tactics.RewriteLocal

/-!
# Scaling Benchmarks for `smc_wire` (2, 4, 8, and 16 Wires)

Stress-tests the reflective `smc_wire` tactic under standard `maxHeartbeats` budgets across
2-, 4-, 8-, and 16-wire permutations (bit-reversals, 6-swap sorting networks, Faro shuffles,
block cyclic shifts, and dagger wiring circuits).
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems.Tests.Benchmarks

universe u

/-! ### Reusable Multi-Wire Permutation Circuits -/

/-- 4-wire bit-reversal `(0,1,2,3) ↦ (3,2,1,0)`. -/
def rev4 (P : PROP.{u}) : P.Hom 4 4 :=
  P.comp (P.braid 2 2) (P.tensor (P.braid 1 1) (P.braid 1 1))

/-- 8-wire bit-reversal `(0..7) ↦ (7..0)`. -/
def rev8 (P : PROP.{u}) : P.Hom 8 8 :=
  P.comp (P.braid 4 4) (P.tensor (rev4 P) (rev4 P))

/-- 16-wire bit-reversal `(0..15) ↦ (15..0)`. -/
def rev16 (P : PROP.{u}) : P.Hom 16 16 :=
  P.comp (P.braid 8 8) (P.tensor (rev8 P) (rev8 P))

/-- 4-wire cyclic left shift by 1 wire (`(0,1,2,3) ↦ (3,0,1,2)`). -/
def shift4 (P : PROP.{u}) : P.Hom 4 4 :=
  homCast (by omega) (by omega) (P.braid 1 3)

/-- 8-wire Faro out-shuffle (`(0,1,2,3,4,5,6,7) ↦ (0,2,4,6,1,3,5,7)`), which has order 3. -/
def faro8 (P : PROP.{u}) : P.Hom 8 8 :=
  let s1 : P.Hom 8 8 :=
    homCast (by omega) (by omega)
      (P.tensor (P.id 2) (P.tensor (P.braid 2 2) (P.id 2)))
  let s2 : P.Hom 8 8 :=
    homCast (by omega) (by omega)
      (P.tensor (P.id 1)
        (P.tensor (P.braid 1 1)
          (P.tensor (P.id 2) (P.tensor (P.braid 1 1) (P.id 1)))))
  P.comp s1 s2

/-- 16-wire cyclic shift of four 4-wire blocks. -/
def blockShift16 (P : PROP.{u}) : P.Hom 16 16 :=
  homCast (by omega) (by omega) (P.braid 4 12)

/-! ### 2-Wire Benchmarks -/

theorem bench_2_braid_sq (P : PROP.{u}) :
    P.comp (P.braid 1 1) (P.braid 1 1) = P.id 2 := by
  smc_wire

theorem bench_2_dagger_braid (D : DaggerPROP.{u}) :
    D.dagger (D.braid 1 1) = D.braid 1 1 := by
  smc_wire

/-! ### 4-Wire Benchmarks -/

theorem bench_4_rev_sq (P : PROP.{u}) :
    P.comp (rev4 P) (rev4 P) = P.id 4 := by
  smc_wire

/-- 4-wire bit-reversal equals a 6-swap bubble-sort network. -/
theorem bench_4_rev_eq_bubble6 (P : PROP.{u}) :
    rev4 P =
      let s01 : P.Hom 4 4 := homCast (by omega) (by omega) (P.tensor (P.braid 1 1) (P.id 2))
      let s12 : P.Hom 4 4 :=
        homCast (by omega) (by omega) (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1)))
      let s23 : P.Hom 4 4 := homCast (by omega) (by omega) (P.tensor (P.id 2) (P.braid 1 1))
      P.comp s01 (P.comp s12 (P.comp s23 (P.comp s01 (P.comp s12 s01)))) := by
  dsimp only
  smc_wire

theorem bench_4_shift_order4 (P : PROP.{u}) :
    P.comp (shift4 P) (P.comp (shift4 P) (P.comp (shift4 P) (shift4 P))) = P.id 4 := by
  smc_wire

/-! ### 8-Wire Benchmarks -/

theorem bench_8_rev_sq (P : PROP.{u}) :
    P.comp (rev8 P) (rev8 P) = P.id 8 := by
  smc_wire

/-- 8-wire Faro out-shuffle has order 3 (`faro8³ = id 8`). -/
theorem bench_8_faro_order3 (P : PROP.{u}) :
    P.comp (faro8 P) (P.comp (faro8 P) (faro8 P)) = P.id 8 := by
  smc_wire

/-- `rev8` is self-adjoint in every `DaggerPROP`. -/
theorem bench_8_rev_dagger (D : DaggerPROP.{u}) :
    D.dagger (rev8 D.toPROP) = rev8 D.toPROP := by
  smc_wire

/-! ### 16-Wire Benchmarks -/

/-- 16-wire bit-reversal is an involution (`rev16² = id 16`). -/
theorem bench_16_rev_sq (P : PROP.{u}) :
    P.comp (rev16 P) (rev16 P) = P.id 16 := by
  smc_wire

/-- 16-wire 4-block cyclic shift has order 4. -/
theorem bench_16_block_shift_order4 (P : PROP.{u}) :
    P.comp (blockShift16 P)
      (P.comp (blockShift16 P) (P.comp (blockShift16 P) (blockShift16 P))) = P.id 16 := by
  smc_wire

/-- 16-wire parallel `rev8 ⊗ rev8` commutes with `braid 8 8`. -/
theorem bench_16_rev8_comm_braid (P : PROP.{u}) :
    P.comp (P.tensor (rev8 P) (rev8 P)) (P.braid 8 8) =
      P.comp (P.braid 8 8) (P.tensor (rev8 P) (rev8 P)) := by
  smc_wire

/-- `rev16` is self-adjoint in every `DaggerPROP`. -/
theorem bench_16_rev_dagger (D : DaggerPROP.{u}) :
    D.dagger (rev16 D.toPROP) = rev16 D.toPROP := by
  smc_wire

end CoherenceTheorems.Tests.Benchmarks
