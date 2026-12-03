/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.SmcWire
public import CoherenceTheorems.Tactics.RewriteLocal

/-!
# Quantum Circuit Examples Using `smc_wire` and `onWires`

Demonstrates Phase 2 coherence theorems and tactics on concrete quantum-circuit patterns:
1. Pure wiring identities (Yang–Baxter, 4-wire reversals, dagger wiring, symbolic block braids)
   closed in one line by `smc_wire`.
2. Arbitrary-qubit local gate rewriting (`onWires`):
   - Lifting 3-CNOT = SWAP to any pair of distinct qubits `(a, b)` in an `n`-qubit register.
   - Commutation of disjoint 2-qubit gates via `on_wires_comm`.
   - Hadamard conjugation reversing `CNOT(a, b)` to `CNOT(b, a)` inside an `n`-qubit circuit.
   - Sliding gates past arbitrary qubit permutations (`onWires_comp_perm`).
   - Dagger / self-adjointness of arbitrary-wire CNOT gates in a `DaggerPROP`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems.Examples.Circuits

universe u

/-! ### 1. Pure Wiring Identities via `smc_wire` -/

/-- Yang–Baxter equation on 3 wires in any `PROP` (raw `P.Hom` syntax). -/
theorem yang_baxter_raw (P : PROP.{u}) :
    P.comp (P.tensor (P.braid 1 1) (P.id 1))
      (P.comp (homCast (by omega) (by omega) (P.tensor (P.id 1) (P.braid 1 1)))
        (P.tensor (P.braid 1 1) (P.id 1))) =
    P.comp (homCast (by omega) (by omega) (P.tensor (P.id 1) (P.braid 1 1)))
      (P.comp (P.tensor (P.braid 1 1) (P.id 1))
        (homCast (by omega) (by omega) (P.tensor (P.id 1) (P.braid 1 1)))) := by
  smc_wire

/-- Yang–Baxter equation in Mathlib's `MonoidalCategory` / `BraidedCategory` syntax on `P.Obj`. -/
theorem yang_baxter_obj (P : PROP.{u}) :
    ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ▷ ⟨1⟩) ≫ (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ ◁ (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom) ≫ (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv ≫
      ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ▷ ⟨1⟩) =
    (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫ (⟨1⟩ ◁ (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv ≫ ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ▷ ⟨1⟩) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫ (⟨1⟩ ◁ (β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv := by
  smc_wire

/-- Symbolic block-braid involution: `braid m n ≫ braid n m = id (m + n)` for arbitrary
symbolic `m, n : ℕ`, handled by `smc_wire`'s symbolic `evalNat` fallback. -/
theorem braid_involution_symbolic (P : PROP.{u}) (m n : ℕ) :
    P.comp (P.braid m n) (P.braid n m) = P.id (m + n) := by
  smc_wire

/-- Symbolic 3-block slide: swapping `m` past `n + k` equals swapping `m` past `n` then `k`. -/
theorem braid_hexagon_symbolic (P : PROP.{u}) (m n k : ℕ) :
    homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (P.braid m (n + k)) =
      P.comp (P.tensor (P.braid m n) (P.id k))
        (homCast (Nat.add_assoc n m k).symm rfl
          (P.tensor (P.id n) (P.braid m k))) := by
  smc_wire

/-- In any `DaggerPROP`, `†` of a composite braid equals the reversed braid circuit. -/
theorem dagger_braid_circuit (D : DaggerPROP.{u}) :
    D.dagger
      (D.comp (D.tensor (D.braid 1 1) (D.id 1))
        (homCast (by omega : 1 + (1 + 1) = 1 + 1 + 1) (by omega : 1 + (1 + 1) = 1 + 1 + 1)
          (D.tensor (D.id 1) (D.braid 1 1)))) =
    D.comp
      (homCast (by omega : 1 + (1 + 1) = 1 + 1 + 1) (by omega : 1 + (1 + 1) = 1 + 1 + 1)
        (D.tensor (D.id 1) (D.braid 1 1)))
      (D.tensor (D.braid 1 1) (D.id 1)) := by
  smc_wire

/-- 4-wire bit-reversal permutation (`(0,1,2,3) ↦ (3,2,1,0)`) is an involution. -/
theorem rev4_involutive (P : PROP.{u}) :
    let rev4 : P.Hom 4 4 :=
      P.comp (P.braid 2 2) (P.tensor (P.braid 1 1) (P.braid 1 1))
    P.comp rev4 rev4 = P.id 4 := by
  intro rev4
  dsimp only [rev4]
  smc_wire

/-! ### 2. Multi-Qubit Circuit Reasoning via `onWires` -/

/-- Abstract quantum gate set inside an arbitrary PROP `P`: a 1-qubit Hadamard `H` and
2-qubit `CNOT` satisfying the standard circuit identities. -/
structure CNOTCircuit (P : PROP.{u}) where
  H : P.Hom 1 1
  CNOT : P.Hom 2 2
  h_sq : P.comp H H = P.id 1
  cnot_sq : P.comp CNOT CNOT = P.id 2
  /-- Conjugating `CNOT` by `H ⊗ H` reverses control and target. -/
  hh_cnot_hh :
    P.comp (P.tensor H H) (P.comp CNOT (P.tensor H H)) =
      P.comp (P.braid 1 1) (P.comp CNOT (P.braid 1 1))
  /-- Three alternating CNOTs implement SWAP (`braid 1 1`). -/
  three_cnot_eq_swap :
    P.comp CNOT (P.comp (P.comp (P.braid 1 1) (P.comp CNOT (P.braid 1 1))) CNOT) =
      P.braid 1 1

namespace CNOTCircuit

variable {P : PROP.{u}} (C : CNOTCircuit P)

/-- `CNOT` applied with control `a` and target `b` inside an `n`-qubit circuit. -/
noncomputable def cnotOn {n : ℕ} (a b : Fin n) (hab : a ≠ b) : P.Hom n n :=
  onWires P (wireEmb2 a b hab) C.CNOT

/-- `H` applied to qubit `a` inside an `n`-qubit circuit. -/
noncomputable def hadamardOn {n : ℕ} (a : Fin n) : P.Hom n n :=
  onWires P (wireEmb1 a) C.H

/-- Helper: `Equiv.swap 0 1` on `Fin 2` corresponds to `P.braid 1 1`. -/
theorem permHom_swap01 :
    PermPROP.permHom P (Equiv.swap (0 : Fin 2) 1) = P.braid 1 1 := by
  have heq : Equiv.swap (0 : Fin 2) 1 = finEquivBraid 1 1 := by
    ext x
    fin_cases x <;> decide
  rw [heq]
  have hb := (PermPROP.elim P).map_braid 1 1
  exact hb

/-- Helper: pre-composing `wireEmb2 a b hab` with `Equiv.swap 0 1` gives `wireEmb2 b a hab.symm`. -/
theorem swap01_trans_wireEmb2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans (wireEmb2 a b hab) = wireEmb2 b a hab.symm := by
  ext i
  fin_cases i <;> rfl

/-- `CNOT(b, a)` equals `CNOT(a, b)` conjugated by local SWAP on `(a, b)`. -/
theorem cnotOn_rev {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    C.cnotOn b a hab.symm =
      onWires P (wireEmb2 a b hab) (P.comp (P.braid 1 1) (P.comp C.CNOT (P.braid 1 1))) := by
  unfold cnotOn
  rw [← swap01_trans_wireEmb2 a b hab, onWires_relabel]
  have hsymm : (Equiv.swap (0 : Fin 2) 1).symm = Equiv.swap (0 : Fin 2) 1 := Equiv.symm_swap 0 1
  rw [hsymm, permHom_swap01]

/-- **3-CNOT = SWAP on arbitrary qubits `(a, b)` in an `n`-qubit register**! -/
theorem three_cnot_eq_swap_on {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    P.comp (C.cnotOn a b hab) (P.comp (C.cnotOn b a hab.symm) (C.cnotOn a b hab)) =
      PermPROP.permHom P (embedPerm (wireEmb2 a b hab) (Equiv.swap (0 : Fin 2) 1)) := by
  rw [C.cnotOn_rev a b hab]
  unfold cnotOn
  rw [onWires_comp, onWires_comp, C.three_cnot_eq_swap, ← permHom_swap01, onWires_perm]

/-- **Hadamard conjugation on arbitrary qubits `(a, b)` in an `n`-qubit circuit**:
`(H_a ≫ H_b) ≫ CNOT(a, b) ≫ (H_a ≫ H_b) = CNOT(b, a)`! -/
theorem hh_cnot_hh_on {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    P.comp (P.comp (C.hadamardOn a) (C.hadamardOn b))
      (P.comp (C.cnotOn a b hab) (P.comp (C.hadamardOn a) (C.hadamardOn b))) =
      C.cnotOn b a hab.symm := by
  have hdisj : ∀ (i j : Fin 1), wireEmb1 a i ≠ wireEmb1 b j := fun _ _ => hab
  have hcat : wireEmbConcat (wireEmb1 a) (wireEmb1 b) hdisj = wireEmb2 a b hab := by
    ext i
    fin_cases i <;> rfl
  have hHH : P.comp (C.hadamardOn a) (C.hadamardOn b) =
      onWires P (wireEmb2 a b hab) (P.tensor C.H C.H) := by
    unfold hadamardOn
    rw [← onWires_tensor P (wireEmb1 a) (wireEmb1 b) hdisj C.H C.H, hcat]
  rw [hHH, C.cnotOn_rev a b hab]
  unfold cnotOn
  rw [onWires_comp, onWires_comp, C.hh_cnot_hh]

/-- **Disjoint 2-qubit CNOTs commute** in a 4-qubit circuit (closed by `on_wires_comm`). -/
theorem disjoint_cnots_comm_4 :
    P.comp (C.cnotOn (0 : Fin 4) 2 (by decide)) (C.cnotOn (3 : Fin 4) 1 (by decide)) =
      P.comp (C.cnotOn (3 : Fin 4) 1 (by decide)) (C.cnotOn (0 : Fin 4) 2 (by decide)) := by
  unfold cnotOn
  on_wires_comm

/-- **CNOT cancellation on arbitrary qubits** (`CNOT(a, b) ≫ CNOT(a, b) = id n`). -/
theorem cnotOn_sq {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    P.comp (C.cnotOn a b hab) (C.cnotOn a b hab) = P.id n := by
  unfold cnotOn
  rw [onWires_comp, C.cnot_sq, onWires_id]

/-- **Dagger / self-adjointness of `CNOT(a, b)`** inside any `DaggerPROP`. -/
theorem cnotOn_selfAdjoint {D : DaggerPROP.{u}} (C : CNOTCircuit D.toPROP)
    (hsa : D.dagger C.CNOT = C.CNOT) {n : ℕ} (a b : Fin n) (hab : a ≠ b) :
    D.dagger (C.cnotOn a b hab) = C.cnotOn a b hab := by
  unfold cnotOn
  rw [onWires_dagger, hsa]

end CNOTCircuit

end CoherenceTheorems.Examples.Circuits
