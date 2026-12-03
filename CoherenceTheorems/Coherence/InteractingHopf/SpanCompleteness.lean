/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.InteractingHopf.Theory
public import CoherenceTheorems.Semantics.CompletenessTransfer
public import CoherenceTheorems.Semantics.Linear.LinSpan

/-!
# Completeness of $\mathbf{IH}_R^{\mathrm{Sp}}$ for Linear Spans over a PID

This file proves **Bonchi–Sobociński–Zanasi, Theorem 5.5** (completeness and fullness of
$\mathbf{IH}_R^{\mathrm{Sp}}$ for spans of finite-dimensional free `R`-modules over an arbitrary
principal ideal domain `R`), both for the strict dagger PROP `SpanMatPROP R` and for the
non-strict finite-dimensional category `LinSpanFGFree.{u} R`:

1. **Soundness (`IHSp.toSpanMat`)**: verifies all six generating equations `(W1)–(W5), (W7)` in
   `SpanMatPROP R` via explicit matrix pullback squares
   (`SpanMatPROP.comp_graph_cograph_of_pullback`) and lifts `SpanMatPROP.graph R` to
   `IHSp.toSpanMat R : DaggerPROPFunctor (IHSp R) (SpanMatPROP R)`.
2. **Normal-Form Inverse (`SpanMatPROP.toIHSp`)**: sends each matrix span `⟦(k, A, B)⟧` to
   `cMat A ≫ gMat B` in `IHSp R`, proving invariance under span isomorphism via `IHSp.span_iso_eq`
   and preservation of composition via `IHSp.pullback_eq`.
3. **Strict Completeness & Fullness (`IHSp.equivSpanMat`, `IHSp.toSpanMat_isComplete`,
   `IHSp.toSpanMat_isFull`, `IHSp.toSpanMat_bijective`)**: proves `toSpanMat` and `toIHSp` are
   mutually inverse dagger PROP functors.
4. **Non-Strict Finite-Dimensional Completeness (`IHSp.toLinSpanFGFree`,
   `IHSp.daggerEquivLinSpanFGFree`, `IHSp.toLinSpanFGFree_map_eq_iff`)**: composes with
   `spanMatDaggerEquivLinSpanFGFree` to establish a braided strong monoidal dagger equivalence
   `(IHSp R).toPROP.Obj ≌ LinSpanFGFree.{u} R`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

namespace InteractingHopf

namespace IHSp

section Soundness

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Axiom `(W1)` in `SpanMatPROP R`: for `l ≠ 0`, `graph [l] ≫ cograph [l] = id 1`. -/
theorem spanMat_w1 (l : R) (hl : l ≠ 0) :
    (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addScale R l))
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addScale R l))) =
      (SpanMatPROP R).id 1 := by
  change (SpanMatPROP R).comp
      ((SpanMatPROP.graph R).map (addScale R l))
      ((SpanMatPROP.cograph R).map (addScale R l)) =
    (SpanMatPROP R).id 1
  have hpb := SpanMatPROP.comp_graph_cograph_of_pullback R
    (addScale R l) (addScale R l) (1 : Matrix (Fin 1) (Fin 1) R) (1 : Matrix (Fin 1) (Fin 1) R)
    rfl (by
      intro p P Q hPQ
      have hEq : P = Q := by
        ext i j
        fin_cases i
        have h0 := congrArg (fun M : Matrix (Fin 1) (Fin p) R => M 0 j) hPQ
        simp only [Matrix.mul_apply, Fin.sum_univ_one, addScale_apply] at h0
        exact mul_left_cancel₀ hl h0
      refine ⟨P, ⟨Matrix.one_mul P, by rw [Matrix.one_mul, hEq]⟩, ?_⟩
      intro H ⟨h1, _⟩
      simpa [Matrix.one_mul] using h1)
  rw [hpb]
  exact (SpanMatPROP R).id_comp _

/-- Axiom `(W2)` in `SpanMatPROP R`: `graph addUnit ≫ cograph addUnit = id 0`. -/
theorem spanMat_w2 :
    (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addUnit R))
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addUnit R))) =
      (SpanMatPROP R).id 0 := by
  change (SpanMatPROP R).comp
      ((SpanMatPROP.graph R).map (addUnit R))
      ((SpanMatPROP.cograph R).map (addUnit R)) =
    (SpanMatPROP R).id 0
  have hpb := SpanMatPROP.comp_graph_cograph_of_pullback R
    (addUnit R) (addUnit R) (1 : Matrix (Fin 0) (Fin 0) R) (1 : Matrix (Fin 0) (Fin 0) R)
    rfl (by
      intro p P Q _
      refine ⟨P, ⟨by ext i _; exact i.elim0, by ext i _; exact i.elim0⟩, ?_⟩
      intro H _
      ext i _; exact i.elim0)
  rw [hpb]
  exact (SpanMatPROP R).id_comp _

/-- Axiom `(W3)` (white Frobenius law) in `SpanMatPROP R`. -/
theorem spanMat_w3 :
    (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addMul R))
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addMul R))) =
      (SpanMatPROP R).comp (m := 2) (n := 3) (k := 2)
        ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addMul R)))
          ((SpanMatPROP R).id 1))
        ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((SpanMatPROP R).id 1) ((SpanMatPROP.graph R).map (addMul R))) := by
  change (SpanMatPROP R).comp
      ((SpanMatPROP.graph R).map (addMul R))
      ((SpanMatPROP.cograph R).map (addMul R)) =
    (SpanMatPROP R).comp (m := 2) (n := 3) (k := 2)
      ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((SpanMatPROP.cograph R).map (addMul R))
        ((SpanMatPROP R).id 1))
      ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
        ((SpanMatPROP R).id 1) ((SpanMatPROP.graph R).map (addMul R)))
  let C : Matrix (Fin 2) (Fin 3) R := addTensor (addMul R) (1 : Matrix (Fin 1) (Fin 1) R)
  let D : Matrix (Fin 2) (Fin 3) R := addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addMul R)
  have hC_mul : ∀ {p : ℕ} (H : Matrix (Fin 3) (Fin p) R) (j : Fin p),
      (C * H) 0 j = H 0 j + H 1 j ∧ (C * H) 1 j = H 2 j := by
    intro p H j
    constructor <;>
      simp [C, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, addTensor_apply_val, addMul]
  have hD_mul : ∀ {p : ℕ} (H : Matrix (Fin 3) (Fin p) R) (j : Fin p),
      (D * H) 0 j = H 0 j ∧ (D * H) 1 j = H 1 j + H 2 j := by
    intro p H j
    constructor <;>
      simp [D, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three, addTensor_apply_val, addMul]
  have hcond : addMul R * C = addMul R * D := by
    ext i j
    fin_cases i; fin_cases j <;>
      simp [C, D, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, addTensor_apply_val, addMul]
  have huniq : ∀ {p : ℕ} (P Q : Matrix (Fin 2) (Fin p) R),
      addMul R * P = addMul R * Q →
        ∃! H : Matrix (Fin 3) (Fin p) R, C * H = P ∧ D * H = Q := by
    intro p P Q hPQ
    have hsum : ∀ j : Fin p, P 0 j + P 1 j = Q 0 j + Q 1 j := by
      intro j
      have h0 := congrArg (fun M : Matrix (Fin 1) (Fin p) R => M 0 j) hPQ
      simpa [Matrix.mul_apply, Fin.sum_univ_two, addMul] using h0
    let H0 : Matrix (Fin 3) (Fin p) R := Matrix.of fun i j =>
      match i with
      | ⟨0, _⟩ => Q 0 j
      | ⟨1, _⟩ => P 0 j - Q 0 j
      | ⟨2, _⟩ => P 1 j
    refine ⟨H0, ⟨?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i
      · change (C * H0) 0 j = P 0 j
        rw [(hC_mul H0 j).1]
        change Q 0 j + (P 0 j - Q 0 j) = P 0 j
        abel
      · change (C * H0) 1 j = P 1 j
        rw [(hC_mul H0 j).2]; rfl
    · ext i j
      fin_cases i
      · change (D * H0) 0 j = Q 0 j
        rw [(hD_mul H0 j).1]; rfl
      · change (D * H0) 1 j = Q 1 j
        rw [(hD_mul H0 j).2]
        change (P 0 j - Q 0 j) + P 1 j = Q 1 j
        have hs := hsum j
        calc
          P 0 j - Q 0 j + P 1 j = (P 0 j + P 1 j) - Q 0 j := by abel
          _ = (Q 0 j + Q 1 j) - Q 0 j := by rw [hs]
          _ = Q 1 j := by abel
    · intro H ⟨hCH, hDH⟩
      ext i j
      have h0 : H 0 j = Q 0 j := by
        rw [← (hD_mul H j).1, hDH]
      have h2 : H 2 j = P 1 j := by
        rw [← (hC_mul H j).2, hCH]
      have h01 : H 0 j + H 1 j = P 0 j := by
        rw [← (hC_mul H j).1, hCH]
      fin_cases i
      · exact h0
      · change H 1 j = P 0 j - Q 0 j
        rw [← h0, ← h01]; abel
      · exact h2
  have hpb := SpanMatPROP.comp_graph_cograph_of_pullback R (addMul R) (addMul R) C D hcond huniq
  rw [hpb]
  have hC : (SpanMatPROP.cograph R).map C =
      (SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((SpanMatPROP.cograph R).map (addMul R)) ((SpanMatPROP R).id 1) := by
    have h1 := (SpanMatPROP.cograph R).map_tensor
      (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (addMul R) ((MatAddPROP R).op.id 1)
    rw [(SpanMatPROP.cograph R).map_id] at h1
    exact h1
  have hD : (SpanMatPROP.graph R).map D =
      (SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
        ((SpanMatPROP R).id 1) ((SpanMatPROP.graph R).map (addMul R)) := by
    have h1 := (SpanMatPROP.graph R).map_tensor
      (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((MatAddPROP R).id 1) (addMul R)
    rw [(SpanMatPROP.graph R).map_id] at h1
    exact h1
  rw [hC, hD]

/-- Axiom `(W4)` (black Frobenius law) in `SpanMatPROP R`. -/
theorem spanMat_w4 :
    (SpanMatPROP R).comp (m := 2) (n := 3) (k := 2)
        ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
          ((SpanMatPROP.graph R).map (addComul R)) ((SpanMatPROP R).id 1))
        ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
          ((SpanMatPROP R).id 1)
          ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addComul R)))) =
      (SpanMatPROP R).comp
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addComul R)))
        ((SpanMatPROP.graph R).map (addComul R)) := by
  change (SpanMatPROP R).comp (m := 2) (n := 3) (k := 2)
      ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
        ((SpanMatPROP.graph R).map (addComul R)) ((SpanMatPROP R).id 1))
      ((SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
        ((SpanMatPROP R).id 1)
        ((SpanMatPROP.cograph R).map (addComul R))) =
    (SpanMatPROP R).comp
      ((SpanMatPROP.cograph R).map (addComul R))
      ((SpanMatPROP.graph R).map (addComul R))
  let A : Matrix (Fin 3) (Fin 2) R := addTensor (addComul R) (1 : Matrix (Fin 1) (Fin 1) R)
  let B : Matrix (Fin 3) (Fin 2) R := addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addComul R)
  have hA : (SpanMatPROP R).tensor (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1)
      ((SpanMatPROP.graph R).map (addComul R)) ((SpanMatPROP R).id 1) =
      (SpanMatPROP.graph R).map A := by
    have h1 := (SpanMatPROP.graph R).map_tensor
      (m₁ := 1) (n₁ := 2) (m₂ := 1) (n₂ := 1) (addComul R) ((MatAddPROP R).id 1)
    rw [(SpanMatPROP.graph R).map_id] at h1
    exact h1.symm
  have hB : (SpanMatPROP R).tensor (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1)
      ((SpanMatPROP R).id 1) ((SpanMatPROP.cograph R).map (addComul R)) =
      (SpanMatPROP.cograph R).map B := by
    have h1 := (SpanMatPROP.cograph R).map_tensor
      (m₁ := 1) (n₁ := 1) (m₂ := 2) (n₂ := 1) ((MatAddPROP R).op.id 1) (addComul R)
    rw [(SpanMatPROP.cograph R).map_id] at h1
    exact h1.symm
  rw [hA, hB]
  have hcond : A * addComul R = B * addComul R := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Matrix.one_apply, addTensor_apply_val, addComul]
  have huniq : ∀ {p : ℕ} (P Q : Matrix (Fin 2) (Fin p) R),
      A * P = B * Q →
        ∃! H : Matrix (Fin 1) (Fin p) R, addComul R * H = P ∧ addComul R * H = Q := by
    intro p P Q hPQ
    have h0 : ∀ j, P 0 j = Q 0 j := fun j => by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin p) R => M 0 j) hPQ
      simpa [A, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        addTensor_apply_val, addComul] using h
    have h1 : ∀ j, P 0 j = Q 1 j := fun j => by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin p) R => M 1 j) hPQ
      simpa [A, B, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul] using h
    have h2 : ∀ j, P 1 j = Q 1 j := fun j => by
      have h := congrArg (fun M : Matrix (Fin 3) (Fin p) R => M 2 j) hPQ
      simpa [A, B, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
        addTensor_apply_val, addComul] using h
    let H0 : Matrix (Fin 1) (Fin p) R := Matrix.of fun _ j => P 0 j
    refine ⟨H0, ⟨?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i
      · simp [H0, Matrix.mul_apply, addComul]
      · simp [H0, Matrix.mul_apply, addComul, h2 j, h1 j]
    · ext i j
      fin_cases i
      · simp [H0, Matrix.mul_apply, addComul, h0 j]
      · simp [H0, Matrix.mul_apply, addComul, h1 j]
    · intro H ⟨hHP, _⟩
      ext i j
      fin_cases i
      have h := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 0 j) hHP
      simpa [H0, Matrix.mul_apply, addComul] using h
  exact SpanMatPROP.comp_graph_cograph_of_pullback R A B (addComul R) (addComul R) hcond huniq

/-- Axiom `(W5)` (white-cup / black-cup antipode law) in `SpanMatPROP R`. -/
theorem spanMat_w5 :
    (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addUnit R))
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addMul R))) =
      (SpanMatPROP R).comp
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addCounit R)))
        ((SpanMatPROP R).comp
          ((SpanMatPROP.graph R).map (addComul R))
          ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
            ((SpanMatPROP.graph R).map (addScale R (-1))))) := by
  change (SpanMatPROP R).comp
      ((SpanMatPROP.graph R).map (addUnit R))
      ((SpanMatPROP.cograph R).map (addMul R)) =
    (SpanMatPROP R).comp
      ((SpanMatPROP.cograph R).map (addCounit R))
      ((SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addComul R))
        ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
          ((SpanMatPROP.graph R).map (addScale R (-1)))))
  let S : Matrix (Fin 2) (Fin 2) R := addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addScale R (-1))
  let D : Matrix (Fin 2) (Fin 1) R := S * addComul R
  have hD_val : D 0 0 = 1 ∧ D 1 0 = -1 := by
    constructor <;>
      simp [D, S, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul, addScale]
  have hD_map :
      (SpanMatPROP R).comp
          ((SpanMatPROP.graph R).map (addComul R))
          ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
            ((SpanMatPROP.graph R).map (addScale R (-1)))) =
        (SpanMatPROP.graph R).map D := by
    have ht : (SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
          ((SpanMatPROP.graph R).map (addScale R (-1))) =
        (SpanMatPROP.graph R).map S := by
      have h1 := (SpanMatPROP.graph R).map_tensor
        (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 1) ((MatAddPROP R).id 1) (addScale R (-1))
      rw [(SpanMatPROP.graph R).map_id] at h1
      exact h1.symm
    rw [ht]
    exact ((SpanMatPROP.graph R).map_comp (m := 1) (n := 2) (k := 2) (addComul R) S).symm
  rw [hD_map]
  have hcond : addUnit R * addCounit R = addMul R * D := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, addUnit, addMul, hD_val.1, hD_val.2]
  have huniq : ∀ {p : ℕ} (P : Matrix (Fin 0) (Fin p) R) (Q : Matrix (Fin 2) (Fin p) R),
      addUnit R * P = addMul R * Q →
        ∃! H : Matrix (Fin 1) (Fin p) R, addCounit R * H = P ∧ D * H = Q := by
    intro p P Q hPQ
    have hsum : ∀ j, Q 0 j + Q 1 j = 0 := fun j => by
      have h := congrArg (fun M : Matrix (Fin 1) (Fin p) R => M 0 j) hPQ
      simpa [Matrix.mul_apply, Fin.sum_univ_two, addUnit, addMul] using h.symm
    let H0 : Matrix (Fin 1) (Fin p) R := Matrix.of fun _ j => Q 0 j
    refine ⟨H0, ⟨by ext i _; exact i.elim0, ?_⟩, ?_⟩
    · ext i j
      fin_cases i
      · simp [H0, Matrix.mul_apply, hD_val.1]
      · change (D * H0) 1 j = Q 1 j
        simp only [H0, Matrix.mul_apply, Fin.sum_univ_one, hD_val.2, Matrix.of_apply, neg_one_mul]
        exact neg_eq_of_add_eq_zero_right (hsum j)
    · intro H ⟨_, hHQ⟩
      ext i j
      fin_cases i
      have h := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 0 j) hHQ
      simpa [H0, Matrix.mul_apply, hD_val.1] using h
  exact SpanMatPROP.comp_graph_cograph_of_pullback R (addUnit R) (addMul R) (addCounit R) D
    hcond huniq

/-- Axiom `(W7)` (scalar-cograph slide across black copy) in `SpanMatPROP R`. -/
theorem spanMat_w7 (k : R) :
    (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addComul R))
        ((SpanMatPROP R).tensor
          ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addScale R k)))
          ((SpanMatPROP R).id 1)) =
      (SpanMatPROP R).comp
        ((SpanMatPROP R).dagger ((SpanMatPROP.graph R).map (addScale R k)))
        ((SpanMatPROP R).comp
          ((SpanMatPROP.graph R).map (addComul R))
          ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
            ((SpanMatPROP.graph R).map (addScale R k)))) := by
  change (SpanMatPROP R).comp
      ((SpanMatPROP.graph R).map (addComul R))
      ((SpanMatPROP R).tensor
        ((SpanMatPROP.cograph R).map (addScale R k))
        ((SpanMatPROP R).id 1)) =
    (SpanMatPROP R).comp
      ((SpanMatPROP.cograph R).map (addScale R k))
      ((SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addComul R))
        ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
          ((SpanMatPROP.graph R).map (addScale R k))))
  let B : Matrix (Fin 2) (Fin 2) R := addTensor (addScale R k) (1 : Matrix (Fin 1) (Fin 1) R)
  let S : Matrix (Fin 2) (Fin 2) R := addTensor (1 : Matrix (Fin 1) (Fin 1) R) (addScale R k)
  let D : Matrix (Fin 2) (Fin 1) R := S * addComul R
  have hB_map : (SpanMatPROP R).tensor
        ((SpanMatPROP.cograph R).map (addScale R k)) ((SpanMatPROP R).id 1) =
      (SpanMatPROP.cograph R).map B := by
    have h1 := (SpanMatPROP.cograph R).map_tensor
      (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 1) (addScale R k) ((MatAddPROP R).op.id 1)
    rw [(SpanMatPROP.cograph R).map_id] at h1
    exact h1.symm
  have hD_map : (SpanMatPROP R).comp
        ((SpanMatPROP.graph R).map (addComul R))
        ((SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
          ((SpanMatPROP.graph R).map (addScale R k))) =
      (SpanMatPROP.graph R).map D := by
    have ht : (SpanMatPROP R).tensor ((SpanMatPROP R).id 1)
          ((SpanMatPROP.graph R).map (addScale R k)) =
        (SpanMatPROP.graph R).map S := by
      have h1 := (SpanMatPROP.graph R).map_tensor
        (m₁ := 1) (n₁ := 1) (m₂ := 1) (n₂ := 1) ((MatAddPROP R).id 1) (addScale R k)
      rw [(SpanMatPROP.graph R).map_id] at h1
      exact h1.symm
    rw [ht]
    exact ((SpanMatPROP.graph R).map_comp (m := 1) (n := 2) (k := 2) (addComul R) S).symm
  rw [hB_map, hD_map]
  have hD_val : D 0 0 = 1 ∧ D 1 0 = k := by
    constructor <;>
      simp [D, S, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul, addScale]
  have hcond : addComul R * addScale R k = B * D := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul, addScale,
        hD_val.1, hD_val.2]
  have huniq : ∀ {p : ℕ} (P : Matrix (Fin 1) (Fin p) R) (Q : Matrix (Fin 2) (Fin p) R),
      addComul R * P = B * Q →
        ∃! H : Matrix (Fin 1) (Fin p) R, addScale R k * H = P ∧ D * H = Q := by
    intro p P Q hPQ
    have h0 : ∀ j, P 0 j = k * Q 0 j := fun j => by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 0 j) hPQ
      simpa [B, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul, addScale] using h
    have h1 : ∀ j, P 0 j = Q 1 j := fun j => by
      have h := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 1 j) hPQ
      simpa [B, Matrix.mul_apply, Fin.sum_univ_two, addTensor_apply_val, addComul, addScale] using h
    let H0 : Matrix (Fin 1) (Fin p) R := Matrix.of fun _ j => Q 0 j
    refine ⟨H0, ⟨?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i
      simp [H0, Matrix.mul_apply, addScale, h0 j]
    · ext i j
      fin_cases i
      · simp [H0, Matrix.mul_apply, hD_val.1]
      · simp [H0, Matrix.mul_apply, hD_val.2, ← h0 j, h1 j]
    · intro H ⟨_, hHQ⟩
      ext i j
      fin_cases i
      have h := congrArg (fun M : Matrix (Fin 2) (Fin p) R => M 0 j) hHQ
      simpa [H0, Matrix.mul_apply, hD_val.1] using h
  exact SpanMatPROP.comp_graph_cograph_of_pullback R (addComul R) B (addScale R k) D hcond huniq

/-- **Soundness functor `IHSp.toSpanMat R`**: canonical dagger PROP functor interpreting
$\mathbf{IH}_R^{\mathrm{Sp}}$ into linear matrix spans `SpanMatPROP R` over any PID `R`. -/
noncomputable def toSpanMat : DaggerPROPFunctor (IHSp R) (SpanMatPROP R) :=
  IHSp.lift (SpanMatPROP.graph R)
    (spanMat_w1 R) (spanMat_w2 R) (spanMat_w3 R) (spanMat_w4 R) (spanMat_w5 R) (spanMat_w7 R)

@[simp]
theorem toSpanMat_g {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toSpanMat R).map (gMat A) = (SpanMatPROP.graph R).map A :=
  rfl

@[simp]
theorem toSpanMat_c {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toSpanMat R).map (cMat A) = (SpanMatPROP.cograph R).map A :=
  rfl

@[simp]
theorem toSpanMat_bone :
    (toSpanMat R).map ((IHSp R).comp (cMat (addCounit R)) (gMat (addCounit R))) =
      SpanMatPROP.bone R := by
  rw [(toSpanMat R).map_comp, toSpanMat_c, toSpanMat_g, ← SpanMatPROP.bone_eq]

end Soundness

end IHSp

end InteractingHopf

/-! ### 2. Normal-Form Inverse Functor `SpanMatPROP.toIHSp` -/

namespace SpanMatPROP

open InteractingHopf

section Inverse

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- **Normal-form inverse functor `SpanMatPROP.toIHSp R`**: sends each isomorphism class of matrix
spans `⟦(k, A, B)⟧` to the syntactic span normal form `cMat A ≫ gMat B` in `IHSp R`. -/
noncomputable def toIHSp : DaggerPROPFunctor (SpanMatPROP R) (IHSp R) where
  map := Quotient.lift
    (fun s : RawMatSpan R _ _ => (IHSp R).comp (IHSp.cMat s.left) (IHSp.gMat s.right))
    (fun s₁ s₂ h => by
      obtain ⟨hk, U, hL, hR⟩ := (RawMatSpan.spanIso_iff_exists_unit s₁ s₂).mp h
      cases s₁ with | mk k₁ L₁ R₁ =>
      cases s₂ with | mk k₂ L₂ R₂ =>
      dsimp only at hk U hL hR
      subst hk
      have hL' : L₁ * (U : Matrix (Fin k₁) (Fin k₁) R) = L₂ := by
        simpa [Matrix.submatrix_id_id] using hL
      have hR' : R₁ * (U : Matrix (Fin k₁) (Fin k₁) R) = R₂ := by
        simpa [Matrix.submatrix_id_id] using hR
      rw [← hL', ← hR', IHSp.span_iso_eq L₁ R₁ U])
  map_id n := by
    change (IHSp R).comp (IHSp.cMat (1 : Matrix (Fin n) (Fin n) R))
        (IHSp.gMat (1 : Matrix (Fin n) (Fin n) R)) = (IHSp R).id n
    rw [IHSp.cMat_one, IHSp.gMat_one, (IHSp R).id_comp]
  map_comp {m n k} f g := by
    refine Quotient.inductionOn₂ f g fun s₁ s₂ => ?_
    let d := Matrix.pidPullbackData s₁.right s₂.left
    change (IHSp R).comp (IHSp.cMat (s₁.left * d.C)) (IHSp.gMat (s₂.right * d.D)) =
      (IHSp R).comp
        ((IHSp R).comp (IHSp.cMat s₁.left) (IHSp.gMat s₁.right))
        ((IHSp R).comp (IHSp.cMat s₂.left) (IHSp.gMat s₂.right))
    rw [IHSp.cMat_mul, IHSp.gMat_mul, (IHSp R).assoc, ← (IHSp R).assoc (IHSp.cMat d.C),
      ← IHSp.pullback_eq s₁.right s₂.left d.C d.D d.condition d.existsUnique]
    simp only [(IHSp R).assoc]
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    refine Quotient.inductionOn₂ f g fun s₁ s₂ => ?_
    change (IHSp R).comp (IHSp.cMat (addTensor s₁.left s₂.left))
        (IHSp.gMat (addTensor s₁.right s₂.right)) =
      (IHSp R).tensor
        ((IHSp R).comp (IHSp.cMat s₁.left) (IHSp.gMat s₁.right))
        ((IHSp R).comp (IHSp.cMat s₂.left) (IHSp.gMat s₂.right))
    rw [IHSp.cMat_addTensor, IHSp.gMat_addTensor, (IHSp R).tensor_comp]
  map_braid m n := by
    change (IHSp R).comp (IHSp.cMat (1 : Matrix (Fin (m + n)) (Fin (m + n)) R))
        (IHSp.gMat (addBraid R m n)) = (IHSp R).braid m n
    rw [IHSp.cMat_one, (IHSp R).id_comp, IHSp.gMat_braid]
  map_dagger {m n} f := by
    refine Quotient.inductionOn f fun s => ?_
    change (IHSp R).comp (IHSp.cMat s.right) (IHSp.gMat s.left) =
      (IHSp R).dagger ((IHSp R).comp (IHSp.cMat s.left) (IHSp.gMat s.right))
    rw [(IHSp R).dagger_comp, IHSp.dagger_gMat, IHSp.dagger_cMat]

@[simp]
theorem toIHSp_ofSpan {m n k : ℕ} (A : Matrix (Fin m) (Fin k) R) (B : Matrix (Fin n) (Fin k) R) :
    (toIHSp R).map (SpanMatPROP.ofSpan (⟨k, A, B⟩ : RawMatSpan R m n)) =
      (IHSp R).comp (IHSp.cMat A) (IHSp.gMat B) :=
  rfl

@[simp]
theorem toIHSp_graph {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    (toIHSp R).map ((SpanMatPROP.graph R).map A) = IHSp.gMat A := by
  change (IHSp R).comp (IHSp.cMat (1 : Matrix (Fin m) (Fin m) R)) (IHSp.gMat A) = IHSp.gMat A
  rw [IHSp.cMat_one, (IHSp R).id_comp]

@[simp]
theorem toIHSp_cograph {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    (toIHSp R).map ((SpanMatPROP.cograph R).map A) = IHSp.cMat A := by
  change (IHSp R).comp (IHSp.cMat A) (IHSp.gMat (1 : Matrix (Fin n) (Fin n) R)) = IHSp.cMat A
  rw [IHSp.gMat_one, (IHSp R).comp_id]

end Inverse

end SpanMatPROP

/-! ### 3. Main Completeness Theorem for Linear Spans (BSZ Theorem 5.5) -/

namespace InteractingHopf

namespace IHSp

section Completeness

variable (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

/-- Left inverse: `toIHSp ∘ toSpanMat = id` on `IHSp R`. -/
@[simp]
theorem toIHSp_comp_toSpanMat {m n : ℕ} (f : (IHSp R).Hom m n) :
    (SpanMatPROP.toIHSp R).map ((toSpanMat R).map f) = f := by
  have hEq : (toSpanMat R).comp (SpanMatPROP.toIHSp R) = DaggerPROPFunctor.id (IHSp R) := by
    have h1 := IHSp.lift_unique (g R)
      (IHSp.w1 (R := R)) (IHSp.w2 (R := R)) (IHSp.w3 (R := R))
      (IHSp.w4 (R := R)) (IHSp.w5 (R := R)) (IHSp.w7 (R := R))
      ((toSpanMat R).comp (SpanMatPROP.toIHSp R))
      (PROPFunctor.ext fun A => SpanMatPROP.toIHSp_graph R A)
    have h2 := IHSp.lift_unique (g R)
      (IHSp.w1 (R := R)) (IHSp.w2 (R := R)) (IHSp.w3 (R := R))
      (IHSp.w4 (R := R)) (IHSp.w5 (R := R)) (IHSp.w7 (R := R))
      (DaggerPROPFunctor.id (IHSp R)) rfl
    exact h1.trans h2.symm
  exact congrArg (fun F : DaggerPROPFunctor (IHSp R) (IHSp R) => F.map f) hEq

/-- Right inverse: `toSpanMat ∘ toIHSp = id` on `SpanMatPROP R`. -/
@[simp]
theorem toSpanMat_comp_toIHSp {m n : ℕ} (s : (SpanMatPROP R).Hom m n) :
    (toSpanMat R).map ((SpanMatPROP.toIHSp R).map s) = s := by
  refine Quotient.inductionOn s fun ⟨k, A, B⟩ => ?_
  rw [SpanMatPROP.toIHSp_ofSpan, (toSpanMat R).map_comp, toSpanMat_c, toSpanMat_g,
    ← SpanMatPROP.ofSpan_eq_comp]

/-- **BSZ Theorem 5.5 (Strict PROP Isomorphism)**: `IHSp R ≅ SpanMatPROP R` over any PID `R`. -/
noncomputable def equivSpanMat : PROPEquiv (IHSp R).toPROP (SpanMatPROP R).toPROP where
  toFun := (toSpanMat R).toPROPFunctor
  invFun := (SpanMatPROP.toIHSp R).toPROPFunctor
  left_inv := PROPFunctor.ext fun f => toIHSp_comp_toSpanMat R f
  right_inv := PROPFunctor.ext fun s => toSpanMat_comp_toIHSp R s

/-- **Completeness of $\mathbf{IH}_R^{\mathrm{Sp}}$ for `SpanMatPROP R` (BSZ Theorem 5.5)**:
semantically equal diagrams in `SpanMatPROP R` are provably equal in `IHSp R`. -/
theorem toSpanMat_isComplete : (toSpanMat R).toPROPFunctor.IsComplete :=
  PROPFunctor.IsFaithful.isComplete (equivSpanMat R).toFun_isFaithful

/-- **Fullness (Universality) of $\mathbf{IH}_R^{\mathrm{Sp}}$ for `SpanMatPROP R`**:
every matrix span over a PID `R` is denoted by a diagram in `IHSp R`. -/
theorem toSpanMat_isFull : (toSpanMat R).toPROPFunctor.IsFull :=
  (equivSpanMat R).toFun_isFull

/-- Hom-set bijection between `IHSp R` and `SpanMatPROP R`. -/
theorem toSpanMat_bijective {m n : ℕ} :
    Function.Bijective ((toSpanMat R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toSpanMat_isComplete R _ _ h, fun s => toSpanMat_isFull R s⟩

/-! ### 4. Non-Strict Finite-Dimensional Linear Span Completeness (`LinSpanFGFree.{u} R`) -/

/-- Dagger equivalence `(IHSp R).toPROP.Obj ≌ (SpanMatPROP R).toPROP.Obj`. -/
noncomputable def daggerEquivSpanMat :
    DaggerEquivalence (IHSp R).toPROP.Obj (SpanMatPROP R).toPROP.Obj where
  functor := (toSpanMat R).toPROPFunctor.toFunctor
  inverse := (SpanMatPROP.toIHSp R).toPROPFunctor.toFunctor
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} f => by
    change f ≫ 𝟙 Y = 𝟙 X ≫ (SpanMatPROP.toIHSp R).map ((toSpanMat R).map f)
    rw [toIHSp_comp_toSpanMat, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} s => by
    change (toSpanMat R).map ((SpanMatPROP.toIHSp R).map s) ≫ 𝟙 Y = 𝟙 X ≫ s
    rw [toSpanMat_comp_toIHSp, Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    change (toSpanMat R).toPROPFunctor.toFunctor.map (𝟙 X) ≫
        𝟙 ((toSpanMat R).toPROPFunctor.toFunctor.obj X) =
      𝟙 ((toSpanMat R).toPROPFunctor.toFunctor.obj X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  functor_isDagger := inferInstance
  inverse_isDagger := inferInstance
  unitIso_isUnitary X := DaggerCategory.dagger_id X
  counitIso_isUnitary Y := DaggerCategory.dagger_id Y

/-- Semantic interpretation functor `(IHSp R).toPROP.Obj ⥤ LinSpanFGFree.{u} R` into the
non-strict category of finite-dimensional linear spans over a PID `R`. -/
noncomputable def toLinSpanFGFree : (IHSp R).toPROP.Obj ⥤ LinSpanFGFree.{u} R :=
  (toSpanMat R).toPROPFunctor.toFunctor ⋙ spanMatToLinSpanFGFree R

/-- **Non-strict Dagger Equivalence (BSZ Theorem 5.5)**:
`(IHSp R).toPROP.Obj ≌ LinSpanFGFree.{u} R` as dagger categories over any PID `R`. -/
noncomputable def daggerEquivLinSpanFGFree :
    DaggerEquivalence (IHSp R).toPROP.Obj (LinSpanFGFree.{u} R) where
  toEquivalence :=
    (daggerEquivSpanMat R).toEquivalence.trans (spanMatDaggerEquivLinSpanFGFree R).toEquivalence
  functor_isDagger :=
    IsDaggerFunctor.comp (daggerEquivSpanMat R).functor (spanMatDaggerEquivLinSpanFGFree R).functor
  inverse_isDagger :=
    IsDaggerFunctor.comp (spanMatDaggerEquivLinSpanFGFree R).inverse (daggerEquivSpanMat R).inverse
  unitIso_isUnitary X := by
    have h1 : ((daggerEquivSpanMat R).unitIso.hom.app X)† =
        (daggerEquivSpanMat R).unitIso.inv.app X :=
      (daggerEquivSpanMat R).unitIso_isUnitary X
    have h2 : ((spanMatDaggerEquivLinSpanFGFree R).unitIso.hom.app
          ((daggerEquivSpanMat R).functor.obj X))† =
        (spanMatDaggerEquivLinSpanFGFree R).unitIso.inv.app
          ((daggerEquivSpanMat R).functor.obj X) :=
      (spanMatDaggerEquivLinSpanFGFree R).unitIso_isUnitary _
    simp only [DaggerCategory.Iso.IsUnitary, Equivalence.trans_unitIso, NatIso.trans_app,
      Iso.trans_hom, Iso.trans_inv, DaggerCategory.dagger_comp]
    simp [← IsDaggerFunctor.map_dagger, h1, h2]
  counitIso_isUnitary Y := by
    have h1 : ((daggerEquivSpanMat R).counitIso.hom.app
          ((spanMatDaggerEquivLinSpanFGFree R).inverse.obj Y))† =
        (daggerEquivSpanMat R).counitIso.inv.app
          ((spanMatDaggerEquivLinSpanFGFree R).inverse.obj Y) :=
      (daggerEquivSpanMat R).counitIso_isUnitary _
    have h2 : ((spanMatDaggerEquivLinSpanFGFree R).counitIso.hom.app Y)† =
        (spanMatDaggerEquivLinSpanFGFree R).counitIso.inv.app Y :=
      (spanMatDaggerEquivLinSpanFGFree R).counitIso_isUnitary Y
    simp only [DaggerCategory.Iso.IsUnitary, Equivalence.trans_counitIso, NatIso.trans_app,
      Iso.trans_hom, Iso.trans_inv, DaggerCategory.dagger_comp]
    simp [← IsDaggerFunctor.map_dagger, h1, h2]

/-- `IHSp.toLinSpanFGFree R` is an equivalence of categories. -/
noncomputable instance toLinSpanFGFree_isEquivalence : (toLinSpanFGFree R).IsEquivalence :=
  (daggerEquivLinSpanFGFree R).toEquivalence.isEquivalence_functor

noncomputable instance : (toLinSpanFGFree R).Full :=
  inferInstance

noncomputable instance : (toLinSpanFGFree R).Faithful :=
  inferInstance

instance : IsDaggerFunctor (toLinSpanFGFree R) :=
  IsDaggerFunctor.comp (toSpanMat R).toPROPFunctor.toFunctor (spanMatToLinSpanFGFree R)

noncomputable instance : (toLinSpanFGFree R).Monoidal :=
  inferInstanceAs (((toSpanMat R).toPROPFunctor.toFunctor ⋙ spanMatToLinSpanFGFree R).Monoidal)

noncomputable instance : (toLinSpanFGFree R).Braided :=
  inferInstanceAs (((toSpanMat R).toPROPFunctor.toFunctor ⋙ spanMatToLinSpanFGFree R).Braided)

/-- **Non-strict Completeness Corollary**: two diagrams in `IHSp R` are provably equal if and only
if their interpretations in the non-strict category `LinSpanFGFree.{u} R` of finite-dimensional
linear spans are equal. -/
theorem toLinSpanFGFree_map_eq_iff {X Y : (IHSp R).toPROP.Obj} (f g : X ⟶ Y) :
    (toLinSpanFGFree R).map f = (toLinSpanFGFree R).map g ↔ f = g :=
  ⟨fun h => (toLinSpanFGFree R).map_injective h, fun h => congrArg (toLinSpanFGFree R).map h⟩

end Completeness

end IHSp

end InteractingHopf

end CoherenceTheorems
