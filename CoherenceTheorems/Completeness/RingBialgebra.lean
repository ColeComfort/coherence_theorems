/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Perm
public import CoherenceTheorems.Algebra.Hopf
public import CoherenceTheorems.Coherence.FinSet
public import CoherenceTheorems.Coherence.SpanFinSet
public import CoherenceTheorems.Semantics.Matrix.MatAdd
public import CoherenceTheorems.Semantics.Linear.FreeMod
public import CoherenceTheorems.Syntax.RingBialgebra
public import CoherenceTheorems.Completeness.Transfer

/-!
# Completeness of `R`-Linear Bialgebras ($\mathbf{HA}_R \cong \mathbf{Mat}_R$)

This file establishes **Bonchi–Sobociński–Zanasi, Proposition 3.3** (the universal property of
`MatAddPROP R` and completeness / fullness of the syntactic PROP `Syntax.HAPROP R` for matrices
and finite-rank free modules over an arbitrary commutative semiring / ring `R`):

1. **Universal Property of `MatAddPROP R`**:
   - `MatAddPROP.elim B : PROPFunctor (MatAddPROP R) P` for any `B : RingBialgInPROP R P`.
   - `MatAddPROP.elim_μ`, `elim_η`, `elim_δ`, `elim_ε`, `elim_scale`, `elim_unique`,
     `elim_unique_eq`.
   - Downstream shortcuts `CommBialgInPROP.elimZMod2` and `HopfAlgInPROP.elimInt`.
2. **Strict Completeness & Fullness of `Syntax.HAPROP R` (BSZ Proposition 3.3)**:
   - `Syntax.HAPROP.toMatAdd R : PROPFunctor (Syntax.HAPROP R) (MatAddPROP R)`
   - `MatAddPROP.toHAPROP R : PROPFunctor (MatAddPROP R) (Syntax.HAPROP R)`
   - `Syntax.HAPROP.equivMatAdd R : PROPEquiv (Syntax.HAPROP R) (MatAddPROP R)`
   - `Syntax.HAPROP.toMatAdd_isComplete`, `Syntax.HAPROP.toMatAdd_isFull`,
     `Syntax.HAPROP.toMatAdd_bijective`.
3. **Non-Strict Equivalence with `FGFreeMod.{u} R`**:
   - `Syntax.HAPROP.toFGFreeMod R : (Syntax.HAPROP R).Obj ⥤ FGFreeMod.{u} R`
   - `Syntax.HAPROP.equivFGFreeMod R : (Syntax.HAPROP R).Obj ≌ FGFreeMod.{u} R`
   - `Syntax.HAPROP.toFGFreeMod_map_eq_iff`.
-/

@[expose] public section

universe u v w

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

namespace MatAddCoherence

/-! ### `Fin`, `homCast`, and `MatAddPROP` Embeddings -/

private theorem comp3_homCast_mid {P : PROP.{u}} {a b b' c c' d : ℕ}
    (hb : b = b') (hc : c = c')
    (f : P.Hom a b) (g : P.Hom b c) (h : P.Hom c d) :
    P.comp f (P.comp g h) =
      P.comp (homCast rfl hb f) (P.comp (homCast hb hc g) (homCast hc rfl h)) := by
  subst hb; subst hc; rfl

private theorem homCast_op_eq {P : PROP.{u}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom n₁ m₁) :
    (homCast (Hom := P.op.Hom) hm hn f : P.Hom n₂ m₂) = homCast (Hom := P.Hom) hn hm f := by
  subst hm; subst hn; rfl

/-- Fold two copies of `Fin n` onto `Fin n`. -/
def finDup (n : ℕ) : Fin (n + n) → Fin n :=
  Fin.addCases id id

@[simp]
theorem finDup_castAdd (n : ℕ) (i : Fin n) : finDup n (Fin.castAdd n i) = i :=
  Fin.addCases_left i

@[simp]
theorem finDup_natAdd (n : ℕ) (i : Fin n) : finDup n (Fin.natAdd n i) = i :=
  Fin.addCases_right i

theorem finDup_val (n : ℕ) (y : Fin (n + n)) :
    (finDup n y).val = if y.val < n then y.val else y.val - n := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) y
  · rw [finDup_castAdd, Fin.val_castAdd]
    simp [a.isLt]
  · rw [finDup_natAdd, Fin.val_natAdd]
    have h : ¬n + b.val < n := by omega
    simp [h]

/-- `finDup n` typed as a morphism in `FinSetPROP`. -/
def finDupHom (n : ℕ) : FinSetPROP.Hom (n + n) n := finDup n

/-- `finDup n` typed as a morphism in `FinSetOpPROP`. -/
def finDupOp (n : ℕ) : FinSetOpPROP.Hom n (n + n) := finDup n

/-- `Fin.elim0` typed as a morphism in `FinSetPROP`. -/
def finZeroHom (n : ℕ) : FinSetPROP.Hom 0 n := Fin.elim0

/-- `Fin.elim0` typed as a morphism in `FinSetOpPROP`. -/
def finDiscardOp (m : ℕ) : FinSetOpPROP.Hom m 0 := Fin.elim0

/-- Constant function `fun _ => i` typed as a morphism in `FinSetPROP`. -/
def finInjHom {n : ℕ} (i : Fin n) : FinSetPROP.Hom 1 n := fun _ => i

/-- Constant function `fun _ => j` typed as a morphism in `FinSetOpPROP`. -/
def finProjOp {m : ℕ} (j : Fin m) : FinSetOpPROP.Hom m 1 := fun _ => j

/-- `0-1` matrix of a function `f : Fin m → Fin n` in `MatAddPROP R`. -/
def finSetMat (R : Type w) [CommSemiring R] {m n : ℕ} (f : Fin m → Fin n) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if f j = i then 1 else 0

@[simp]
theorem finSetMat_apply (R : Type w) [CommSemiring R] {m n : ℕ} (f : Fin m → Fin n)
    (i : Fin n) (j : Fin m) :
    finSetMat R f i j = if f j = i then 1 else 0 := rfl

/-- Canonical embedding `FinSetPROP ⟶ MatAddPROP R` sending `f` to its `0-1` column matrix. -/
def finSetToMatAdd (R : Type w) [CommSemiring R] : PROPFunctor FinSetPROP (MatAddPROP R) where
  map f := finSetMat R f
  map_id n := by
    apply Matrix.ext; intro i j
    change (if j = i then (1 : R) else 0) = (1 : Matrix (Fin n) (Fin n) R) i j
    rw [Matrix.one_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h
      simp [h, h']
  map_comp f g := by
    apply Matrix.ext; intro i j
    change (if g (f j) = i then (1 : R) else 0) =
      ∑ k : Fin _, (if g k = i then (1 : R) else 0) * (if f j = k then 1 else 0)
    have hsum : ∀ k : Fin _,
        (if g k = i then (1 : R) else 0) * (if f j = k then 1 else 0) =
          if k = f j then (if g k = i then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = f j
      · subst hk; simp
      · have hk' : f j ≠ k := Ne.symm hk
        simp [hk, hk']
    simp_rw [hsum]
    simp
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    let f' : Fin m₁ → Fin n₁ := f
    let g' : Fin m₂ → Fin n₂ := g
    apply Matrix.ext; intro i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i <;>
      refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · change (if finFunTensor f' g' (Fin.castAdd m₂ j₁) = Fin.castAdd n₂ i₁ then (1 : R) else 0) =
        addTensor (finSetMat R f') (finSetMat R g') (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁)
      rw [finFunTensor_apply_castAdd, addTensor_apply_castAdd_castAdd, finSetMat_apply]
      simp
    · change (if finFunTensor f' g' (Fin.natAdd m₁ j₂) = Fin.castAdd n₂ i₁ then (1 : R) else 0) =
        addTensor (finSetMat R f') (finSetMat R g') (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂)
      rw [finFunTensor_apply_natAdd, addTensor_apply_castAdd_natAdd]
      have hne : Fin.natAdd n₁ (g' j₂) ≠ Fin.castAdd n₂ i₁ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · change (if finFunTensor f' g' (Fin.castAdd m₂ j₁) = Fin.natAdd n₁ i₂ then (1 : R) else 0) =
        addTensor (finSetMat R f') (finSetMat R g') (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁)
      rw [finFunTensor_apply_castAdd, addTensor_apply_natAdd_castAdd]
      have hne : Fin.castAdd n₂ (f' j₁) ≠ Fin.natAdd n₁ i₂ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
    · change (if finFunTensor f' g' (Fin.natAdd m₁ j₂) = Fin.natAdd n₁ i₂ then (1 : R) else 0) =
        addTensor (finSetMat R f') (finSetMat R g') (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂)
      rw [finFunTensor_apply_natAdd, addTensor_apply_natAdd_natAdd, finSetMat_apply]
      simp
  map_braid m n := by
    apply Matrix.ext; intro i j
    change (if finEquivBraid m n j = i then (1 : R) else 0) =
      permMatrix R (finEquivBraid m n) i j
    rw [permMatrix_apply]
    by_cases h : i = finEquivBraid m n j
    · subst h; simp
    · have h' : finEquivBraid m n j ≠ i := Ne.symm h
      simp [h, h']

theorem finSetToMatAdd_merge2 (R : Type w) [CommSemiring R] :
    (finSetToMatAdd R).map FinSetPROP.merge2 = addMul R := by
  apply Matrix.ext; intro i j
  fin_cases i
  change (if (0 : Fin 1) = 0 then (1 : R) else 0) = 1
  simp

theorem finSetToMatAdd_unit0 (R : Type w) [CommSemiring R] :
    (finSetToMatAdd R).map FinSetPROP.unit0 = addUnit R := by
  apply Matrix.ext; intro _ j; exact j.elim0

theorem finSetToMatAdd_eq_elim (R : Type w) [CommSemiring R] :
    finSetToMatAdd R = FinSetPROP.elim (MatAddPROP.commBialg R).toCommMonInPROP :=
  FinSetPROP.elim_unique (MatAddPROP.commBialg R).toCommMonInPROP (finSetToMatAdd R)
    (finSetToMatAdd_merge2 R) (finSetToMatAdd_unit0 R)

/-- Transpose `0-1` matrix of a morphism `f : FinSetOpPROP.Hom m n` in `MatAddPROP R`. -/
def finSetOpMat (R : Type w) [CommSemiring R] {m n : ℕ} (f : Fin n → Fin m) :
    Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j => if f i = j then 1 else 0

@[simp]
theorem finSetOpMat_apply (R : Type w) [CommSemiring R] {m n : ℕ} (f : Fin n → Fin m)
    (i : Fin n) (j : Fin m) :
    finSetOpMat R f i j = if f i = j then 1 else 0 := rfl

/-- Canonical embedding `FinSetOpPROP ⟶ MatAddPROP R` sending `f` to `(finSetMat R f)ᵀ`. -/
def finSetOpToMatAdd (R : Type w) [CommSemiring R] : PROPFunctor FinSetOpPROP (MatAddPROP R) where
  map f := finSetOpMat R f
  map_id n := by
    have hid : finSetMat R (FinSetPROP.id n) = (1 : Matrix (Fin n) (Fin n) R) :=
      (finSetToMatAdd R).map_id n
    change (finSetMat R (FinSetPROP.id n))ᵀ = (1 : Matrix (Fin n) (Fin n) R)
    rw [hid, Matrix.transpose_one]
  map_comp {m n k} f g := by
    let f' : FinSetPROP.Hom n m := f
    let g' : FinSetPROP.Hom k n := g
    have hcomp : finSetMat R (FinSetPROP.comp g' f') = finSetMat R f' * finSetMat R g' :=
      (finSetToMatAdd R).map_comp g' f'
    change (finSetMat R (FinSetPROP.comp g' f'))ᵀ = (finSetMat R g')ᵀ * (finSetMat R f')ᵀ
    rw [hcomp]
    exact Matrix.transpose_mul (finSetMat R f') (finSetMat R g')
  map_tensor {m₁ n₁ m₂ n₂} f g := by
    let f' : FinSetPROP.Hom n₁ m₁ := f
    let g' : FinSetPROP.Hom n₂ m₂ := g
    have hten : finSetMat R (FinSetPROP.tensor f' g') =
        addTensor (finSetMat R f') (finSetMat R g') :=
      (finSetToMatAdd R).map_tensor f' g'
    change (finSetMat R (FinSetPROP.tensor f' g'))ᵀ =
      addTensor (finSetMat R f')ᵀ (finSetMat R g')ᵀ
    rw [hten]
    exact (MatAddTransposeDaggerPROP R).dagger_tensor (finSetMat R f') (finSetMat R g')
  map_braid m n := by
    have hbr : finSetMat R (FinSetPROP.braid n m) = addBraid R n m :=
      (finSetToMatAdd R).map_braid n m
    change (finSetMat R (FinSetPROP.braid n m))ᵀ = addBraid R m n
    rw [hbr]
    exact (MatAddTransposeDaggerPROP R).dagger_braid n m

theorem finSetOpToMatAdd_split2 (R : Type w) [CommSemiring R] :
    (finSetOpToMatAdd R).map FinSetOpPROP.split2 = addComul R := by
  have hm : finSetMat R FinSetPROP.merge2 = addMul R := finSetToMatAdd_merge2 R
  change (finSetMat R FinSetPROP.merge2)ᵀ = addComul R
  rw [hm]
  exact addMul_transpose R

theorem finSetOpToMatAdd_counit0 (R : Type w) [CommSemiring R] :
    (finSetOpToMatAdd R).map FinSetOpPROP.counit0 = addCounit R := by
  have hu : finSetMat R FinSetPROP.unit0 = addUnit R := finSetToMatAdd_unit0 R
  change (finSetMat R FinSetPROP.unit0)ᵀ = addCounit R
  rw [hu]
  exact addUnit_transpose R

theorem finSetOpToMatAdd_eq_elim (R : Type w) [CommSemiring R] :
    finSetOpToMatAdd R = FinSetOpPROP.elim (MatAddPROP.commBialg R).toCommComonInPROP :=
  FinSetOpPROP.elim_unique (MatAddPROP.commBialg R).toCommComonInPROP (finSetOpToMatAdd R)
    (finSetOpToMatAdd_split2 R) (finSetOpToMatAdd_counit0 R)

/-- Identity PROP isomorphism from `MatAddPROP ℕ` to `MatNatPROP.toPROP`. -/
def matAddNatToMatNat : PROPFunctor (MatAddPROP ℕ) MatNatPROP.toPROP where
  map A := A
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor {m₁ n₁ m₂ n₂} A B := by
    let A' : Matrix (Fin n₁) (Fin m₁) ℕ := A
    let B' : Matrix (Fin n₂) (Fin m₂) ℕ := B
    apply Matrix.ext; intro i j
    change addTensor A' B' i j = matNatTensor A' B' i j
    rw [addTensor_apply_val, matNatTensor_apply_val]
  map_braid m n := by
    apply Matrix.ext; intro i j
    change permMatrix ℕ (finEquivBraid m n) i j = matNatPermMatrix (finEquivBraid m n) i j
    rw [permMatrix_apply, matNatPermMatrix_apply]
    by_cases h : i = finEquivBraid m n j
    · subst h; simp
    · have h' : finEquivBraid m n j ≠ i := Ne.symm h
      simp [h, h']

/-- Canonical `ℕ`-matrix evaluation `MatAddPROP ℕ ⟶ P` via `SpanFinSetPROP ≅ MatNatPROP`. -/
noncomputable def natElim {P : PROP.{u}} (B : CommBialgInPROP P) :
    PROPFunctor (MatAddPROP ℕ) P :=
  matAddNatToMatNat.comp (matNatToSpan.comp (SpanFinSetPROP.elim B))

private theorem spanToMatNat_merge2 :
    spanToMatNat.map SpanFinSetPROP.merge2 = addMul ℕ := by
  apply Matrix.ext; intro i j
  fin_cases i; fin_cases j
  · change Fintype.card { x : Fin 2 // (0 : Fin 1) = 0 ∧ x = 0 } = 1
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl, rfl⟩, fun ⟨x, _, hx⟩ => Subtype.ext hx⟩
  · change Fintype.card { x : Fin 2 // (0 : Fin 1) = 0 ∧ x = 1 } = 1
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl, rfl⟩, fun ⟨x, _, hx⟩ => Subtype.ext hx⟩

private theorem spanToMatNat_unit0 :
    spanToMatNat.map SpanFinSetPROP.unit0 = addUnit ℕ := by
  apply Matrix.ext; intro _ j; exact j.elim0

private theorem spanToMatNat_split2 :
    spanToMatNat.map SpanFinSetPROP.split2 = addComul ℕ := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j
  · change Fintype.card { x : Fin 2 // x = 0 ∧ (0 : Fin 1) = 0 } = 1
    exact Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl, rfl⟩, fun ⟨x, hx, _⟩ => Subtype.ext hx⟩
  · change Fintype.card { x : Fin 2 // x = 1 ∧ (0 : Fin 1) = 0 } = 1
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, rfl, rfl⟩, fun ⟨x, hx, _⟩ => Subtype.ext hx⟩

private theorem spanToMatNat_counit0 :
    spanToMatNat.map SpanFinSetPROP.counit0 = addCounit ℕ := by
  apply Matrix.ext; intro i _; exact i.elim0

theorem natElim_addMul {P : PROP.{u}} (B : CommBialgInPROP P) :
    (natElim B).map (addMul ℕ) = B.μ := by
  change (SpanFinSetPROP.elim B).map (matNatToSpanMap (addMul ℕ)) = B.μ
  rw [← spanToMatNat_merge2, matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_merge2]

theorem natElim_addUnit {P : PROP.{u}} (B : CommBialgInPROP P) :
    (natElim B).map (addUnit ℕ) = B.η := by
  change (SpanFinSetPROP.elim B).map (matNatToSpanMap (addUnit ℕ)) = B.η
  rw [← spanToMatNat_unit0, matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_unit0]

theorem natElim_addComul {P : PROP.{u}} (B : CommBialgInPROP P) :
    (natElim B).map (addComul ℕ) = B.δ := by
  change (SpanFinSetPROP.elim B).map (matNatToSpanMap (addComul ℕ)) = B.δ
  rw [← spanToMatNat_split2, matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_split2]

theorem natElim_addCounit {P : PROP.{u}} (B : CommBialgInPROP P) :
    (natElim B).map (addCounit ℕ) = B.ε := by
  change (SpanFinSetPROP.elim B).map (matNatToSpanMap (addCounit ℕ)) = B.ε
  rw [← spanToMatNat_counit0, matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_counit0]

theorem finSetToMatAdd_comp_natElim {P : PROP.{u}} (B : CommBialgInPROP P) :
    (finSetToMatAdd ℕ).comp (natElim B) = FinSetPROP.elim B.toCommMonInPROP := by
  apply FinSetPROP.elim_unique
  · change (natElim B).map ((finSetToMatAdd ℕ).map FinSetPROP.merge2) = B.μ
    rw [finSetToMatAdd_merge2, natElim_addMul]
  · change (natElim B).map ((finSetToMatAdd ℕ).map FinSetPROP.unit0) = B.η
    rw [finSetToMatAdd_unit0, natElim_addUnit]

theorem finSetOpToMatAdd_comp_natElim {P : PROP.{u}} (B : CommBialgInPROP P) :
    (finSetOpToMatAdd ℕ).comp (natElim B) = FinSetOpPROP.elim B.toCommComonInPROP := by
  apply FinSetOpPROP.elim_unique
  · change (natElim B).map ((finSetOpToMatAdd ℕ).map FinSetOpPROP.split2) = B.δ
    rw [finSetOpToMatAdd_split2, natElim_addComul]
  · change (natElim B).map ((finSetOpToMatAdd ℕ).map FinSetOpPROP.counit0) = B.ε
    rw [finSetOpToMatAdd_counit0, natElim_addCounit]

/-! ### Multi-Wire Convolution Commutative Monoid on `P.Hom m n` -/

/-- `m`-wire copy morphism `m ⟶ m + m` in `P`. -/
noncomputable def splitPair {P : PROP.{u}} (B : CommBialgInPROP P) (m : ℕ) : P.Hom m (m + m) :=
  (FinSetOpPROP.elim B.toCommComonInPROP).map (finDupOp m)

/-- `m`-wire discard morphism `m ⟶ 0` in `P`. -/
noncomputable def discardN {P : PROP.{u}} (B : CommBialgInPROP P) (m : ℕ) : P.Hom m 0 :=
  (FinSetOpPROP.elim B.toCommComonInPROP).map (finDiscardOp m)

/-- `n`-wire merge morphism `n + n ⟶ n` in `P`. -/
noncomputable def mergePair {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) : P.Hom (n + n) n :=
  (FinSetPROP.elim B.toCommMonInPROP).map (finDupHom n)

/-- `n`-wire zero unit morphism `0 ⟶ n` in `P`. -/
noncomputable def zeroN {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) : P.Hom 0 n :=
  (FinSetPROP.elim B.toCommMonInPROP).map (finZeroHom n)

/-- Convolution sum `f + g := splitPair m ≫ (f ⊗ g) ≫ mergePair n` on `P.Hom m n`. -/
noncomputable def convHom {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f g : P.Hom m n) : P.Hom m n :=
  P.comp (splitPair B m) (P.comp (P.tensor f g) (mergePair B n))

/-- Convolution zero `discardN m ≫ zeroN n` on `P.Hom m n`. -/
noncomputable def convZeroHom {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) : P.Hom m n :=
  P.comp (discardN B m) (zeroN B n)

theorem splitPair_one {P : PROP.{u}} (B : CommBialgInPROP P) :
    splitPair B 1 = B.δ := by
  have h : finDupOp 1 = FinSetOpPROP.split2 := by
    funext x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  unfold splitPair; rw [h, FinSetOpPROP.elim_map_split2]

theorem discardN_one {P : PROP.{u}} (B : CommBialgInPROP P) :
    discardN B 1 = B.ε :=
  FinSetOpPROP.elim_map_counit0 B.toCommComonInPROP

theorem mergePair_one {P : PROP.{u}} (B : CommBialgInPROP P) :
    mergePair B 1 = B.μ := by
  have h : finDupHom 1 = FinSetPROP.merge2 := by
    funext x; exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  unfold mergePair; rw [h, FinSetPROP.elim_map_merge2]

theorem zeroN_one {P : PROP.{u}} (B : CommBialgInPROP P) :
    zeroN B 1 = B.η :=
  FinSetPROP.elim_map_unit0 B.toCommMonInPROP

private theorem midSwap_op (P : PROP.{u}) (a b c d : ℕ) :
    (midSwap P.op a b c d : P.Hom ((a + c) + (b + d)) ((a + b) + (c + d))) =
      midSwap P a c b d := by
  unfold midSwap
  exact homCast_op_eq (P := P) (by omega) (by omega)
    (P.tensor (P.id a) (P.tensor (P.braid c b) (P.id d)))

private theorem finSet_midSwap_apply (a b c d : ℕ) (x : Fin ((a + b) + (c + d))) :
    ((midSwap FinSetPROP a b c d : Fin ((a + b) + (c + d)) → Fin ((a + c) + (b + d))) x).val =
      if x.val < a then x.val
      else if x.val < a + b then x.val + c
      else if x.val < a + b + c then x.val - b
      else x.val := by
  change (homCast (Hom := fun m n => Fin m → Fin n)
      (by omega : a + ((b + c) + d) = (a + b) + (c + d))
      (by omega : a + ((c + b) + d) = (a + c) + (b + d))
      (finFunTensor id (finFunTensor (fun y => finEquivBraid b c y) id)) x).val = _
  rw [homCast_finFun]
  simp only [Fin.val_cast, finFunTensor_apply_val, finEquivBraid_apply_val, id_eq]
  split_ifs <;> omega

private theorem splitPair_coassoc {P : PROP.{u}} (B : CommBialgInPROP P) (m : ℕ) :
    P.comp (splitPair B m)
      (homCast rfl (Nat.add_assoc m m m) (P.tensor (splitPair B m) (P.id m))) =
      P.comp (splitPair B m) (P.tensor (P.id m) (splitPair B m)) := by
  let FC := FinSetOpPROP.elim B.toCommComonInPROP
  have hfn : FinSetOpPROP.comp (finDupOp m)
      (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.add_assoc m m m)
        (FinSetOpPROP.tensor (finDupOp m) (FinSetOpPROP.id m))) =
      FinSetOpPROP.comp (finDupOp m) (FinSetOpPROP.tensor (FinSetOpPROP.id m) (finDupOp m)) := by
    funext x
    apply Fin.ext
    have hcast : (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.add_assoc m m m)
        (FinSetOpPROP.tensor (finDupOp m) (FinSetOpPROP.id m)) :
          Fin (m + (m + m)) → Fin (m + m)) =
        homCast (Hom := fun a b => Fin a → Fin b) (Nat.add_assoc m m m) rfl
          (finFunTensor (finDup m) id) :=
      homCast_op_eq (P := FinSetPROP) rfl (Nat.add_assoc m m m) (finFunTensor (finDup m) id)
    have hL : (FinSetOpPROP.comp (finDupOp m)
        (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.add_assoc m m m)
          (FinSetOpPROP.tensor (finDupOp m) (FinSetOpPROP.id m))) : Fin _ → Fin m) x =
        finDup m (homCast (Hom := fun a b => Fin a → Fin b) (Nat.add_assoc m m m) rfl
          (finFunTensor (finDup m) id) x) :=
      congrArg (fun g : Fin (m + (m + m)) → Fin (m + m) => finDup m (g x)) hcast
    rw [hL, homCast_finFun]
    change (finDup m (Fin.cast rfl (finFunTensor (finDup m) id _))).val =
      (finDup m (finFunTensor id (finDup m) x)).val
    simp only [finDup_val, finFunTensor_apply_val, Fin.val_cast, id_eq]
    split_ifs <;> omega
  have h := congrArg FC.map hfn
  rw [FC.map_comp, FC.map_comp, FC.map_homCast, FC.map_tensor, FC.map_tensor, FC.map_id] at h
  exact h

private theorem mergePair_assoc {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (homCast (Nat.add_assoc n n n) rfl (P.tensor (mergePair B n) (P.id n)))
      (mergePair B n) =
      P.comp (P.tensor (P.id n) (mergePair B n)) (mergePair B n) :=
  splitPair_coassoc B.toOp n

private theorem splitPair_comm {P : PROP.{u}} (B : CommBialgInPROP P) (m : ℕ) :
    P.comp (splitPair B m) (P.braid m m) = splitPair B m := by
  let FC := FinSetOpPROP.elim B.toCommComonInPROP
  have hfn : FinSetOpPROP.comp (finDupOp m) (FinSetOpPROP.braid m m) = finDupOp m := by
    funext x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · change finDup m (finEquivBraid m m (Fin.castAdd m a)) = finDup m (Fin.castAdd m a)
      rw [finEquivBraid_apply_castAdd, finDup_natAdd, finDup_castAdd]
    · change finDup m (finEquivBraid m m (Fin.natAdd m b)) = finDup m (Fin.natAdd m b)
      rw [finEquivBraid_apply_natAdd, finDup_castAdd, finDup_natAdd]
  have h := congrArg FC.map hfn
  rw [FC.map_comp, FC.map_braid] at h
  exact h

private theorem mergePair_comm {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (P.braid n n) (mergePair B n) = mergePair B n :=
  splitPair_comm B.toOp n

private theorem splitPair_counit_left {P : PROP.{u}} (B : CommBialgInPROP P) (m : ℕ) :
    P.comp (splitPair B m) (homCast rfl (Nat.zero_add m) (P.tensor (discardN B m) (P.id m))) =
      P.id m := by
  let FC := FinSetOpPROP.elim B.toCommComonInPROP
  have hfn : FinSetOpPROP.comp (finDupOp m)
      (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.zero_add m)
        (FinSetOpPROP.tensor (finDiscardOp m) (FinSetOpPROP.id m))) =
      FinSetOpPROP.id m := by
    funext x
    apply Fin.ext
    have hcast : (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.zero_add m)
        (FinSetOpPROP.tensor (finDiscardOp m) (FinSetOpPROP.id m)) : Fin m → Fin (m + m)) =
        homCast (Hom := fun a b => Fin a → Fin b) (Nat.zero_add m) rfl
          (finFunTensor Fin.elim0 id) :=
      homCast_op_eq (P := FinSetPROP) rfl (Nat.zero_add m) (finFunTensor Fin.elim0 id)
    have hL : (FinSetOpPROP.comp (finDupOp m)
        (homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.zero_add m)
          (FinSetOpPROP.tensor (finDiscardOp m) (FinSetOpPROP.id m))) : Fin m → Fin m) x =
        finDup m (homCast (Hom := fun a b => Fin a → Fin b) (Nat.zero_add m) rfl
          (finFunTensor Fin.elim0 id) x) :=
      congrArg (fun g : Fin m → Fin (m + m) => finDup m (g x)) hcast
    rw [hL, homCast_finFun]
    change (finDup m (Fin.cast rfl (finFunTensor Fin.elim0 id _))).val = x.val
    simp only [finDup_val, finFunTensor_apply_val, Fin.val_cast, Nat.not_lt_zero, ↓reduceDIte,
      Nat.sub_zero, id_eq]
    split_ifs <;> omega
  have h := congrArg FC.map hfn
  rw [FC.map_comp, FC.map_homCast, FC.map_tensor, FC.map_id] at h
  exact h

private theorem mergePair_unit_left {P : PROP.{u}} (B : CommBialgInPROP P) (n : ℕ) :
    P.comp (homCast (Nat.zero_add n) rfl (P.tensor (zeroN B n) (P.id n))) (mergePair B n) =
      P.id n :=
  splitPair_counit_left B.toOp n

theorem convHom_assoc {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f g h : P.Hom m n) :
    convHom B (convHom B f g) h = convHom B f (convHom B g h) := by
  unfold convHom
  have hL : P.tensor (P.comp (splitPair B m) (P.comp (P.tensor f g) (mergePair B n))) h =
      P.comp (P.tensor (splitPair B m) (P.id m))
        (P.comp (P.tensor (P.tensor f g) h) (P.tensor (mergePair B n) (P.id n))) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hR : P.tensor f (P.comp (splitPair B m) (P.comp (P.tensor g h) (mergePair B n))) =
      P.comp (P.tensor (P.id m) (splitPair B m))
        (P.comp (P.tensor f (P.tensor g h)) (P.tensor (P.id n) (mergePair B n))) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hmid := comp3_homCast_mid (Nat.add_assoc m m m) (Nat.add_assoc n n n)
    (P.tensor (splitPair B m) (P.id m)) (P.tensor (P.tensor f g) h)
    (P.tensor (mergePair B n) (P.id n))
  rw [P.tensor_assoc f g h] at hmid
  rw [hL, hmid, hR]
  simp only [← P.assoc]
  rw [splitPair_coassoc B m]
  simp only [P.assoc]
  rw [mergePair_assoc B n]

theorem convHom_comm {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f g : P.Hom m n) :
    convHom B f g = convHom B g f := by
  unfold convHom
  calc
    P.comp (splitPair B m) (P.comp (P.tensor f g) (mergePair B n))
      = P.comp (P.comp (splitPair B m) (P.braid m m)) (P.comp (P.tensor f g) (mergePair B n)) := by
        rw [splitPair_comm B m]
    _ = P.comp (splitPair B m) (P.comp (P.comp (P.braid m m) (P.tensor f g)) (mergePair B n)) := by
        simp only [P.assoc]
    _ = P.comp (splitPair B m) (P.comp (P.comp (P.tensor g f) (P.braid n n)) (mergePair B n)) := by
        rw [← P.braid_natural g f]
    _ = P.comp (splitPair B m) (P.comp (P.tensor g f) (P.comp (P.braid n n) (mergePair B n))) := by
        simp only [P.assoc]
    _ = P.comp (splitPair B m) (P.comp (P.tensor g f) (mergePair B n)) := by
        rw [mergePair_comm B n]

theorem convHom_zero_left {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f : P.Hom m n) :
    convHom B (convZeroHom B m n) f = f := by
  unfold convHom convZeroHom
  have hfac : P.tensor (P.comp (discardN B m) (zeroN B n)) f =
      P.comp (P.tensor (discardN B m) (P.id m))
        (P.comp (P.tensor (P.id 0) f) (P.tensor (zeroN B n) (P.id n))) := by
    simp only [P.tensor_comp, P.id_comp, P.comp_id]
  have hmid := comp3_homCast_mid (Nat.zero_add m) (Nat.zero_add n)
    (P.tensor (discardN B m) (P.id m)) (P.tensor (P.id 0) f) (P.tensor (zeroN B n) (P.id n))
  rw [P.tensor_zero_left f] at hmid
  rw [hfac, hmid]
  calc
    P.comp (splitPair B m)
        (P.comp (P.comp (homCast rfl (Nat.zero_add m) (P.tensor (discardN B m) (P.id m)))
          (P.comp f (homCast (Nat.zero_add n) rfl (P.tensor (zeroN B n) (P.id n)))))
          (mergePair B n))
      = P.comp (P.comp (splitPair B m)
            (homCast rfl (Nat.zero_add m) (P.tensor (discardN B m) (P.id m))))
          (P.comp f (P.comp (homCast (Nat.zero_add n) rfl (P.tensor (zeroN B n) (P.id n)))
            (mergePair B n))) := by simp only [P.assoc]
    _ = f := by rw [splitPair_counit_left B m, mergePair_unit_left B n, P.id_comp, P.comp_id]

theorem convHom_zero_right {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f : P.Hom m n) :
    convHom B f (convZeroHom B m n) = f := by
  rw [convHom_comm, convHom_zero_left]

/-- Thin wrapper equipping `P.Hom m n` with the convolution `AddCommMonoid` induced by `B`. -/
structure ConvHom {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) where
  /-- Underlying morphism in `P.Hom m n`. -/
  val : P.Hom m n

@[ext]
theorem ConvHom.ext {P : PROP.{u}} {B : CommBialgInPROP P} {m n : ℕ}
    {x y : ConvHom B m n} (h : x.val = y.val) : x = y := by
  cases x; cases y; exact congrArg ConvHom.mk h

/-- Natural-number scalar multiplication on `ConvHom B m n` by iterated convolution. -/
noncomputable def convNsmul {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ} :
    ℕ → ConvHom B m n → ConvHom B m n
  | 0, _ => ⟨convZeroHom B m n⟩
  | k + 1, x => ⟨convHom B (convNsmul B k x).val x.val⟩

noncomputable instance instAddCommMonoidConvHom {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    AddCommMonoid (ConvHom B m n) where
  add x y := ⟨convHom B x.val y.val⟩
  zero := ⟨convZeroHom B m n⟩
  add_assoc x y z := ConvHom.ext (convHom_assoc B x.val y.val z.val)
  zero_add x := ConvHom.ext (convHom_zero_left B x.val)
  add_zero x := ConvHom.ext (convHom_zero_right B x.val)
  add_comm x y := ConvHom.ext (convHom_comm B x.val y.val)
  nsmul := convNsmul B
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl

@[simp]
theorem ConvHom.val_zero {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    (0 : ConvHom B m n).val = convZeroHom B m n := rfl

@[simp]
theorem ConvHom.val_add {P : PROP.{u}} {B : CommBialgInPROP P} {m n : ℕ}
    (x y : ConvHom B m n) :
    (x + y).val = convHom B x.val y.val := rfl

private theorem splitPair_tensor {P : PROP.{u}} (B : CommBialgInPROP P) (m₁ m₂ : ℕ) :
    P.comp (P.tensor (splitPair B m₁) (splitPair B m₂)) (midSwap P m₁ m₁ m₂ m₂) =
      splitPair B (m₁ + m₂) := by
  let FC := FinSetOpPROP.elim B.toCommComonInPROP
  have hfn : FinSetOpPROP.comp (FinSetOpPROP.tensor (finDupOp m₁) (finDupOp m₂))
      (midSwap FinSetOpPROP m₁ m₁ m₂ m₂) = finDupOp (m₁ + m₂) := by
    funext x
    apply Fin.ext
    have hms : (midSwap FinSetOpPROP m₁ m₁ m₂ m₂ :
        Fin ((m₁ + m₂) + (m₁ + m₂)) → Fin ((m₁ + m₁) + (m₂ + m₂))) =
        midSwap FinSetPROP m₁ m₂ m₁ m₂ :=
      midSwap_op FinSetPROP m₁ m₁ m₂ m₂
    change (finFunTensor (finDup m₁) (finDup m₂)
      ((midSwap FinSetOpPROP m₁ m₁ m₂ m₂ :
        Fin ((m₁ + m₂) + (m₁ + m₂)) → Fin ((m₁ + m₁) + (m₂ + m₂))) x)).val =
      (finDup (m₁ + m₂) x).val
    rw [hms, finFunTensor_apply_val]
    set y := (midSwap FinSetPROP m₁ m₂ m₁ m₂ :
      Fin ((m₁ + m₂) + (m₁ + m₂)) → Fin ((m₁ + m₁) + (m₂ + m₂))) x
    have hy : y.val =
        if x.val < m₁ then x.val
        else if x.val < m₁ + m₂ then x.val + m₁
        else if x.val < m₁ + m₂ + m₁ then x.val - m₂
        else x.val := finSet_midSwap_apply m₁ m₂ m₁ m₂ x
    simp only [finDup_val]
    split_ifs at hy ⊢ <;> omega
  have h := congrArg FC.map hfn
  rw [FC.map_comp, FC.map_tensor, map_midSwap] at h
  exact h

private theorem mergePair_tensor {P : PROP.{u}} (B : CommBialgInPROP P) (n₁ n₂ : ℕ) :
    P.comp (midSwap P n₁ n₂ n₁ n₂) (P.tensor (mergePair B n₁) (mergePair B n₂)) =
      mergePair B (n₁ + n₂) := by
  have h := splitPair_tensor B.toOp n₁ n₂
  change P.comp (midSwap P.op n₁ n₁ n₂ n₂) (P.tensor (mergePair B n₁) (mergePair B n₂)) =
    mergePair B (n₁ + n₂) at h
  rwa [midSwap_op P n₁ n₁ n₂ n₂] at h

private theorem discardN_tensor {P : PROP.{u}} (B : CommBialgInPROP P) (m₁ m₂ : ℕ) :
    P.tensor (discardN B m₁) (discardN B m₂) = discardN B (m₁ + m₂) := by
  let FC := FinSetOpPROP.elim B.toCommComonInPROP
  have hfn : FinSetOpPROP.tensor (finDiscardOp m₁) (finDiscardOp m₂) =
      finDiscardOp (m₁ + m₂) := by
    funext x; exact x.elim0
  have h := congrArg FC.map hfn
  rw [FC.map_tensor] at h
  exact h

private theorem zeroN_tensor {P : PROP.{u}} (B : CommBialgInPROP P) (n₁ n₂ : ℕ) :
    P.tensor (zeroN B n₁) (zeroN B n₂) = zeroN B (n₁ + n₂) :=
  discardN_tensor B.toOp n₁ n₂

theorem convHom_tensor {P : PROP.{u}} (B : CommBialgInPROP P)
    {m₁ n₁ m₂ n₂ : ℕ} (f₁ f₂ : P.Hom m₁ n₁) (g₁ g₂ : P.Hom m₂ n₂) :
    convHom B (P.tensor f₁ g₁) (P.tensor f₂ g₂) =
      P.tensor (convHom B f₁ f₂) (convHom B g₁ g₂) := by
  unfold convHom
  rw [← splitPair_tensor B m₁ m₂, ← mergePair_tensor B n₁ n₂]
  calc
    P.comp (P.comp (P.tensor (splitPair B m₁) (splitPair B m₂)) (midSwap P m₁ m₁ m₂ m₂))
        (P.comp (P.tensor (P.tensor f₁ g₁) (P.tensor f₂ g₂))
          (P.comp (midSwap P n₁ n₂ n₁ n₂) (P.tensor (mergePair B n₁) (mergePair B n₂))))
      = P.comp (P.tensor (splitPair B m₁) (splitPair B m₂))
          (P.comp (P.comp (P.comp (midSwap P m₁ m₁ m₂ m₂) (midSwap P m₁ m₂ m₁ m₂))
              (P.tensor (P.tensor f₁ f₂) (P.tensor g₁ g₂)))
            (P.tensor (mergePair B n₁) (mergePair B n₂))) := by
        simp only [P.assoc]
        congr 1
        rw [← P.assoc (P.tensor (P.tensor f₁ g₁) (P.tensor f₂ g₂)), midSwap_natural P f₁ g₁ f₂ g₂]
        simp only [P.assoc]
    _ = P.comp (P.tensor (splitPair B m₁) (splitPair B m₂))
          (P.comp (P.tensor (P.tensor f₁ f₂) (P.tensor g₁ g₂))
            (P.tensor (mergePair B n₁) (mergePair B n₂))) := by
        rw [midSwap_invol, P.id_comp]
    _ = P.tensor (P.comp (splitPair B m₁) (P.comp (P.tensor f₁ f₂) (mergePair B n₁)))
          (P.comp (splitPair B m₂) (P.comp (P.tensor g₁ g₂) (mergePair B n₂))) := by
        rw [P.tensor_comp, P.tensor_comp]

theorem convZeroHom_tensor {P : PROP.{u}} (B : CommBialgInPROP P)
    (m₁ n₁ m₂ n₂ : ℕ) :
    P.tensor (convZeroHom B m₁ n₁) (convZeroHom B m₂ n₂) =
      convZeroHom B (m₁ + m₂) (n₁ + n₂) := by
  unfold convZeroHom
  rw [← P.tensor_comp, discardN_tensor, zeroN_tensor]

/-- Additive map `f ↦ f ⊗ 0` on convolution monoids. -/
noncomputable def tensorZeroRightAddHom {P : PROP.{u}} (B : CommBialgInPROP P)
    (m₁ n₁ m₂ n₂ : ℕ) :
    ConvHom B m₁ n₁ →+ ConvHom B (m₁ + m₂) (n₁ + n₂) where
  toFun x := ⟨P.tensor x.val (convZeroHom B m₂ n₂)⟩
  map_zero' := ConvHom.ext (convZeroHom_tensor B m₁ n₁ m₂ n₂)
  map_add' x y := ConvHom.ext (by
    simp only [ConvHom.val_add]
    rw [convHom_tensor, convHom_zero_left])

/-- Additive map `g ↦ 0 ⊗ g` on convolution monoids. -/
noncomputable def tensorZeroLeftAddHom {P : PROP.{u}} (B : CommBialgInPROP P)
    (m₁ n₁ m₂ n₂ : ℕ) :
    ConvHom B m₂ n₂ →+ ConvHom B (m₁ + m₂) (n₁ + n₂) where
  toFun y := ⟨P.tensor (convZeroHom B m₁ n₁) y.val⟩
  map_zero' := ConvHom.ext (convZeroHom_tensor B m₁ n₁ m₂ n₂)
  map_add' x y := ConvHom.ext (by
    simp only [ConvHom.val_add]
    rw [convHom_tensor, convHom_zero_left])

/-! ### Convolution on `MatAddPROP R` Equals Matrix Addition -/

theorem convHom_matAdd (R : Type w) [CommSemiring R] {m n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin m) R) :
    convHom (MatAddPROP.commBialg R) A₁ A₂ = A₁ + A₂ := by
  unfold convHom splitPair mergePair
  rw [← finSetOpToMatAdd_eq_elim R, ← finSetToMatAdd_eq_elim R]
  apply Matrix.ext; intro i j
  change ((finSetMat R (finDupHom n) * addTensor A₁ A₂) *
      finSetOpMat R (finDupOp m)) i j = A₁ i j + A₂ i j
  rw [Matrix.mul_assoc]
  have hinner : ∀ x : Fin (n + n),
      (addTensor A₁ A₂ * finSetOpMat R (finDupOp m)) x j =
        addTensor A₁ A₂ x (Fin.castAdd m j) + addTensor A₁ A₂ x (Fin.natAdd m j) := by
    intro x
    rw [Matrix.mul_apply, Fin.sum_univ_add]
    simp only [finSetOpMat_apply, finDupOp, finDup_castAdd, finDup_natAdd, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  simp_rw [hinner]
  simp only [finSetMat_apply, finDupHom, finDup_castAdd, finDup_natAdd,
    addTensor_apply_castAdd_castAdd, addTensor_apply_castAdd_natAdd,
    addTensor_apply_natAdd_castAdd, addTensor_apply_natAdd_natAdd,
    add_zero, zero_add, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem convZeroHom_matAdd (R : Type w) [CommSemiring R] (m n : ℕ) :
    convZeroHom (MatAddPROP.commBialg R) m n = (0 : Matrix (Fin n) (Fin m) R) := by
  unfold convZeroHom discardN zeroN
  rw [← finSetOpToMatAdd_eq_elim R, ← finSetToMatAdd_eq_elim R]
  apply Matrix.ext; intro i j
  simp [MatAddPROP, Matrix.mul_apply]

/-! ### Bialgebra Morphisms and Distributivity -/

/-- A morphism `f : P.Hom m n` is a bialgebra morphism if it intertwines `mergePair`, `zeroN`,
`splitPair`, and `discardN`. -/
structure IsBialgHom {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ} (f : P.Hom m n) : Prop where
  hom_merge : P.comp (P.tensor f f) (mergePair B n) = P.comp (mergePair B m) f
  hom_zero : P.comp (zeroN B m) f = zeroN B n
  hom_split : P.comp f (splitPair B n) = P.comp (splitPair B m) (P.tensor f f)
  hom_discard : P.comp f (discardN B n) = discardN B m

theorem IsBialgHom.comp {P : PROP.{u}} {B : CommBialgInPROP P} {l m n : ℕ}
    {f : P.Hom l m} {g : P.Hom m n} (hf : IsBialgHom B f) (hg : IsBialgHom B g) :
    IsBialgHom B (P.comp f g) where
  hom_merge := by
    rw [← P.tensor_comp, P.assoc, hg.hom_merge, ← P.assoc, hf.hom_merge, P.assoc]
  hom_zero := by
    rw [← P.assoc, hf.hom_zero, hg.hom_zero]
  hom_split := by
    rw [P.assoc, hg.hom_split, ← P.assoc, hf.hom_split, P.assoc, P.tensor_comp]
  hom_discard := by
    rw [P.assoc, hg.hom_discard, hf.hom_discard]

theorem IsBialgHom.tensor {P : PROP.{u}} {B : CommBialgInPROP P} {m₁ n₁ m₂ n₂ : ℕ}
    {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂} (hf : IsBialgHom B f) (hg : IsBialgHom B g) :
    IsBialgHom B (P.tensor f g) where
  hom_merge := by
    rw [← mergePair_tensor B n₁ n₂, ← mergePair_tensor B m₁ m₂]
    calc
      P.comp (P.tensor (P.tensor f g) (P.tensor f g))
          (P.comp (midSwap P n₁ n₂ n₁ n₂) (P.tensor (mergePair B n₁) (mergePair B n₂)))
        = P.comp (midSwap P m₁ m₂ m₁ m₂)
            (P.comp (P.tensor (P.tensor f f) (P.tensor g g))
              (P.tensor (mergePair B n₁) (mergePair B n₂))) := by
          rw [← P.assoc, midSwap_natural P f g f g, P.assoc]
      _ = P.comp (midSwap P m₁ m₂ m₁ m₂)
            (P.comp (P.tensor (mergePair B m₁) (mergePair B m₂)) (P.tensor f g)) := by
          rw [P.tensor_comp, hf.hom_merge, hg.hom_merge, ← P.tensor_comp]
      _ = P.comp (P.comp (midSwap P m₁ m₂ m₁ m₂) (P.tensor (mergePair B m₁) (mergePair B m₂)))
            (P.tensor f g) := (P.assoc _ _ _).symm
  hom_zero := by
    rw [← zeroN_tensor B m₁ m₂, ← zeroN_tensor B n₁ n₂, P.tensor_comp, hf.hom_zero, hg.hom_zero]
  hom_split := by
    rw [← splitPair_tensor B n₁ n₂, ← splitPair_tensor B m₁ m₂]
    calc
      P.comp (P.tensor f g)
          (P.comp (P.tensor (splitPair B n₁) (splitPair B n₂)) (midSwap P n₁ n₁ n₂ n₂))
        = P.comp (P.tensor (P.comp f (splitPair B n₁)) (P.comp g (splitPair B n₂)))
            (midSwap P n₁ n₁ n₂ n₂) := by
          rw [← P.assoc, P.tensor_comp]
      _ = P.comp (P.tensor (splitPair B m₁) (splitPair B m₂))
            (P.comp (P.tensor (P.tensor f f) (P.tensor g g)) (midSwap P n₁ n₁ n₂ n₂)) := by
          rw [hf.hom_split, hg.hom_split, ← P.tensor_comp, P.assoc]
      _ = P.comp (P.comp (P.tensor (splitPair B m₁) (splitPair B m₂)) (midSwap P m₁ m₁ m₂ m₂))
            (P.tensor (P.tensor f g) (P.tensor f g)) := by
          rw [midSwap_natural P f f g g, P.assoc]
  hom_discard := by
    rw [← discardN_tensor B n₁ n₂, ← discardN_tensor B m₁ m₂, P.tensor_comp,
      hf.hom_discard, hg.hom_discard]

theorem isBialgHom_matAdd (R : Type w) [CommSemiring R] {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) R) :
    IsBialgHom (MatAddPROP.commBialg R) M where
  hom_merge := by
    unfold mergePair
    rw [← finSetToMatAdd_eq_elim R]
    apply Matrix.ext; intro i j
    refine Fin.addCases (fun j₁ => ?_) (fun j₂ => ?_) j
    · change (finSetMat R (finDupHom n) * addTensor M M) i (Fin.castAdd m j₁) =
        (M * finSetMat R (finDupHom m)) i (Fin.castAdd m j₁)
      rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
      simp only [finSetMat_apply, finDupHom, finDup_castAdd, finDup_natAdd,
        addTensor_apply_castAdd_castAdd, addTensor_apply_natAdd_castAdd,
        mul_zero, Finset.sum_const_zero, add_zero, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · change (finSetMat R (finDupHom n) * addTensor M M) i (Fin.natAdd m j₂) =
        (M * finSetMat R (finDupHom m)) i (Fin.natAdd m j₂)
      rw [Matrix.mul_apply, Fin.sum_univ_add, Matrix.mul_apply]
      simp only [finSetMat_apply, finDupHom, finDup_castAdd, finDup_natAdd,
        addTensor_apply_castAdd_natAdd, addTensor_apply_natAdd_natAdd,
        mul_zero, Finset.sum_const_zero, zero_add, ite_mul, mul_ite, one_mul, mul_one, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  hom_zero := by
    apply Matrix.ext; intro _ j; exact j.elim0
  hom_split := by
    unfold splitPair
    rw [← finSetOpToMatAdd_eq_elim R]
    apply Matrix.ext; intro i j
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · change (finSetOpMat R (finDupOp n) * M) (Fin.castAdd n i₁) j =
        (addTensor M M * finSetOpMat R (finDupOp m)) (Fin.castAdd n i₁) j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
      simp only [finSetOpMat_apply, finDupOp, finDup_castAdd, finDup_natAdd,
        addTensor_apply_castAdd_castAdd, addTensor_apply_castAdd_natAdd,
        zero_mul, add_zero, ite_mul, mul_ite, one_mul, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · change (finSetOpMat R (finDupOp n) * M) (Fin.natAdd n i₂) j =
        (addTensor M M * finSetOpMat R (finDupOp m)) (Fin.natAdd n i₂) j
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_add]
      simp only [finSetOpMat_apply, finDupOp, finDup_castAdd, finDup_natAdd,
        addTensor_apply_natAdd_castAdd, addTensor_apply_natAdd_natAdd,
        zero_mul, zero_add, ite_mul, mul_ite, one_mul, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  hom_discard := by
    apply Matrix.ext; intro i _; exact i.elim0

private theorem map_finSet_of_agree {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : CommBialgInPROP P) (F : PROPFunctor (MatAddPROP R) P)
    (hμ : F.map (addMul R) = B.μ) (hη : F.map (addUnit R) = B.η) :
    (finSetToMatAdd R).comp F = FinSetPROP.elim B.toCommMonInPROP := by
  apply FinSetPROP.elim_unique
  · change F.map ((finSetToMatAdd R).map FinSetPROP.merge2) = B.μ
    rw [finSetToMatAdd_merge2, hμ]
  · change F.map ((finSetToMatAdd R).map FinSetPROP.unit0) = B.η
    rw [finSetToMatAdd_unit0, hη]

private theorem map_finSetOp_of_agree {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : CommBialgInPROP P) (F : PROPFunctor (MatAddPROP R) P)
    (hδ : F.map (addComul R) = B.δ) (hε : F.map (addCounit R) = B.ε) :
    (finSetOpToMatAdd R).comp F = FinSetOpPROP.elim B.toCommComonInPROP := by
  apply FinSetOpPROP.elim_unique
  · change F.map ((finSetOpToMatAdd R).map FinSetOpPROP.split2) = B.δ
    rw [finSetOpToMatAdd_split2, hδ]
  · change F.map ((finSetOpToMatAdd R).map FinSetOpPROP.counit0) = B.ε
    rw [finSetOpToMatAdd_counit0, hε]

theorem IsBialgHom.of_natElim {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (M : Matrix (Fin n) (Fin m) ℕ) :
    IsBialgHom B ((natElim B).map M) := by
  let M' : (MatAddPROP ℕ).Hom m n := M
  have hM : IsBialgHom (MatAddPROP.commBialg ℕ) M' := isBialgHom_matAdd ℕ M
  have hmerge : ∀ k, (natElim B).map (mergePair (MatAddPROP.commBialg ℕ) k) = mergePair B k := by
    intro k
    unfold mergePair
    rw [← finSetToMatAdd_eq_elim ℕ]
    exact congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finDupHom k))
      (finSetToMatAdd_comp_natElim B)
  have hzero : ∀ k, (natElim B).map (zeroN (MatAddPROP.commBialg ℕ) k) = zeroN B k := by
    intro k
    unfold zeroN
    rw [← finSetToMatAdd_eq_elim ℕ]
    exact congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finZeroHom k))
      (finSetToMatAdd_comp_natElim B)
  have hsplit : ∀ k, (natElim B).map (splitPair (MatAddPROP.commBialg ℕ) k) = splitPair B k := by
    intro k
    unfold splitPair
    rw [← finSetOpToMatAdd_eq_elim ℕ]
    exact congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finDupOp k))
      (finSetOpToMatAdd_comp_natElim B)
  have hdisc : ∀ k, (natElim B).map (discardN (MatAddPROP.commBialg ℕ) k) = discardN B k := by
    intro k
    unfold discardN
    rw [← finSetOpToMatAdd_eq_elim ℕ]
    exact congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finDiscardOp k))
      (finSetOpToMatAdd_comp_natElim B)
  exact
    { hom_merge := by
        have h := congrArg (natElim B).map hM.hom_merge
        simpa only [(natElim B).map_comp, (natElim B).map_tensor, hmerge] using h
      hom_zero := by
        have h := congrArg (natElim B).map hM.hom_zero
        simpa only [(natElim B).map_comp, hzero] using h
      hom_split := by
        have h := congrArg (natElim B).map hM.hom_split
        simpa only [(natElim B).map_comp, (natElim B).map_tensor, hsplit] using h
      hom_discard := by
        have h := congrArg (natElim B).map hM.hom_discard
        simpa only [(natElim B).map_comp, hdisc] using h }

theorem IsBialgHom.of_finSet {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (g : FinSetPROP.Hom m n) :
    IsBialgHom B ((FinSetPROP.elim B.toCommMonInPROP).map g) := by
  have h := congrArg (fun G : PROPFunctor FinSetPROP P => G.map g) (finSetToMatAdd_comp_natElim B)
  rw [← h]
  exact IsBialgHom.of_natElim B ((finSetToMatAdd ℕ).map g)

theorem IsBialgHom.of_finSetOp {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (f : FinSetOpPROP.Hom m n) :
    IsBialgHom B ((FinSetOpPROP.elim B.toCommComonInPROP).map f) := by
  have h := congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map f)
    (finSetOpToMatAdd_comp_natElim B)
  rw [← h]
  exact IsBialgHom.of_natElim B ((finSetOpToMatAdd ℕ).map f)

theorem IsBialgHom.convZero {P : PROP.{u}} (B : CommBialgInPROP P) (m n : ℕ) :
    IsBialgHom B (convZeroHom B m n) :=
  (IsBialgHom.of_finSetOp B (finDiscardOp m)).comp (IsBialgHom.of_finSet B (finZeroHom n))

theorem IsBialgHom.conv {P : PROP.{u}} {B : CommBialgInPROP P} {m n : ℕ}
    {f g : P.Hom m n} (hf : IsBialgHom B f) (hg : IsBialgHom B g) :
    IsBialgHom B (convHom B f g) :=
  (IsBialgHom.of_finSetOp B (finDupOp m)).comp
    ((hf.tensor hg).comp (IsBialgHom.of_finSet B (finDupHom n)))

theorem IsBialgHom.scale {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (r : R) :
    IsBialgHom B.toCommBialgInPROP (B.scale r) where
  hom_merge := by rw [mergePair_one]; exact B.scale_μ r
  hom_zero := by rw [zeroN_one]; exact B.scale_η r
  hom_split := by rw [splitPair_one]; exact B.scale_δ r
  hom_discard := by rw [discardN_one]; exact B.scale_ε r

/-- Left composition with a bialgebra morphism is an `AddMonoidHom` on convolution monoids. -/
noncomputable def compLeftAddHom {P : PROP.{u}} (B : CommBialgInPROP P) {m n k : ℕ}
    (f : P.Hom m n) (hf : IsBialgHom B f) :
    ConvHom B n k →+ ConvHom B m k where
  toFun g := ⟨P.comp f g.val⟩
  map_zero' := ConvHom.ext (by
    simp only [ConvHom.val_zero]
    unfold convZeroHom
    rw [← P.assoc, hf.hom_discard])
  map_add' g₁ g₂ := ConvHom.ext (by
    simp only [ConvHom.val_add]
    unfold convHom
    rw [← P.assoc, hf.hom_split, P.assoc, ← P.assoc (P.tensor f f), P.tensor_comp])

/-- Right composition with a bialgebra morphism is an `AddMonoidHom` on convolution monoids. -/
noncomputable def compRightAddHom {P : PROP.{u}} (B : CommBialgInPROP P) {m n k : ℕ}
    (g : P.Hom n k) (hg : IsBialgHom B g) :
    ConvHom B m n →+ ConvHom B m k where
  toFun f := ⟨P.comp f.val g⟩
  map_zero' := ConvHom.ext (by
    simp only [ConvHom.val_zero]
    unfold convZeroHom
    rw [P.assoc, hg.hom_zero])
  map_add' f₁ f₂ := ConvHom.ext (by
    simp only [ConvHom.val_add]
    unfold convHom
    rw [P.assoc, P.assoc, ← hg.hom_merge, ← P.assoc (P.tensor f₁.val f₂.val), P.tensor_comp])

/-- Any `PROPFunctor (MatAddPROP R) P` agreeing with `B` on `μ, η, δ, ε` preserves matrix
addition and zero as an `AddMonoidHom` into `ConvHom B m n`. -/
noncomputable def propFunctorAddHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : CommBialgInPROP P) (F : PROPFunctor (MatAddPROP R) P)
    (hμ : F.map (addMul R) = B.μ) (hη : F.map (addUnit R) = B.η)
    (hδ : F.map (addComul R) = B.δ) (hε : F.map (addCounit R) = B.ε) (m n : ℕ) :
    Matrix (Fin n) (Fin m) R →+ ConvHom B m n where
  toFun A := ⟨F.map A⟩
  map_zero' := ConvHom.ext (by
    simp only [ConvHom.val_zero]
    have h0 : (0 : Matrix (Fin n) (Fin m) R) = convZeroHom (MatAddPROP.commBialg R) m n :=
      (convZeroHom_matAdd R m n).symm
    change F.map (0 : Matrix (Fin n) (Fin m) R) = convZeroHom B m n
    rw [h0]
    unfold convZeroHom discardN zeroN
    rw [← finSetOpToMatAdd_eq_elim R, ← finSetToMatAdd_eq_elim R, F.map_comp]
    have h1 := congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finDiscardOp m))
      (map_finSetOp_of_agree B F hδ hε)
    have h2 := congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finZeroHom n))
      (map_finSet_of_agree B F hμ hη)
    exact congrArg₂ P.comp h1 h2)
  map_add' A₁ A₂ := ConvHom.ext (by
    simp only [ConvHom.val_add]
    let A₁' : (MatAddPROP R).Hom m n := A₁
    let A₂' : (MatAddPROP R).Hom m n := A₂
    have ha : ((A₁ + A₂ : Matrix (Fin n) (Fin m) R) : (MatAddPROP R).Hom m n) =
        convHom (MatAddPROP.commBialg R) A₁' A₂' :=
      (convHom_matAdd R A₁ A₂).symm
    change F.map ((A₁ + A₂ : Matrix (Fin n) (Fin m) R) : (MatAddPROP R).Hom m n) =
      convHom B (F.map A₁') (F.map A₂')
    rw [ha]
    unfold convHom splitPair mergePair
    rw [← finSetOpToMatAdd_eq_elim R, ← finSetToMatAdd_eq_elim R, F.map_comp, F.map_comp,
      F.map_tensor]
    have h1 := congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finDupOp m))
      (map_finSetOp_of_agree B F hδ hε)
    have h2 := congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finDupHom n))
      (map_finSet_of_agree B F hμ hη)
    exact congrArg₂ P.comp h1 (congrArg (P.comp (P.tensor (F.map A₁') (F.map A₂'))) h2))

/-! ### Matrix-Unit Morphisms `entryHom` and `MatAddPROP.elim` -/

/-- Projection `m ⟶ 1` selecting input wire `j : Fin m` and discarding all others. -/
noncomputable def proj {P : PROP.{u}} (B : CommBialgInPROP P) {m : ℕ} (j : Fin m) : P.Hom m 1 :=
  (FinSetOpPROP.elim B.toCommComonInPROP).map (finProjOp j)

/-- Injection `1 ⟶ n` sending the wire to output `i : Fin n` and filling all others with `η`. -/
noncomputable def inj {P : PROP.{u}} (B : CommBialgInPROP P) {n : ℕ} (i : Fin n) : P.Hom 1 n :=
  (FinSetPROP.elim B.toCommMonInPROP).map (finInjHom i)

/-- Single matrix entry `r · E_{i, j} : m ⟶ n` in `P`: `proj j ≫ scale r ≫ inj i`. -/
noncomputable def entryHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (i : Fin n) (j : Fin m) (r : R) : P.Hom m n :=
  P.comp (proj B.toCommBialgInPROP j) (P.comp (B.scale r) (inj B.toCommBialgInPROP i))

theorem entryHom_isBialgHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (i : Fin n) (j : Fin m) (r : R) :
    IsBialgHom B.toCommBialgInPROP (entryHom B i j r) :=
  (IsBialgHom.of_finSetOp B.toCommBialgInPROP (finProjOp j)).comp
    ((IsBialgHom.scale B r).comp (IsBialgHom.of_finSet B.toCommBialgInPROP (finInjHom i)))

theorem entryHom_zero {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (i : Fin n) (j : Fin m) :
    entryHom B i j 0 = convZeroHom B.toCommBialgInPROP m n := by
  unfold entryHom convZeroHom proj inj discardN zeroN
  rw [B.scale_zero]
  have h1 : P.comp ((FinSetOpPROP.elim B.toCommComonInPROP).map (finProjOp j)) B.ε =
      (FinSetOpPROP.elim B.toCommComonInPROP).map (finDiscardOp m) := by
    rw [← FinSetOpPROP.elim_map_counit0 B.toCommComonInPROP,
      ← (FinSetOpPROP.elim B.toCommComonInPROP).map_comp]
    congr 1; funext x; exact x.elim0
  have h2 : P.comp B.η ((FinSetPROP.elim B.toCommMonInPROP).map (finInjHom i)) =
      (FinSetPROP.elim B.toCommMonInPROP).map (finZeroHom n) := by
    rw [← FinSetPROP.elim_map_unit0 B.toCommMonInPROP,
      ← (FinSetPROP.elim B.toCommMonInPROP).map_comp]
    congr 1; funext x; exact x.elim0
  rw [← P.assoc, ← P.assoc, h1, P.assoc, h2]

theorem entryHom_add {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (i : Fin n) (j : Fin m) (r s : R) :
    entryHom B i j (r + s) =
      convHom B.toCommBialgInPROP (entryHom B i j r) (entryHom B i j s) := by
  let BC := B.toCommBialgInPROP
  have hp : P.comp (proj BC j) B.δ =
      P.comp (splitPair BC m) (P.tensor (proj BC j) (proj BC j)) := by
    have h := (IsBialgHom.of_finSetOp BC (finProjOp j)).hom_split
    rwa [splitPair_one] at h
  have hi : P.comp (P.tensor (inj BC i) (inj BC i)) (mergePair BC n) = P.comp B.μ (inj BC i) := by
    have h := (IsBialgHom.of_finSet BC (finInjHom i)).hom_merge
    rwa [mergePair_one] at h
  unfold entryHom convHom
  rw [B.scale_add r s]
  calc
    P.comp (proj BC j)
        (P.comp (P.comp B.δ (P.comp (P.tensor (B.scale r) (B.scale s)) B.μ)) (inj BC i))
      = P.comp (P.comp (proj BC j) B.δ)
          (P.comp (P.tensor (B.scale r) (B.scale s)) (P.comp B.μ (inj BC i))) := by
        simp only [P.assoc]
    _ = P.comp (P.comp (splitPair BC m) (P.tensor (proj BC j) (proj BC j)))
          (P.comp (P.tensor (B.scale r) (B.scale s))
            (P.comp (P.tensor (inj BC i) (inj BC i)) (mergePair BC n))) := by
        rw [hp, ← hi]
    _ = P.comp (splitPair BC m)
          (P.comp (P.tensor (P.comp (proj BC j) (P.comp (B.scale r) (inj BC i)))
            (P.comp (proj BC j) (P.comp (B.scale s) (inj BC i)))) (mergePair BC n)) := by
        have hcomb :
            P.tensor (P.comp (proj BC j) (P.comp (B.scale r) (inj BC i)))
              (P.comp (proj BC j) (P.comp (B.scale s) (inj BC i))) =
            P.comp (P.tensor (proj BC j) (proj BC j))
              (P.comp (P.tensor (B.scale r) (B.scale s)) (P.tensor (inj BC i) (inj BC i))) := by
          simp only [P.tensor_comp]
        rw [hcomb]
        simp only [P.assoc]

/-- Additive map `r ↦ entryHom B i j r` into `ConvHom`. -/
noncomputable def entryAddHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (i : Fin n) (j : Fin m) :
    R →+ ConvHom B.toCommBialgInPROP m n where
  toFun r := ⟨entryHom B i j r⟩
  map_zero' := ConvHom.ext (entryHom_zero B i j)
  map_add' r s := ConvHom.ext (entryHom_add B i j r s)

theorem comp_inj_proj {P : PROP.{u}} (B : CommBialgInPROP P) {k : ℕ} (t s : Fin k) :
    P.comp (inj B t) (proj B s) = if t = s then P.id 1 else P.comp B.ε B.η := by
  have hinj : inj B t = (natElim B).map ((finSetToMatAdd ℕ).map (finInjHom t)) :=
    (congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finInjHom t))
      (finSetToMatAdd_comp_natElim B)).symm
  have hproj : proj B s = (natElim B).map ((finSetOpToMatAdd ℕ).map (finProjOp s)) :=
    (congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finProjOp s))
      (finSetOpToMatAdd_comp_natElim B)).symm
  rw [hinj, hproj, ← (natElim B).map_comp]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    have hmat : (MatAddPROP ℕ).comp ((finSetToMatAdd ℕ).map (finInjHom t))
        ((finSetOpToMatAdd ℕ).map (finProjOp t)) = (MatAddPROP ℕ).id 1 := by
      change finSetOpMat ℕ (finProjOp t) * finSetMat ℕ (finInjHom t) =
        (1 : Matrix (Fin 1) (Fin 1) ℕ)
      apply Matrix.ext; intro i j
      fin_cases i; fin_cases j
      change ∑ x : Fin k, (if t = x then (1 : ℕ) else 0) * (if t = x then 1 else 0) = 1
      have hterm : ∀ x : Fin k,
          (if t = x then (1 : ℕ) else 0) * (if t = x then 1 else 0) =
            if x = t then 1 else 0 := by
        intro x; by_cases hx : x = t
        · subst hx; simp
        · have hx' : t ≠ x := Ne.symm hx; simp [hx, hx']
      simp_rw [hterm]
      simp
    rw [hmat, (natElim B).map_id]
  · simp only [hts, ↓reduceIte]
    let c : (MatAddPROP ℕ).Hom 1 0 := addCounit ℕ
    let u : (MatAddPROP ℕ).Hom 0 1 := addUnit ℕ
    have hmat : (MatAddPROP ℕ).comp ((finSetToMatAdd ℕ).map (finInjHom t))
        ((finSetOpToMatAdd ℕ).map (finProjOp s)) = (MatAddPROP ℕ).comp c u := by
      change finSetOpMat ℕ (finProjOp s) * finSetMat ℕ (finInjHom t) =
        addUnit ℕ * addCounit ℕ
      apply Matrix.ext; intro i j
      fin_cases i; fin_cases j
      change ∑ x : Fin k, (if s = x then (1 : ℕ) else 0) * (if t = x then 1 else 0) = 0
      refine Finset.sum_eq_zero fun x _ => ?_
      by_cases hs : s = x
      · subst hs; simp [hts]
      · simp [hs]
    rw [hmat, (natElim B).map_comp]
    exact congrArg₂ P.comp (natElim_addCounit B) (natElim_addUnit B)

theorem comp_entryHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m k n : ℕ}
    (t s : Fin k) (j : Fin m) (i : Fin n) (r₁ r₂ : R) :
    P.comp (entryHom B t j r₁) (entryHom B i s r₂) =
      if t = s then entryHom B i j (r₂ * r₁) else convZeroHom B.toCommBialgInPROP m n := by
  let BC := B.toCommBialgInPROP
  unfold entryHom
  calc
    P.comp (P.comp (proj BC j) (P.comp (B.scale r₁) (inj BC t)))
        (P.comp (proj BC s) (P.comp (B.scale r₂) (inj BC i)))
      = P.comp (proj BC j) (P.comp (B.scale r₁)
          (P.comp (P.comp (inj BC t) (proj BC s)) (P.comp (B.scale r₂) (inj BC i)))) := by
        simp only [P.assoc]
    _ = P.comp (proj BC j) (P.comp (B.scale r₁)
          (P.comp (if t = s then P.id 1 else P.comp B.ε B.η)
            (P.comp (B.scale r₂) (inj BC i)))) := by
        rw [comp_inj_proj BC t s]
    _ = if t = s then P.comp (proj BC j) (P.comp (B.scale (r₂ * r₁)) (inj BC i))
        else convZeroHom BC m n := by
        by_cases hts : t = s
        · simp only [hts, ↓reduceIte, P.id_comp, ← P.assoc (B.scale r₁), ← B.scale_mul r₂ r₁]
        · simp only [hts, ↓reduceIte]
          have h0 : P.comp (B.scale r₁) (P.comp (P.comp B.ε B.η) (B.scale r₂)) = B.scale 0 := by
            rw [B.scale_zero, ← P.assoc, ← P.assoc, B.scale_ε r₁, P.assoc, B.scale_η r₂]
          calc
            P.comp (proj BC j)
                (P.comp (B.scale r₁) (P.comp (P.comp B.ε B.η) (P.comp (B.scale r₂) (inj BC i))))
              = P.comp (proj BC j)
                  (P.comp (P.comp (B.scale r₁) (P.comp (P.comp B.ε B.η) (B.scale r₂)))
                    (inj BC i)) := by simp only [P.assoc]
            _ = entryHom B i j 0 := by rw [h0]; rfl
            _ = convZeroHom BC m n := entryHom_zero B i j

private theorem entryHom_castAdd {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m₁ n₁ m₂ n₂ : ℕ}
    (i₁ : Fin n₁) (j₁ : Fin m₁) (r : R) :
    entryHom B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) r =
      P.tensor (entryHom B i₁ j₁ r) (convZeroHom B.toCommBialgInPROP m₂ n₂) := by
  let BC := B.toCommBialgInPROP
  have hproj : proj BC (Fin.castAdd m₂ j₁) = P.tensor (proj BC j₁) (discardN BC m₂) := by
    unfold proj discardN
    rw [← (FinSetOpPROP.elim BC.toCommComonInPROP).map_tensor]
    congr 1; funext x
    change Fin.castAdd m₂ j₁ = finFunTensor (fun _ : Fin 1 => j₁) Fin.elim0 (Fin.castAdd 0 x)
    rw [finFunTensor_apply_castAdd]
  have hinj : inj BC (Fin.castAdd n₂ i₁) = P.tensor (inj BC i₁) (zeroN BC n₂) := by
    unfold inj zeroN
    rw [← (FinSetPROP.elim BC.toCommMonInPROP).map_tensor]
    congr 1; funext x
    change Fin.castAdd n₂ i₁ = finFunTensor (fun _ : Fin 1 => i₁) Fin.elim0 (Fin.castAdd 0 x)
    rw [finFunTensor_apply_castAdd]
  have hzr : (P.tensor (B.scale r) (P.id 0) : P.Hom 1 1) = B.scale r := by
    simpa only [homCast_rfl] using P.tensor_zero_right (B.scale r)
  calc
    entryHom B (Fin.castAdd n₂ i₁) (Fin.castAdd m₂ j₁) r
      = P.comp (P.tensor (proj BC j₁) (discardN BC m₂))
          (P.comp (P.tensor (B.scale r) (P.id 0)) (P.tensor (inj BC i₁) (zeroN BC n₂))) := by
        unfold entryHom
        rw [hproj, hinj, hzr]
    _ = P.tensor (entryHom B i₁ j₁ r) (convZeroHom BC m₂ n₂) := by
        unfold entryHom convZeroHom
        rw [P.tensor_comp, P.tensor_comp, P.id_comp]

private theorem entryHom_natAdd {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m₁ n₁ m₂ n₂ : ℕ}
    (i₂ : Fin n₂) (j₂ : Fin m₂) (r : R) :
    entryHom B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) r =
      P.tensor (convZeroHom B.toCommBialgInPROP m₁ n₁) (entryHom B i₂ j₂ r) := by
  let BC := B.toCommBialgInPROP
  have hproj : proj BC (Fin.natAdd m₁ j₂) = P.tensor (discardN BC m₁) (proj BC j₂) := by
    unfold proj discardN
    rw [← (FinSetOpPROP.elim BC.toCommComonInPROP).map_tensor]
    congr 1; funext x
    have hx : x = Fin.natAdd 0 x := Fin.ext (Nat.zero_add x.val).symm
    change Fin.natAdd m₁ j₂ = finFunTensor Fin.elim0 (fun _ : Fin 1 => j₂) x
    rw [hx, finFunTensor_apply_natAdd]
  have hinj : inj BC (Fin.natAdd n₁ i₂) = P.tensor (zeroN BC n₁) (inj BC i₂) := by
    unfold inj zeroN
    rw [← (FinSetPROP.elim BC.toCommMonInPROP).map_tensor]
    congr 1; funext x
    have hx : x = Fin.natAdd 0 x := Fin.ext (Nat.zero_add x.val).symm
    change Fin.natAdd n₁ i₂ = finFunTensor Fin.elim0 (fun _ : Fin 1 => i₂) x
    rw [hx, finFunTensor_apply_natAdd]
  have hzl : (P.tensor (P.id 0) (B.scale r) : P.Hom 1 1) = B.scale r := by
    simpa only [homCast_rfl] using P.tensor_zero_left (B.scale r)
  calc
    entryHom B (Fin.natAdd n₁ i₂) (Fin.natAdd m₁ j₂) r
      = P.comp (P.tensor (discardN BC m₁) (proj BC j₂))
          (P.comp (P.tensor (P.id 0) (B.scale r)) (P.tensor (zeroN BC n₁) (inj BC i₂))) := by
        unfold entryHom
        rw [hproj, hinj, hzl]
    _ = P.tensor (convZeroHom BC m₁ n₁) (entryHom B i₂ j₂ r) := by
        unfold entryHom convZeroHom
        rw [P.tensor_comp, P.tensor_comp, P.id_comp]

/-- Convolution sum defining `MatAddPROP.elim B` on a matrix `A : Matrix (Fin n) (Fin m) R`. -/
noncomputable def elimConv {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    ConvHom B.toCommBialgInPROP m n :=
  ∑ i : Fin n, ∑ j : Fin m, entryAddHom B i j (A i j)

private theorem isBialgHom_sum {P : PROP.{u}} {B : CommBialgInPROP P} {α : Type*}
    {m n : ℕ} (s : Finset α) (f : α → ConvHom B m n)
    (hf : ∀ a ∈ s, IsBialgHom B (f a).val) :
    IsBialgHom B (∑ a ∈ s, f a).val := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, ConvHom.val_zero]
    exact IsBialgHom.convZero B m n
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ConvHom.val_add]
    exact (hf a (Finset.mem_insert_self a s)).conv
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem elimConv_isBialgHom {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    IsBialgHom B.toCommBialgInPROP (elimConv B A).val :=
  isBialgHom_sum Finset.univ _ fun i _ =>
    isBialgHom_sum Finset.univ _ fun j _ =>
      entryHom_isBialgHom B i j (A i j)

/-- On any `0-1` matrix `M : Matrix (Fin n) (Fin m) ℕ`, `elimConv` agrees with `natElim`. -/
theorem elimConv_map_natCast {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m n : ℕ} (M : Matrix (Fin n) (Fin m) ℕ)
    (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    (elimConv B (M.map Nat.cast)).val = (natElim B.toCommBialgInPROP).map M := by
  let BC := B.toCommBialgInPROP
  let F := natElim BC
  let Fadd := propFunctorAddHom BC F (natElim_addMul BC) (natElim_addUnit BC)
    (natElim_addComul BC) (natElim_addCounit BC) m n
  have hM : M = ∑ i : Fin n, ∑ j : Fin m,
      Matrix.of (fun i' j' : Fin _ => if i' = i ∧ j' = j then M i j else 0) := by
    let Mfun : Fin n → Fin m → ℕ := M
    apply Matrix.ext; intro i' j'
    change Mfun i' j' = (∑ i : Fin n, ∑ j : Fin m,
      Matrix.of (fun i'' j'' : Fin _ => if i'' = i ∧ j'' = j then Mfun i j else 0)) i' j'
    simp only [Matrix.sum_apply, Matrix.of_apply]
    have h1 : ∀ i : Fin n,
        (∑ j : Fin m, if i' = i ∧ j' = j then Mfun i j else 0) =
          if i = i' then Mfun i j' else 0 := by
      intro i
      by_cases hi : i = i'
      · subst hi
        have h2 : ∀ j : Fin m,
            (if i = i ∧ j' = j then Mfun i j else 0) = if j = j' then Mfun i j else 0 := by
          intro j; by_cases hj : j = j'
          · subst hj; simp
          · have hj' : j' ≠ j := Ne.symm hj; simp [hj, hj']
        rw [Finset.sum_congr rfl fun j _ => h2 j]
        simp
      · have hi' : i' ≠ i := Ne.symm hi
        simp [hi, hi']
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hentry : ∀ (i : Fin n) (j : Fin m),
      entryAddHom B i j (M i j : R) =
        Fadd (Matrix.of fun i' j' => if i' = i ∧ j' = j then M i j else 0) := by
    intro i j
    rcases h01 i j with h0 | h1
    · rw [h0, Nat.cast_zero, map_zero]
      have hz : (Matrix.of fun i' j' => if i' = i ∧ j' = j then (0 : ℕ) else 0) = 0 := by
        apply Matrix.ext; intro a b; simp
      rw [hz, map_zero]
    · rw [h1, Nat.cast_one]
      apply ConvHom.ext
      change P.comp (proj BC j) (P.comp (B.scale 1) (inj BC i)) =
        F.map (Matrix.of fun i' j' => if i' = i ∧ j' = j then (1 : ℕ) else 0)
      rw [B.scale_one, P.id_comp]
      have hproj : proj BC j = F.map ((finSetOpToMatAdd ℕ).map (finProjOp j)) :=
        (congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finProjOp j))
          (finSetOpToMatAdd_comp_natElim BC)).symm
      have hinj : inj BC i = F.map ((finSetToMatAdd ℕ).map (finInjHom i)) :=
        (congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finInjHom i))
          (finSetToMatAdd_comp_natElim BC)).symm
      rw [hproj, hinj, ← F.map_comp]
      congr 1
      apply Matrix.ext; intro a b
      change (finSetMat ℕ (fun _ : Fin 1 => i) * finSetOpMat ℕ (fun _ : Fin 1 => j)) a b =
        if a = i ∧ b = j then 1 else 0
      simp only [Matrix.mul_apply, Fin.sum_univ_one, finSetMat_apply, finSetOpMat_apply]
      by_cases ha : a = i <;> by_cases hb : b = j
      · subst ha; subst hb; simp
      · subst ha; have hb' : j ≠ b := Ne.symm hb; simp [hb, hb']
      · subst hb; have ha' : i ≠ a := Ne.symm ha; simp [ha, ha']
      · have ha' : i ≠ a := Ne.symm ha; simp [ha, ha']
  have hsum : elimConv B (M.map Nat.cast) = Fadd M := by
    unfold elimConv
    conv_rhs => rw [hM]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => hentry i j
  exact congrArg ConvHom.val hsum

theorem elimConv_id {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (n : ℕ) :
    (elimConv B (1 : Matrix (Fin n) (Fin n) R)).val = P.id n := by
  have hmap : ((1 : Matrix (Fin n) (Fin n) ℕ).map (Nat.cast : ℕ → R)) = 1 := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [← hmap, elimConv_map_natCast B (1 : Matrix (Fin n) (Fin n) ℕ) (fun i j => by
    simp only [Matrix.one_apply]; split_ifs <;> simp)]
  exact (natElim B.toCommBialgInPROP).map_id n

theorem elimConv_braid {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (m n : ℕ) :
    (elimConv B (addBraid R m n)).val = P.braid m n := by
  have hmap : ((addBraid ℕ m n).map (Nat.cast : ℕ → R)) = addBraid R m n := by
    apply Matrix.ext; intro i j
    simp only [Matrix.map_apply, addBraid, permMatrix_apply]
    split_ifs <;> simp
  rw [← hmap, elimConv_map_natCast B (addBraid ℕ m n) (fun i j => by
    simp only [addBraid, permMatrix_apply]; split_ifs <;> simp)]
  exact (natElim B.toCommBialgInPROP).map_braid m n

theorem elimConv_comp {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m k n : ℕ}
    (A₁ : Matrix (Fin k) (Fin m) R) (A₂ : Matrix (Fin n) (Fin k) R) :
    (elimConv B (A₂ * A₁)).val = P.comp (elimConv B A₁).val (elimConv B A₂).val := by
  let BC := B.toCommBialgInPROP
  have h1 : IsBialgHom BC (elimConv B A₁).val := elimConv_isBialgHom B A₁
  suffices h : elimConv B (A₂ * A₁) =
      compLeftAddHom BC (elimConv B A₁).val h1 (elimConv B A₂) from
    congrArg ConvHom.val h
  symm
  calc
    compLeftAddHom BC (elimConv B A₁).val h1 (elimConv B A₂)
      = ∑ i : Fin n, ∑ s : Fin k,
          compLeftAddHom BC (elimConv B A₁).val h1 (entryAddHom B i s (A₂ i s)) := by
        unfold elimConv
        simp only [map_sum]
    _ = ∑ i : Fin n, ∑ s : Fin k,
          compRightAddHom BC (entryHom B i s (A₂ i s)) (entryHom_isBialgHom B i s (A₂ i s))
            (elimConv B A₁) := rfl
    _ = ∑ i : Fin n, ∑ s : Fin k, ∑ t : Fin k, ∑ j : Fin m,
          compRightAddHom BC (entryHom B i s (A₂ i s)) (entryHom_isBialgHom B i s (A₂ i s))
            (entryAddHom B t j (A₁ t j)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
        unfold elimConv
        simp only [map_sum]
    _ = ∑ i : Fin n, ∑ s : Fin k, ∑ t : Fin k, ∑ j : Fin m,
          if t = s then entryAddHom B i j (A₂ i s * A₁ t j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun j _ => ?_
        apply ConvHom.ext
        change P.comp (entryHom B t j (A₁ t j)) (entryHom B i s (A₂ i s)) =
          (if t = s then entryAddHom B i j (A₂ i s * A₁ t j) else 0).val
        rw [comp_entryHom]
        split_ifs <;> rfl
    _ = ∑ i : Fin n, ∑ s : Fin k, ∑ j : Fin m, ∑ t : Fin k,
          if t = s then entryAddHom B i j (A₂ i s * A₁ t j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
        exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin m, ∑ s : Fin k, ∑ t : Fin k,
          if t = s then entryAddHom B i j (A₂ i s * A₁ t j) else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact Finset.sum_comm
    _ = ∑ i : Fin n, ∑ j : Fin m, ∑ s : Fin k,
          entryAddHom B i j (A₂ i s * A₁ s j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun s _ => ?_
        simp
    _ = elimConv B (A₂ * A₁) := by
        unfold elimConv
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [← map_sum, Matrix.mul_apply]

theorem elimConv_tensor {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) {m₁ n₁ m₂ n₂ : ℕ}
    (A₁ : Matrix (Fin n₁) (Fin m₁) R) (A₂ : Matrix (Fin n₂) (Fin m₂) R) :
    (elimConv B (addTensor A₁ A₂)).val =
      P.tensor (elimConv B A₁).val (elimConv B A₂).val := by
  let BC := B.toCommBialgInPROP
  have hsum : elimConv B (addTensor A₁ A₂) =
      tensorZeroRightAddHom BC m₁ n₁ m₂ n₂ (elimConv B A₁) +
      tensorZeroLeftAddHom BC m₁ n₁ m₂ n₂ (elimConv B A₂) := by
    unfold elimConv
    rw [Fin.sum_univ_add]
    congr 1
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Fin.sum_univ_add, map_sum]
      have h0 : (∑ j₂ : Fin m₂, entryAddHom B (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂)
          (addTensor A₁ A₂ (Fin.castAdd n₂ i₁) (Fin.natAdd m₁ j₂))) = 0 := by
        refine Finset.sum_eq_zero fun j₂ _ => ?_
        rw [addTensor_apply_castAdd_natAdd, map_zero]
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun j₁ _ => ConvHom.ext ?_
      rw [addTensor_apply_castAdd_castAdd]
      exact entryHom_castAdd B i₁ j₁ (A₁ i₁ j₁)
    · rw [map_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Fin.sum_univ_add, map_sum]
      have h0 : (∑ j₁ : Fin m₁, entryAddHom B (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁)
          (addTensor A₁ A₂ (Fin.natAdd n₁ i₂) (Fin.castAdd m₂ j₁))) = 0 := by
        refine Finset.sum_eq_zero fun j₁ _ => ?_
        rw [addTensor_apply_natAdd_castAdd, map_zero]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun j₂ _ => ConvHom.ext ?_
      rw [addTensor_apply_natAdd_natAdd]
      exact entryHom_natAdd B i₂ j₂ (A₂ i₂ j₂)
  rw [congrArg ConvHom.val hsum]
  change convHom BC (P.tensor (elimConv B A₁).val (convZeroHom BC m₂ n₂))
    (P.tensor (convZeroHom BC m₁ n₁) (elimConv B A₂).val) =
    P.tensor (elimConv B A₁).val (elimConv B A₂).val
  rw [convHom_tensor, convHom_zero_right, convHom_zero_left]

end MatAddCoherence

/-! ### Main Free PROP Universal Property of `MatAddPROP R` -/

namespace MatAddPROP

open MatAddCoherence

/-- **Free PROP Universal Property of `MatAddPROP R` (Existence)**: for any `R`-bialgebra `B`
in a PROP `P`, there is a canonical `PROPFunctor (MatAddPROP R) P` interpreting each matrix
`A : Matrix (Fin n) (Fin m) R` via convolution of scaled wire entries. -/
noncomputable def elim {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) : PROPFunctor (MatAddPROP R) P where
  map A := (elimConv B A).val
  map_id n := elimConv_id B n
  map_comp A₁ A₂ := elimConv_comp B A₁ A₂
  map_tensor A₁ A₂ := elimConv_tensor B A₁ A₂
  map_braid m n := elimConv_braid B m n

@[simp]
theorem elim_μ {R : Type w} [CommSemiring R] {P : PROP.{u}} (B : RingBialgInPROP R P) :
    (MatAddPROP.elim B).map (addMul R) = B.μ := by
  have hmap : ((addMul ℕ).map (Nat.cast : ℕ → R)) = addMul R := by
    apply Matrix.ext; intro i j; simp [addMul]
  change (elimConv B (addMul R)).val = B.μ
  rw [← hmap, elimConv_map_natCast B (addMul ℕ) (fun _ _ => Or.inr rfl), natElim_addMul]

@[simp]
theorem elim_η {R : Type w} [CommSemiring R] {P : PROP.{u}} (B : RingBialgInPROP R P) :
    (MatAddPROP.elim B).map (addUnit R) = B.η := by
  have hmap : ((addUnit ℕ).map (Nat.cast : ℕ → R)) = addUnit R := by
    apply Matrix.ext; intro _ j; exact j.elim0
  change (elimConv B (addUnit R)).val = B.η
  rw [← hmap, elimConv_map_natCast B (addUnit ℕ) (fun _ j => j.elim0), natElim_addUnit]

@[simp]
theorem elim_δ {R : Type w} [CommSemiring R] {P : PROP.{u}} (B : RingBialgInPROP R P) :
    (MatAddPROP.elim B).map (addComul R) = B.δ := by
  have hmap : ((addComul ℕ).map (Nat.cast : ℕ → R)) = addComul R := by
    apply Matrix.ext; intro i j; simp [addComul]
  change (elimConv B (addComul R)).val = B.δ
  rw [← hmap, elimConv_map_natCast B (addComul ℕ) (fun _ _ => Or.inr rfl), natElim_addComul]

@[simp]
theorem elim_ε {R : Type w} [CommSemiring R] {P : PROP.{u}} (B : RingBialgInPROP R P) :
    (MatAddPROP.elim B).map (addCounit R) = B.ε := by
  have hmap : ((addCounit ℕ).map (Nat.cast : ℕ → R)) = addCounit R := by
    apply Matrix.ext; intro i _; exact i.elim0
  change (elimConv B (addCounit R)).val = B.ε
  rw [← hmap, elimConv_map_natCast B (addCounit ℕ) (fun i _ => i.elim0), natElim_addCounit]

@[simp]
theorem elim_scale {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (r : R) :
    (MatAddPROP.elim B).map (addScale R r) = B.scale r := by
  change (elimConv B (addScale R r)).val = B.scale r
  unfold elimConv
  simp only [Fin.sum_univ_one]
  change P.comp (proj B.toCommBialgInPROP (0 : Fin 1))
    (P.comp (B.scale r) (inj B.toCommBialgInPROP (0 : Fin 1))) = B.scale r
  have hproj : proj B.toCommBialgInPROP (0 : Fin 1) = P.id 1 := by
    unfold proj
    have h : finProjOp (0 : Fin 1) = FinSetOpPROP.id 1 := by
      funext x; exact (Fin.eq_zero x).symm
    rw [h, (FinSetOpPROP.elim B.toCommComonInPROP).map_id]
  have hinj : inj B.toCommBialgInPROP (0 : Fin 1) = P.id 1 := by
    unfold inj
    have h : finInjHom (0 : Fin 1) = FinSetPROP.id 1 := by
      funext x; exact (Fin.eq_zero x).symm
    rw [h, (FinSetPROP.elim B.toCommMonInPROP).map_id]
  rw [hproj, hinj, P.id_comp, P.comp_id]

/-- **Free PROP Universal Property of `MatAddPROP R` (Uniqueness)**: any
`PROPFunctor (MatAddPROP R) P` agreeing with `B` on `μ, η, δ, ε, scale` agrees with
`MatAddPROP.elim B` on every matrix `A`. -/
theorem elim_unique {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (F : PROPFunctor (MatAddPROP R) P)
    (hμ : F.map (addMul R) = B.μ) (hη : F.map (addUnit R) = B.η)
    (hδ : F.map (addComul R) = B.δ) (hε : F.map (addCounit R) = B.ε)
    (hscale : ∀ r : R, F.map (addScale R r) = B.scale r)
    {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    F.map A = (MatAddPROP.elim B).map A := by
  let BC := B.toCommBialgInPROP
  let A' : Matrix (Fin n) (Fin m) R := A
  let Fadd := propFunctorAddHom BC F hμ hη hδ hε m n
  have hfinSet : (finSetToMatAdd R).comp F = FinSetPROP.elim B.toCommMonInPROP := by
    apply FinSetPROP.elim_unique
    · change F.map ((finSetToMatAdd R).map FinSetPROP.merge2) = B.μ
      rw [finSetToMatAdd_merge2, hμ]
    · change F.map ((finSetToMatAdd R).map FinSetPROP.unit0) = B.η
      rw [finSetToMatAdd_unit0, hη]
  have hfinSetOp : (finSetOpToMatAdd R).comp F = FinSetOpPROP.elim B.toCommComonInPROP := by
    apply FinSetOpPROP.elim_unique
    · change F.map ((finSetOpToMatAdd R).map FinSetOpPROP.split2) = B.δ
      rw [finSetOpToMatAdd_split2, hδ]
    · change F.map ((finSetOpToMatAdd R).map FinSetOpPROP.counit0) = B.ε
      rw [finSetOpToMatAdd_counit0, hε]
  let Eij : Fin n → Fin m → Matrix (Fin n) (Fin m) R := fun i j =>
    (finSetMat R (finInjHom i) * addScale R (A' i j)) * finSetOpMat R (finProjOp j)
  have hA : A' = ∑ i : Fin n, ∑ j : Fin m, Eij i j := by
    let Afun : Fin n → Fin m → R := A'
    apply Matrix.ext; intro a b
    change Afun a b = (∑ i : Fin n, ∑ j : Fin m,
      (finSetMat R (fun _ : Fin 1 => i) * addScale R (Afun i j)) *
        finSetOpMat R (fun _ : Fin 1 => j)) a b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one,
      finSetMat_apply, finSetOpMat_apply, addScale_apply]
    have h1 : ∀ i : Fin n,
        (∑ j : Fin m, ((if i = a then (1 : R) else 0) * Afun i j) * (if j = b then 1 else 0)) =
          if i = a then Afun i b else 0 := by
      intro i
      by_cases hi : i = a
      · subst hi
        have h2 : ∀ j : Fin m,
            ((if i = i then (1 : R) else 0) * Afun i j) * (if j = b then 1 else 0) =
              if j = b then Afun i j else 0 := by
          intro j; by_cases hj : j = b <;> simp [hj]
        rw [Finset.sum_congr rfl fun j _ => h2 j]
        simp
      · simp [hi]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp
  have hconv : Fadd A' = elimConv B A' := by
    conv_lhs => rw [hA]
    unfold elimConv
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ConvHom.ext ?_
    let r : R := A' i j
    let sr : (MatAddPROP R).Hom 1 1 := addScale R r
    have hE : (Eij i j : (MatAddPROP R).Hom m n) =
        (MatAddPROP R).comp ((finSetOpToMatAdd R).map (finProjOp j))
          ((MatAddPROP R).comp sr ((finSetToMatAdd R).map (finInjHom i))) := rfl
    change F.map (Eij i j : (MatAddPROP R).Hom m n) =
      P.comp (proj BC j) (P.comp (B.scale r) (inj BC i))
    rw [hE, F.map_comp, F.map_comp]
    have hs : F.map sr = B.scale r := hscale r
    have hp := congrArg (fun G : PROPFunctor FinSetOpPROP P => G.map (finProjOp j)) hfinSetOp
    have hi := congrArg (fun G : PROPFunctor FinSetPROP P => G.map (finInjHom i)) hfinSet
    exact congrArg₂ P.comp hp (congrArg₂ P.comp hs hi)
  exact congrArg ConvHom.val hconv

/-- Functor-level uniqueness of `MatAddPROP.elim B`. -/
theorem elim_unique_eq {R : Type w} [CommSemiring R] {P : PROP.{u}}
    (B : RingBialgInPROP R P) (F : PROPFunctor (MatAddPROP R) P)
    (hμ : F.map (addMul R) = B.μ) (hη : F.map (addUnit R) = B.η)
    (hδ : F.map (addComul R) = B.δ) (hε : F.map (addCounit R) = B.ε)
    (hscale : ∀ r : R, F.map (addScale R r) = B.scale r) :
    F = MatAddPROP.elim B := by
  ext m n A
  exact elim_unique B F hμ hη hδ hε hscale A

/-- Canonical normal-form reification `MatAddPROP R ⟶ Syntax.HAPROP R` sending each matrix
to its syntactic `R`-bialgebra diagram in `Syntax.HAPROP R`. -/
noncomputable def toHAPROP (R : Type u) [CommSemiring R] :
    PROPFunctor (MatAddPROP R) (Syntax.HAPROP R) :=
  MatAddPROP.elim (Syntax.HAPROP.ringBialg R)

@[simp]
theorem toHAPROP_μ (R : Type u) [CommSemiring R] :
    (toHAPROP R).map (addMul R) = Syntax.HAPROP.wμ :=
  elim_μ (Syntax.HAPROP.ringBialg R)

@[simp]
theorem toHAPROP_η (R : Type u) [CommSemiring R] :
    (toHAPROP R).map (addUnit R) = Syntax.HAPROP.wη :=
  elim_η (Syntax.HAPROP.ringBialg R)

@[simp]
theorem toHAPROP_δ (R : Type u) [CommSemiring R] :
    (toHAPROP R).map (addComul R) = Syntax.HAPROP.bδ :=
  elim_δ (Syntax.HAPROP.ringBialg R)

@[simp]
theorem toHAPROP_ε (R : Type u) [CommSemiring R] :
    (toHAPROP R).map (addCounit R) = Syntax.HAPROP.bε :=
  elim_ε (Syntax.HAPROP.ringBialg R)

@[simp]
theorem toHAPROP_scale (R : Type u) [CommSemiring R] (r : R) :
    (toHAPROP R).map (addScale R r) = Syntax.HAPROP.sc r :=
  elim_scale (Syntax.HAPROP.ringBialg R) r

end MatAddPROP

/-! ### Downstream Shortcuts (`ZMod 2` and `ℤ`) -/

/-- Canonical `MatAddPROP (ZMod 2) ⟶ P` functor for any characteristic-2 commutative bialgebra
(`δ ≫ μ = ε ≫ η`), e.g. CNOT / phase-free ZX-calculus circuits. -/
noncomputable def CommBialgInPROP.elimZMod2 {P : PROP.{u}} (B : CommBialgInPROP P)
    (h : P.comp B.δ B.μ = P.comp B.ε B.η) : PROPFunctor (MatAddPROP (ZMod 2)) P :=
  MatAddPROP.elim (B.toRingBialgZMod2 h)

/-- Canonical `MatAddPROP ℤ ⟶ P` functor for any commutative Hopf algebra in `P`. -/
noncomputable def HopfAlgInPROP.elimInt {P : PROP.{u}} (H : HopfAlgInPROP P) :
    PROPFunctor (MatAddPROP ℤ) P :=
  MatAddPROP.elim H.toRingBialgInt

/-! ### BSZ Proposition 3.3: Completeness & Fullness of `Syntax.HAPROP R` -/

namespace Syntax.HAPROP

section SemiringCompleteness

variable (R : Type u) [CommSemiring R]

/-- Semantic interpretation functor `Syntax.HAPROP R ⟶ MatAddPROP R` sending the five bialgebra
generators to `(addMul, addUnit, addComul, addCounit, addScale)`. -/
def toMatAdd : PROPFunctor (HAPROP R) (MatAddPROP R) :=
  HAPROP.elim (MatAddPROP.ringBialg R)

@[simp]
theorem toMatAdd_wμ : (toMatAdd R).map wμ = addMul R := rfl

@[simp]
theorem toMatAdd_wη : (toMatAdd R).map wη = addUnit R := rfl

@[simp]
theorem toMatAdd_bδ : (toMatAdd R).map bδ = addComul R := rfl

@[simp]
theorem toMatAdd_bε : (toMatAdd R).map bε = addCounit R := rfl

@[simp]
theorem toMatAdd_sc (r : R) : (toMatAdd R).map (sc r) = addScale R r := rfl

/-- Left inverse: `toHAPROP ∘ toMatAdd = id` on `Syntax.HAPROP R`. -/
@[simp]
theorem toHAPROP_comp_toMatAdd {m n : ℕ} (f : (HAPROP R).Hom m n) :
    (MatAddPROP.toHAPROP R).map ((toMatAdd R).map f) = f := by
  have hEq : (toMatAdd R).comp (MatAddPROP.toHAPROP R) = PROPFunctor.id (HAPROP R) := by
    have h1 := HAPROP.elim_unique (HAPROP.ringBialg R)
      ((toMatAdd R).comp (MatAddPROP.toHAPROP R))
      (MatAddPROP.toHAPROP_μ R) (MatAddPROP.toHAPROP_η R)
      (MatAddPROP.toHAPROP_δ R) (MatAddPROP.toHAPROP_ε R) (MatAddPROP.toHAPROP_scale R)
    have h2 := HAPROP.elim_unique (HAPROP.ringBialg R)
      (PROPFunctor.id (HAPROP R)) rfl rfl rfl rfl (fun _ => rfl)
    exact h1.trans h2.symm
  exact congrArg (fun F : PROPFunctor (HAPROP R) (HAPROP R) => F.map f) hEq

/-- Right inverse: `toMatAdd ∘ toHAPROP = id` on `MatAddPROP R`. -/
@[simp]
theorem toMatAdd_comp_toHAPROP {m n : ℕ} (A : (MatAddPROP R).Hom m n) :
    (toMatAdd R).map ((MatAddPROP.toHAPROP R).map A) = A := by
  have hEq : (MatAddPROP.toHAPROP R).comp (toMatAdd R) = PROPFunctor.id (MatAddPROP R) := by
    have h1 := MatAddPROP.elim_unique_eq (MatAddPROP.ringBialg R)
      ((MatAddPROP.toHAPROP R).comp (toMatAdd R))
      (by change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map (addMul R)) = addMul R
          rw [MatAddPROP.toHAPROP_μ, toMatAdd_wμ])
      (by change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map (addUnit R)) = addUnit R
          rw [MatAddPROP.toHAPROP_η, toMatAdd_wη])
      (by change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map (addComul R)) = addComul R
          rw [MatAddPROP.toHAPROP_δ, toMatAdd_bδ])
      (by change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map (addCounit R)) = addCounit R
          rw [MatAddPROP.toHAPROP_ε, toMatAdd_bε])
      (fun r => by
        change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map (addScale R r)) = addScale R r
        rw [MatAddPROP.toHAPROP_scale, toMatAdd_sc])
    have h2 := MatAddPROP.elim_unique_eq (MatAddPROP.ringBialg R)
      (PROPFunctor.id (MatAddPROP R)) rfl rfl rfl rfl (fun _ => rfl)
    exact h1.trans h2.symm
  exact congrArg (fun F : PROPFunctor (MatAddPROP R) (MatAddPROP R) => F.map A) hEq

/-- **BSZ Proposition 3.3 (Strict PROP Isomorphism)**: `Syntax.HAPROP R ≅ MatAddPROP R` over any
commutative semiring `R`. -/
noncomputable def equivMatAdd : PROPEquiv (HAPROP R) (MatAddPROP R) where
  toFun := toMatAdd R
  invFun := MatAddPROP.toHAPROP R
  left_inv := PROPFunctor.ext fun f => toHAPROP_comp_toMatAdd R f
  right_inv := PROPFunctor.ext fun A => toMatAdd_comp_toHAPROP R A

/-- **Completeness of $\mathbf{HA}_R$ for `MatAddPROP R` (BSZ Proposition 3.3)**:
diagrams in `Syntax.HAPROP R` with the same matrix semantics are provably equal. -/
theorem toMatAdd_isComplete : (toMatAdd R).IsComplete :=
  PROPFunctor.IsFaithful.isComplete (equivMatAdd R).toFun_isFaithful

/-- **Fullness (Universality) of $\mathbf{HA}_R$ for `MatAddPROP R`**:
every matrix in `MatAddPROP R` is denoted by a diagram in `Syntax.HAPROP R`. -/
theorem toMatAdd_isFull : (toMatAdd R).IsFull :=
  (equivMatAdd R).toFun_isFull

/-- Hom-set bijection between `Syntax.HAPROP R` and `MatAddPROP R` (BSZ Proposition 3.3). -/
theorem toMatAdd_bijective {m n : ℕ} :
    Function.Bijective ((toMatAdd R).map (m := m) (n := n)) :=
  ⟨fun _ _ h => toMatAdd_isComplete R _ _ h, fun A => toMatAdd_isFull R A⟩

end SemiringCompleteness

/-! ### Non-Strict Equivalence with `FGFreeMod.{u} R` -/

section NonStrictEquivalence

variable (R : Type u) [CommRing R]

/-- Strict categorical equivalence `(Syntax.HAPROP R).Obj ≌ (MatAddPROP R).Obj`. -/
noncomputable def equivMatAddObj : (HAPROP R).Obj ≌ (MatAddPROP R).Obj where
  functor := (toMatAdd R).toFunctor
  inverse := (MatAddPROP.toHAPROP R).toFunctor
  unitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} f => by
    change f ≫ 𝟙 Y = 𝟙 X ≫ (MatAddPROP.toHAPROP R).map ((toMatAdd R).map f)
    rw [toHAPROP_comp_toMatAdd, Category.comp_id, Category.id_comp])
  counitIso := NatIso.ofComponents (fun X => Iso.refl X) (fun {X Y} A => by
    change (toMatAdd R).map ((MatAddPROP.toHAPROP R).map A) ≫ 𝟙 Y = 𝟙 X ≫ A
    rw [toMatAdd_comp_toHAPROP, Category.comp_id, Category.id_comp])
  functor_unitIso_comp X := by
    change (toMatAdd R).toFunctor.map (𝟙 X) ≫ 𝟙 ((toMatAdd R).toFunctor.obj X) =
      𝟙 ((toMatAdd R).toFunctor.obj X)
    rw [CategoryTheory.Functor.map_id, Category.id_comp]

/-- Semantic interpretation functor `(Syntax.HAPROP R).Obj ⥤ FGFreeMod.{u} R` into the non-strict
category of finitely generated free `R`-modules. -/
noncomputable def toFGFreeMod : (HAPROP R).Obj ⥤ FGFreeMod.{u} R :=
  (toMatAdd R).toFunctor ⋙ matAddToFGFreeMod R

/-- **BSZ Proposition 3.3 (Non-Strict Equivalence)**:
`(Syntax.HAPROP R).Obj ≌ FGFreeMod.{u} R` over any commutative ring `R`. -/
noncomputable def equivFGFreeMod : (HAPROP R).Obj ≌ FGFreeMod.{u} R :=
  (equivMatAddObj R).trans (matAddEquivFGFreeMod R)

/-- `Syntax.HAPROP.toFGFreeMod R` is an equivalence of categories. -/
noncomputable instance toFGFreeMod_isEquivalence : (toFGFreeMod R).IsEquivalence :=
  (equivFGFreeMod R).isEquivalence_functor

noncomputable instance : (toFGFreeMod R).Full :=
  inferInstance

noncomputable instance : (toFGFreeMod R).Faithful :=
  inferInstance

noncomputable instance : (toFGFreeMod R).Monoidal :=
  inferInstanceAs (((toMatAdd R).toFunctor ⋙ matAddToFGFreeMod R).Monoidal)

noncomputable instance : (toFGFreeMod R).Braided :=
  inferInstanceAs (((toMatAdd R).toFunctor ⋙ matAddToFGFreeMod R).Braided)

/-- **Non-strict Completeness Corollary**: two diagrams in `Syntax.HAPROP R` are provably equal
if and only if their interpretations in `FGFreeMod.{u} R` are equal. -/
theorem toFGFreeMod_map_eq_iff {X Y : (HAPROP R).Obj} (f g : X ⟶ Y) :
    (toFGFreeMod R).map f = (toFGFreeMod R).map g ↔ f = g :=
  ⟨fun h => (toFGFreeMod R).map_injective h, fun h => congrArg (toFGFreeMod R).map h⟩

end NonStrictEquivalence

end Syntax.HAPROP

end CoherenceTheorems
