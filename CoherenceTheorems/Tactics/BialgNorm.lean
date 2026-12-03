/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public meta import Lean
public import CoherenceTheorems.Coherence.SpanFinSet

/-!
# Reflective `bialg_norm` Tactic for Commutative Bialgebras in PROPs

Provides a verified, kernel-reducible reflective decision procedure `bialg_norm` for arbitrary
commutative bialgebra equalities in any `PROP` equipped with `B : CommBialgInPROP P`.

## Architecture
1. `FlatMat m n`: pure list-of-lists `List (List ℕ)` representation of an `n × m` natural-number
   matrix (`MatNatPROP.Hom m n`), with fast pure-`List` operations (`idMat`, `mulMat`, `tensorMat`,
   `braidMat`, `castMat`, `mulGenMat`, `unitGenMat`, `comulGenMat`, `counitGenMat`) and exact
   bridge `FlatMat.toMatrix : FlatMat m n → Matrix (Fin n) (Fin m) ℕ`.
2. `BialgExpr m n`: inductive syntax tree for commutative bialgebra PROP diagrams (`id`, `comp`,
   `tensor`, `braid`, `cast`, `μ`, `η`, `δ`, `ε`), denotation `BialgExpr.denote B`, and computable
   matrix evaluator `BialgExpr.evalMat`.
3. `BialgExpr.sound`: factors `e.denote B` through `(SpanFinSetPROP.elim B).map (matNatToSpan.map
   e.evalMat.toMatrix)` and discharges `(e₁.evalMat == e₂.evalMat) = true` purely in the Lean 4
   kernel via `rfl` (zero `native_decide`, zero extra axioms).
4. `MetaM` reifier & `bialg_norm` tactic supporting both raw `P.Hom m n` expressions and Mathlib
   `CategoryTheory` / `MonoidalCategory` / `BraidedCategory` expressions on `P.Obj`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

universe u

/-! ### Pure List-Backed Matrix Evaluator (`FlatMat`) -/

/-- Pure list-of-lists representation of an `n × m` natural-number matrix
(representing a morphism `m ⟶ n` in `MatNatPROP`). Contains zero `Fin` indices or proof terms so
kernel `rfl` reduces matrix evaluations directly. -/
structure FlatMat (m n : ℕ) where
  entries : List (List ℕ)
  deriving DecidableEq

namespace FlatMat

instance {m n : ℕ} : BEq (FlatMat m n) where
  beq a b := a.entries == b.entries

theorem eq_of_beq {m n : ℕ} {a b : FlatMat m n} (h : (a == b) = true) : a = b := by
  cases a with
  | mk ea =>
    cases b with
    | mk eb =>
      exact congrArg FlatMat.mk (beq_iff_eq.mp (show (ea == eb) = true from h))

/-- Well-formedness predicate: `entries` has `n` rows, each of length `m`. -/
structure Valid {m n : ℕ} (A : FlatMat m n) : Prop where
  rows_len : A.entries.length = n
  cols_len : ∀ r ∈ A.entries, r.length = m

/-- Safe `(i, j)` lookup into a `FlatMat m n`. -/
def entry {m n : ℕ} (A : FlatMat m n) (i j : ℕ) : ℕ :=
  (A.entries.getD i []).getD j 0

/-- Interpret a `FlatMat m n` as a Mathlib matrix `Matrix (Fin n) (Fin m) ℕ`. -/
def toMatrix {m n : ℕ} (A : FlatMat m n) : Matrix (Fin n) (Fin m) ℕ :=
  Matrix.of fun i j => A.entry i.val j.val

private theorem getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

theorem entry_eq_getElem {m n : ℕ} {A : FlatMat m n} (hA : A.Valid) (i : Fin n) (j : Fin m) :
    A.entry i.val j.val =
      (A.entries[i.val]'(hA.rows_len.symm ▸ i.isLt))[j.val]'(by
        rw [hA.cols_len _ (List.getElem_mem _)]; exact j.isLt) := by
  unfold entry
  have hi : i.val < A.entries.length := hA.rows_len.symm ▸ i.isLt
  rw [getD_eq_getElem _ _ _ hi]
  have hj : j.val < (A.entries[i.val]'hi).length := by
    rw [hA.cols_len _ (List.getElem_mem hi)]; exact j.isLt
  exact getD_eq_getElem _ _ _ hj

/-- Dot product of two lists of natural numbers. -/
def dot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dot xs ys

theorem dot_eq_sum :
    ∀ {k : ℕ} (xs ys : List ℕ) (hxs : xs.length = k) (hys : ys.length = k),
      dot xs ys = ∑ t : Fin k, (xs[t.val]'(hxs.symm ▸ t.isLt)) * (ys[t.val]'(hys.symm ▸ t.isLt))
  | 0, [], [], _, _ => rfl
  | _ + 1, x :: xs, y :: ys, hxs, hys => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hxs hys
    rw [dot, Fin.sum_univ_succ]
    congr 1
    exact dot_eq_sum xs ys hxs hys

/-- Identity `n × n` matrix. -/
def idMat (n : ℕ) : FlatMat n n :=
  ⟨(List.range n).map fun i => (List.range n).map fun j => if i == j then 1 else 0⟩

/-- Extract the list of `m` columns of `A : FlatMat m k` (each a list of length `k`). -/
def colList {m k : ℕ} (A : FlatMat m k) : List (List ℕ) :=
  (List.range m).map fun j => A.entries.map fun row => row.getD j 0

/-- Diagrammatic matrix composition matching `MatNatPROP`: `mulMat A B` computes `B * A`. -/
def mulMat {m k n : ℕ} (A : FlatMat m k) (B : FlatMat k n) : FlatMat m n :=
  let colsA := colList A
  ⟨B.entries.map fun rowB => colsA.map fun colA => dot rowB colA⟩

/-- Block-diagonal direct sum tensor matching `matNatTensor`. -/
def tensorMat {m₁ n₁ m₂ n₂ : ℕ} (A : FlatMat m₁ n₁) (B : FlatMat m₂ n₂) :
    FlatMat (m₁ + m₂) (n₁ + n₂) :=
  let zerosRight := List.replicate m₂ 0
  let zerosLeft := List.replicate m₁ 0
  ⟨A.entries.map (· ++ zerosRight) ++ B.entries.map (zerosLeft ++ ·)⟩

/-- Braiding permutation matrix matching `MatNatPROP.braid m n`. -/
def braidMat (m n : ℕ) : FlatMat (m + n) (n + m) :=
  ⟨(List.range (n + m)).map fun i =>
    (List.range (m + n)).map fun j =>
      if i == (if j < m then n + j else j - m) then 1 else 0⟩

/-- Zero-cost arity cast on `FlatMat`. -/
def castMat {m₁ m₂ n₁ n₂ : ℕ} (_hm : m₁ = m₂) (_hn : n₁ = n₂) (A : FlatMat m₁ n₁) :
    FlatMat m₂ n₂ :=
  ⟨A.entries⟩

/-- Multiplication generator matrix `μ : 2 ⟶ 1` (`1 × 2`: `[[1, 1]]`). -/
def mulGenMat : FlatMat 2 1 := ⟨[[1, 1]]⟩

/-- Unit generator matrix `η : 0 ⟶ 1` (`1 × 0`: `[[]]`). -/
def unitGenMat : FlatMat 0 1 := ⟨[[]]⟩

/-- Comultiplication generator matrix `δ : 1 ⟶ 2` (`2 × 1`: `[[1], [1]]`). -/
def comulGenMat : FlatMat 1 2 := ⟨[[1], [1]]⟩

/-- Counit generator matrix `ε : 1 ⟶ 0` (`0 × 1`: `[]`). -/
def counitGenMat : FlatMat 1 0 := ⟨[]⟩

/-! ### Validity and Matrix-Bridge Soundness Lemmas -/

theorem valid_idMat (n : ℕ) : (idMat n).Valid where
  rows_len := by simp [idMat]
  cols_len r hr := by
    simp only [idMat, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp

theorem toMatrix_idMat (n : ℕ) :
    (idMat n).toMatrix = (MatNatPROP.id n : Matrix (Fin n) (Fin n) ℕ) := by
  apply Matrix.ext; intro i j
  change (idMat n).entry i.val j.val = (1 : Matrix (Fin n) (Fin n) ℕ) i j
  rw [entry_eq_getElem (valid_idMat n) i j, Matrix.one_apply]
  simp only [idMat, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · have hv : (i.val == j.val) = false := beq_false_of_ne (fun heq => h (Fin.ext heq))
    simp [h, hv]

theorem valid_mulMat {m k n : ℕ} {A : FlatMat m k} {B : FlatMat k n}
    (_hA : A.Valid) (hB : B.Valid) : (mulMat A B).Valid where
  rows_len := by simp [mulMat, hB.rows_len]
  cols_len r hr := by
    simp only [mulMat, List.mem_map] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp [colList]

theorem toMatrix_mulMat {m k n : ℕ} {A : FlatMat m k} {B : FlatMat k n}
    (hA : A.Valid) (hB : B.Valid) :
    (mulMat A B).toMatrix = MatNatPROP.comp A.toMatrix B.toMatrix := by
  apply Matrix.ext; intro i j
  change (mulMat A B).entry i.val j.val = (B.toMatrix * A.toMatrix) i j
  rw [entry_eq_getElem (valid_mulMat hA hB) i j, Matrix.mul_apply]
  simp only [mulMat, colList, List.getElem_map, List.getElem_range]
  have hrowB_len : (B.entries[i.val]'(hB.rows_len.symm ▸ i.isLt)).length = k :=
    hB.cols_len _ (List.getElem_mem _)
  have hcolA_len : (A.entries.map fun row => row.getD j.val 0).length = k := by
    simp [hA.rows_len]
  rw [dot_eq_sum _ _ hrowB_len hcolA_len]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [List.getElem_map, toMatrix, Matrix.of_apply]
  rw [entry_eq_getElem hB i t, entry_eq_getElem hA t j]
  have hj : j.val < (A.entries[t.val]'(hA.rows_len.symm ▸ t.isLt)).length := by
    rw [hA.cols_len _ (List.getElem_mem _)]; exact j.isLt
  rw [getD_eq_getElem _ _ _ hj]

theorem valid_tensorMat {m₁ n₁ m₂ n₂ : ℕ} {A : FlatMat m₁ n₁} {B : FlatMat m₂ n₂}
    (hA : A.Valid) (hB : B.Valid) : (tensorMat A B).Valid where
  rows_len := by simp [tensorMat, hA.rows_len, hB.rows_len]
  cols_len r hr := by
    simp only [tensorMat, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨row, hrow, rfl⟩ | ⟨row, hrow, rfl⟩
    · simp [hA.cols_len row hrow]
    · simp [hB.cols_len row hrow]

theorem toMatrix_tensorMat {m₁ n₁ m₂ n₂ : ℕ} {A : FlatMat m₁ n₁} {B : FlatMat m₂ n₂}
    (hA : A.Valid) (hB : B.Valid) :
    (tensorMat A B).toMatrix = MatNatPROP.tensor A.toMatrix B.toMatrix := by
  apply Matrix.ext; intro i j
  change ((A.entries.map (· ++ List.replicate m₂ 0) ++
    B.entries.map (List.replicate m₁ 0 ++ ·)).getD i.val []).getD j.val 0 =
      matNatTensor A.toMatrix B.toMatrix i j
  rw [matNatTensor_apply_val]
  have hlenA : (A.entries.map (· ++ List.replicate m₂ 0)).length = n₁ := by
    simp [hA.rows_len]
  have hlenB : (B.entries.map (List.replicate m₁ 0 ++ ·)).length = n₂ := by
    simp [hB.rows_len]
  rw [getD_eq_getElem (A.entries.map (· ++ List.replicate m₂ 0) ++
    B.entries.map (List.replicate m₁ 0 ++ ·)) i.val [] (by simp [hlenA, hlenB])]
  by_cases hi : i.val < n₁
  · simp only [hi, ↓reduceDIte]
    rw [List.getElem_append_left (by omega)]
    simp only [List.getElem_map]
    have hrowLen : (A.entries[i.val]'(by rw [hA.rows_len]; exact hi)).length = m₁ :=
      hA.cols_len _ (List.getElem_mem _)
    rw [getD_eq_getElem _ j.val 0 (by simp [hrowLen])]
    by_cases hj : j.val < m₁
    · simp only [hj, ↓reduceDIte]
      rw [List.getElem_append_left (by omega)]
      exact (entry_eq_getElem hA ⟨i.val, hi⟩ ⟨j.val, hj⟩).symm
    · simp only [hj, ↓reduceDIte]
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
  · simp only [hi, ↓reduceDIte]
    rw [List.getElem_append_right (by omega)]
    simp only [List.getElem_map, hlenA]
    have hrowLen : (B.entries[i.val - n₁]'(by rw [hB.rows_len]; omega)).length = m₂ :=
      hB.cols_len _ (List.getElem_mem _)
    rw [getD_eq_getElem _ j.val 0 (by simp [hrowLen])]
    by_cases hj : j.val < m₁
    · simp only [hj, ↓reduceDIte]
      rw [List.getElem_append_left (by simp [hj]), List.getElem_replicate]
    · simp only [hj, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      exact (entry_eq_getElem hB ⟨i.val - n₁, by omega⟩ ⟨j.val - m₁, by omega⟩).symm

theorem valid_braidMat (m n : ℕ) : (braidMat m n).Valid where
  rows_len := by simp [braidMat]
  cols_len r hr := by
    simp only [braidMat, List.mem_map, List.mem_range] at hr
    obtain ⟨_, _, rfl⟩ := hr
    simp

theorem toMatrix_braidMat (m n : ℕ) :
    (braidMat m n).toMatrix = (MatNatPROP.braid m n : Matrix (Fin (n + m)) (Fin (m + n)) ℕ) := by
  apply Matrix.ext; intro i j
  change (braidMat m n).entry i.val j.val = matNatPermMatrix (finEquivBraid m n) i j
  rw [entry_eq_getElem (valid_braidMat m n) i j, matNatPermMatrix_apply]
  simp only [braidMat, List.getElem_map, List.getElem_range]
  have hbv : (finEquivBraid m n j).val = if j.val < m then n + j.val else j.val - m :=
    finEquivBraid_apply_val m n j
  rw [← hbv]
  by_cases h : finEquivBraid m n j = i
  · subst h; simp
  · have hv : (i.val == (finEquivBraid m n j).val) = false :=
      beq_false_of_ne (fun heq => h (Fin.ext heq).symm)
    simp [h, hv]

theorem valid_castMat {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) {A : FlatMat m₁ n₁}
    (hA : A.Valid) : (castMat hm hn A).Valid := by
  subst hm; subst hn; exact hA

theorem toMatrix_castMat {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (A : FlatMat m₁ n₁) :
    (castMat hm hn A).toMatrix = homCast (Hom := MatNatPROP.Hom) hm hn A.toMatrix := by
  subst hm; subst hn; rfl

private theorem spanFiberCard_eq_one {m k n : ℕ} (g : Fin k → Fin m) (f : Fin k → Fin n)
    (i : Fin n) (j : Fin m) (x₀ : Fin k) (hf : f x₀ = i) (hg : g x₀ = j)
    (huniq : ∀ x : Fin k, f x = i → g x = j → x = x₀) :
    spanFiberCard g f i j = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨x₀, hf, hg⟩, fun ⟨x, hx1, hx2⟩ => Subtype.ext (huniq x hx1 hx2)⟩

theorem valid_mulGenMat : mulGenMat.Valid where
  rows_len := rfl
  cols_len r hr := by simp only [mulGenMat, List.mem_singleton] at hr; subst hr; rfl

theorem toMatrix_mulGenMat :
    mulGenMat.toMatrix = spanToMatNat.map SpanFinSetPROP.merge2 := by
  apply Matrix.ext; intro i j
  have h1 : mulGenMat.toMatrix i j = 1 := by fin_cases i; fin_cases j <;> rfl
  rw [h1]
  symm
  exact spanFiberCard_eq_one (FinSetOpPROP.id 2) FinSetPROP.merge2 i j j
    ((Fin.eq_zero _).trans (Fin.eq_zero i).symm) rfl (fun _ _ hx => hx)

theorem valid_unitGenMat : unitGenMat.Valid where
  rows_len := rfl
  cols_len r hr := by simp only [unitGenMat, List.mem_singleton] at hr; subst hr; rfl

theorem toMatrix_unitGenMat :
    unitGenMat.toMatrix = spanToMatNat.map SpanFinSetPROP.unit0 := by
  apply Matrix.ext; intro _ j; exact j.elim0

theorem valid_comulGenMat : comulGenMat.Valid where
  rows_len := rfl
  cols_len r hr := by
    simp only [comulGenMat, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> rfl

theorem toMatrix_comulGenMat :
    comulGenMat.toMatrix = spanToMatNat.map SpanFinSetPROP.split2 := by
  apply Matrix.ext; intro i j
  have h1 : comulGenMat.toMatrix i j = 1 := by fin_cases i <;> fin_cases j <;> rfl
  rw [h1]
  symm
  exact spanFiberCard_eq_one FinSetOpPROP.split2 (FinSetPROP.id 2) i j i
    rfl ((Fin.eq_zero _).trans (Fin.eq_zero j).symm) (fun _ hx _ => hx)

theorem valid_counitGenMat : counitGenMat.Valid where
  rows_len := rfl
  cols_len r hr := by simp [counitGenMat] at hr

theorem toMatrix_counitGenMat :
    counitGenMat.toMatrix = spanToMatNat.map SpanFinSetPROP.counit0 := by
  apply Matrix.ext; intro i _; exact i.elim0

end FlatMat

/-! ### Reified Commutative Bialgebra AST and Soundness Theorems -/

/-- Reified syntax tree for commutative bialgebra PROP diagrams. -/
inductive BialgExpr : ℕ → ℕ → Type
  | id (n : ℕ) : BialgExpr n n
  | comp {m k n : ℕ} (f : BialgExpr m k) (g : BialgExpr k n) : BialgExpr m n
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : BialgExpr m₁ n₁) (g : BialgExpr m₂ n₂) :
      BialgExpr (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : BialgExpr (m + n) (n + m)
  | cast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : BialgExpr m₁ n₁) :
      BialgExpr m₂ n₂
  | μ : BialgExpr 2 1
  | η : BialgExpr 0 1
  | δ : BialgExpr 1 2
  | ε : BialgExpr 1 0

namespace BialgExpr

/-- Interpretation of a `BialgExpr m n` into an arbitrary `CommBialgInPROP P`. -/
def denote {P : PROP.{u}} (B : CommBialgInPROP P) : {m n : ℕ} → BialgExpr m n → P.Hom m n
  | _, _, .id n => P.id n
  | _, _, .comp f g => P.comp (f.denote B) (g.denote B)
  | _, _, .tensor f g => P.tensor (f.denote B) (g.denote B)
  | _, _, .braid m n => P.braid m n
  | _, _, .cast hm hn f => homCast hm hn (f.denote B)
  | _, _, .μ => B.μ
  | _, _, .η => B.η
  | _, _, .δ => B.δ
  | _, _, .ε => B.ε

/-- Fast pure-`List` matrix evaluator `BialgExpr m n → FlatMat m n`. -/
def evalMat : {m n : ℕ} → BialgExpr m n → FlatMat m n
  | _, _, .id n => FlatMat.idMat n
  | _, _, .comp f g => FlatMat.mulMat f.evalMat g.evalMat
  | _, _, .tensor f g => FlatMat.tensorMat f.evalMat g.evalMat
  | _, _, .braid m n => FlatMat.braidMat m n
  | _, _, .cast hm hn f => FlatMat.castMat hm hn f.evalMat
  | _, _, .μ => FlatMat.mulGenMat
  | _, _, .η => FlatMat.unitGenMat
  | _, _, .δ => FlatMat.comulGenMat
  | _, _, .ε => FlatMat.counitGenMat

/-- Every `BialgExpr.evalMat` is well-formed and denotes the exact same morphism as `e.denote B`
through `matNatToSpan` and `SpanFinSetPROP.elim B`. -/
theorem evalMat_valid_and_denote {P : PROP.{u}} (B : CommBialgInPROP P) :
    ∀ {m n : ℕ} (e : BialgExpr m n),
      e.evalMat.Valid ∧
      e.denote B = (SpanFinSetPROP.elim B).map (matNatToSpan.map e.evalMat.toMatrix)
  | _, _, .id n =>
    ⟨FlatMat.valid_idMat n, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_idMat, matNatToSpan.map_id, (SpanFinSetPROP.elim B).map_id]⟩
  | _, _, .comp f g => by
    obtain ⟨hfv, hfd⟩ := evalMat_valid_and_denote B f
    obtain ⟨hgv, hgd⟩ := evalMat_valid_and_denote B g
    refine ⟨FlatMat.valid_mulMat hfv hgv, ?_⟩
    dsimp only [denote, evalMat]
    rw [FlatMat.toMatrix_mulMat hfv hgv]
    rw [matNatToSpan.map_comp (f := (f.evalMat.toMatrix : MatNatPROP.Hom _ _))
      (g := (g.evalMat.toMatrix : MatNatPROP.Hom _ _)),
      (SpanFinSetPROP.elim B).map_comp, hfd, hgd]
  | _, _, .tensor f g => by
    obtain ⟨hfv, hfd⟩ := evalMat_valid_and_denote B f
    obtain ⟨hgv, hgd⟩ := evalMat_valid_and_denote B g
    refine ⟨FlatMat.valid_tensorMat hfv hgv, ?_⟩
    dsimp only [denote, evalMat]
    rw [FlatMat.toMatrix_tensorMat hfv hgv]
    rw [matNatToSpan.map_tensor (f := (f.evalMat.toMatrix : MatNatPROP.Hom _ _))
      (g := (g.evalMat.toMatrix : MatNatPROP.Hom _ _)),
      (SpanFinSetPROP.elim B).map_tensor, hfd, hgd]
  | _, _, .braid m n =>
    ⟨FlatMat.valid_braidMat m n, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_braidMat, matNatToSpan.map_braid, (SpanFinSetPROP.elim B).map_braid]⟩
  | _, _, .cast hm hn f => by
    subst hm; subst hn
    exact evalMat_valid_and_denote B f
  | _, _, .μ =>
    ⟨FlatMat.valid_mulGenMat, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_mulGenMat]
      change B.μ = (SpanFinSetPROP.elim B).map (matNatToSpanMap (spanToMatNat.map _))
      rw [matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_merge2]⟩
  | _, _, .η =>
    ⟨FlatMat.valid_unitGenMat, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_unitGenMat]
      change B.η = (SpanFinSetPROP.elim B).map (matNatToSpanMap (spanToMatNat.map _))
      rw [matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_unit0]⟩
  | _, _, .δ =>
    ⟨FlatMat.valid_comulGenMat, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_comulGenMat]
      change B.δ = (SpanFinSetPROP.elim B).map (matNatToSpanMap (spanToMatNat.map _))
      rw [matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_split2]⟩
  | _, _, .ε =>
    ⟨FlatMat.valid_counitGenMat, by
      dsimp only [denote, evalMat]
      rw [FlatMat.toMatrix_counitGenMat]
      change B.ε = (SpanFinSetPROP.elim B).map (matNatToSpanMap (spanToMatNat.map _))
      rw [matNatToSpanMap_spanToMatNat, SpanFinSetPROP.elim_map_counit0]⟩

/-- **Reflective Soundness Theorem** (zero `native_decide`): if `(e₁.evalMat == e₂.evalMat) = true`
reduces by kernel `rfl`, then `e₁.denote B = e₂.denote B` in every `CommBialgInPROP P`. -/
theorem sound {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ}
    (e₁ e₂ : BialgExpr m n) (h : (e₁.evalMat == e₂.evalMat) = true) :
    e₁.denote B = e₂.denote B := by
  have hmat : e₁.evalMat = e₂.evalMat := FlatMat.eq_of_beq h
  rw [(evalMat_valid_and_denote B e₁).2, (evalMat_valid_and_denote B e₂).2, hmat]

/-! ### Reification Proof Combinators -/

theorem sound_of_eq {P : PROP.{u}} (B : CommBialgInPROP P) {m n : ℕ} {lhs rhs : P.Hom m n}
    (e₁ e₂ : BialgExpr m n) (h₁ : lhs = e₁.denote B) (h₂ : rhs = e₂.denote B)
    (heq : (e₁.evalMat == e₂.evalMat) = true) :
    lhs = rhs := by
  rw [h₁, h₂]
  exact sound B e₁ e₂ heq

theorem comp_congr {P : PROP.{u}} (B : CommBialgInPROP P)
    {m k n : ℕ} {f : P.Hom m k} {g : P.Hom k n}
    {ef : BialgExpr m k} {eg : BialgExpr k n}
    (hf : f = ef.denote B) (hg : g = eg.denote B) :
    P.comp f g = (BialgExpr.comp ef eg).denote B := by
  rw [hf, hg]; rfl

theorem tensor_congr {P : PROP.{u}} (B : CommBialgInPROP P)
    {m₁ n₁ m₂ n₂ : ℕ} {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : BialgExpr m₁ n₁} {eg : BialgExpr m₂ n₂}
    (hf : f = ef.denote B) (hg : g = eg.denote B) :
    P.tensor f g = (BialgExpr.tensor ef eg).denote B := by
  rw [hf, hg]; rfl

theorem cast_congr {P : PROP.{u}} (B : CommBialgInPROP P)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : BialgExpr m₁ n₁} (hf : f = ef.denote B) :
    homCast hm hn f = (BialgExpr.cast hm hn ef).denote B := by
  rw [hf]; rfl

section ObjBridge

theorem eqToHom_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) {X Y : P.Obj} (h : X = Y) :
    (eqToHom h : P.Hom X.val Y.val) =
      (BialgExpr.cast (congrArg PROP.Obj.val h).symm rfl (BialgExpr.id Y.val)).denote B := by
  subst h; rfl

theorem associator_hom_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X Y Z : P.Obj) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      (BialgExpr.cast (Nat.add_assoc X.val Y.val Z.val).symm rfl
        (BialgExpr.id (X.val + (Y.val + Z.val)))).denote B := by
  rw [PROP.associator_eqToIso]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val))

theorem associator_inv_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X Y Z : P.Obj) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      (BialgExpr.cast (Nat.add_assoc X.val Y.val Z.val) rfl
        (BialgExpr.id (X.val + Y.val + Z.val))).denote B := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm

theorem leftUnitor_hom_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X : P.Obj) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      (BialgExpr.cast (Nat.zero_add X.val).symm rfl (BialgExpr.id X.val)).denote B := by
  rw [PROP.leftUnitor_eqToIso]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.zero_add X.val))

theorem leftUnitor_inv_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X : P.Obj) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      (BialgExpr.cast (Nat.zero_add X.val) rfl (BialgExpr.id (0 + X.val))).denote B := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.zero_add X.val)).symm

theorem rightUnitor_hom_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X : P.Obj) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      (BialgExpr.cast (Nat.add_zero X.val).symm rfl (BialgExpr.id X.val)).denote B := by
  rw [PROP.rightUnitor_eqToIso]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.add_zero X.val))

theorem rightUnitor_inv_eq_denote {P : PROP.{u}} (B : CommBialgInPROP P) (X : P.Obj) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      (BialgExpr.cast (Nat.add_zero X.val) rfl (BialgExpr.id (X.val + 0))).denote B := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact eqToHom_eq_denote B (PROP.obj_ext P (Nat.add_zero X.val)).symm

theorem whiskerLeft_congr {P : PROP.{u}} (B : CommBialgInPROP P) (X : P.Obj) {Y Z : P.Obj}
    {f : Y ⟶ Z} {ef : BialgExpr Y.val Z.val}
    (hf : (f : P.Hom Y.val Z.val) = ef.denote B) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) =
      (BialgExpr.tensor (BialgExpr.id X.val) ef).denote B := by
  change P.tensor (P.id X.val) f = P.tensor (P.id X.val) (ef.denote B)
  rw [hf]

theorem whiskerRight_congr {P : PROP.{u}} (B : CommBialgInPROP P) {X Y : P.Obj}
    {f : X ⟶ Y} (Z : P.Obj) {ef : BialgExpr X.val Y.val}
    (hf : (f : P.Hom X.val Y.val) = ef.denote B) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) =
      (BialgExpr.tensor ef (BialgExpr.id Z.val)).denote B := by
  change P.tensor f (P.id Z.val) = P.tensor (ef.denote B) (P.id Z.val)
  rw [hf]

end ObjBridge

end BialgExpr

end CoherenceTheorems

end

/-! ### `MetaM` Reifier and `bialg_norm` Tactic -/

public meta section

open Lean Meta Elab Tactic
open CategoryTheory CoherenceTheorems

namespace CoherenceTheorems.BialgNorm

/-- Context describing the target PROP `P` and `CommBialgInPROP P` discovered from the goal. -/
structure BialgCtx where
  u : Level
  P : Expr
  B : Expr

/-- Result of reifying a morphism expression into `BialgExpr m n`. -/
structure ReifyResult where
  m : Expr
  n : Expr
  ast : Expr
  pf : Expr

/-- Extract the underlying `ℕ` arity of an expression `x : P.Obj`, simplifying `⟨n⟩`, `𝟙_ _`,
and `X ⊗ Y` into clean `ℕ` arithmetic so `BialgExpr.evalMat` reduces smoothly. -/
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
  match pTy.getAppFn with
  | .const ``PROP [u] => pure u
  | _ =>
    let l ← getLevel pTy
    match l with
    | .succ (.succ u') => pure u'
    | .succ u' => pure u'
    | _ => pure Level.zero

/-- Extract `(u, P, m, n)` from a morphism type `P.Hom m n` or `(X ⟶ Y)` with `X Y : P.Obj`. -/
def extractPROPAndEndpoints (ty : Expr) : MetaM (Level × Expr × Expr × Expr) := do
  let ty ← instantiateMVars ty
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
  throwError "bialg_norm: expected equality of `P.Hom m n` or `P.Obj` morphisms, got type `{ty}`"

/-- Scan an expression to discover a `CommBialgInPROP P` term. -/
partial def findBialgInExpr (u : Level) (P : Expr) (e : Expr) : MetaM (Option BialgCtx) := do
  let e := e.consumeMData
  match e.getAppFnArgs with
  | (``CommBialgInPROP.toCommMonInPROP, #[P', B])
  | (``CommBialgInPROP.toCommComonInPROP, #[P', B]) =>
    if ← isDefEq P P' then
      return some { u, P, B }
  | _ => pure ()
  let eTy ← try inferType e catch _ => pure (mkSort Level.zero)
  let eTy ← whnfR eTy
  match eTy.getAppFnArgs with
  | (``CommBialgInPROP, #[P']) =>
    if ← isDefEq P P' then
      return some { u, P, B := e }
  | _ => pure ()
  match e with
  | .app f a =>
    if let some ctx ← findBialgInExpr u P f then return some ctx
    findBialgInExpr u P a
  | _ => return none

/-- Search local context for a `CommBialgInPROP P` if not directly found inside the goal terms. -/
def findBialgInLocalCtx (u : Level) (P : Expr) : MetaM (Option BialgCtx) := do
  let lctx ← getLCtx
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    let ty ← whnfR ldecl.type
    match ty.getAppFnArgs with
    | (``CommBialgInPROP, #[P']) =>
      if ← isDefEq P P' then
        return some { u, P, B := ldecl.toExpr }
    | _ => pure ()
  return none

/-- Reify a morphism expression `e` (in raw `P.Hom m n` or `P.Obj` categorical syntax) into
`BialgExpr m n` with an equality proof `e = ast.denote ctx.B`. -/
partial def reifyBialg (ctx : BialgCtx) (e : Expr) (depth : Nat := 128) : MetaM ReifyResult := do
  if depth == 0 then
    throwError "bialg_norm: reification depth exceeded on `{e}`"
  let e ← instantiateMVars e
  let e := e.consumeMData
  if let .letE _ _ val body _ := e then
    return ← reifyBialg ctx (body.instantiate1 val) (depth - 1)
  if e.isHeadBetaTarget then
    return ← reifyBialg ctx e.headBeta (depth - 1)
  -- Handle `Iso.hom` / `Iso.inv` projections on braiding, associator, and unitors first.
  match e.getAppFnArgs with
  | (``CategoryTheory.Iso.hom, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``BialgExpr.braid) m n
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
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mR mL mR mR hSymm hRefl
        (mkApp (mkConst ``BialgExpr.id) mR)
      let pf ← mkAppOptM ``BialgExpr.associator_hom_eq_denote
        #[some ctx.P, some ctx.B, some X, some Y, some Z]
      return { m := mL, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``BialgExpr.id) mx)
      let pf ← mkAppOptM ``BialgExpr.leftUnitor_hom_eq_denote #[some ctx.P, some ctx.B, some X]
      return { m := mL, n := mx, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mL ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hSymm ← mkAppM ``Eq.symm #[hZero]
      let hRefl ← mkEqRefl mx
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mx mL mx mx hSymm hRefl
        (mkApp (mkConst ``BialgExpr.id) mx)
      let pf ← mkAppOptM ``BialgExpr.rightUnitor_hom_eq_denote #[some ctx.P, some ctx.B, some X]
      return { m := mL, n := mx, ast, pf }
    | _ => pure ()
  | (``CategoryTheory.Iso.inv, #[_, _, _, _, iso]) =>
    match iso.consumeMData.getAppFnArgs with
    | (``BraidedCategory.braiding, #[_, _, _, _, X, Y]) =>
      let m ← objValExpr X
      let n ← objValExpr Y
      let ast := mkApp2 (mkConst ``BialgExpr.braid) n m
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
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mL mR mL mL hAssoc hRefl
        (mkApp (mkConst ``BialgExpr.id) mL)
      let pf ← mkAppOptM ``BialgExpr.associator_inv_eq_denote
        #[some ctx.P, some ctx.B, some X, some Y, some Z]
      return { m := mR, n := mL, ast, pf }
    | (``MonoidalCategoryStruct.leftUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mkNatLit 0, mx]
      let hZero ← mkAppM ``Nat.zero_add #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``BialgExpr.id) mR)
      let pf ← mkAppOptM ``BialgExpr.leftUnitor_inv_eq_denote #[some ctx.P, some ctx.B, some X]
      return { m := mx, n := mR, ast, pf }
    | (``MonoidalCategoryStruct.rightUnitor, #[_, _, _, X]) =>
      let mx ← objValExpr X
      let mR ← mkAppM ``HAdd.hAdd #[mx, mkNatLit 0]
      let hZero ← mkAppM ``Nat.add_zero #[mx]
      let hRefl ← mkEqRefl mR
      let ast := mkApp7 (mkConst ``BialgExpr.cast) mR mx mR mR hZero hRefl
        (mkApp (mkConst ``BialgExpr.id) mR)
      let pf ← mkAppOptM ``BialgExpr.rightUnitor_inv_eq_denote #[some ctx.P, some ctx.B, some X]
      return { m := mx, n := mR, ast, pf }
    | _ => pure ()
  | _ => pure ()
  -- Handle core PROP, CategoryTheory / MonoidalCategory, and CommBialgInPROP primitives.
  match e.getAppFnArgs with
  | (``PROP.id, #[_, n]) =>
    let ast := mkApp (mkConst ``BialgExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``CategoryStruct.id, #[_, _, X]) =>
    let n ← objValExpr X
    let ast := mkApp (mkConst ``BialgExpr.id) n
    let pf ← mkEqRefl e
    return { m := n, n, ast, pf }
  | (``PROP.comp, #[_, _, _, _, f, g]) =>
    let rf ← reifyBialg ctx f (depth - 1)
    let rg ← reifyBialg ctx g (depth - 1)
    let ast := mkApp5 (mkConst ``BialgExpr.comp) rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``BialgExpr.comp_congr
      #[some ctx.P, some ctx.B, some rf.m, some rf.n, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``CategoryStruct.comp, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyBialg ctx f (depth - 1)
    let rg ← reifyBialg ctx g (depth - 1)
    let ast := mkApp5 (mkConst ``BialgExpr.comp) rf.m rf.n rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``BialgExpr.comp_congr
      #[some ctx.P, some ctx.B, some rf.m, some rf.n, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m := rf.m, n := rg.n, ast, pf }
  | (``PROP.tensor, #[_, _, _, _, _, f, g]) =>
    let rf ← reifyBialg ctx f (depth - 1)
    let rg ← reifyBialg ctx g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp6 (mkConst ``BialgExpr.tensor) rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``BialgExpr.tensor_congr
      #[some ctx.P, some ctx.B, some rf.m, some rf.n, some rg.m, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.tensorHom, #[_, _, _, _, _, _, _, f, g]) =>
    let rf ← reifyBialg ctx f (depth - 1)
    let rg ← reifyBialg ctx g (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, rg.m]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, rg.n]
    let ast := mkApp6 (mkConst ``BialgExpr.tensor) rf.m rf.n rg.m rg.n rf.ast rg.ast
    let pf ← mkAppOptM ``BialgExpr.tensor_congr
      #[some ctx.P, some ctx.B, some rf.m, some rf.n, some rg.m, some rg.n,
        some f, some g, some rf.ast, some rg.ast, some rf.pf, some rg.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerLeft, #[_, _, _, X, Y, Z, f]) =>
    let mx ← objValExpr X
    let rf ← reifyBialg ctx f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[mx, rf.m]
    let n ← mkAppM ``HAdd.hAdd #[mx, rf.n]
    let ast := mkApp6 (mkConst ``BialgExpr.tensor) mx mx rf.m rf.n
      (mkApp (mkConst ``BialgExpr.id) mx) rf.ast
    let pf ← mkAppOptM ``BialgExpr.whiskerLeft_congr
      #[some ctx.P, some ctx.B, some X, some Y, some Z, some f, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``MonoidalCategoryStruct.whiskerRight, #[_, _, _, X, Y, f, Z]) =>
    let mz ← objValExpr Z
    let rf ← reifyBialg ctx f (depth - 1)
    let m ← mkAppM ``HAdd.hAdd #[rf.m, mz]
    let n ← mkAppM ``HAdd.hAdd #[rf.n, mz]
    let ast := mkApp6 (mkConst ``BialgExpr.tensor) rf.m rf.n mz mz
      rf.ast (mkApp (mkConst ``BialgExpr.id) mz)
    let pf ← mkAppOptM ``BialgExpr.whiskerRight_congr
      #[some ctx.P, some ctx.B, some X, some Y, some f, some Z, some rf.ast, some rf.pf]
    return { m, n, ast, pf }
  | (``PROP.braid, #[_, m, n]) =>
    let ast := mkApp2 (mkConst ``BialgExpr.braid) m n
    let pf ← mkEqRefl e
    let mn ← mkAppM ``HAdd.hAdd #[m, n]
    let nm ← mkAppM ``HAdd.hAdd #[n, m]
    return { m := mn, n := nm, ast, pf }
  | (``homCast, #[_, _, m₂, _, n₂, hm, hn, f]) =>
    let rf ← reifyBialg ctx f (depth - 1)
    let ast := mkApp7 (mkConst ``BialgExpr.cast) rf.m m₂ rf.n n₂ hm hn rf.ast
    let pf ← mkAppOptM ``BialgExpr.cast_congr
      #[some ctx.P, some ctx.B, some rf.m, some m₂, some rf.n, some n₂,
        some hm, some hn, some f, some rf.ast, some rf.pf]
    return { m := m₂, n := n₂, ast, pf }
  | (``CategoryTheory.eqToHom, #[_, _, X, Y, h]) =>
    let mx ← objValExpr X
    let my ← objValExpr Y
    let hVal ← mkAppM ``congrArg #[mkApp (mkConst ``PROP.Obj.val [ctx.u]) ctx.P, h]
    let hSymm ← mkAppM ``Eq.symm #[hVal]
    let hRefl ← mkEqRefl my
    let ast := mkApp7 (mkConst ``BialgExpr.cast) my mx my my hSymm hRefl
      (mkApp (mkConst ``BialgExpr.id) my)
    let pf ← mkAppOptM ``BialgExpr.eqToHom_eq_denote
      #[some ctx.P, some ctx.B, some X, some Y, some h]
    return { m := mx, n := my, ast, pf }
  | (``CommMonInPROP.μ, #[_, M]) =>
    let expectedM := mkApp2 (mkConst ``CommBialgInPROP.toCommMonInPROP [ctx.u]) ctx.P ctx.B
    if ← isDefEq M expectedM then
      let ast := mkConst ``BialgExpr.μ
      let pf ← mkEqRefl e
      return { m := mkNatLit 2, n := mkNatLit 1, ast, pf }
    throwError "bialg_norm: `CommMonInPROP.μ` does not belong to `{ctx.B}`"
  | (``CommMonInPROP.η, #[_, M]) =>
    let expectedM := mkApp2 (mkConst ``CommBialgInPROP.toCommMonInPROP [ctx.u]) ctx.P ctx.B
    if ← isDefEq M expectedM then
      let ast := mkConst ``BialgExpr.η
      let pf ← mkEqRefl e
      return { m := mkNatLit 0, n := mkNatLit 1, ast, pf }
    throwError "bialg_norm: `CommMonInPROP.η` does not belong to `{ctx.B}`"
  | (``CommComonInPROP.δ, #[_, C]) =>
    let expectedC := mkApp2 (mkConst ``CommBialgInPROP.toCommComonInPROP [ctx.u]) ctx.P ctx.B
    if ← isDefEq C expectedC then
      let ast := mkConst ``BialgExpr.δ
      let pf ← mkEqRefl e
      return { m := mkNatLit 1, n := mkNatLit 2, ast, pf }
    throwError "bialg_norm: `CommComonInPROP.δ` does not belong to `{ctx.B}`"
  | (``CommComonInPROP.ε, #[_, C]) =>
    let expectedC := mkApp2 (mkConst ``CommBialgInPROP.toCommComonInPROP [ctx.u]) ctx.P ctx.B
    if ← isDefEq C expectedC then
      let ast := mkConst ``BialgExpr.ε
      let pf ← mkEqRefl e
      return { m := mkNatLit 1, n := mkNatLit 0, ast, pf }
    throwError "bialg_norm: `CommComonInPROP.ε` does not belong to `{ctx.B}`"
  | _ =>
    if let some e' ← unfoldDefinition? e then
      reifyBialg ctx e' (depth - 1)
    else
      throwError "bialg_norm: cannot reify `{e}` as a commutative bialgebra PROP morphism"

/-- Core `TacticM` implementation of `bialg_norm`. -/
def bialgNormTac : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let some (ty, lhs, rhs) := target.eq?
      | throwError "bialg_norm: goal must be an equality of PROP morphisms, got `{target}`"
    let (u, P, m, n) ← extractPROPAndEndpoints ty
    let ctx? ← match ← findBialgInExpr u P lhs with
      | some ctx => pure (some ctx)
      | none =>
        match ← findBialgInExpr u P rhs with
        | some ctx => pure (some ctx)
        | none => findBialgInLocalCtx u P
    let some ctx := ctx?
      | throwError "bialg_norm: could not find a `CommBialgInPROP` for `{P}`"
    let r₁ ← reifyBialg ctx lhs
    let r₂ ← reifyBialg ctx rhs
    let e₁ := r₁.ast
    let e₂ := r₂.ast
    let eval₁ ← mkAppOptM ``BialgExpr.evalMat #[some m, some n, some e₁]
    let eval₂ ← mkAppOptM ``BialgExpr.evalMat #[some m, some n, some e₂]
    let checkExpr ← mkAppM ``BEq.beq #[eval₁, eval₂]
    let trueExpr := mkConst ``Bool.true
    if !(← isDefEq checkExpr trueExpr) then
      throwError "bialg_norm: bialgebra diagrams denote distinct `ℕ`-matrices \
        (`{← reduce eval₁}` vs `{← reduce eval₂}`)"
    let reflTrue ← mkEqRefl trueExpr
    let proof ← mkAppOptM ``BialgExpr.sound_of_eq
      #[some ctx.P, some ctx.B, some m, some n, some lhs, some rhs,
        some e₁, some e₂, some r₁.pf, some r₂.pf, some reflTrue]
    goal.assign proof

/-- Reflective decision procedure for commutative bialgebra equalities in any `PROP`.

Closes goals built from raw PROP operations (`P.id`, `P.comp`, `P.tensor`, `P.braid`, `homCast`),
Mathlib `P.Obj` categorical operations (`𝟙`, `≫`, `⊗ₘ`, `◁`, `▷`, `(β_ _ _).hom`/`.inv`,
`(α_ _ _ _).hom`/`.inv`, `(λ_ _).hom`/`.inv`, `(ρ_ _).hom`/`.inv`, `eqToHom`), and commutative
bialgebra generators (`B.μ`, `B.η`, `B.δ`, `B.ε`). Normalizes both sides to `ℕ`-matrices via
`FlatMat` and verifies equality purely in the kernel via `rfl` (never `native_decide`). -/
elab "bialg_norm" : tactic => bialgNormTac

end CoherenceTheorems.BialgNorm

end

/-! ### Self-Contained Verification Examples -/

section Examples

universe u

open CategoryTheory MonoidalCategory BraidedCategory CoherenceTheorems

/-- Example 1: Bialgebra interchange axiom in raw `PROP` proved automatically by `bialg_norm`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.μ B.δ =
      P.comp (P.tensor B.δ B.δ : P.Hom 2 4)
        (P.comp
          (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3) : P.Hom 4 4)
          (P.tensor B.μ B.μ : P.Hom 4 2)) := by
  bialg_norm

/-- Example 2a: 3-input, 3-output copy-add associativity in raw `PROP`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp
      (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ)
      (P.comp B.δ (P.tensor B.δ (P.id 1) : P.Hom 2 3)) =
    P.comp
      (P.comp (P.tensor (P.id 1) B.μ : P.Hom 3 2) B.μ)
      (P.comp B.δ (P.tensor (P.id 1) B.δ : P.Hom 2 3)) := by
  bialg_norm

/-- Example 2b: True 3-input copy-add distribution (`3 ⟶ 2`) in raw `PROP`:
summing 3 inputs and copying into 2 outputs equals copying each input, interleaving wires, and
summing each 3-wire group. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) B.δ =
      P.comp
        (P.tensor B.δ (P.tensor B.δ B.δ : P.Hom 2 4) : P.Hom 3 6)
        (P.comp
          (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 3) : P.Hom 5 5) : P.Hom 6 6)
          (P.comp
            (P.tensor (P.id 2) (P.tensor (P.braid 2 1) (P.id 1) : P.Hom 4 4) : P.Hom 6 6)
            (P.tensor
              (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ)
              (P.comp (P.tensor B.μ (P.id 1) : P.Hom 3 2) B.μ) : P.Hom 6 2))) := by
  bialg_norm

/-- Example 3a: Unit absorption `(η ⊗ id 1) ≫ μ = id 1`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp (P.tensor B.η (P.id 1) : P.Hom 1 2) B.μ = P.id 1 := by
  bialg_norm

/-- Example 3b: Unit-comultiplication law `η ≫ δ = η ⊗ η`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.η B.δ = P.tensor B.η B.η := by
  bialg_norm

/-- Example 3c: Unit-counit annihilation `η ≫ ε = id 0`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    P.comp B.η B.ε = P.id 0 := by
  bialg_norm

/-- Example 4a: `P.Obj` categorical notation using `≫`, `⊗ₘ`, `◁`, `▷`, `(β_ _ _).hom`, and
`(α_ _ _ _).hom`/`.inv`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    (B.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ≫ (B.δ : (⟨1⟩ : P.Obj) ⟶ (⟨1⟩ ⊗ ⟨1⟩)) =
      ((B.δ : (⟨1⟩ : P.Obj) ⟶ (⟨1⟩ ⊗ ⟨1⟩)) ⊗ₘ (B.δ : (⟨1⟩ : P.Obj) ⟶ (⟨1⟩ ⊗ ⟨1⟩))) ≫
        (α_ (⟨1⟩ : P.Obj) ⟨1⟩ (⟨1⟩ ⊗ ⟨1⟩)).hom ≫
        ((⟨1⟩ : P.Obj) ◁ (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv) ≫
        ((⟨1⟩ : P.Obj) ◁ ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ▷ (⟨1⟩ : P.Obj))) ≫
        ((⟨1⟩ : P.Obj) ◁ (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom) ≫
        (α_ (⟨1⟩ : P.Obj) ⟨1⟩ (⟨1⟩ ⊗ ⟨1⟩)).inv ≫
        ((B.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ⊗ₘ (B.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩)) := by
  bialg_norm

/-- Example 4b: `P.Obj` unit absorption using `𝟙`, `(λ_ _).inv`, `(ρ_ _).inv`, `⊗ₘ`, and
`eqToHom`. -/
example {P : PROP.{u}} (B : CommBialgInPROP P) :
    (λ_ (⟨1⟩ : P.Obj)).inv ≫
      ((B.η : (𝟙_ P.Obj) ⟶ ⟨1⟩) ⊗ₘ 𝟙 (⟨1⟩ : P.Obj)) ≫
      (B.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) ≫
      eqToHom (rfl : (⟨1⟩ : P.Obj) = ⟨1⟩) =
    (ρ_ (⟨1⟩ : P.Obj)).inv ≫
      (𝟙 (⟨1⟩ : P.Obj) ⊗ₘ (B.η : (𝟙_ P.Obj) ⟶ ⟨1⟩)) ≫
      (B.μ : (⟨1⟩ ⊗ ⟨1⟩ : P.Obj) ⟶ ⟨1⟩) := by
  bialg_norm

end Examples
