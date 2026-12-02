/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.PermPROP

/-!
# The Finite-Set PROP (`FinSetPROP`), Its Opposite (`FinSetOpPROP`), and Coherence

This file defines:
* `PROP.op`: the opposite PROP of any bundled `PROP`.
* `FinSetPROP : PROP.{0}`: morphisms `m ⟶ n` are functions `Fin m → Fin n`, composed in
  diagrammatic order (`g ∘ f`), with disjoint-union tensor product and block-swap braiding.
* `FinSetOpPROP : PROP.{0}`: the opposite PROP `FinSetPROP.op` (`Hom m n := Fin n → Fin m`).
* `CommMonInPROP P` and `CommComonInPROP P`: commutative monoid and commutative comonoid
  objects in an arbitrary PROP `P`.
* **Initiality of `FinSetPROP` (`FinSetPROP.elim` / `FinSetPROP.elim_unique`)**: for any
  commutative monoid `M` in `P`, there is a unique `PROPFunctor FinSetPROP P` sending the
  canonical merge `Fin 2 → Fin 1` to `M.μ` and unit `Fin 0 → Fin 1` to `M.η`.
* **Initiality of `FinSetOpPROP` (`FinSetOpPROP.elim` / `FinSetOpPROP.elim_unique`)**: dual
  universal property for commutative comonoids, derived directly via `PROP.op`.
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory MonoidalCategory BraidedCategory

namespace CoherenceTheorems

/-! ### Opposite PROP -/

namespace PROP

private theorem homCast_op {P : PROP.{u}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom n₁ m₁) :
    homCast (Hom := fun a b => P.Hom b a) hm hn f = homCast (Hom := P.Hom) hn hm f := by
  subst hm; subst hn; rfl

/-- The opposite of a bundled PROP: reverses composition and braiding while preserving tensor. -/
def op (P : PROP.{u}) : PROP.{u} where
  Hom m n := P.Hom n m
  id n := P.id n
  comp f g := P.comp g f
  tensor f g := P.tensor f g
  braid m n := P.braid n m
  id_comp f := P.comp_id f
  comp_id f := P.id_comp f
  assoc f g h := (P.assoc h g f).symm
  tensor_id m n := P.tensor_id m n
  tensor_comp f₁ g₁ f₂ g₂ := P.tensor_comp g₁ f₁ g₂ f₂
  tensor_assoc f₁ f₂ f₃ := by
    rw [homCast_op]; exact P.tensor_assoc f₁ f₂ f₃
  tensor_zero_left f := by
    rw [homCast_op]; exact P.tensor_zero_left f
  tensor_zero_right f := by
    rw [homCast_op]; exact P.tensor_zero_right f
  braid_natural f g := (P.braid_natural g f).symm
  braid_symm m n := P.braid_symm m n
  braid_hexagon m n k := by
    rw [homCast_op, homCast_op]
    -- Invert both sides of `P.braid_hexagon m n k` using `P.braid_symm`.
    let L : P.Hom (m + n + k) (n + (k + m)) :=
      homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (P.braid m (n + k))
    let Li : P.Hom (n + (k + m)) (m + n + k) :=
      homCast (Nat.add_assoc n k m) (Nat.add_assoc m n k).symm (P.braid (n + k) m)
    let R : P.Hom (m + n + k) (n + (k + m)) :=
      P.comp (P.tensor (P.braid m n) (P.id k))
        (homCast (Nat.add_assoc n m k).symm rfl (P.tensor (P.id n) (P.braid m k)))
    let Ri : P.Hom (n + (k + m)) (m + n + k) :=
      P.comp (homCast rfl (Nat.add_assoc n m k).symm (P.tensor (P.id n) (P.braid k m)))
        (P.tensor (P.braid n m) (P.id k))
    have hLR : L = R := P.braid_hexagon m n k
    have hLiL : P.comp Li L = P.id (n + (k + m)) := by
      dsimp only [Li, L]
      rw [PermPROP.homCast_comp, P.braid_symm, PermPROP.homCast_id]
    have hRRi : P.comp R Ri = P.id (m + n + k) := by
      dsimp only [R, Ri]
      rw [P.assoc]
      have hmid : P.comp
          (homCast (Nat.add_assoc n m k).symm rfl (P.tensor (P.id n) (P.braid m k)))
          (P.comp (homCast rfl (Nat.add_assoc n m k).symm (P.tensor (P.id n) (P.braid k m)))
            (P.tensor (P.braid n m) (P.id k))) =
          P.tensor (P.braid n m) (P.id k) := by
        rw [← P.assoc, PermPROP.homCast_comp, P.tensor_comp, P.id_comp, P.braid_symm,
          P.tensor_id, PermPROP.homCast_id, P.id_comp]
      rw [hmid, P.tensor_comp, P.braid_symm, P.id_comp, P.tensor_id]
    change Li = Ri
    calc
      Li = P.comp Li (P.id (m + n + k)) := (P.comp_id Li).symm
      _ = P.comp Li (P.comp R Ri) := by rw [hRRi]
      _ = P.comp (P.comp Li L) Ri := by rw [← hLR, ← P.assoc]
      _ = Ri := by rw [hLiL, P.id_comp]

end PROP

namespace PROPFunctor

/-- Opposite of a PROP functor. -/
def op {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : PROPFunctor P.op Q.op where
  map f := F.map f
  map_id n := F.map_id n
  map_comp f g := F.map_comp g f
  map_tensor f g := F.map_tensor f g
  map_braid m n := F.map_braid n m

end PROPFunctor

/-! ### Parallel Tensor of Functions on `Fin` -/

/-- Parallel composition (disjoint union) of functions `Fin m₁ → Fin n₁` and `Fin m₂ → Fin n₂`. -/
def finFunTensor {m₁ n₁ m₂ n₂ : ℕ} (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) :
    Fin (m₁ + m₂) → Fin (n₁ + n₂) :=
  fun x => finSumFinEquiv (Sum.map f₁ f₂ (finSumFinEquiv.symm x))

theorem finFunTensor_apply_castAdd {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (i : Fin m₁) :
    finFunTensor f₁ f₂ (Fin.castAdd m₂ i) = Fin.castAdd n₂ (f₁ i) := by
  simp [finFunTensor]

theorem finFunTensor_apply_natAdd {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (j : Fin m₂) :
    finFunTensor f₁ f₂ (Fin.natAdd m₁ j) = Fin.natAdd n₁ (f₂ j) := by
  simp [finFunTensor]

theorem finFunTensor_apply_val {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (x : Fin (m₁ + m₂)) :
    (finFunTensor f₁ f₂ x).val =
      if h : x.val < m₁ then (f₁ ⟨x.val, h⟩).val
      else n₁ + (f₂ ⟨x.val - m₁, by omega⟩).val := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · simp [finFunTensor_apply_castAdd, i.isLt]
  · simp [finFunTensor_apply_natAdd]

/-- `homCast` on `Fin m → Fin n` acts by `Fin.cast` on input and output. -/
theorem homCast_finFun {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : Fin m₁ → Fin n₁) (x : Fin m₂) :
    homCast (Hom := fun m n => Fin m → Fin n) hm hn f x =
      Fin.cast hn (f (Fin.cast hm.symm x)) := by
  subst hm; subst hn; rfl

/-! ### `FinSetPROP` and `FinSetOpPROP` -/

/-- The finite-set PROP: morphisms `m ⟶ n` are functions `Fin m → Fin n`. -/
def FinSetPROP : PROP.{0} where
  Hom m n := Fin m → Fin n
  id _ := fun x => x
  comp f g := fun x => g (f x)
  tensor f₁ f₂ := finFunTensor f₁ f₂
  braid m n := fun x => finEquivBraid m n x
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  tensor_id m n := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finFunTensor_apply_castAdd]
    · simp [finFunTensor_apply_natAdd]
  tensor_comp f₁ g₁ f₂ g₂ := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finFunTensor_apply_castAdd]
    · simp [finFunTensor_apply_natAdd]
  tensor_assoc f₁ f₂ f₃ := by
    funext x
    apply Fin.ext
    rw [homCast_finFun]
    simp only [Fin.val_cast, finFunTensor_apply_val]
    split_ifs <;> first
      | rfl
      | omega
      | (rw [Nat.add_assoc]; congr 4; apply Fin.ext; dsimp only; omega)
  tensor_zero_left f := by
    funext x
    apply Fin.ext
    rw [homCast_finFun]
    simp only [Fin.val_cast, finFunTensor_apply_val, Nat.not_lt_zero, ↓reduceDIte,
      Nat.sub_zero, Nat.zero_add]
  tensor_zero_right f := by
    funext x
    apply Fin.ext
    rw [homCast_finFun]
    simp only [Fin.val_cast, finFunTensor_apply_val, x.isLt, ↓reduceDIte]
  braid_natural f g := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finFunTensor_apply_castAdd, finEquivBraid_apply_castAdd,
        finFunTensor_apply_natAdd]
    · simp [finFunTensor_apply_natAdd, finEquivBraid_apply_natAdd,
        finFunTensor_apply_castAdd]
  braid_symm m n := by
    funext x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
    · simp [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]
  braid_hexagon m n k := by
    funext x
    apply Fin.ext
    rw [homCast_finFun]
    simp only [homCast_finFun, Fin.val_cast, finEquivBraid_apply_val, finFunTensor_apply_val]
    split_ifs <;> omega

/-- The opposite finite-set PROP: morphisms `m ⟶ n` are functions `Fin n → Fin m`. -/
def FinSetOpPROP : PROP.{0} := FinSetPROP.op

/-- Canonical inclusion `PermPROP ⟶ FinSetPROP` forgetting invertibility. -/
theorem permPROP_elim_finSetPROP_map {m n : ℕ} (e : Fin m ≃ Fin n) :
    PermPROP.elimMap FinSetPROP e = (e : Fin m → Fin n) := by
  let F : PROPFunctor PermPROP FinSetPROP :=
    { map := fun {a b} (e' : Fin a ≃ Fin b) => (e' : Fin a → Fin b)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_tensor := fun {m₁ n₁ m₂ n₂} (f : Fin m₁ ≃ Fin n₁) (g : Fin m₂ ≃ Fin n₂) => by
        change (finEquivTensor f g : Fin (m₁ + m₂) → Fin (n₁ + n₂)) =
          finFunTensor (f : Fin m₁ → Fin n₁) (g : Fin m₂ → Fin n₂)
        funext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · simp [finEquivTensor_apply_castAdd, finFunTensor_apply_castAdd]
        · simp [finEquivTensor_apply_natAdd, finFunTensor_apply_natAdd]
      map_braid := fun _ _ => rfl }
  have hF : F = PermPROP.elim FinSetPROP := PermPROP.elim_unique FinSetPROP F
  exact (congrArg (fun G : PROPFunctor PermPROP FinSetPROP => G.map e) hF).symm

/-- Canonical inclusion `PermPROP ⟶ FinSetOpPROP` taking `e ↦ e.symm`. -/
theorem permPROP_elim_finSetOpPROP_map {m n : ℕ} (e : Fin m ≃ Fin n) :
    PermPROP.elimMap FinSetOpPROP e = (e.symm : Fin n → Fin m) := by
  let F : PROPFunctor PermPROP FinSetOpPROP :=
    { map := fun {a b} (e' : Fin a ≃ Fin b) => (e'.symm : Fin b → Fin a)
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl
      map_tensor := fun {m₁ n₁ m₂ n₂} (f : Fin m₁ ≃ Fin n₁) (g : Fin m₂ ≃ Fin n₂) => by
        change ((finEquivTensor f g).symm : Fin (n₁ + n₂) → Fin (m₁ + m₂)) =
          finFunTensor (f.symm : Fin n₁ → Fin m₁) (g.symm : Fin n₂ → Fin m₂)
        funext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · rw [finFunTensor_apply_castAdd]
          apply (finEquivTensor f g).injective
          rw [Equiv.apply_symm_apply, finEquivTensor_apply_castAdd, Equiv.apply_symm_apply]
        · rw [finFunTensor_apply_natAdd]
          apply (finEquivTensor f g).injective
          rw [Equiv.apply_symm_apply, finEquivTensor_apply_natAdd, Equiv.apply_symm_apply]
      map_braid := fun m n => by
        change ((finEquivBraid m n).symm : Fin (n + m) → Fin (m + n)) =
          (finEquivBraid n m : Fin (n + m) → Fin (m + n))
        funext x
        refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · rw [finEquivBraid_apply_castAdd]
          apply (finEquivBraid m n).injective
          simp [finEquivBraid_apply_natAdd]
        · rw [finEquivBraid_apply_natAdd]
          apply (finEquivBraid m n).injective
          simp [finEquivBraid_apply_castAdd] }
  have hF : F = PermPROP.elim FinSetOpPROP := PermPROP.elim_unique FinSetOpPROP F
  exact (congrArg (fun G : PROPFunctor PermPROP FinSetOpPROP => G.map e) hF).symm

/-! ### Commutative Monoids and Comonoids in an Arbitrary PROP -/

/-- A commutative monoid object in an arbitrary PROP `P`. -/
structure CommMonInPROP (P : PROP.{u}) where
  /-- Binary multiplication `2 ⟶ 1`. -/
  μ : P.Hom 2 1
  /-- Unit `0 ⟶ 1`. -/
  η : P.Hom 0 1
  /-- Associativity `(μ ⊗ id 1) ≫ μ = (id 1 ⊗ μ) ≫ μ`. -/
  mul_assoc : P.comp (P.tensor μ (P.id 1)) μ = P.comp (P.tensor (P.id 1) μ) μ
  /-- Left unit `(η ⊗ id 1) ≫ μ = id 1`. -/
  unit_left : P.comp (P.tensor η (P.id 1)) μ = P.id 1
  /-- Right unit `(id 1 ⊗ η) ≫ μ = id 1`. -/
  unit_right : P.comp (P.tensor (P.id 1) η) μ = P.id 1
  /-- Commutativity `braid 1 1 ≫ μ = μ`. -/
  mul_comm : P.comp (P.braid 1 1) μ = μ

/-- A commutative comonoid object in an arbitrary PROP `P`. -/
structure CommComonInPROP (P : PROP.{u}) where
  /-- Binary comultiplication `1 ⟶ 2`. -/
  δ : P.Hom 1 2
  /-- Counit `1 ⟶ 0`. -/
  ε : P.Hom 1 0
  /-- Coassociativity `δ ≫ (δ ⊗ id 1) = δ ≫ (id 1 ⊗ δ)`. -/
  comul_assoc : P.comp δ (P.tensor δ (P.id 1)) = P.comp δ (P.tensor (P.id 1) δ)
  /-- Left counit `δ ≫ (ε ⊗ id 1) = id 1`. -/
  counit_left : P.comp δ (P.tensor ε (P.id 1)) = P.id 1
  /-- Right counit `δ ≫ (id 1 ⊗ ε) = id 1`. -/
  counit_right : P.comp δ (P.tensor (P.id 1) ε) = P.id 1
  /-- Cocommutativity `δ ≫ braid 1 1 = δ`. -/
  comul_comm : P.comp δ (P.braid 1 1) = δ

namespace CommComonInPROP

/-- View a commutative comonoid in `P` as a commutative monoid in `P.op`. -/
def toOp {P : PROP.{u}} (C : CommComonInPROP P) : CommMonInPROP P.op where
  μ := C.δ
  η := C.ε
  mul_assoc := C.comul_assoc
  unit_left := C.counit_left
  unit_right := C.counit_right
  mul_comm := C.comul_comm

end CommComonInPROP

namespace FinSetPROP

/-- The canonical binary merge `Fin 2 → Fin 1` in `FinSetPROP`. -/
def merge2 : FinSetPROP.Hom 2 1 := fun _ => 0

/-- The canonical unit `Fin 0 → Fin 1` in `FinSetPROP`. -/
def unit0 : FinSetPROP.Hom 0 1 := Fin.elim0

/-- The canonical commutative monoid in `FinSetPROP`. -/
def commMon : CommMonInPROP FinSetPROP where
  μ := merge2
  η := unit0
  mul_assoc := by funext x; exact Fin.eq_zero _
  unit_left := by
    funext x
    have hx : x = 0 := Fin.eq_zero x
    subst hx
    rfl
  unit_right := by
    funext x
    have hx : x = 0 := Fin.eq_zero x
    subst hx
    rfl
  mul_comm := by funext x; exact Fin.eq_zero _

end FinSetPROP

namespace FinSetOpPROP

/-- The canonical binary split `1 ⟶ 2` in `FinSetOpPROP` (`Fin 2 → Fin 1`). -/
def split2 : FinSetOpPROP.Hom 1 2 := fun _ => 0

/-- The canonical counit `1 ⟶ 0` in `FinSetOpPROP` (`Fin 0 → Fin 1`). -/
def counit0 : FinSetOpPROP.Hom 1 0 := Fin.elim0

/-- The canonical commutative comonoid in `FinSetOpPROP`. -/
def commComon : CommComonInPROP FinSetOpPROP where
  δ := split2
  ε := counit0
  comul_assoc := FinSetPROP.commMon.mul_assoc
  counit_left := FinSetPROP.commMon.unit_left
  counit_right := FinSetPROP.commMon.unit_right
  comul_comm := FinSetPROP.commMon.mul_comm

end FinSetOpPROP

/-! ### `n`-ary Merges and Block-Tensor Machinery -/

namespace FinSetPROP

private theorem elimMap_refl (P : PROP.{u}) (n : ℕ) :
    PermPROP.elimMap P (Equiv.refl (Fin n)) = P.id n :=
  (PermPROP.elim P).map_id n

private theorem elimMap_trans (P : PROP.{u}) {m n k : ℕ}
    (e₁ : Fin m ≃ Fin n) (e₂ : Fin n ≃ Fin k) :
    PermPROP.elimMap P (e₁.trans e₂) = P.comp (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) :=
  (PermPROP.elim P).map_comp e₁ e₂

private theorem elimMap_tensor (P : PROP.{u}) {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    PermPROP.elimMap P (finEquivTensor e₁ e₂) =
      P.tensor (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) :=
  (PermPROP.elim P).map_tensor e₁ e₂

private theorem elimMap_braid (P : PROP.{u}) (m n : ℕ) :
    PermPROP.elimMap P (finEquivBraid m n) = P.braid m n :=
  (PermPROP.elim P).map_braid m n

private theorem elimMap_cast (P : PROP.{u}) {a b : ℕ} (h : a = b) :
    PermPROP.elimMap P (Equiv.cast (congrArg Fin h)) = homCast rfl h (P.id a) := by
  subst h; exact elimMap_refl P a

private theorem equiv_cast_fin_apply {a b : ℕ} (h : a = b) (x : Fin a) :
    Equiv.cast (congrArg Fin h) x = Fin.cast h x := by
  subst h; rfl

/-- Iterated `k`-ary merge `k ⟶ 1` built from a commutative monoid `M` in `P`. -/
def mergeN {P : PROP.{u}} (M : CommMonInPROP P) : (k : ℕ) → P.Hom k 1
  | 0 => M.η
  | k + 1 => P.comp (P.tensor (mergeN M k) (P.id 1)) M.μ

@[simp]
theorem mergeN_zero {P : PROP.{u}} (M : CommMonInPROP P) :
    mergeN M 0 = M.η := rfl

@[simp]
theorem mergeN_one {P : PROP.{u}} (M : CommMonInPROP P) :
    mergeN M 1 = P.id 1 :=
  M.unit_left

@[simp]
theorem mergeN_two {P : PROP.{u}} (M : CommMonInPROP P) :
    mergeN M 2 = M.μ := by
  change P.comp (P.tensor (mergeN M 1) (P.id 1)) M.μ = M.μ
  rw [mergeN_one, P.tensor_id, P.id_comp]

private theorem homCast_mergeN {P : PROP.{u}} (M : CommMonInPROP P) {a b : ℕ} (h : a = b) :
    homCast h rfl (mergeN M a) = mergeN M b := by
  subst h; rfl

/-- Splitting a `(a + b)`-ary merge into an `a`-ary merge, a `b`-ary merge, and `M.μ`. -/
theorem mergeN_add {P : PROP.{u}} (M : CommMonInPROP P) (a b : ℕ) :
    P.comp (P.tensor (mergeN M a) (mergeN M b)) M.μ = mergeN M (a + b) := by
  induction b with
  | zero =>
    have hz : P.tensor (mergeN M a) (P.id 0) =
        homCast (Nat.add_zero a).symm (Nat.add_zero 1).symm (mergeN M a) := by
      rw [← homCast_eq_iff]; exact P.tensor_zero_right (mergeN M a)
    have hsplit : P.tensor (mergeN M a) M.η =
        P.comp (P.tensor (mergeN M a) (P.id 0)) (P.tensor (P.id 1) M.η) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [mergeN_zero, hsplit, P.assoc, M.unit_right, P.comp_id, hz]
    rfl
  | succ b ih =>
    change P.comp (P.tensor (mergeN M a) (P.comp (P.tensor (mergeN M b) (P.id 1)) M.μ)) M.μ =
      P.comp (P.tensor (mergeN M (a + b)) (P.id 1)) M.μ
    have h1 : P.tensor (mergeN M a) (P.comp (P.tensor (mergeN M b) (P.id 1)) M.μ) =
        P.comp (P.tensor (mergeN M a) (P.tensor (mergeN M b) (P.id 1)))
          (P.tensor (P.id 1) M.μ) := by
      rw [P.tensor_comp, P.comp_id]
    rw [h1, P.assoc, ← M.mul_assoc, ← P.assoc]
    have h2 : P.tensor (mergeN M a) (P.tensor (mergeN M b) (P.id 1)) =
        homCast (Nat.add_assoc a b 1) rfl
          (P.tensor (P.tensor (mergeN M a) (mergeN M b)) (P.id 1)) :=
      (P.tensor_assoc (mergeN M a) (mergeN M b) (P.id 1)).symm
    have h3 : P.comp
        (homCast (Nat.add_assoc a b 1) rfl
          (P.tensor (P.tensor (mergeN M a) (mergeN M b)) (P.id 1)))
        (P.tensor M.μ (P.id 1)) =
        homCast (Nat.add_assoc a b 1) rfl
          (P.tensor (P.comp (P.tensor (mergeN M a) (mergeN M b)) M.μ) (P.id 1)) := by
      have hc := PermPROP.homCast_comp (Nat.add_assoc a b 1) (rfl : 1 + 1 + 1 = 2 + 1) rfl
        (P.tensor (P.tensor (mergeN M a) (mergeN M b)) (P.id 1))
        (P.tensor M.μ (P.id 1))
      rw [P.tensor_comp, P.id_comp] at hc
      exact hc
    rw [h2, h3, ih]
    rfl

/-- Splitting a `(a + b + c)`-ary merge into three blocks. -/
theorem mergeN_add3 {P : PROP.{u}} (M : CommMonInPROP P) (a b c : ℕ) :
    mergeN M (a + b + c) =
      P.comp (P.tensor (P.tensor (mergeN M a) (mergeN M b)) (mergeN M c))
        (P.comp (P.tensor M.μ (P.id 1)) M.μ) := by
  rw [← P.assoc, P.tensor_comp, P.comp_id, mergeN_add, mergeN_add]

/-- Every adjacent wire swap is absorbed by `mergeN M k`. -/
theorem adjSwap_comp_mergeN {P : PROP.{u}} (M : CommMonInPROP P) (k i : ℕ) (hi : i + 1 < k) :
    P.comp (PermPROP.adjSwap P k i hi) (mergeN M k) = mergeN M k := by
  have hk : i + (1 + 1) + (k - (i + 2)) = k := by omega
  rw [← homCast_mergeN M hk]
  unfold PermPROP.adjSwap
  rw [PermPROP.homCast_comp, mergeN_add3 M i 2 (k - (i + 2)), ← P.assoc, P.tensor_comp,
    P.tensor_comp, P.id_comp, P.id_comp, mergeN_two, M.mul_comm, ← mergeN_two M]

/-- Every permutation `σ : Equiv.Perm (Fin k)` is absorbed by `mergeN M k`. -/
theorem permHom_comp_mergeN {P : PROP.{u}} (M : CommMonInPROP P) {k : ℕ}
    (σ : Equiv.Perm (Fin k)) :
    P.comp (PermPROP.permHom P σ) (mergeN M k) = mergeN M k := by
  refine PermPROP.perm_induction_adjSwap
    (fun τ => P.comp (PermPROP.permHom P τ) (mergeN M k) = mergeN M k) ?_ ?_ σ
  · rw [PermPROP.permHom_refl, P.id_comp]
  · intro τ i hi ih
    rw [PermPROP.permHom_trans_adjSwap, P.assoc, adjSwap_comp_mergeN, ih]

/-- Recursive sum of a tuple `d : Fin n → ℕ` (tail-recursive on `n`, avoiding `Finset.sum`). -/
def sumFin : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, d => sumFin n (fun i => d i.castSucc) + d (Fin.last n)

/-- Canonical equivalence between the sigma type `Σ j : Fin n, Fin (d j)` and `Fin (sumFin n d)`. -/
def finSigmaEquiv : (n : ℕ) → (d : Fin n → ℕ) → (Σ j : Fin n, Fin (d j)) ≃ Fin (sumFin n d)
  | 0, _ =>
    { toFun := fun p => p.1.elim0
      invFun := fun x => x.elim0
      left_inv := fun p => p.1.elim0
      right_inv := fun x => x.elim0 }
  | n + 1, d =>
    let eSplit : (Σ j : Fin (n + 1), Fin (d j)) ≃
        (Σ i : Fin n, Fin (d i.castSucc)) ⊕ Fin (d (Fin.last n)) :=
      { toFun := fun ⟨j, t⟩ =>
          Fin.lastCases
            (motive := fun k => Fin (d k) →
              (Σ i : Fin n, Fin (d i.castSucc)) ⊕ Fin (d (Fin.last n)))
            (fun t => Sum.inr t)
            (fun i t => Sum.inl ⟨i, t⟩) j t
        invFun := Sum.elim (fun ⟨i, t⟩ => ⟨i.castSucc, t⟩) (fun t => ⟨Fin.last n, t⟩)
        left_inv := fun ⟨j, t⟩ => by
          revert t
          refine Fin.lastCases ?_ (fun i => ?_) j <;> (intro t; simp)
        right_inv := fun s => by
          cases s with
          | inl p => cases p; simp
          | inr t => simp }
    (eSplit.trans (Equiv.sumCongr (finSigmaEquiv n (fun i => d i.castSucc)) (Equiv.refl _))).trans
      finSumFinEquiv

/-- The canonical monotone projection `Fin (sumFin n d) → Fin n` whose `j`-th fiber has
size `d j`. -/
def projOfSizes (n : ℕ) (d : Fin n → ℕ) : Fin (sumFin n d) → Fin n :=
  fun x => ((finSigmaEquiv n d).symm x).1

theorem projOfSizes_finSigmaEquiv (n : ℕ) (d : Fin n → ℕ) (j : Fin n) (t : Fin (d j)) :
    projOfSizes n d (finSigmaEquiv n d ⟨j, t⟩) = j := by
  simp [projOfSizes]

theorem finSigmaEquiv_succ_castAdd {n : ℕ} (d : Fin (n + 1) → ℕ)
    (i : Fin n) (t : Fin (d i.castSucc)) :
    finSigmaEquiv (n + 1) d ⟨i.castSucc, t⟩ =
      Fin.castAdd (d (Fin.last n)) (finSigmaEquiv n (fun k => d k.castSucc) ⟨i, t⟩) := by
  change finSumFinEquiv (Sum.map (finSigmaEquiv n (fun k => d k.castSucc)) id
    (Fin.lastCases
      (motive := fun k => Fin (d k) →
        (Σ i : Fin n, Fin (d i.castSucc)) ⊕ Fin (d (Fin.last n)))
      (fun t => Sum.inr t) (fun i t => Sum.inl ⟨i, t⟩) i.castSucc t)) = _
  rw [Fin.lastCases_castSucc]
  simp

theorem finSigmaEquiv_succ_natAdd {n : ℕ} (d : Fin (n + 1) → ℕ) (t : Fin (d (Fin.last n))) :
    finSigmaEquiv (n + 1) d ⟨Fin.last n, t⟩ =
      Fin.natAdd (sumFin n (fun k => d k.castSucc)) t := by
  change finSumFinEquiv (Sum.map (finSigmaEquiv n (fun k => d k.castSucc)) id
    (Fin.lastCases
      (motive := fun k => Fin (d k) →
        (Σ i : Fin n, Fin (d i.castSucc)) ⊕ Fin (d (Fin.last n)))
      (fun t => Sum.inr t) (fun i t => Sum.inl ⟨i, t⟩) (Fin.last n) t)) = _
  rw [Fin.lastCases_last]
  simp

theorem projOfSizes_succ_castAdd {n : ℕ} (d : Fin (n + 1) → ℕ)
    (x : Fin (sumFin n (fun k => d k.castSucc))) :
    projOfSizes (n + 1) d (Fin.castAdd (d (Fin.last n)) x) =
      (projOfSizes n (fun k => d k.castSucc) x).castSucc := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (finSigmaEquiv n (fun k => d k.castSucc)).surjective x
  rw [← finSigmaEquiv_succ_castAdd, projOfSizes_finSigmaEquiv, projOfSizes_finSigmaEquiv]

theorem projOfSizes_succ_natAdd {n : ℕ} (d : Fin (n + 1) → ℕ) (t : Fin (d (Fin.last n))) :
    projOfSizes (n + 1) d (Fin.natAdd (sumFin n (fun k => d k.castSucc)) t) = Fin.last n := by
  rw [← finSigmaEquiv_succ_natAdd, projOfSizes_finSigmaEquiv]

/-- Parallel tensor of `n` merges of widths `d 0, ..., d (n - 1)`. -/
def tensorMergeN {P : PROP.{u}} (M : CommMonInPROP P) :
    (n : ℕ) → (d : Fin n → ℕ) → P.Hom (sumFin n d) n
  | 0, _ => P.id 0
  | n + 1, d =>
    P.tensor (tensorMergeN M n (fun i => d i.castSucc)) (mergeN M (d (Fin.last n)))

theorem tensorMergeN_finSetPROP (n : ℕ) (d : Fin n → ℕ) :
    (tensorMergeN FinSetPROP.commMon n d : Fin (sumFin n d) → Fin n) = projOfSizes n d := by
  induction n with
  | zero => funext x; exact x.elim0
  | succ n ih =>
    funext x
    let f1 : Fin (sumFin n (fun k => d k.castSucc)) → Fin n :=
      tensorMergeN FinSetPROP.commMon n (fun k => d k.castSucc)
    let f2 : Fin (d (Fin.last n)) → Fin 1 := mergeN FinSetPROP.commMon (d (Fin.last n))
    change finFunTensor f1 f2 x = projOfSizes (n + 1) d x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · rw [finFunTensor_apply_castAdd, projOfSizes_succ_castAdd]
      have hi : f1 i = projOfSizes n (fun k => d k.castSucc) i := congrFun (ih _) i
      rw [hi]
      rfl
    · rw [finFunTensor_apply_natAdd, projOfSizes_succ_natAdd]
      apply Fin.ext
      have h0 : f2 j = 0 := Fin.eq_zero _
      simp [h0]

/-- Splitting `sumFin (a + b) d` into `sumFin a (left) + sumFin b (right)`. -/
theorem sumFin_add (a b : ℕ) (d : Fin (a + b) → ℕ) :
    sumFin (a + b) d =
      sumFin a (fun i => d (Fin.castAdd b i)) + sumFin b (fun j => d (Fin.natAdd a j)) := by
  induction b with
  | zero => simp [sumFin]
  | succ b ih =>
    change sumFin (a + b) (fun k => d k.castSucc) + d (Fin.last (a + b)) =
      sumFin a (fun i => d (Fin.castAdd (b + 1) i)) +
        (sumFin b (fun j => d (Fin.natAdd a j.castSucc)) + d (Fin.natAdd a (Fin.last b)))
    rw [ih (fun k => d k.castSucc), Nat.add_assoc]
    congr 2

private theorem tensorMergeN_congr {P : PROP.{u}} (M : CommMonInPROP P)
    {n : ℕ} {d₁ d₂ : Fin n → ℕ} (h : d₁ = d₂) :
    tensorMergeN M n d₁ = homCast (congrArg (sumFin n) h.symm) rfl (tensorMergeN M n d₂) := by
  subst h; rfl

/-- Splitting `tensorMergeN M (a + b) d` into a tensor of two `tensorMergeN`s. -/
theorem tensorMergeN_add {P : PROP.{u}} (M : CommMonInPROP P)
    (a b : ℕ) (d : Fin (a + b) → ℕ) :
    tensorMergeN M (a + b) d =
      homCast (sumFin_add a b d).symm rfl
        (P.tensor (tensorMergeN M a (fun i => d (Fin.castAdd b i)))
          (tensorMergeN M b (fun j => d (Fin.natAdd a j)))) := by
  induction b with
  | zero =>
    have hz := P.tensor_zero_right (tensorMergeN M a (fun i => d (Fin.castAdd 0 i)))
    rw [homCast_eq_iff] at hz
    change tensorMergeN M a d =
      homCast (Nat.add_zero (sumFin a d)) (Nat.add_zero a)
        (P.tensor (tensorMergeN M a (fun i => d (Fin.castAdd 0 i))) (P.id 0))
    rw [hz, homCast_trans, homCast_rfl]
    rfl
  | succ b ih =>
    have hL : (fun i : Fin a => d (Fin.castAdd b i).castSucc) =
        (fun i : Fin a => d (Fin.castAdd (b + 1) i)) := by funext i; rfl
    have hR : (fun j : Fin b => d (Fin.natAdd a j).castSucc) =
        (fun j : Fin b => d (Fin.natAdd a j.castSucc)) := by funext j; rfl
    have hlast : d (Fin.last (a + b)) = d (Fin.natAdd a (Fin.last b)) := by congr 1
    have hcastM : mergeN M (d (Fin.last (a + b))) =
        homCast hlast.symm rfl (mergeN M (d (Fin.natAdd a (Fin.last b)))) :=
      (homCast_mergeN M hlast.symm).symm
    have h1 : tensorMergeN M (a + b) (fun k => d k.castSucc) =
        homCast (by rw [sumFin_add, hL, hR]) rfl
          (P.tensor (tensorMergeN M a (fun i => d (Fin.castAdd (b + 1) i)))
            (tensorMergeN M b (fun j => d (Fin.natAdd a j.castSucc)))) := by
      rw [ih (fun k => d k.castSucc), tensorMergeN_congr M hL, tensorMergeN_congr M hR,
        PermPROP.homCast_tensor, homCast_trans]
    change P.tensor (tensorMergeN M (a + b) (fun k => d k.castSucc))
        (mergeN M (d (Fin.last (a + b)))) =
      homCast (sumFin_add a (b + 1) d).symm rfl
        (P.tensor (tensorMergeN M a (fun i => d (Fin.castAdd (b + 1) i)))
          (P.tensor (tensorMergeN M b (fun j => d (Fin.natAdd a j.castSucc)))
            (mergeN M (d (Fin.natAdd a (Fin.last b))))))
    rw [h1, hcastM, PermPROP.homCast_tensor, PermPROP.tensor_assoc_symm, homCast_trans]
    rfl

/-- Fiberwise permutation on `Fin (sumFin n d)` acting by `τ j` on each fiber `Fin (d j)`. -/
def fiberPermEquiv {n : ℕ} (d : Fin n → ℕ) (τ : ∀ j : Fin n, Equiv.Perm (Fin (d j))) :
    Equiv.Perm (Fin (sumFin n d)) :=
  ((finSigmaEquiv n d).symm.trans (Equiv.sigmaCongrRight τ)).trans (finSigmaEquiv n d)

theorem fiberPermEquiv_succ {n : ℕ} (d : Fin (n + 1) → ℕ)
    (τ : ∀ j : Fin (n + 1), Equiv.Perm (Fin (d j))) :
    fiberPermEquiv d τ =
      finEquivTensor (fiberPermEquiv (fun i => d i.castSucc) (fun i => τ i.castSucc))
        (τ (Fin.last n)) := by
  apply Equiv.ext; intro x
  obtain ⟨⟨j, t⟩, rfl⟩ := (finSigmaEquiv (n + 1) d).surjective x
  revert t
  refine Fin.lastCases ?_ (fun i => ?_) j <;> intro t
  · dsimp only [fiberPermEquiv, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSigmaEquiv (n + 1) d ⟨Fin.last n, τ (Fin.last n) t⟩ = _
    rw [finSigmaEquiv_succ_natAdd, finSigmaEquiv_succ_natAdd]
    exact (finEquivTensor_apply_natAdd
      (fiberPermEquiv (fun i => d i.castSucc) (fun i => τ i.castSucc)) (τ (Fin.last n)) t).symm
  · dsimp only [fiberPermEquiv, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSigmaEquiv (n + 1) d ⟨i.castSucc, τ i.castSucc t⟩ = _
    rw [finSigmaEquiv_succ_castAdd, finSigmaEquiv_succ_castAdd]
    refine Eq.trans ?_ (finEquivTensor_apply_castAdd
      (fiberPermEquiv (fun i => d i.castSucc) (fun i => τ i.castSucc)) (τ (Fin.last n))
      (finSigmaEquiv n (fun k => d k.castSucc) ⟨i, t⟩)).symm
    congr 1
    dsimp only [fiberPermEquiv, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    rfl

/-- Any fiberwise permutation is absorbed by `tensorMergeN M n d`. -/
theorem fiberPermEquiv_comp_tensorMergeN {P : PROP.{u}} (M : CommMonInPROP P)
    {n : ℕ} (d : Fin n → ℕ) (τ : ∀ j : Fin n, Equiv.Perm (Fin (d j))) :
    P.comp (PermPROP.elimMap P (fiberPermEquiv d τ)) (tensorMergeN M n d) =
      tensorMergeN M n d := by
  induction n with
  | zero =>
    dsimp only [sumFin, tensorMergeN]
    have h : (fiberPermEquiv d τ : Fin 0 ≃ Fin 0) = Equiv.refl (Fin 0) := by
      ext x; exact x.elim0
    rw [h, elimMap_refl, P.id_comp]
  | succ n ih =>
    dsimp only [sumFin, tensorMergeN]
    have hsucc : (fiberPermEquiv d τ :
        Fin (sumFin n (fun i => d i.castSucc) + d (Fin.last n)) ≃
        Fin (sumFin n (fun i => d i.castSucc) + d (Fin.last n))) =
        finEquivTensor (fiberPermEquiv (fun i => d i.castSucc) (fun i => τ i.castSucc))
          (τ (Fin.last n)) := fiberPermEquiv_succ d τ
    rw [hsucc, elimMap_tensor, P.tensor_comp, ih, PermPROP.elimMap_eq_permHom, permHom_comp_mergeN]

/-- Block permutation induced by permuting the `n` blocks of sizes `d : Fin n → ℕ` by `σ`. -/
def blockPermEquiv {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    Fin (sumFin n d) ≃ Fin (sumFin n (d ∘ σ.symm)) :=
  ((finSigmaEquiv n d).symm.trans
    (Equiv.sigmaCongr σ (fun j => Equiv.cast (by simp [Function.comp])))).trans
      (finSigmaEquiv n (d ∘ σ.symm))

theorem projOfSizes_blockPermEquiv {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n))
    (x : Fin (sumFin n d)) :
    projOfSizes n (d ∘ σ.symm) (blockPermEquiv d σ x) = σ (projOfSizes n d x) := by
  obtain ⟨⟨j, t⟩, rfl⟩ := (finSigmaEquiv n d).surjective x
  dsimp only [projOfSizes, blockPermEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem blockPermEquiv_refl {n : ℕ} (d : Fin n → ℕ) :
    blockPermEquiv d (Equiv.refl (Fin n)) = Equiv.refl (Fin (sumFin n d)) := by
  apply Equiv.ext; intro x
  obtain ⟨⟨j, t⟩, rfl⟩ := (finSigmaEquiv n d).surjective x
  dsimp only [blockPermEquiv, Equiv.trans_apply, Equiv.refl_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Two bijections `Fin m ≃ Fin (sumFin n d)` inducing the same map to `Fin n` yield the
same morphism when post-composed with `tensorMergeN M n d`. -/
theorem perm_comp_tensorMergeN_eq_of_proj_eq {P : PROP.{u}} (M : CommMonInPROP P)
    {m n : ℕ} (d : Fin n → ℕ) (e₁ e₂ : Fin m ≃ Fin (sumFin n d))
    (hproj : ∀ x : Fin m, projOfSizes n d (e₁ x) = projOfSizes n d (e₂ x)) :
    P.comp (PermPROP.elimMap P e₁) (tensorMergeN M n d) =
      P.comp (PermPROP.elimMap P e₂) (tensorMergeN M n d) := by
  let φ : Equiv.Perm (Fin (sumFin n d)) := e₁.symm.trans e₂
  have hφ_proj : ∀ y : Fin (sumFin n d), projOfSizes n d (φ y) = projOfSizes n d y := by
    intro y
    change projOfSizes n d (e₂ (e₁.symm y)) = projOfSizes n d y
    rw [← hproj (e₁.symm y), Equiv.apply_symm_apply]
  have hφ_symm_proj : ∀ y : Fin (sumFin n d), projOfSizes n d (φ.symm y) = projOfSizes n d y := by
    intro y
    have h := hφ_proj (φ.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hSigmaReconstruct : ∀ (j : Fin n) (p : Σ k : Fin n, Fin (d k)) (hp : p.1 = j),
      (⟨j, Fin.cast (congrArg d hp) p.2⟩ : Σ k : Fin n, Fin (d k)) = p := by
    intro j ⟨k, s⟩ hp
    dsimp only at hp
    subst hp; rfl
  let τ : ∀ j : Fin n, Equiv.Perm (Fin (d j)) := fun j =>
    { toFun := fun t =>
        let p := (finSigmaEquiv n d).symm (φ (finSigmaEquiv n d ⟨j, t⟩))
        have hp : p.1 = j := by
          simpa [p, projOfSizes] using hφ_proj (finSigmaEquiv n d ⟨j, t⟩)
        Fin.cast (congrArg d hp) p.2
      invFun := fun t =>
        let p := (finSigmaEquiv n d).symm (φ.symm (finSigmaEquiv n d ⟨j, t⟩))
        have hp : p.1 = j := by
          simpa [p, projOfSizes] using hφ_symm_proj (finSigmaEquiv n d ⟨j, t⟩)
        Fin.cast (congrArg d hp) p.2
      left_inv := fun t => by
        apply Fin.ext
        rw [Fin.val_cast]
        have hEq := hSigmaReconstruct j
          ((finSigmaEquiv n d).symm (φ (finSigmaEquiv n d ⟨j, t⟩)))
          (by simpa [projOfSizes] using hφ_proj (finSigmaEquiv n d ⟨j, t⟩))
        rw [hEq, Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      right_inv := fun t => by
        apply Fin.ext
        rw [Fin.val_cast]
        have hEq := hSigmaReconstruct j
          ((finSigmaEquiv n d).symm (φ.symm (finSigmaEquiv n d ⟨j, t⟩)))
          (by simpa [projOfSizes] using hφ_symm_proj (finSigmaEquiv n d ⟨j, t⟩))
        rw [hEq, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }
  have hφ_eq : φ = fiberPermEquiv d τ := by
    apply Equiv.ext; intro y
    obtain ⟨⟨j, t⟩, rfl⟩ := (finSigmaEquiv n d).surjective y
    dsimp only [fiberPermEquiv, Equiv.trans_apply]
    apply (finSigmaEquiv n d).symm.injective
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
    exact (hSigmaReconstruct j
      ((finSigmaEquiv n d).symm (φ (finSigmaEquiv n d ⟨j, t⟩)))
      (by simpa [projOfSizes] using hφ_proj (finSigmaEquiv n d ⟨j, t⟩))).symm
  have he₂ : e₂ = e₁.trans φ := by
    ext x; simp [φ]
  rw [he₂, elimMap_trans, P.assoc, hφ_eq, fiberPermEquiv_comp_tensorMergeN]

private theorem sumFin_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ) :
    sumFin a (fun k => f (Fin.cast h k)) = sumFin b f := by
  subst h; rfl

private theorem tensorMergeN_cast {P : PROP.{u}} (M : CommMonInPROP P)
    {a b : ℕ} (h : a = b) (f : Fin b → ℕ) :
    homCast (sumFin_cast h f) h (tensorMergeN M a (fun k => f (Fin.cast h k))) =
      tensorMergeN M b f := by
  subst h; rfl

private theorem sumFin_split3 {n i : ℕ} (hi : i + 1 < n) (f : Fin n → ℕ) :
    sumFin i (fun k => f ⟨k.val, by omega⟩) +
      (f ⟨i, by omega⟩ + f ⟨i + 1, hi⟩) +
      sumFin (n - (i + 2)) (fun k => f ⟨i + 2 + k.val, by omega⟩) = sumFin n f := by
  have hlen : i + 2 + (n - (i + 2)) = n := by omega
  rw [← sumFin_cast hlen f, sumFin_add (i + 2) (n - (i + 2)), sumFin_add i 2]
  have h2 : sumFin 2 (fun j => f (Fin.cast hlen (Fin.castAdd (n - (i + 2)) (Fin.natAdd i j)))) =
      f ⟨i, by omega⟩ + f ⟨i + 1, hi⟩ := by
    change (0 + f ⟨i + 0, by omega⟩) + f ⟨i + 1, hi⟩ = _
    simp
  rw [h2]
  rfl

private theorem tensorMergeN_split3 {P : PROP.{u}} (M : CommMonInPROP P)
    {n i : ℕ} (hi : i + 1 < n) (f : Fin n → ℕ) :
    tensorMergeN M n f =
      homCast (sumFin_split3 hi f) (by omega : i + (1 + 1) + (n - (i + 2)) = n)
        (P.tensor
          (P.tensor (tensorMergeN M i (fun k => f ⟨k.val, by omega⟩))
            (P.tensor (mergeN M (f ⟨i, by omega⟩)) (mergeN M (f ⟨i + 1, hi⟩))))
          (tensorMergeN M (n - (i + 2)) (fun k => f ⟨i + 2 + k.val, by omega⟩))) := by
  have hlen : i + 2 + (n - (i + 2)) = n := by omega
  rw [← tensorMergeN_cast M hlen f, tensorMergeN_add M (i + 2) (n - (i + 2)),
    tensorMergeN_add M i 2]
  have h2sum : f ⟨i, by omega⟩ + f ⟨i + 1, hi⟩ =
      sumFin 2 (fun j => f (Fin.cast hlen (Fin.castAdd (n - (i + 2)) (Fin.natAdd i j)))) := by
    change _ = (0 + f ⟨i + 0, by omega⟩) + f ⟨i + 1, hi⟩
    simp
  have h2 : tensorMergeN M 2
      (fun j => f (Fin.cast hlen (Fin.castAdd (n - (i + 2)) (Fin.natAdd i j)))) =
      homCast h2sum rfl
        (P.tensor (mergeN M (f ⟨i, by omega⟩)) (mergeN M (f ⟨i + 1, hi⟩))) := by
    change P.tensor (P.tensor (P.id 0) (mergeN M (f ⟨i + 0, by omega⟩)))
        (mergeN M (f ⟨i + 1, hi⟩)) = _
    have hz := P.tensor_zero_left (mergeN M (f ⟨i + 0, by omega⟩))
    rw [homCast_eq_iff] at hz
    have h0eq : f ⟨i + 0, by omega⟩ = f ⟨i, by omega⟩ := by congr 1
    rw [hz, PermPROP.homCast_tensor_left, ← homCast_mergeN M h0eq.symm,
      PermPROP.homCast_tensor_left, homCast_trans]
    rfl
  rw [h2, PermPROP.homCast_tensor_right, homCast_trans, PermPROP.homCast_tensor_left,
    PermPROP.homCast_tensor_left, homCast_trans, homCast_trans]
  have hfl : (fun k : Fin i => f (Fin.cast hlen (Fin.castAdd (n - (i + 2)) (Fin.castAdd 2 k)))) =
      (fun k : Fin i => f ⟨k.val, by omega⟩) := by funext k; rfl
  have hfr : (fun k : Fin (n - (i + 2)) => f (Fin.cast hlen (Fin.natAdd (i + 2) k))) =
      (fun k : Fin (n - (i + 2)) => f ⟨i + 2 + k.val, by omega⟩) := by funext k; rfl
  rw [tensorMergeN_congr M hfl, tensorMergeN_congr M hfr,
    PermPROP.homCast_tensor_left, PermPROP.homCast_tensor, homCast_trans]

private theorem adjSwapPerm_symm_eq (n i : ℕ) (hi : i + 1 < n) :
    (PermPROP.adjSwapPerm n i hi).symm = PermPROP.adjSwapPerm n i hi :=
  Equiv.symm_swap _ _

private theorem tensorMergeN_comp_adjSwap_aux {P : PROP.{u}} (M : CommMonInPROP P)
    {n i : ℕ} (d : Fin n → ℕ) (hi : i + 1 < n) :
    let s := PermPROP.adjSwapPerm n i hi
    let d' := d ∘ s.symm
    let a := sumFin i (fun k => d ⟨k.val, by omega⟩)
    let b1 := d ⟨i, by omega⟩
    let b2 := d ⟨i + 1, hi⟩
    let c := sumFin (n - (i + 2)) (fun k => d ⟨i + 2 + k.val, by omega⟩)
    ∃ (h1 : a + (b1 + b2) + c = sumFin n d) (h2 : a + (b2 + b1) + c = sumFin n d'),
      P.comp (tensorMergeN M n d) (PermPROP.adjSwap P n i hi) =
        P.comp (PermPROP.elimMap P (homCast (Hom := fun x y => Fin x ≃ Fin y) h1 h2
            (finEquivTensor (finEquivTensor (Equiv.refl (Fin a)) (finEquivBraid b1 b2))
              (Equiv.refl (Fin c)))))
          (tensorMergeN M n d') := by
  intro s d' a b1 b2 c
  have hs : s.symm = s := adjSwapPerm_symm_eq n i hi
  have hdl : (fun k : Fin i => d' ⟨k.val, by omega⟩) = (fun k : Fin i => d ⟨k.val, by omega⟩) := by
    funext k
    dsimp only [d', Function.comp]
    congr 1; apply Fin.ext
    rw [hs, PermPROP.adjSwapPerm_apply_val]
    dsimp only
    have hk := k.isLt
    split_ifs <;> omega
  have hdr : (fun k : Fin (n - (i + 2)) => d' ⟨i + 2 + k.val, by omega⟩) =
      (fun k : Fin (n - (i + 2)) => d ⟨i + 2 + k.val, by omega⟩) := by
    funext k
    dsimp only [d', Function.comp]
    congr 1; apply Fin.ext
    rw [hs, PermPROP.adjSwapPerm_apply_val]
    dsimp only
    split_ifs <;> omega
  have hdm0 : d' ⟨i, by omega⟩ = b2 := by
    dsimp only [d', b2, Function.comp]
    congr 1; apply Fin.ext
    rw [hs, PermPROP.adjSwapPerm_apply_val]
    dsimp only
    split_ifs <;> omega
  have hdm1 : d' ⟨i + 1, hi⟩ = b1 := by
    dsimp only [d', b1, Function.comp]
    congr 1; apply Fin.ext
    rw [hs, PermPROP.adjSwapPerm_apply_val]
    dsimp only
    split_ifs <;> omega
  have h1 : a + (b1 + b2) + c = sumFin n d := sumFin_split3 hi d
  have h2 : a + (b2 + b1) + c = sumFin n d' := by
    have h := sumFin_split3 hi d'
    rw [hdl, hdr, hdm0, hdm1] at h
    exact h
  refine ⟨h1, h2, ?_⟩
  rw [tensorMergeN_split3 M hi d, tensorMergeN_split3 M hi d']
  unfold PermPROP.adjSwap
  rw [PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.comp_id, P.comp_id, P.braid_natural]
  have helim : PermPROP.elimMap P (homCast (Hom := fun x y => Fin x ≃ Fin y) h1 h2
      (finEquivTensor (finEquivTensor (Equiv.refl (Fin a)) (finEquivBraid b1 b2))
        (Equiv.refl (Fin c)))) =
      homCast h1 h2 (P.tensor (P.tensor (P.id a) (P.braid b1 b2)) (P.id c)) := by
    have hcast : ∀ {x₁ x₂ y₁ y₂ : ℕ} (hx : x₁ = x₂) (hy : y₁ = y₂) (e : Fin x₁ ≃ Fin y₁),
        PermPROP.elimMap P (homCast (Hom := fun x y => Fin x ≃ Fin y) hx hy e) =
          homCast hx hy (PermPROP.elimMap P e) := by
      rintro x₁ _ y₁ _ rfl rfl e; rfl
    rw [hcast, elimMap_tensor, elimMap_tensor, elimMap_refl, elimMap_braid, elimMap_refl]
  rw [helim, tensorMergeN_congr M hdl, tensorMergeN_congr M hdr,
    ← homCast_mergeN M hdm0.symm, ← homCast_mergeN M hdm1.symm,
    PermPROP.homCast_tensor, PermPROP.homCast_tensor, PermPROP.homCast_tensor,
    homCast_trans, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp]

/-- Pulling an adjacent transposition back through `tensorMergeN`. -/
theorem tensorMergeN_comp_adjSwap {P : PROP.{u}} (M : CommMonInPROP P)
    {n i : ℕ} (d : Fin n → ℕ) (hi : i + 1 < n) :
    P.comp (tensorMergeN M n d) (PermPROP.adjSwap P n i hi) =
      P.comp (PermPROP.elimMap P (blockPermEquiv d (PermPROP.adjSwapPerm n i hi)))
        (tensorMergeN M n (d ∘ (PermPROP.adjSwapPerm n i hi).symm)) := by
  let s := PermPROP.adjSwapPerm n i hi
  let d' := d ∘ s.symm
  obtain ⟨h1, h2, hLHS⟩ := tensorMergeN_comp_adjSwap_aux M d hi
  obtain ⟨_, _, hSet⟩ := tensorMergeN_comp_adjSwap_aux FinSetPROP.commMon d hi
  let a := sumFin i (fun k => d ⟨k.val, by omega⟩)
  let b1 := d ⟨i, by omega⟩
  let b2 := d ⟨i + 1, hi⟩
  let c := sumFin (n - (i + 2)) (fun k => d ⟨i + 2 + k.val, by omega⟩)
  let eBraid : Fin (sumFin n d) ≃ Fin (sumFin n d') :=
    homCast (Hom := fun x y => Fin x ≃ Fin y) h1 h2
      (finEquivTensor (finEquivTensor (Equiv.refl (Fin a)) (finEquivBraid b1 b2))
        (Equiv.refl (Fin c)))
  rw [hLHS]
  apply perm_comp_tensorMergeN_eq_of_proj_eq M d' eBraid (blockPermEquiv d s)
  intro x
  have hx := congrFun hSet x
  change (PermPROP.adjSwap FinSetPROP n i hi) (tensorMergeN FinSetPROP.commMon n d x) =
    (tensorMergeN FinSetPROP.commMon n d') (PermPROP.elimMap FinSetPROP eBraid x) at hx
  rw [tensorMergeN_finSetPROP, tensorMergeN_finSetPROP, permPROP_elim_finSetPROP_map,
    ← PermPROP.permHom_adjSwapPerm, ← PermPROP.elimMap_eq_permHom,
    permPROP_elim_finSetPROP_map] at hx
  rw [← hx, projOfSizes_blockPermEquiv]

/-- Pulling an arbitrary permutation `σ : Equiv.Perm (Fin n)` back through `tensorMergeN`. -/
theorem tensorMergeN_comp_permHom {P : PROP.{u}} (M : CommMonInPROP P)
    {n : ℕ} (d : Fin n → ℕ) (σ : Equiv.Perm (Fin n)) :
    P.comp (tensorMergeN M n d) (PermPROP.elimMap P σ) =
      P.comp (PermPROP.elimMap P (blockPermEquiv d σ))
        (tensorMergeN M n (d ∘ σ.symm)) := by
  refine PermPROP.perm_induction_adjSwap
    (fun τ => P.comp (tensorMergeN M n d) (PermPROP.elimMap P τ) =
      P.comp (PermPROP.elimMap P (blockPermEquiv d τ))
        (tensorMergeN M n (d ∘ τ.symm))) ?_ ?_ σ
  · have hbr : (blockPermEquiv d (Equiv.refl (Fin n)) :
        Fin (sumFin n d) ≃ Fin (sumFin n d)) = Equiv.refl (Fin (sumFin n d)) :=
      blockPermEquiv_refl d
    change P.comp (tensorMergeN M n d) (PermPROP.elimMap P (Equiv.refl (Fin n))) =
      P.comp (PermPROP.elimMap P
        (blockPermEquiv d (Equiv.refl (Fin n)) : Fin (sumFin n d) ≃ Fin (sumFin n d)))
        (tensorMergeN M n d)
    rw [elimMap_refl, P.comp_id, hbr]
    exact (P.id_comp _).symm.trans
      (congrArg (fun u => P.comp u (tensorMergeN M n d)) (elimMap_refl P (sumFin n d)).symm)
  · intro τ i hi ih
    have hmap : PermPROP.elimMap P (τ.trans (PermPROP.adjSwapPerm n i hi)) =
        P.comp (PermPROP.elimMap P τ) (PermPROP.adjSwap P n i hi) := by
      rw [PermPROP.elimMap_eq_permHom, PermPROP.elimMap_eq_permHom]
      exact PermPROP.permHom_trans_adjSwap P τ i hi
    rw [hmap, ← P.assoc, ih, P.assoc, tensorMergeN_comp_adjSwap, ← P.assoc, ← elimMap_trans]
    apply perm_comp_tensorMergeN_eq_of_proj_eq
    intro x
    change projOfSizes n ((d ∘ τ.symm) ∘ (PermPROP.adjSwapPerm n i hi).symm)
        (blockPermEquiv (d ∘ τ.symm) (PermPROP.adjSwapPerm n i hi) (blockPermEquiv d τ x)) =
      projOfSizes n (d ∘ (τ.trans (PermPROP.adjSwapPerm n i hi)).symm)
        (blockPermEquiv d (τ.trans (PermPROP.adjSwapPerm n i hi)) x)
    rw [projOfSizes_blockPermEquiv, projOfSizes_blockPermEquiv, projOfSizes_blockPermEquiv]
    rfl

private theorem tensorMergeN_comp_mergeN {P : PROP.{u}} (M : CommMonInPROP P)
    (r : ℕ) (f : Fin r → ℕ) :
    P.comp (tensorMergeN M r f) (mergeN M r) = mergeN M (sumFin r f) := by
  induction r with
  | zero => exact P.id_comp M.η
  | succ r ih =>
    change P.comp
        (P.tensor (tensorMergeN M r (fun i => f i.castSucc)) (mergeN M (f (Fin.last r))))
        (P.comp (P.tensor (mergeN M r) (P.id 1)) M.μ) =
      mergeN M (sumFin r (fun i => f i.castSucc) + f (Fin.last r))
    rw [← P.assoc, P.tensor_comp, ih, P.comp_id, mergeN_add]

/-- Composing `tensorMergeN M n d` with `tensorMergeN M k c` (when `sumFin k c = n`) yields
a single `tensorMergeN` up to a canonical reindexing bijection. -/
theorem tensorMergeN_comp_tensorMergeN {P : PROP.{u}} (M : CommMonInPROP P)
    {k : ℕ} (c : Fin k → ℕ) (d : Fin (sumFin k c) → ℕ) :
    let d' : Fin k → ℕ := fun y => sumFin (c y) (fun t => d (finSigmaEquiv k c ⟨y, t⟩))
    ∃ e : Fin (sumFin (sumFin k c) d) ≃ Fin (sumFin k d'),
      (∀ x, projOfSizes k d' (e x) = projOfSizes k c (projOfSizes (sumFin k c) d x)) ∧
      P.comp (tensorMergeN M (sumFin k c) d) (tensorMergeN M k c) =
        P.comp (PermPROP.elimMap P e) (tensorMergeN M k d') := by
  induction k with
  | zero =>
    refine ⟨Equiv.refl (Fin 0), fun x => x.elim0, ?_⟩
    change P.comp (P.id 0) (P.id 0) = P.comp (PermPROP.elimMap P (Equiv.refl (Fin 0))) (P.id 0)
    rw [elimMap_refl, P.id_comp]
  | succ k ih =>
    intro d'
    let cPre : Fin k → ℕ := fun i => c i.castSucc
    let cLast : ℕ := c (Fin.last k)
    let d0 : Fin (sumFin k cPre + cLast) → ℕ := d
    let dPre : Fin (sumFin k cPre) → ℕ := fun x => d0 (Fin.castAdd cLast x)
    let dLast : Fin cLast → ℕ := fun t => d0 (Fin.natAdd (sumFin k cPre) t)
    obtain ⟨ePre, hprojPre, hcompPre⟩ := ih cPre dPre
    have hdPre' :
        (fun y : Fin k => sumFin (cPre y) (fun t => dPre (finSigmaEquiv k cPre ⟨y, t⟩))) =
        (fun y : Fin k => d' y.castSucc) := by
      funext y
      dsimp only [d', cPre, dPre, d0]
      congr 1; funext t
      rw [finSigmaEquiv_succ_castAdd]
    have hdLast' : sumFin cLast dLast = d' (Fin.last k) := by
      dsimp only [d', cLast, dLast, d0]
      congr 1; funext t
      rw [finSigmaEquiv_succ_natAdd]
    have hsumOut :
        sumFin k (fun y => sumFin (cPre y) (fun t => dPre (finSigmaEquiv k cPre ⟨y, t⟩))) +
          sumFin cLast dLast = sumFin (k + 1) d' := by
      change _ = sumFin k (fun y => d' y.castSucc) + d' (Fin.last k)
      rw [hdPre', hdLast']
    let eCastSum : Fin (sumFin (sumFin k cPre + cLast) d0) ≃
        Fin (sumFin (sumFin k cPre) dPre + sumFin cLast dLast) :=
      Equiv.cast (congrArg Fin (sumFin_add (sumFin k cPre) cLast d0))
    let eCastOut :
        Fin (sumFin k (fun y => sumFin (cPre y) (fun t => dPre (finSigmaEquiv k cPre ⟨y, t⟩))) +
          sumFin cLast dLast) ≃ Fin (sumFin (k + 1) d') :=
      Equiv.cast (congrArg Fin hsumOut)
    let e : Fin (sumFin (sumFin k cPre + cLast) d0) ≃ Fin (sumFin (k + 1) d') :=
      (eCastSum.trans (finEquivTensor ePre (Equiv.refl (Fin (sumFin cLast dLast))))).trans eCastOut
    refine ⟨e, ?_, ?_⟩
    · intro x
      let x0 : Fin (sumFin (sumFin k cPre + cLast) d0) := x
      set y := eCastSum x0
      have hproj_d : projOfSizes (sumFin k cPre + cLast) d0 x0 =
          Fin.addCases (fun u => Fin.castAdd cLast (projOfSizes (sumFin k cPre) dPre u))
            (fun v => Fin.natAdd (sumFin k cPre) (projOfSizes cLast dLast v)) y := by
        have hadd := tensorMergeN_add FinSetPROP.commMon (sumFin k cPre) cLast d0
        have hx := congrFun hadd x0
        let g1 : Fin (sumFin (sumFin k cPre) dPre) → Fin (sumFin k cPre) :=
          tensorMergeN FinSetPROP.commMon (sumFin k cPre) dPre
        let g2 : Fin (sumFin cLast dLast) → Fin cLast :=
          tensorMergeN FinSetPROP.commMon cLast dLast
        change (tensorMergeN FinSetPROP.commMon (sumFin k cPre + cLast) d0 : Fin _ → Fin _) x0 =
          homCast (Hom := fun a b => Fin a → Fin b) (sumFin_add (sumFin k cPre) cLast d0).symm rfl
            (finFunTensor g1 g2) x0 at hx
        rw [tensorMergeN_finSetPROP, homCast_finFun, Fin.cast_refl] at hx
        dsimp only [id_eq] at hx
        have hfx : Fin.cast (sumFin_add (sumFin k cPre) cLast d0) x0 = y :=
          (equiv_cast_fin_apply (sumFin_add (sumFin k cPre) cLast d0) x0).symm
        rw [hfx] at hx
        rw [hx]
        refine Fin.addCases (fun u => ?_) (fun v => ?_) y
        · rw [finFunTensor_apply_castAdd, Fin.addCases_left]
          change Fin.castAdd cLast
            ((tensorMergeN FinSetPROP.commMon (sumFin k cPre) dPre : Fin _ → Fin _) u) = _
          rw [tensorMergeN_finSetPROP]
        · rw [finFunTensor_apply_natAdd, Fin.addCases_right]
          change Fin.natAdd (sumFin k cPre)
            ((tensorMergeN FinSetPROP.commMon cLast dLast : Fin _ → Fin _) v) = _
          rw [tensorMergeN_finSetPROP]
      change projOfSizes (k + 1) d' (eCastOut (finEquivTensor ePre (Equiv.refl _) y)) =
        projOfSizes (k + 1) c (projOfSizes (sumFin k cPre + cLast) d0 x0)
      rw [hproj_d]
      refine Fin.addCases (fun u => ?_) (fun v => ?_) y
      · rw [finEquivTensor_apply_castAdd, Fin.addCases_left, projOfSizes_succ_castAdd,
          ← hprojPre u]
        have hsub : eCastOut (Fin.castAdd (sumFin cLast dLast) (ePre u)) =
            Fin.castAdd (d' (Fin.last k)) (Fin.cast (congrArg (sumFin k) hdPre') (ePre u)) := by
          apply Fin.ext
          dsimp only [eCastOut]
          rw [equiv_cast_fin_apply hsumOut]; simp
        rw [hsub, projOfSizes_succ_castAdd]
        congr 1
        have hcp : ∀ (f₁ f₂ : Fin k → ℕ) (hf : f₁ = f₂) (z : Fin (sumFin k f₁)),
            projOfSizes k f₂ (Fin.cast (congrArg (sumFin k) hf) z) = projOfSizes k f₁ z := by
          rintro f₁ _ rfl z; rfl
        exact hcp _ _ hdPre' (ePre u)
      · rw [finEquivTensor_apply_natAdd, Equiv.refl_apply, Fin.addCases_right,
          projOfSizes_succ_natAdd]
        have hsub : eCastOut (Fin.natAdd _ v) =
            Fin.natAdd (sumFin k (fun i => d' i.castSucc)) (Fin.cast hdLast' v) := by
          apply Fin.ext
          dsimp only [eCastOut]
          rw [equiv_cast_fin_apply hsumOut]
          simp only [Fin.val_cast, Fin.val_natAdd, hdPre']
        rw [hsub, projOfSizes_succ_natAdd]
    · change P.comp (tensorMergeN M (sumFin k cPre + cLast) d0)
          (P.tensor (tensorMergeN M k cPre) (mergeN M cLast)) =
        P.comp (PermPROP.elimMap P e)
          (P.tensor (tensorMergeN M k (fun i => d' i.castSucc)) (mergeN M (d' (Fin.last k))))
      rw [tensorMergeN_add M (sumFin k cPre) cLast d0]
      have h1 : P.comp
          (homCast (sumFin_add (sumFin k cPre) cLast d0).symm rfl
            (P.tensor (tensorMergeN M (sumFin k cPre) dPre) (tensorMergeN M cLast dLast)))
          (P.tensor (tensorMergeN M k cPre) (mergeN M cLast)) =
          homCast (sumFin_add (sumFin k cPre) cLast d0).symm rfl
            (P.tensor (P.comp (tensorMergeN M (sumFin k cPre) dPre) (tensorMergeN M k cPre))
              (P.comp (tensorMergeN M cLast dLast) (mergeN M cLast))) := by
        have hc := PermPROP.homCast_comp (sumFin_add (sumFin k cPre) cLast d0).symm rfl rfl
          (P.tensor (tensorMergeN M (sumFin k cPre) dPre) (tensorMergeN M cLast dLast))
          (P.tensor (tensorMergeN M k cPre) (mergeN M cLast))
        rw [homCast_rfl] at hc
        rw [hc, P.tensor_comp]
      rw [h1, hcompPre, tensorMergeN_comp_mergeN M cLast dLast]
      have he_map : PermPROP.elimMap P e =
          homCast (sumFin_add (sumFin k cPre) cLast d0).symm hsumOut
            (P.tensor (PermPROP.elimMap P ePre) (P.id (sumFin cLast dLast))) := by
        dsimp only [e]
        rw [elimMap_trans, elimMap_trans, elimMap_tensor, elimMap_refl,
          elimMap_cast P (sumFin_add (sumFin k cPre) cLast d0), elimMap_cast P hsumOut]
        have hcompL : ∀ {a b c : ℕ} (hab : a = b) (f : P.Hom b c),
            P.comp (homCast rfl hab (P.id a)) f = homCast hab.symm rfl f := by
          rintro a _ c rfl f; exact P.id_comp f
        have hcompR : ∀ {a b c : ℕ} (hbc : b = c) (f : P.Hom a b),
            P.comp f (homCast rfl hbc (P.id b)) = homCast rfl hbc f := by
          rintro a b _ rfl f; exact P.comp_id f
        rw [hcompL, hcompR, homCast_trans]
      rw [he_map, tensorMergeN_congr M hdPre'.symm, ← homCast_mergeN M hdLast',
        PermPROP.homCast_tensor]
      have hcastC := PermPROP.homCast_comp (sumFin_add (sumFin k cPre) cLast d0).symm hsumOut rfl
        (P.tensor (PermPROP.elimMap P ePre) (P.id (sumFin cLast dLast)))
        (P.tensor
          (tensorMergeN M k
            (fun y => sumFin (cPre y) (fun t => dPre (finSigmaEquiv k cPre ⟨y, t⟩))))
          (mergeN M (sumFin cLast dLast)))
      rw [P.tensor_comp, P.id_comp] at hcastC
      exact hcastC.symm

/-! ### Universal Property (Initiality) of `FinSetPROP` -/

/-- Fiber cardinality function `fiberSizes f : Fin n → ℕ` for `f : Fin m → Fin n`. -/
noncomputable def fiberSizes {m n : ℕ} (f : Fin m → Fin n) : Fin n → ℕ :=
  fun j => Fintype.card { x : Fin m // f x = j }

/-- Every `f : Fin m → Fin n` factors as `projOfSizes n (fiberSizes f) ∘ e` for a bijection `e`. -/
noncomputable def factorEquiv {m n : ℕ} (f : Fin m → Fin n) :
    Fin m ≃ Fin (sumFin n (fiberSizes f)) :=
  let e1 : Fin m ≃ Σ j : Fin n, { x : Fin m // f x = j } :=
    { toFun := fun x => ⟨f x, ⟨x, rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨j, ⟨x, hx⟩⟩ => by subst hx; rfl }
  let e2 : (Σ j : Fin n, { x : Fin m // f x = j }) ≃ Σ j : Fin n, Fin (fiberSizes f j) :=
    Equiv.sigmaCongrRight (fun j => Fintype.equivFin { x : Fin m // f x = j })
  (e1.trans e2).trans (finSigmaEquiv n (fiberSizes f))

theorem projOfSizes_factorEquiv {m n : ℕ} (f : Fin m → Fin n) (x : Fin m) :
    projOfSizes n (fiberSizes f) (factorEquiv f x) = f x := by
  dsimp only [projOfSizes, factorEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

/-- Uniqueness of fiber sizes: if `projOfSizes n d ∘ e = f`, then `d = fiberSizes f`. -/
theorem eq_fiberSizes_of_proj {m n : ℕ} (f : Fin m → Fin n) (d : Fin n → ℕ)
    (e : Fin m ≃ Fin (sumFin n d)) (h : ∀ x, projOfSizes n d (e x) = f x) :
    d = fiberSizes f := by
  funext j
  dsimp only [fiberSizes]
  symm
  rw [← Fintype.card_fin (d j)]
  apply Fintype.card_congr
  have hSigmaReconstruct : ∀ (p : Σ k : Fin n, Fin (d k)) (hp : p.1 = j),
      (⟨j, Fin.cast (congrArg d hp) p.2⟩ : Σ k : Fin n, Fin (d k)) = p := by
    intro ⟨k, s⟩ hp
    dsimp only at hp
    subst hp; rfl
  exact
    { toFun := fun ⟨x, hx⟩ =>
        let p := (finSigmaEquiv n d).symm (e x)
        have hp : p.1 = j := by simpa [p, projOfSizes] using (h x).trans hx
        Fin.cast (congrArg d hp) p.2
      invFun := fun t =>
        ⟨e.symm (finSigmaEquiv n d ⟨j, t⟩), by
          rw [← h, Equiv.apply_symm_apply, projOfSizes_finSigmaEquiv]⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hEq := hSigmaReconstruct ((finSigmaEquiv n d).symm (e x))
          (by simpa [projOfSizes] using (h x).trans hx)
        dsimp only
        rw [hEq, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      right_inv := fun t => by
        apply Fin.ext
        rw [Fin.val_cast, Equiv.apply_symm_apply, Equiv.symm_apply_apply] }

/-- Action of `FinSetPROP.elim M` on a morphism `f : Fin m → Fin n`. -/
noncomputable def elimMap {P : PROP.{u}} (M : CommMonInPROP P) {m n : ℕ} (f : Fin m → Fin n) :
    P.Hom m n :=
  P.comp (PermPROP.elimMap P (factorEquiv f)) (tensorMergeN M n (fiberSizes f))

/-- Any factorization `f = projOfSizes n d ∘ e` computes `elimMap M f`. -/
theorem elimMap_eq_of_factor {P : PROP.{u}} (M : CommMonInPROP P) {m n : ℕ}
    (f : Fin m → Fin n) (d : Fin n → ℕ) (e : Fin m ≃ Fin (sumFin n d))
    (h : ∀ x, projOfSizes n d (e x) = f x) :
    elimMap M f = P.comp (PermPROP.elimMap P e) (tensorMergeN M n d) := by
  have hd : d = fiberSizes f := eq_fiberSizes_of_proj f d e h
  subst hd
  apply perm_comp_tensorMergeN_eq_of_proj_eq
  intro x
  rw [projOfSizes_factorEquiv, h]

theorem elimMap_perm {P : PROP.{u}} (M : CommMonInPROP P) {m n : ℕ} (e : Fin m ≃ Fin n) :
    elimMap M (e : Fin m → Fin n) = PermPROP.elimMap P e := by
  have h1 : ∀ n : ℕ, sumFin n (fun _ => 1) = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => change sumFin n (fun _ => 1) + 1 = n + 1; omega
  have ht1 : ∀ n : ℕ, tensorMergeN M n (fun _ => 1) = homCast (h1 n).symm rfl (P.id n) := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      dsimp only [sumFin, tensorMergeN]
      rw [ih, mergeN_one, PermPROP.homCast_tensor_left, P.tensor_id]
  have hproj1 : ∀ (n : ℕ) (x : Fin (sumFin n (fun _ => 1))),
      projOfSizes n (fun _ => 1) x = Fin.cast (h1 n) x := by
    intro n; induction n with
    | zero => intro x; exact x.elim0
    | succ n ih =>
      intro x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [projOfSizes_succ_castAdd, ih]
        apply Fin.ext
        rw [Fin.val_castSucc, Fin.val_cast]
        exact (Fin.val_cast (h1 (n + 1)) (Fin.castAdd 1 i)).symm
      · rw [projOfSizes_succ_natAdd]
        apply Fin.ext
        have hj : j = 0 := Fin.eq_zero j
        subst hj
        rw [Fin.val_last]
        have hv : (Fin.cast (h1 (n + 1)) (Fin.natAdd (sumFin n (fun _ => 1)) 0)).val =
            sumFin n (fun _ => 1) + 0 := Fin.val_cast (h1 (n + 1)) _
        rw [hv, Nat.add_zero, h1 n]
  let e' : Fin m ≃ Fin (sumFin n (fun _ => 1)) :=
    e.trans (Equiv.cast (congrArg Fin (h1 n).symm))
  rw [elimMap_eq_of_factor M (e : Fin m → Fin n) (fun _ => 1) e' (by
    intro x
    rw [hproj1]
    apply Fin.ext
    dsimp only [e', Equiv.trans_apply]
    rw [equiv_cast_fin_apply (h1 n).symm]; simp)]
  rw [ht1, elimMap_trans, elimMap_cast P (h1 n).symm, P.assoc, PermPROP.homCast_comp, P.id_comp,
    homCast_rfl, P.comp_id]

theorem elimMap_tensorMergeN {P : PROP.{u}} (M : CommMonInPROP P) (n : ℕ) (d : Fin n → ℕ) :
    elimMap M (projOfSizes n d) = tensorMergeN M n d := by
  rw [elimMap_eq_of_factor M (projOfSizes n d) d (Equiv.refl _) (fun _ => rfl),
    elimMap_refl, P.id_comp]

private theorem projOfSizes_cast {a b : ℕ} (h : a = b) (f : Fin b → ℕ)
    (x : Fin (sumFin a (fun k => f (Fin.cast h k)))) :
    projOfSizes b f (Fin.cast (sumFin_cast h f) x) =
      Fin.cast h (projOfSizes a (fun k => f (Fin.cast h k)) x) := by
  subst h; rfl

/-- **Universal Property (Initiality) of `FinSetPROP`**: for any commutative monoid `M` in a
PROP `P`, there is a canonical `PROPFunctor FinSetPROP P` sending `merge2 ↦ M.μ` and
`unit0 ↦ M.η`. -/
noncomputable def elim {P : PROP.{u}} (M : CommMonInPROP P) : PROPFunctor FinSetPROP P where
  map f := elimMap M f
  map_id n := by
    change elimMap M (Equiv.refl (Fin n) : Fin n → Fin n) = P.id n
    rw [elimMap_perm, elimMap_refl]
  map_comp {m n k} (f : Fin m → Fin n) (g : Fin n → Fin k) := by
    let df := fiberSizes f
    let ef := factorEquiv f
    let dg := fiberSizes g
    let eg := factorEquiv g
    have hnk : n = sumFin k dg := by simpa using Fintype.card_congr eg
    let σ : Equiv.Perm (Fin n) := eg.trans (Equiv.cast (congrArg Fin hnk.symm))
    let d1 : Fin (sumFin k dg) → ℕ := fun x => (df ∘ σ.symm) (Fin.cast hnk.symm x)
    obtain ⟨eComp, hprojComp, hcomp⟩ := tensorMergeN_comp_tensorMergeN M dg d1
    have hsum1 : sumFin n (df ∘ σ.symm) = sumFin (sumFin k dg) d1 :=
      (sumFin_cast hnk.symm (df ∘ σ.symm)).symm
    let eCast1 : Fin (sumFin n (df ∘ σ.symm)) ≃ Fin (sumFin (sumFin k dg) d1) :=
      Equiv.cast (congrArg Fin hsum1)
    let eTotal :
        Fin m ≃ Fin (sumFin k (fun y => sumFin (dg y) (fun t => d1 (finSigmaEquiv k dg ⟨y, t⟩)))) :=
      ((ef.trans (blockPermEquiv df σ)).trans eCast1).trans eComp
    have hfac : ∀ x : Fin m,
        projOfSizes k (fun y => sumFin (dg y) (fun t => d1 (finSigmaEquiv k dg ⟨y, t⟩)))
          (eTotal x) = g (f x) := by
      intro x
      dsimp only [eTotal, Equiv.trans_apply]
      rw [hprojComp]
      have hcastProj : projOfSizes (sumFin k dg) d1 (eCast1 (blockPermEquiv df σ (ef x))) =
          Fin.cast hnk (projOfSizes n (df ∘ σ.symm) (blockPermEquiv df σ (ef x))) := by
        have h := projOfSizes_cast hnk.symm (df ∘ σ.symm)
          (eCast1 (blockPermEquiv df σ (ef x)))
        have hy : Fin.cast (sumFin_cast hnk.symm (df ∘ σ.symm))
            (eCast1 (blockPermEquiv df σ (ef x))) = blockPermEquiv df σ (ef x) := by
          apply Fin.ext
          dsimp only [eCast1]; rw [equiv_cast_fin_apply hsum1]; simp
        rw [hy] at h
        apply Fin.ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_cast] at hv ⊢
        exact hv.symm
      rw [hcastProj, projOfSizes_blockPermEquiv, projOfSizes_factorEquiv]
      have hσ : Fin.cast hnk (σ (f x)) = eg (f x) := by
        apply Fin.ext
        dsimp only [σ, Equiv.trans_apply]
        rw [Fin.val_cast, equiv_cast_fin_apply hnk.symm, Fin.val_cast]
      rw [hσ, projOfSizes_factorEquiv]
    change elimMap M (fun x => g (f x)) = P.comp (elimMap M f) (elimMap M g)
    rw [elimMap_eq_of_factor M (fun x => g (f x)) _ eTotal hfac]
    change P.comp (PermPROP.elimMap P eTotal) _ =
      P.comp (P.comp (PermPROP.elimMap P ef) (tensorMergeN M n df))
        (P.comp (PermPROP.elimMap P eg) (tensorMergeN M k dg))
    have heg : eg = σ.trans (Equiv.cast (congrArg Fin hnk)) := by
      ext x
      dsimp only [σ, Equiv.trans_apply]
      rw [equiv_cast_fin_apply hnk, equiv_cast_fin_apply hnk.symm, Fin.val_cast, Fin.val_cast]
    have hcastStep : P.comp (tensorMergeN M n (df ∘ σ.symm))
        (PermPROP.elimMap P (Equiv.cast (congrArg Fin hnk))) =
        P.comp (PermPROP.elimMap P eCast1) (tensorMergeN M (sumFin k dg) d1) := by
      rw [elimMap_cast P hnk, elimMap_cast P hsum1]
      have hL : ∀ {a b c : ℕ} (h : b = c) (u : P.Hom a b),
          P.comp u (homCast rfl h (P.id b)) = homCast rfl h u := by
        rintro a b _ rfl u; exact P.comp_id u
      have hR : ∀ {a b c : ℕ} (h : a = b) (u : P.Hom b c),
          P.comp (homCast rfl h (P.id a)) u = homCast h.symm rfl u := by
        rintro a _ c rfl u; exact P.id_comp u
      rw [hL, hR]
      have htc := tensorMergeN_cast M hnk.symm (df ∘ σ.symm)
      rw [← htc, homCast_trans]
    have hmid : P.comp (tensorMergeN M n df)
        (P.comp (PermPROP.elimMap P eg) (tensorMergeN M k dg)) =
        P.comp (PermPROP.elimMap P (blockPermEquiv df σ))
          (P.comp (PermPROP.elimMap P eCast1)
            (P.comp (tensorMergeN M (sumFin k dg) d1) (tensorMergeN M k dg))) := by
      rw [heg, elimMap_trans, P.assoc, ← P.assoc (tensorMergeN M n df), tensorMergeN_comp_permHom,
        P.assoc, ← P.assoc (tensorMergeN M n (df ∘ σ.symm)), hcastStep, P.assoc]
    conv_rhs => rw [P.assoc, hmid, hcomp]
    dsimp only [eTotal]
    rw [elimMap_trans, elimMap_trans, elimMap_trans]
    simp only [P.assoc]
  map_tensor {m₁ n₁ m₂ n₂} (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) := by
    let d₁ := fiberSizes f₁
    let d₂ := fiberSizes f₂
    let e₁ := factorEquiv f₁
    let e₂ := factorEquiv f₂
    let d : Fin (n₁ + n₂) → ℕ := Fin.addCases d₁ d₂
    have hd1_eq : (fun i : Fin n₁ => d (Fin.castAdd n₂ i)) = d₁ := by funext i; simp [d]
    have hd2_eq : (fun j : Fin n₂ => d (Fin.natAdd n₁ j)) = d₂ := by funext j; simp [d]
    have hsum : sumFin n₁ d₁ + sumFin n₂ d₂ = sumFin (n₁ + n₂) d := by
      rw [sumFin_add, hd1_eq, hd2_eq]
    let eCast : Fin (sumFin n₁ d₁ + sumFin n₂ d₂) ≃ Fin (sumFin (n₁ + n₂) d) :=
      Equiv.cast (congrArg Fin hsum)
    let e : Fin (m₁ + m₂) ≃ Fin (sumFin (n₁ + n₂) d) :=
      (finEquivTensor e₁ e₂).trans eCast
    have hfac : ∀ x : Fin (m₁ + m₂), projOfSizes (n₁ + n₂) d (e x) = finFunTensor f₁ f₂ x := by
      intro x
      have hadd := tensorMergeN_add FinSetPROP.commMon n₁ n₂ d
      have hx := congrFun hadd (e x)
      let g1 : Fin (sumFin n₁ (fun i => d (Fin.castAdd n₂ i))) → Fin n₁ :=
        tensorMergeN FinSetPROP.commMon n₁ (fun i => d (Fin.castAdd n₂ i))
      let g2 : Fin (sumFin n₂ (fun j => d (Fin.natAdd n₁ j))) → Fin n₂ :=
        tensorMergeN FinSetPROP.commMon n₂ (fun j => d (Fin.natAdd n₁ j))
      change (tensorMergeN FinSetPROP.commMon (n₁ + n₂) d : Fin _ → Fin _) (e x) =
        homCast (Hom := fun a b => Fin a → Fin b) (sumFin_add n₁ n₂ d).symm rfl
          (finFunTensor g1 g2) (e x) at hx
      rw [tensorMergeN_finSetPROP, homCast_finFun, Fin.cast_refl] at hx
      dsimp only [id_eq] at hx
      rw [hx]
      have hex : ∀ y : Fin (m₁ + m₂),
          (Fin.cast (sumFin_add n₁ n₂ d) (e y)).val = (finEquivTensor e₁ e₂ y).val := by
        intro y
        dsimp only [e, eCast, Equiv.trans_apply]
        rw [Fin.val_cast, equiv_cast_fin_apply hsum, Fin.val_cast]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [finFunTensor_apply_castAdd]
        have hpos : Fin.cast (sumFin_add n₁ n₂ d) (e (Fin.castAdd m₂ i)) =
            Fin.castAdd _ (Fin.cast (congrArg (sumFin n₁) hd1_eq.symm) (e₁ i)) := by
          apply Fin.ext; rw [hex, finEquivTensor_apply_castAdd]; simp
        rw [hpos, finFunTensor_apply_castAdd]
        congr 1
        dsimp only [g1]
        rw [tensorMergeN_finSetPROP]
        have hcp : ∀ (u₁ u₂ : Fin n₁ → ℕ) (hu : u₁ = u₂) (z : Fin (sumFin n₁ u₁)),
            projOfSizes n₁ u₂ (Fin.cast (congrArg (sumFin n₁) hu) z) = projOfSizes n₁ u₁ z := by
          rintro u₁ _ rfl z; rfl
        rw [hcp _ _ hd1_eq.symm, projOfSizes_factorEquiv]
      · rw [finFunTensor_apply_natAdd]
        have hpos : Fin.cast (sumFin_add n₁ n₂ d) (e (Fin.natAdd m₁ j)) =
            Fin.natAdd _ (Fin.cast (congrArg (sumFin n₂) hd2_eq.symm) (e₂ j)) := by
          apply Fin.ext
          rw [hex, finEquivTensor_apply_natAdd]
          simp only [Fin.val_natAdd, Fin.val_cast, hd1_eq]
          rfl
        rw [hpos, finFunTensor_apply_natAdd]
        congr 1
        dsimp only [g2]
        rw [tensorMergeN_finSetPROP]
        have hcp : ∀ (u₁ u₂ : Fin n₂ → ℕ) (hu : u₁ = u₂) (z : Fin (sumFin n₂ u₁)),
            projOfSizes n₂ u₂ (Fin.cast (congrArg (sumFin n₂) hu) z) = projOfSizes n₂ u₁ z := by
          rintro u₁ _ rfl z; rfl
        rw [hcp _ _ hd2_eq.symm, projOfSizes_factorEquiv]
    change elimMap M (finFunTensor f₁ f₂) = P.tensor (elimMap M f₁) (elimMap M f₂)
    rw [elimMap_eq_of_factor M (finFunTensor f₁ f₂) d e hfac]
    change P.comp (PermPROP.elimMap P ((finEquivTensor e₁ e₂).trans eCast)) (tensorMergeN M _ d) =
      P.tensor (P.comp (PermPROP.elimMap P e₁) (tensorMergeN M n₁ d₁))
        (P.comp (PermPROP.elimMap P e₂) (tensorMergeN M n₂ d₂))
    rw [elimMap_trans, elimMap_tensor, P.assoc, ← P.tensor_comp]
    congr 1
    rw [tensorMergeN_add M n₁ n₂ d, elimMap_cast P hsum, tensorMergeN_congr M hd1_eq,
      tensorMergeN_congr M hd2_eq, PermPROP.homCast_tensor, homCast_trans]
    have hcompId : ∀ {a b c : ℕ} (hab : a = b) (u : P.Hom a c),
        P.comp (homCast rfl hab (P.id a)) (homCast hab rfl u) = u := by
      rintro a _ c rfl u; exact P.id_comp u
    exact hcompId hsum (P.tensor (tensorMergeN M n₁ d₁) (tensorMergeN M n₂ d₂))
  map_braid m n := by
    change elimMap M (finEquivBraid m n : Fin (m + n) → Fin (n + m)) = P.braid m n
    rw [elimMap_perm, elimMap_braid]

@[simp]
theorem elim_map_merge2 {P : PROP.{u}} (M : CommMonInPROP P) :
    (elim M).map merge2 = M.μ := by
  have h : (merge2 : Fin 2 → Fin 1) = projOfSizes 1 (fun _ => 2) := by
    funext x
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  have htm : elimMap M (projOfSizes 1 (fun _ => 2) : Fin 2 → Fin 1) =
      P.tensor (P.id 0) (mergeN M 2) := elimMap_tensorMergeN M 1 (fun _ => 2)
  have hzl : (P.tensor (P.id 0) (mergeN M 2) : P.Hom 2 1) = M.μ := by
    rw [mergeN_two]
    simpa only [homCast_rfl] using P.tensor_zero_left M.μ
  change elimMap M (merge2 : Fin 2 → Fin 1) = M.μ
  rw [h]
  exact htm.trans hzl

@[simp]
theorem elim_map_unit0 {P : PROP.{u}} (M : CommMonInPROP P) :
    (elim M).map unit0 = M.η := by
  have h : (unit0 : Fin 0 → Fin 1) = projOfSizes 1 (fun _ => 0) := by
    funext x; exact x.elim0
  have htm : elimMap M (projOfSizes 1 (fun _ => 0) : Fin 0 → Fin 1) =
      P.tensor (P.id 0) (mergeN M 0) := elimMap_tensorMergeN M 1 (fun _ => 0)
  have hzl : (P.tensor (P.id 0) (mergeN M 0) : P.Hom 0 1) = M.η := by
    rw [mergeN_zero]
    simpa only [homCast_rfl] using P.tensor_zero_left M.η
  change elimMap M (unit0 : Fin 0 → Fin 1) = M.η
  rw [h]
  exact htm.trans hzl

/-- **Generator induction principle for `FinSetPROP`**: any property of `FinSetPROP` morphisms
that holds for permutations, `merge2`, and `unit0`, and is closed under `comp` and `tensor`,
holds for every morphism in `FinSetPROP`. -/
theorem induction_gen (Q : ∀ {m n : ℕ}, FinSetPROP.Hom m n → Prop)
    (hperm : ∀ {m n : ℕ} (e : Fin m ≃ Fin n), Q (e : Fin m → Fin n))
    (hmerge2 : Q merge2)
    (hunit0 : Q unit0)
    (hcomp : ∀ {l m n : ℕ} {f : FinSetPROP.Hom l m} {g : FinSetPROP.Hom m n},
      Q f → Q g → Q (FinSetPROP.comp f g))
    (htensor : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : FinSetPROP.Hom m₁ n₁} {g : FinSetPROP.Hom m₂ n₂},
      Q f → Q g → Q (FinSetPROP.tensor f g)) :
    ∀ {m n : ℕ} (f : FinSetPROP.Hom m n), Q f := by
  have hid : ∀ n : ℕ, Q (FinSetPROP.id n) := fun n => hperm (Equiv.refl (Fin n))
  have hmerge : ∀ k : ℕ, Q (mergeN FinSetPROP.commMon k) := by
    intro k
    induction k with
    | zero => exact hunit0
    | succ k ih => exact hcomp (htensor ih (hid 1)) hmerge2
  have htensorMerge : ∀ (n : ℕ) (d : Fin n → ℕ),
      Q (projOfSizes n d : FinSetPROP.Hom (sumFin n d) n) := by
    intro n
    induction n with
    | zero =>
      intro d
      have h : (projOfSizes 0 d : FinSetPROP.Hom (sumFin 0 d) 0) = FinSetPROP.id 0 := by
        funext x; exact x.elim0
      rw [h]
      exact hid 0
    | succ n ih =>
      intro d
      rw [← tensorMergeN_finSetPROP]
      change Q (FinSetPROP.tensor
        (tensorMergeN FinSetPROP.commMon n (fun i => d i.castSucc))
        (mergeN FinSetPROP.commMon (d (Fin.last n))))
      rw [tensorMergeN_finSetPROP]
      exact htensor (ih _) (hmerge _)
  intro m n f
  let f' : Fin m → Fin n := f
  let e : FinSetPROP.Hom m (sumFin n (fiberSizes f')) := (factorEquiv f' : Fin m → Fin _)
  let p : FinSetPROP.Hom (sumFin n (fiberSizes f')) n := projOfSizes n (fiberSizes f')
  have hfac : f = FinSetPROP.comp e p := by
    funext x
    exact (projOfSizes_factorEquiv f' x).symm
  rw [hfac]
  exact hcomp (hperm (factorEquiv f')) (htensorMerge n (fiberSizes f'))

/-- **Uniqueness**: `FinSetPROP.elim M` is the unique `PROPFunctor FinSetPROP P` sending
`merge2 ↦ M.μ` and `unit0 ↦ M.η`. -/
theorem elim_unique {P : PROP.{u}} (M : CommMonInPROP P)
    (F : PROPFunctor FinSetPROP P)
    (hμ : F.map merge2 = M.μ) (hη : F.map unit0 = M.η) :
    F = elim M := by
  have hperm : ∀ {m n : ℕ} (e : Fin m ≃ Fin n),
      F.map (e : Fin m → Fin n) = PermPROP.elimMap P e := by
    let Fp : PROPFunctor PermPROP P := (PermPROP.elim FinSetPROP).comp F
    have hFp : Fp = PermPROP.elim P := PermPROP.elim_unique P Fp
    intro m n e
    have h := congrArg (fun G : PROPFunctor PermPROP P => G.map e) hFp
    change F.map (PermPROP.elimMap FinSetPROP e) = PermPROP.elimMap P e at h
    rwa [permPROP_elim_finSetPROP_map] at h
  ext m n f
  refine induction_gen (fun {a b} g => F.map g = (elim M).map g)
    (fun e => by
      rw [hperm e]
      exact (elimMap_perm M e).symm)
    (by rw [hμ, elim_map_merge2])
    (by rw [hη, elim_map_unit0])
    (fun hf hg => by rw [F.map_comp, (elim M).map_comp, hf, hg])
    (fun hf hg => by rw [F.map_tensor, (elim M).map_tensor, hf, hg]) f

end FinSetPROP

/-! ### Universal Property (Initiality) of `FinSetOpPROP` -/

namespace FinSetOpPROP

/-- **Generator induction principle for `FinSetOpPROP`**: any property of `FinSetOpPROP` morphisms
that holds for permutations, `split2`, and `counit0`, and is closed under `comp` and `tensor`,
holds for every morphism in `FinSetOpPROP`. -/
theorem induction_gen (Q : ∀ {m n : ℕ}, FinSetOpPROP.Hom m n → Prop)
    (hperm : ∀ {m n : ℕ} (e : Fin m ≃ Fin n),
      Q (e.symm : Fin n → Fin m))
    (hsplit2 : Q split2)
    (hcounit0 : Q counit0)
    (hcomp : ∀ {l m n : ℕ} {f : FinSetOpPROP.Hom l m} {g : FinSetOpPROP.Hom m n},
      Q f → Q g → Q (FinSetOpPROP.comp f g))
    (htensor : ∀ {m₁ n₁ m₂ n₂ : ℕ} {f : FinSetOpPROP.Hom m₁ n₁} {g : FinSetOpPROP.Hom m₂ n₂},
      Q f → Q g → Q (FinSetOpPROP.tensor f g)) :
    ∀ {m n : ℕ} (f : FinSetOpPROP.Hom m n), Q f := by
  intro m n f
  exact FinSetPROP.induction_gen (fun {a b} g => Q (g : FinSetOpPROP.Hom b a))
    (fun e => hperm e.symm)
    hsplit2
    hcounit0
    (fun hf hg => hcomp hg hf)
    (fun hf hg => htensor hf hg) f

/-- **Universal Property (Initiality) of `FinSetOpPROP`**: for any commutative comonoid `C` in
a PROP `P`, there is a canonical `PROPFunctor FinSetOpPROP P` sending `split2 ↦ C.δ` and
`counit0 ↦ C.ε`. -/
noncomputable def elim {P : PROP.{u}} (C : CommComonInPROP P) : PROPFunctor FinSetOpPROP P :=
  (FinSetPROP.elim C.toOp).op

@[simp]
theorem elim_map_split2 {P : PROP.{u}} (C : CommComonInPROP P) :
    (elim C).map split2 = C.δ :=
  FinSetPROP.elim_map_merge2 C.toOp

@[simp]
theorem elim_map_counit0 {P : PROP.{u}} (C : CommComonInPROP P) :
    (elim C).map counit0 = C.ε :=
  FinSetPROP.elim_map_unit0 C.toOp

/-- **Uniqueness**: `FinSetOpPROP.elim C` is the unique `PROPFunctor FinSetOpPROP P` sending
`split2 ↦ C.δ` and `counit0 ↦ C.ε`. -/
theorem elim_unique {P : PROP.{u}} (C : CommComonInPROP P)
    (F : PROPFunctor FinSetOpPROP P)
    (hδ : F.map split2 = C.δ) (hε : F.map counit0 = C.ε) :
    F = elim C := by
  have hop : F.op = FinSetPROP.elim C.toOp :=
    FinSetPROP.elim_unique C.toOp F.op hδ hε
  ext m n f
  exact congrArg (fun G : PROPFunctor FinSetPROP P.op => G.map f) hop

end FinSetOpPROP

end CoherenceTheorems
