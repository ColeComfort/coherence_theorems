/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Quotient
public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Coherence.FreeTracedBij

/-!
# Self-Dual PROPs, the Brauer PROP, and Self-Dual Compact Closed Coherence

Formalizes monochrome self-dual (dagger) compact closed PROPs (`SelfDualPROP`,
`SelfDualDaggerPROP`), bridges them to `SelfDualCompactCategory` and
`SelfDualDaggerCompactCategory`, constructs the free self-dual dagger compact closed PROP
`BrauerPROP` (Brauer diagrams = fixed-point-free involutions paired with scalar loop counts),
and proves its universal property (`BrauerPROP.elim`, `BrauerPROP.elim_unique`,
`BrauerPROP.elimDagger`).

## Design Highlights
* **Constructive terminating composition**: `BrauerDiagram.comp` glues `d₁ : BrauerDiagram m k`
  and `d₂ : BrauerDiagram k l` into an involution-with-flip bijection on
  `Fin (m + l) ⊕ Fin (k + k)` and delegates path-following and cycle counting directly to
  `FreeTracedBij.traceEquiv` and `FreeTracedBij.countCycles`. A single palindrome lemma
  `no_uPath_flip` proves both fixed-point-freeness of `comp` and evenness of `countCycles`
  (`newLoops = countCycles / 2`), and associativity follows cleanly from `FreeTracedBij`'s
  vanishing-tensor and sliding laws.
* **Self-Dual Brauer Coherence**: Every `d : BrauerDiagram m n` factors into permutations,
  parallel caps, scalar loops, and parallel cups, with hyperoctahedral invariance proved via
  `PermPROP.perm_induction_adjSwap`. This yields the canonical `PROPFunctor` `BrauerPROP.elim P`,
  its uniqueness `BrauerPROP.elim_unique`, and dagger preservation `BrauerPROP.elimDagger D`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory ExactPairing

namespace CoherenceTheorems

/-! ### Self-Dual PROPs and Self-Dual Dagger PROPs -/

/-- A monochrome self-dual compact closed PROP: a `PROP` equipped with a generating cup
`0 ⟶ 2` and cap `2 ⟶ 0` satisfying the two snake equations and cup symmetry. -/
class SelfDualPROP (P : PROP.{u}) where
  /-- The generating cup `0 ⟶ 2`. -/
  cup : P.Hom 0 2
  /-- The generating cap `2 ⟶ 0`. -/
  cap : P.Hom 2 0
  /-- Left snake equation: `(id 1 ⊗ cup) ≫ (cap ⊗ id 1) = id 1`. -/
  cup_cap : P.comp (P.tensor (P.id 1) cup : P.Hom 1 3) (P.tensor cap (P.id 1) : P.Hom 3 1) = P.id 1
  /-- Right snake equation: `(cup ⊗ id 1) ≫ (id 1 ⊗ cap) = id 1`. -/
  cap_cup : P.comp (P.tensor cup (P.id 1) : P.Hom 1 3) (P.tensor (P.id 1) cap : P.Hom 3 1) = P.id 1
  /-- Cup symmetry: `cup ≫ braid 1 1 = cup`. -/
  cup_symm : P.comp cup (P.braid 1 1) = cup

/-- A self-dual dagger PROP: a `DaggerPROP` with a `SelfDualPROP` structure where `cup† = cap`. -/
class SelfDualDaggerPROP (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] : Prop where
  dagger_cup : D.dagger (SelfDualPROP.cup (P := D.toPROP)) = SelfDualPROP.cap

namespace SelfDualDaggerPROP

variable (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D]

theorem dagger_cup_eq : D.dagger (SelfDualPROP.cup (P := D.toPROP)) = SelfDualPROP.cap :=
  SelfDualDaggerPROP.dagger_cup

theorem dagger_cap_eq : D.dagger (SelfDualPROP.cap (P := D.toPROP)) = SelfDualPROP.cup := by
  rw [← dagger_cup_eq, D.dagger_dagger]

end SelfDualDaggerPROP

namespace SelfDualPROP

variable (P : PROP.{u}) [SelfDualPROP P]

/-- Symmetry of the cap follows automatically from `cup_symm` and the snake equations. -/
theorem cap_symm : P.comp (P.braid 1 1) (cap (P := P)) = cap (P := P) := by
  let _ : ExactPairing (⟨1⟩ : P.Obj) ⟨1⟩ :=
    { coevaluation' := cup (P := P)
      evaluation' := cap (P := P)
      coevaluation_evaluation' := by
        have h : (⟨1⟩ : P.Obj) ◁ (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ≫
            (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).inv ≫
            (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj) ▷ (⟨1⟩ : P.Obj) =
            P.comp (P.tensor (P.id 1) cup : P.Hom 1 3) (P.tensor cap (P.id 1) : P.Hom 3 1) := by
          simp only [PROP.associator_eqToIso, eqToIso.inv, eqToHom_refl]
          change _ ≫ (𝟙 (⟨3⟩ : P.Obj) ≫ _) = _
          rw [Category.id_comp]
          rfl
        rw [h, cup_cap]
        simp [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso]
        rfl
      evaluation_coevaluation' := by
        have h : (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ▷ (⟨1⟩ : P.Obj) ≫
            (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
            (⟨1⟩ : P.Obj) ◁ (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj) =
            P.comp (P.tensor cup (P.id 1) : P.Hom 1 3) (P.tensor (P.id 1) cap : P.Hom 3 1) := by
          simp only [PROP.associator_eqToIso, eqToIso.hom, eqToHom_refl, Category.id_comp]
          rfl
        rw [h, cap_cup]
        simp [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso]
        rfl }
  apply (tensorLeftHomEquiv (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩ (𝟙_ P.Obj)).injective
  have hswap : ((cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ≫
        (β_ (⟨1⟩ : P.Obj) ⟨1⟩).inv) ▷ (⟨1⟩ : P.Obj) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ : P.Obj) ◁ ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫
        (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj)) =
      (λ_ (⟨1⟩ : P.Obj)).hom ≫ (ρ_ (⟨1⟩ : P.Obj)).inv :=
    (BraidedCategory.exactPairing_swap (⟨1⟩ : P.Obj) ⟨1⟩).evaluation_coevaluation'
  have hcup : (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ≫
      (β_ (⟨1⟩ : P.Obj) ⟨1⟩).inv = cup (P := P) := cup_symm (P := P)
  rw [hcup] at hswap
  change (λ_ (⟨1⟩ : P.Obj)).inv ≫
      (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ▷ (⟨1⟩ : P.Obj) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ : P.Obj) ◁ ((β_ (⟨1⟩ : P.Obj) ⟨1⟩).hom ≫
        (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj)) =
    (λ_ (⟨1⟩ : P.Obj)).inv ≫
      (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ▷ (⟨1⟩ : P.Obj) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ : P.Obj) ◁ (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj)
  rw [hswap]
  have hcc : (cup (P := P) : 𝟙_ P.Obj ⟶ (⟨1⟩ : P.Obj) ⊗ ⟨1⟩) ▷ (⟨1⟩ : P.Obj) ≫
      (α_ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩).hom ≫
      (⟨1⟩ : P.Obj) ◁ (cap (P := P) : (⟨1⟩ : P.Obj) ⊗ ⟨1⟩ ⟶ 𝟙_ P.Obj) =
      (λ_ (⟨1⟩ : P.Obj)).hom ≫ (ρ_ (⟨1⟩ : P.Obj)).inv :=
    ExactPairing.evaluation_coevaluation' (X := (⟨1⟩ : P.Obj)) (Y := ⟨1⟩)
  rw [hcc]

/-! ### Parallel Cups, Caps, Scalar Loops, and Hyperoctahedral Invariance -/

/-- The scalar loop morphism `cup ≫ cap : 0 ⟶ 0`. -/
def loop : P.Hom 0 0 := P.comp cup cap

/-- `l`-fold composition of scalar loops `0 ⟶ 0`. -/
def loopPow : ℕ → P.Hom 0 0
  | 0 => P.id 0
  | l + 1 => P.comp (loopPow l) (loop P)

theorem loopPow_add (a b : ℕ) :
    P.comp (loopPow P a) (loopPow P b) = loopPow P (a + b) := by
  induction b with
  | zero => simp [loopPow, P.comp_id]
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [loopPow, ← P.assoc, ih]

theorem loopPow_tensor (a b : ℕ) :
    P.tensor (loopPow P a) (loopPow P b) = loopPow P (a + b) := by
  have h1 : P.tensor (loopPow P a) (loopPow P b) =
      P.comp (P.tensor (loopPow P a) (P.id 0)) (P.tensor (P.id 0) (loopPow P b)) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have h2 : P.tensor (loopPow P a) (P.id 0) = loopPow P a := by
    simpa [homCast_rfl] using P.tensor_zero_right (loopPow P a)
  have h3 : P.tensor (P.id 0) (loopPow P b) = loopPow P b := by
    simpa [homCast_rfl] using P.tensor_zero_left (loopPow P b)
  rw [h1, h2, h3, loopPow_add]

omit [SelfDualPROP P] in
/-- Any scalar `s : P.Hom 0 0` slides freely across any morphism `f : P.Hom m n`. -/
theorem scalar_comm_left {m n : ℕ} (s : P.Hom 0 0) (f : P.Hom m n) :
    P.comp (homCast (Nat.zero_add m) (Nat.zero_add m) (P.tensor s (P.id m))) f =
      P.comp f (homCast (Nat.zero_add n) (Nat.zero_add n) (P.tensor s (P.id n))) := by
  have hL : P.comp (homCast (Nat.zero_add m) (Nat.zero_add m) (P.tensor s (P.id m))) f =
      homCast (Nat.zero_add m) (Nat.zero_add n) (P.tensor s f) := by
    have hf := P.tensor_zero_left f
    conv_lhs => rw [← hf]
    rw [PermPROP.homCast_comp, P.tensor_comp, P.comp_id, P.id_comp]
  have hR : P.comp f (homCast (Nat.zero_add n) (Nat.zero_add n) (P.tensor s (P.id n))) =
      homCast (Nat.zero_add m) (Nat.zero_add n) (P.tensor s f) := by
    have hf := P.tensor_zero_left f
    conv_lhs => rw [← hf]
    rw [PermPROP.homCast_comp, P.tensor_comp, P.id_comp, P.comp_id]
  exact hL.trans hR.symm

/-- Parallel adjacent cups `cups P k : P.Hom 0 (k + k)`, pairing `2i` with `2i + 1`. -/
def cups : ∀ k : ℕ, P.Hom 0 (k + k)
  | 0 => P.id 0
  | k + 1 =>
    homCast (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
      (P.tensor (cups k) (cup (P := P)))

/-- Parallel adjacent caps `caps P k : P.Hom (k + k) 0`, pairing `2i` with `2i + 1`. -/
def caps : ∀ k : ℕ, P.Hom (k + k) 0
  | 0 => P.id 0
  | k + 1 =>
    homCast (by omega : (k + k) + 2 = (k + 1) + (k + 1)) (Nat.add_zero 0)
      (P.tensor (caps k) (cap (P := P)))

theorem cups_add (a b : ℕ) :
    homCast (Nat.add_zero 0) (by omega : (a + a) + (b + b) = (a + b) + (a + b))
      (P.tensor (cups P a) (cups P b)) = cups P (a + b) := by
  induction b with
  | zero =>
    change homCast _ _ (P.tensor (cups P a) (P.id 0)) = cups P a
    simpa using P.tensor_zero_right (cups P a)
  | succ b ih =>
    change homCast (Nat.add_zero 0) _
        (P.tensor (cups P a)
          (homCast (Nat.add_zero 0) (by omega : (b + b) + 2 = (b + 1) + (b + 1))
            (P.tensor (cups P b) (cup (P := P))))) =
      homCast (Nat.add_zero 0) _ (P.tensor (cups P (a + b)) (cup (P := P)))
    rw [← ih, PermPROP.homCast_tensor_right, PermPROP.homCast_tensor_left,
      homCast_trans, homCast_trans, ← P.tensor_assoc, homCast_trans]

theorem caps_add (a b : ℕ) :
    homCast (by omega : (a + a) + (b + b) = (a + b) + (a + b)) (Nat.add_zero 0)
      (P.tensor (caps P a) (caps P b)) = caps P (a + b) := by
  induction b with
  | zero =>
    change homCast _ _ (P.tensor (caps P a) (P.id 0)) = caps P a
    simpa using P.tensor_zero_right (caps P a)
  | succ b ih =>
    change homCast _ (Nat.add_zero 0)
        (P.tensor (caps P a)
          (homCast (by omega : (b + b) + 2 = (b + 1) + (b + 1)) (Nat.add_zero 0)
            (P.tensor (caps P b) (cap (P := P))))) =
      homCast _ (Nat.add_zero 0) (P.tensor (caps P (a + b)) (cap (P := P)))
    rw [← ih, PermPROP.homCast_tensor_right, PermPROP.homCast_tensor_left,
      homCast_trans, homCast_trans, ← P.tensor_assoc, homCast_trans]

/-- Adjacent pair involution `pairFlip k : Equiv.Perm (Fin (k + k))` swapping `2i ↔ 2i + 1`. -/
def pairFlip (k : ℕ) : Equiv.Perm (Fin (k + k)) where
  toFun x := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by split_ifs <;> omega⟩
  invFun x := ⟨if x.val % 2 = 0 then x.val + 1 else x.val - 1, by split_ifs <;> omega⟩
  left_inv x := by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv x := by apply Fin.ext; dsimp only; split_ifs <;> omega

theorem pairFlip_invol (k : ℕ) (x : Fin (k + k)) : pairFlip k (pairFlip k x) = x :=
  (pairFlip k).left_inv x

theorem pairFlip_ne (k : ℕ) (x : Fin (k + k)) : pairFlip k x ≠ x := by
  intro h
  have hv := congrArg Fin.val h
  simp only [pairFlip, Equiv.coe_fn_mk] at hv
  split_ifs at hv <;> omega

/-- Permutation flipping pair `i` (`2i ↔ 2i + 1`) whenever `s i = true`. -/
def flipPairsPerm : ∀ {k : ℕ}, (Fin k → Bool) → Equiv.Perm (Fin (k + k))
  | 0, _ => Equiv.refl (Fin 0)
  | k + 1, s =>
    let tail := flipPairsPerm (fun i : Fin k => s i.castSucc)
    let last : Equiv.Perm (Fin 2) :=
      if s (Fin.last k) then finEquivBraid 1 1 else Equiv.refl (Fin 2)
    homCast (Hom := fun a b => Fin a ≃ Fin b)
      (by omega : (k + k) + 2 = (k + 1) + (k + 1))
      (by omega : (k + k) + 2 = (k + 1) + (k + 1))
      (finEquivTensor tail last)

theorem flipPairsPerm_apply_val :
    ∀ {k : ℕ} (s : Fin k → Bool) (x : Fin (k + k)),
      (flipPairsPerm s x).val =
        if s ⟨x.val / 2, by omega⟩ then (pairFlip k x).val else x.val
  | 0, _, x => x.elim0
  | k + 1, s, x => by
    unfold flipPairsPerm
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val]
    by_cases hx : x.val < k + k
    · simp only [hx, ↓reduceDIte]
      rw [flipPairsPerm_apply_val]
      have hidx : (⟨x.val / 2, by omega⟩ : Fin k).castSucc = ⟨x.val / 2, by omega⟩ := rfl
      rw [hidx]
      simp only [pairFlip, Equiv.coe_fn_mk]
    · simp only [hx, ↓reduceDIte]
      have hlast : (⟨x.val / 2, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        apply Fin.ext; simp only [Fin.val_last]; omega
      rw [hlast]
      by_cases hs : s (Fin.last k) = true
      · simp only [hs, ↓reduceIte, pairFlip, Equiv.coe_fn_mk]
        rw [finEquivBraid_apply_val]
        dsimp only
        have hxlt := x.isLt
        split_ifs <;> omega
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Equiv.refl_apply]
        omega

/-- Permutation moving 2-wire blocks `(2i, 2i+1)` according to `π : Equiv.Perm (Fin k)`. -/
def blockPerm {k : ℕ} (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + k)) where
  toFun x := ⟨2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2, by
    have := (π ⟨x.val / 2, by omega⟩).isLt; omega⟩
  invFun y := ⟨2 * (π.symm ⟨y.val / 2, by omega⟩).val + y.val % 2, by
    have := (π.symm ⟨y.val / 2, by omega⟩).isLt; omega⟩
  left_inv x := by
    apply Fin.ext; dsimp only
    have h1 : (2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2 =
        (π ⟨x.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 = x.val % 2 := by omega
    have hfin : (⟨(2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2, by omega⟩ : Fin k) =
        π ⟨x.val / 2, by omega⟩ := Fin.ext h1
    rw [hfin, Equiv.symm_apply_apply]
    dsimp only; omega
  right_inv y := by
    apply Fin.ext; dsimp only
    have h1 : (2 * (π.symm ⟨y.val / 2, by omega⟩).val + y.val % 2) / 2 =
        (π.symm ⟨y.val / 2, by omega⟩).val := by omega
    have h2 : (2 * (π.symm ⟨y.val / 2, by omega⟩).val + y.val % 2) % 2 = y.val % 2 := by omega
    have hfin : (⟨(2 * (π.symm ⟨y.val / 2, by omega⟩).val + y.val % 2) / 2, by omega⟩ : Fin k) =
        π.symm ⟨y.val / 2, by omega⟩ := Fin.ext h1
    rw [hfin, Equiv.apply_symm_apply]
    dsimp only; omega

theorem blockPerm_refl (k : ℕ) : blockPerm (Equiv.refl (Fin k)) = Equiv.refl (Fin (k + k)) := by
  ext x; simp only [blockPerm, Equiv.coe_fn_mk, Equiv.refl_apply]; omega

theorem blockPerm_trans {k : ℕ} (π₁ π₂ : Equiv.Perm (Fin k)) :
    blockPerm (π₁.trans π₂) = (blockPerm π₁).trans (blockPerm π₂) := by
  ext x
  simp only [blockPerm, Equiv.trans_apply, Equiv.coe_fn_mk]
  have h1 : (⟨(2 * (π₁ ⟨x.val / 2, by omega⟩).val + x.val % 2) / 2, by omega⟩ : Fin k) =
      π₁ ⟨x.val / 2, by omega⟩ := Fin.ext (by dsimp only; omega)
  rw [h1]; omega

theorem cups_comp_flipPairsPerm {k : ℕ} (s : Fin k → Bool) :
    P.comp (cups P k) (PermPROP.permHom P (flipPairsPerm s)) = cups P k := by
  induction k with
  | zero =>
    have hs : flipPairsPerm s = Equiv.refl (Fin 0) := rfl
    rw [hs, PermPROP.permHom_refl, P.comp_id]
  | succ k ih =>
    unfold cups flipPairsPerm
    have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
        PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
          homCast h h (PermPROP.permHom P σ) := by
      rintro a _ rfl σ; rfl
    rw [hcast, PermPROP.permHom_tensor, PermPROP.homCast_comp, P.tensor_comp, ih]
    congr 2
    by_cases hs : s (Fin.last k) = true
    · simp only [hs, ↓reduceIte]
      have hb : PermPROP.permHom P (finEquivBraid 1 1) = P.braid 1 1 := by
        simpa [homCast_rfl] using PermPROP.permHom_braid P 1 1
      rw [hb, cup_symm]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, PermPROP.permHom_refl, P.comp_id]

theorem caps_precomp_flipPairsPerm {k : ℕ} (s : Fin k → Bool) :
    P.comp (PermPROP.permHom P (flipPairsPerm s)) (caps P k) = caps P k := by
  induction k with
  | zero =>
    have hs : flipPairsPerm s = Equiv.refl (Fin 0) := rfl
    rw [hs, PermPROP.permHom_refl, P.id_comp]
  | succ k ih =>
    unfold caps flipPairsPerm
    have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
        PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
          homCast h h (PermPROP.permHom P σ) := by
      rintro a _ rfl σ; rfl
    rw [hcast, PermPROP.permHom_tensor, PermPROP.homCast_comp, P.tensor_comp, ih]
    congr 2
    by_cases hs : s (Fin.last k) = true
    · simp only [hs, ↓reduceIte]
      have hb : PermPROP.permHom P (finEquivBraid 1 1) = P.braid 1 1 := by
        simpa [homCast_rfl] using PermPROP.permHom_braid P 1 1
      rw [hb, cap_symm]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, PermPROP.permHom_refl, P.id_comp]

theorem cups_comp_blockPerm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    P.comp (cups P k) (PermPROP.permHom P (blockPerm π)) = cups P k := by
  refine PermPROP.perm_induction_adjSwap
    (fun π => P.comp (cups P k) (PermPROP.permHom P (blockPerm π)) = cups P k) ?_ ?_ π
  · rw [blockPerm_refl, PermPROP.permHom_refl, P.comp_id]
  · intro π i hi ih
    rw [blockPerm_trans, PermPROP.permHom_trans, ← P.assoc, ih]
    let r := k - (i + 2)
    have hk : (i + 2) + r = k := by omega
    have hswap : blockPerm (PermPROP.adjSwapPerm k i hi) =
        homCast (Hom := fun a b => Fin a ≃ Fin b)
          (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k)
          (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k)
          (finEquivTensor
            (finEquivTensor (Equiv.refl (Fin (i + i))) (finEquivBraid 2 2))
            (Equiv.refl (Fin (r + r)))) := by
      ext x
      rw [homCast_finEquiv]
      simp only [blockPerm, Equiv.coe_fn_mk, Fin.val_cast, PermPROP.adjSwapPerm_apply_val,
        finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
      split_ifs <;> omega
    have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
        PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
          homCast h h (PermPROP.permHom P σ) := by
      rintro a _ rfl σ; rfl
    rw [hswap, hcast, PermPROP.permHom_tensor, PermPROP.permHom_tensor,
      PermPROP.permHom_refl, PermPROP.permHom_refl]
    have hb22 : PermPROP.permHom P (finEquivBraid 2 2) = P.braid 2 2 := by
      simpa [homCast_rfl] using PermPROP.permHom_braid P 2 2
    rw [hb22]
    have hcups_split : cups P k =
        homCast (by omega : 0 = 0) (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k)
          (P.tensor (P.tensor (cups P i) (P.tensor (cup (P := P)) (cup (P := P)))) (cups P r)) := by
      have h1 := (cups_add P i 2).symm
      have h2 := (cups_add P (i + 2) r).symm
      have hc1 : cups P 1 = cup (P := P) := by
        change homCast (Nat.add_zero 0) (by omega : 0 + 2 = 1 + 1)
          (P.tensor (P.id 0) (cup (P := P))) = cup
        simpa [homCast_rfl] using P.tensor_zero_left (cup (P := P))
      have hc2 : cups P 2 = homCast (Nat.add_zero 0) (by omega : 2 + 2 = 2 + 2)
          (P.tensor (cup (P := P)) (cup (P := P))) := by
        change homCast (Nat.add_zero 0) (by omega : (1 + 1) + 2 = 2 + 2)
          (P.tensor (cups P 1) (cup (P := P))) = _
        rw [hc1]
      have hcast_cups : ∀ {a b : ℕ} (h : a = b),
          cups P b = homCast rfl (by omega : a + a = b + b) (cups P a) := by
        rintro a _ rfl; simp [homCast_rfl]
      rw [hcast_cups hk, h2, h1, hc2, PermPROP.homCast_tensor_right, PermPROP.homCast_tensor_left,
        homCast_trans, PermPROP.homCast_tensor_left, homCast_trans, homCast_trans]
    rw [hcups_split, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.comp_id, P.comp_id]
    have hnat : P.comp (P.tensor (cup (P := P)) (cup (P := P))) (P.braid 2 2) =
        P.tensor (cup (P := P)) (cup (P := P)) := by
      rw [P.braid_natural]
      have hb00 : P.braid 0 0 = P.id 0 := by
        simpa [homCast_rfl] using PermPROP.braid_zero_right P 0
      rw [hb00, P.id_comp]
    rw [hnat]

theorem caps_precomp_blockPerm {k : ℕ} (π : Equiv.Perm (Fin k)) :
    P.comp (PermPROP.permHom P (blockPerm π)) (caps P k) = caps P k := by
  refine PermPROP.perm_induction_adjSwap
    (fun π => P.comp (PermPROP.permHom P (blockPerm π)) (caps P k) = caps P k) ?_ ?_ π
  · rw [blockPerm_refl, PermPROP.permHom_refl, P.id_comp]
  · intro π i hi ih
    rw [blockPerm_trans, PermPROP.permHom_trans, P.assoc]
    have hstep : P.comp (PermPROP.permHom P (blockPerm (PermPROP.adjSwapPerm k i hi))) (caps P k) =
        caps P k := by
      let r := k - (i + 2)
      have hk : (i + 2) + r = k := by omega
      have hswap : blockPerm (PermPROP.adjSwapPerm k i hi) =
          homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k)
            (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k)
            (finEquivTensor
              (finEquivTensor (Equiv.refl (Fin (i + i))) (finEquivBraid 2 2))
              (Equiv.refl (Fin (r + r)))) := by
        ext x
        rw [homCast_finEquiv]
        simp only [blockPerm, Equiv.coe_fn_mk, Fin.val_cast, PermPROP.adjSwapPerm_apply_val,
          finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
        split_ifs <;> omega
      have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
          PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
            homCast h h (PermPROP.permHom P σ) := by
        rintro a _ rfl σ; rfl
      rw [hswap, hcast, PermPROP.permHom_tensor, PermPROP.permHom_tensor,
        PermPROP.permHom_refl, PermPROP.permHom_refl]
      have hb22 : PermPROP.permHom P (finEquivBraid 2 2) = P.braid 2 2 := by
        simpa [homCast_rfl] using PermPROP.permHom_braid P 2 2
      rw [hb22]
      have hcaps_split : caps P k =
          homCast (by omega : ((i + i) + (2 + 2)) + (r + r) = k + k) (by omega : 0 = 0)
            (P.tensor
              (P.tensor (caps P i) (P.tensor (cap (P := P)) (cap (P := P))))
              (caps P r)) := by
        have h1 := (caps_add P i 2).symm
        have h2 := (caps_add P (i + 2) r).symm
        have hc1 : caps P 1 = cap (P := P) := by
          change homCast (by omega : 0 + 2 = 1 + 1) (Nat.add_zero 0)
            (P.tensor (P.id 0) (cap (P := P))) = cap
          simpa [homCast_rfl] using P.tensor_zero_left (cap (P := P))
        have hc2 : caps P 2 = homCast (by omega : 2 + 2 = 2 + 2) (Nat.add_zero 0)
            (P.tensor (cap (P := P)) (cap (P := P))) := by
          change homCast (by omega : (1 + 1) + 2 = 2 + 2) (Nat.add_zero 0)
            (P.tensor (caps P 1) (cap (P := P))) = _
          rw [hc1]
        have hcast_caps : ∀ {a b : ℕ} (h : a = b),
            caps P b = homCast (by omega : a + a = b + b) rfl (caps P a) := by
          rintro a _ rfl; simp [homCast_rfl]
        rw [hcast_caps hk, h2, h1, hc2, PermPROP.homCast_tensor_right, PermPROP.homCast_tensor_left,
          homCast_trans, PermPROP.homCast_tensor_left, homCast_trans, homCast_trans]
      rw [hcaps_split, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp]
      have hnat : P.comp (P.braid 2 2) (P.tensor (cap (P := P)) (cap (P := P))) =
          P.tensor (cap (P := P)) (cap (P := P)) := by
        rw [← P.braid_natural]
        have hb00 : P.braid 0 0 = P.id 0 := by
          simpa [homCast_rfl] using PermPROP.braid_zero_right P 0
        rw [hb00, P.comp_id]
      rw [hnat]
    rw [hstep, ih]

/-- Every permutation commuting with `pairFlip k` factors as `flipPairsPerm s ≫ blockPerm π`. -/
theorem hyperoct_factor {k : ℕ} (σ : Equiv.Perm (Fin (k + k)))
    (hcomm : ∀ x, σ (pairFlip k x) = pairFlip k (σ x)) :
    ∃ (s : Fin k → Bool) (π : Equiv.Perm (Fin k)),
      σ = (flipPairsPerm s).trans (blockPerm π) := by
  have hpair : ∀ x : Fin (k + k), (σ x).val / 2 = (σ (pairFlip k x)).val / 2 := by
    intro x
    rw [hcomm x]
    dsimp only [pairFlip, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hsame : ∀ x y : Fin (k + k), x.val / 2 = y.val / 2 → (σ x).val / 2 = (σ y).val / 2 := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq; rfl
    · have hpf : y = pairFlip k x := by
        apply Fin.ext
        have hne : x.val ≠ y.val := fun h => heq (Fin.ext h)
        dsimp only [pairFlip, Equiv.coe_fn_mk]
        split_ifs <;> omega
      rw [hpf]
      exact hpair x
  have hcomm_symm : ∀ y, σ.symm (pairFlip k y) = pairFlip k (σ.symm y) := by
    intro y
    apply σ.injective
    rw [Equiv.apply_symm_apply, hcomm, Equiv.apply_symm_apply]
  have hsame_symm : ∀ x y : Fin (k + k), x.val / 2 = y.val / 2 →
      (σ.symm x).val / 2 = (σ.symm y).val / 2 := by
    intro x y hxy
    by_cases heq : x = y
    · subst heq; rfl
    · have hpf : y = pairFlip k x := by
        apply Fin.ext
        have hne : x.val ≠ y.val := fun h => heq (Fin.ext h)
        dsimp only [pairFlip, Equiv.coe_fn_mk]
        split_ifs <;> omega
      rw [hpf, hcomm_symm]
      dsimp only [pairFlip, Equiv.coe_fn_mk]
      split_ifs <;> omega
  let π : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(σ ⟨2 * i.val, by omega⟩).val / 2, by
        have := (σ ⟨2 * i.val, by omega⟩).isLt; omega⟩
      invFun := fun j => ⟨(σ.symm ⟨2 * j.val, by omega⟩).val / 2, by
        have := (σ.symm ⟨2 * j.val, by omega⟩).isLt; omega⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp only
        have h1 := hsame_symm ⟨2 * ((σ ⟨2 * i.val, by omega⟩).val / 2), by
            have := (σ ⟨2 * i.val, by omega⟩).isLt; omega⟩
          (σ ⟨2 * i.val, by omega⟩) (by dsimp only; omega)
        rw [h1, Equiv.symm_apply_apply]; dsimp only; omega
      right_inv := fun j => by
        apply Fin.ext; dsimp only
        have h1 := hsame ⟨2 * ((σ.symm ⟨2 * j.val, by omega⟩).val / 2), by
            have := (σ.symm ⟨2 * j.val, by omega⟩).isLt; omega⟩
          (σ.symm ⟨2 * j.val, by omega⟩) (by dsimp only; omega)
        rw [h1, Equiv.apply_symm_apply]; dsimp only; omega }
  let s : Fin k → Bool := fun i => decide ((σ ⟨2 * i.val, by omega⟩).val % 2 = 1)
  refine ⟨s, π, ?_⟩
  ext x
  simp only [Equiv.trans_apply, blockPerm, Equiv.coe_fn_mk]
  have hfv := flipPairsPerm_apply_val s x
  have hdiv : (flipPairsPerm s x).val / 2 = x.val / 2 := by
    rw [hfv]
    dsimp only [pairFlip, Equiv.coe_fn_mk]
    split_ifs <;> omega
  have hfin : (⟨(flipPairsPerm s x).val / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ :=
    Fin.ext hdiv
  rw [hfin]
  have hdiv_eq : (σ x).val / 2 = (π ⟨x.val / 2, by omega⟩).val :=
    hsame x ⟨2 * (x.val / 2), by omega⟩ (by dsimp only; omega)
  have hmod_eq : (σ x).val % 2 = (flipPairsPerm s x).val % 2 := by
    have hfv_mod : (flipPairsPerm s x).val % 2 =
        if (σ ⟨2 * (x.val / 2), by omega⟩).val % 2 = 1 then
          1 - x.val % 2
        else x.val % 2 := by
      rw [hfv]
      simp only [s, pairFlip, Equiv.coe_fn_mk, decide_eq_true_eq]
      split_ifs <;> omega
    rw [hfv_mod]
    by_cases hx0 : x.val % 2 = 0
    · have hxeq : x = ⟨2 * (x.val / 2), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [← hxeq]
      split_ifs <;> omega
    · have hxeq : x = pairFlip k ⟨2 * (x.val / 2), by omega⟩ := by
        apply Fin.ext; simp only [pairFlip, Equiv.coe_fn_mk]
        split_ifs <;> omega
      have hσx : (σ x).val = (pairFlip k (σ ⟨2 * (x.val / 2), by omega⟩)).val :=
        congrArg Fin.val ((congrArg σ hxeq).trans (hcomm _))
      rw [hσx]
      simp only [pairFlip, Equiv.coe_fn_mk]
      split_ifs <;> omega
  omega

/-- **Hyperoctahedral invariance of `cups`**: any permutation commuting with `pairFlip k` is
absorbed by `cups P k`. -/
theorem cups_comp_permHom_of_comm {k : ℕ} (σ : Equiv.Perm (Fin (k + k)))
    (hcomm : ∀ x, σ (pairFlip k x) = pairFlip k (σ x)) :
    P.comp (cups P k) (PermPROP.permHom P σ) = cups P k := by
  obtain ⟨s, π, rfl⟩ := hyperoct_factor σ hcomm
  rw [PermPROP.permHom_trans, ← P.assoc, cups_comp_flipPairsPerm, cups_comp_blockPerm]

/-- **Hyperoctahedral invariance of `caps`**: any permutation commuting with `pairFlip k` is
absorbed by `caps P k`. -/
theorem caps_precomp_permHom_of_comm {k : ℕ} (σ : Equiv.Perm (Fin (k + k)))
    (hcomm : ∀ x, σ (pairFlip k x) = pairFlip k (σ x)) :
    P.comp (PermPROP.permHom P σ) (caps P k) = caps P k := by
  obtain ⟨s, π, rfl⟩ := hyperoct_factor σ hcomm
  rw [PermPROP.permHom_trans, P.assoc, caps_precomp_blockPerm, caps_precomp_flipPairsPerm]

/-! ### Bridge to `SelfDualCompactCategory` and `SelfDualDaggerCompactCategory` -/

/-- Permutation interleaving `k` adjacent pairs `(2i, 2i+1)` into parallel pairs `(i, k+i)`. -/
def interleavePerm (k : ℕ) : Equiv.Perm (Fin (k + k)) where
  toFun x := ⟨if x.val % 2 = 0 then x.val / 2 else k + x.val / 2, by split_ifs <;> omega⟩
  invFun y := ⟨if y.val < k then 2 * y.val else 2 * (y.val - k) + 1, by split_ifs <;> omega⟩
  left_inv x := by apply Fin.ext; dsimp only; split_ifs <;> omega
  right_inv y := by apply Fin.ext; dsimp only; split_ifs <;> omega

/-- `n`-wire cup `0 ⟶ n + n` pairing wire `i` with wire `n + i`. -/
def cupN (n : ℕ) : P.Hom 0 (n + n) :=
  P.comp (cups P n) (PermPROP.permHom P (interleavePerm n))

/-- `n`-wire cap `n + n ⟶ 0` pairing wire `i` with wire `n + i`. -/
def capN (n : ℕ) : P.Hom (n + n) 0 :=
  P.comp (PermPROP.permHom P (interleavePerm n).symm) (caps P n)

theorem cupN_symm (n : ℕ) : P.comp (cupN P n) (P.braid n n) = cupN P n := by
  unfold cupN
  have hb : P.braid n n = PermPROP.permHom P (finEquivBraid n n) := by
    simpa [homCast_rfl] using (PermPROP.permHom_braid P n n).symm
  rw [hb, P.assoc, ← PermPROP.permHom_trans]
  have hconj : (interleavePerm n).trans (finEquivBraid n n) =
      (pairFlip n).trans (interleavePerm n) := by
    ext x
    simp only [Equiv.trans_apply, interleavePerm, finEquivBraid_apply_val, pairFlip,
      Equiv.coe_fn_mk]
    split_ifs <;> omega
  rw [hconj, PermPROP.permHom_trans, ← P.assoc,
    cups_comp_permHom_of_comm P (pairFlip n) (fun _ => rfl)]

theorem cupN_succ (n : ℕ) :
    cupN P (n + 1) =
      P.comp
        (homCast (Nat.add_zero 0) (by omega : (n + n) + 2 = (n + 1) + (n + 1))
          (P.tensor (cupN P n) (cup (P := P))))
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : (n + (n + 1)) + 1 = (n + 1) + (n + 1))
            (by omega : (n + (1 + n)) + 1 = (n + 1) + (n + 1))
            (finEquivTensor (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid n 1))
              (Equiv.refl (Fin 1))))) := by
  unfold cupN
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  have h1 : P.tensor (P.comp (cups P n) (PermPROP.permHom P (interleavePerm n))) (cup (P := P)) =
      P.comp (P.tensor (cups P n) (cup (P := P)))
        (P.tensor (PermPROP.permHom P (interleavePerm n)) (P.id 2)) := by
    rw [P.tensor_comp, P.comp_id]
  rw [h1, ← PermPROP.permHom_refl P 2, ← PermPROP.permHom_tensor]
  rw [← PermPROP.homCast_comp (hm := Nat.add_zero 0)
    (hn := (by omega : (n + n) + 2 = (n + 1) + (n + 1)))
    (hk := (by omega : (n + n) + 2 = (n + 1) + (n + 1)))]
  change P.comp (cups P (n + 1)) (PermPROP.permHom P (interleavePerm (n + 1))) =
    P.comp (P.comp (cups P (n + 1))
      (homCast (by omega : (n + n) + 2 = (n + 1) + (n + 1))
        (by omega : (n + n) + 2 = (n + 1) + (n + 1))
        (PermPROP.permHom P (finEquivTensor (interleavePerm n) (Equiv.refl (Fin 2)))))) _
  rw [← hcast (by omega), P.assoc, ← PermPROP.permHom_trans]
  congr 2
  ext x
  simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
    finEquivBraid_apply_val, interleavePerm, Equiv.coe_fn_mk, Equiv.refl_apply]
  split_ifs <;> omega

theorem capN_succ (n : ℕ) :
    capN P (n + 1) =
      P.comp
        (PermPROP.permHom P
          (homCast (Hom := fun a b => Fin a ≃ Fin b)
            (by omega : (n + (1 + n)) + 1 = (n + 1) + (n + 1))
            (by omega : (n + (n + 1)) + 1 = (n + 1) + (n + 1))
            (finEquivTensor (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 n))
              (Equiv.refl (Fin 1)))))
        (homCast (by omega : (n + n) + 2 = (n + 1) + (n + 1)) (Nat.add_zero 0)
          (P.tensor (capN P n) (cap (P := P)))) := by
  unfold capN
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  have h1 : P.tensor (P.comp (PermPROP.permHom P (interleavePerm n).symm) (caps P n))
        (cap (P := P)) =
      P.comp (P.tensor (PermPROP.permHom P (interleavePerm n).symm) (P.id 2))
        (P.tensor (caps P n) (cap (P := P))) := by
    rw [P.tensor_comp, P.id_comp]
  rw [h1, ← PermPROP.permHom_refl P 2, ← PermPROP.permHom_tensor]
  rw [← PermPROP.homCast_comp (hm := (by omega : (n + n) + 2 = (n + 1) + (n + 1)))
    (hn := (by omega : (n + n) + 2 = (n + 1) + (n + 1)))
    (hk := Nat.add_zero 0)]
  change P.comp (PermPROP.permHom P (interleavePerm (n + 1)).symm) (caps P (n + 1)) =
    P.comp _ (P.comp
      (homCast (by omega : (n + n) + 2 = (n + 1) + (n + 1))
        (by omega : (n + n) + 2 = (n + 1) + (n + 1))
        (PermPROP.permHom P (finEquivTensor (interleavePerm n).symm (Equiv.refl (Fin 2)))))
      (caps P (n + 1)))
  rw [← hcast (by omega), ← P.assoc, ← PermPROP.permHom_trans]
  congr 2
  ext x
  simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
    finEquivBraid_apply_val, interleavePerm, Equiv.coe_fn_symm_mk, Equiv.refl_apply]
  split_ifs <;> omega

theorem cupN_capN (n : ℕ) :
    P.comp (P.tensor (P.id n) (cupN P n))
      (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n))) =
      homCast (Nat.add_zero n).symm (Nat.zero_add n).symm (P.id n) := by
  induction n with
  | zero =>
    unfold cupN capN cups caps
    have h0 : interleavePerm 0 = Equiv.refl (Fin 0) := by ext x; exact x.elim0
    rw [h0, Equiv.refl_symm, PermPROP.permHom_refl, P.comp_id, P.tensor_id, homCast_rfl,
      P.comp_id]
  | succ n ih =>
    rw [cupN_succ, capN_succ]
    let σR : Equiv.Perm (Fin ((n + 1) + (n + 1))) :=
      homCast (Hom := fun a b => Fin a ≃ Fin b)
        (by omega : (n + (n + 1)) + 1 = (n + 1) + (n + 1))
        (by omega : (n + (1 + n)) + 1 = (n + 1) + (n + 1))
        (finEquivTensor (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid n 1))
          (Equiv.refl (Fin 1)))
    let σL : Equiv.Perm (Fin ((n + 1) + (n + 1))) :=
      homCast (Hom := fun a b => Fin a ≃ Fin b)
        (by omega : (n + (1 + n)) + 1 = (n + 1) + (n + 1))
        (by omega : (n + (n + 1)) + 1 = (n + 1) + (n + 1))
        (finEquivTensor (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 n))
          (Equiv.refl (Fin 1)))
    change P.comp
        (P.tensor (P.id (n + 1))
          (P.comp (homCast (Nat.add_zero 0) (by omega) (P.tensor (cupN P n) (cup (P := P))))
            (PermPROP.permHom P σR)))
        (homCast (Nat.add_assoc (n + 1) (n + 1) (n + 1)) rfl
          (P.tensor
            (P.comp (PermPROP.permHom P σL)
              (homCast (by omega) (Nat.add_zero 0) (P.tensor (capN P n) (cap (P := P)))))
            (P.id (n + 1)))) =
      homCast (Nat.add_zero (n + 1)).symm (Nat.zero_add (n + 1)).symm (P.id (n + 1))
    have hsplitL : P.tensor (P.id (n + 1))
        (P.comp (homCast (Nat.add_zero 0) (by omega) (P.tensor (cupN P n) (cup (P := P))))
          (PermPROP.permHom P σR)) =
        P.comp
          (P.tensor (P.id (n + 1))
            (homCast (Nat.add_zero 0) (by omega) (P.tensor (cupN P n) (cup (P := P)))))
          (P.tensor (P.id (n + 1)) (PermPROP.permHom P σR)) := by
      rw [P.tensor_comp, P.id_comp]
    have hsplitR : P.tensor
        (P.comp (PermPROP.permHom P σL)
          (homCast (by omega) (Nat.add_zero 0) (P.tensor (capN P n) (cap (P := P)))))
        (P.id (n + 1)) =
        P.comp (P.tensor (PermPROP.permHom P σL) (P.id (n + 1)))
          (P.tensor (homCast (by omega) (Nat.add_zero 0) (P.tensor (capN P n) (cap (P := P))))
            (P.id (n + 1))) := by
      rw [P.tensor_comp, P.comp_id]
    rw [hsplitL, hsplitR,
      ← PermPROP.homCast_comp (hn := Nat.add_assoc (n + 1) (n + 1) (n + 1))]
    have hmid :
        P.comp (P.tensor (P.id (n + 1)) (PermPROP.permHom P σR))
          (homCast (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (P.tensor (PermPROP.permHom P σL) (P.id (n + 1)))) =
        P.comp
          (homCast (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
            (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
            (P.tensor (P.id n) (P.tensor (P.braid 1 (n + n)) (P.id 2))))
          (homCast (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
            (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
            (P.tensor (P.id (n + n)) (P.tensor (P.braid n 2) (P.id 1)))) := by
      have hLHS : P.comp (P.tensor (P.id (n + 1)) (PermPROP.permHom P σR))
          (homCast (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (P.tensor (PermPROP.permHom P σL) (P.id (n + 1)))) =
          PermPROP.elimMap P
            ((finEquivTensor (Equiv.refl (Fin (n + 1))) σR).trans
              (homCast (Hom := fun x y => Fin x ≃ Fin y)
                (Nat.add_assoc (n + 1) (n + 1) (n + 1))
                (Nat.add_assoc (n + 1) (n + 1) (n + 1))
                (finEquivTensor σL (Equiv.refl (Fin (n + 1)))))) := by
        let σR' : PermPROP.Hom ((n + 1) + (n + 1)) ((n + 1) + (n + 1)) := σR
        let σL' : PermPROP.Hom ((n + 1) + (n + 1)) ((n + 1) + (n + 1)) := σL
        let e1 : PermPROP.Hom ((n + 1) + ((n + 1) + (n + 1))) ((n + 1) + ((n + 1) + (n + 1))) :=
          PermPROP.tensor (PermPROP.id (n + 1)) σR'
        let e2 : PermPROP.Hom ((n + 1) + ((n + 1) + (n + 1))) ((n + 1) + ((n + 1) + (n + 1))) :=
          homCast (Hom := PermPROP.Hom)
            (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (Nat.add_assoc (n + 1) (n + 1) (n + 1))
            (PermPROP.tensor σL' (PermPROP.id (n + 1)))
        have hc := ((PermPROP.elim P).map_comp e1 e2).symm
        dsimp only [e1, e2] at hc
        rw [(PermPROP.elim P).map_homCast, (PermPROP.elim P).map_tensor,
          (PermPROP.elim P).map_tensor, (PermPROP.elim P).map_id] at hc
        exact hc
      have hRHS :
          P.comp
            (homCast (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
              (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
              (P.tensor (P.id n) (P.tensor (P.braid 1 (n + n)) (P.id 2))))
            (homCast (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
              (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
              (P.tensor (P.id (n + n)) (P.tensor (P.braid n 2) (P.id 1)))) =
          PermPROP.elimMap P
            ((homCast (Hom := fun x y => Fin x ≃ Fin y)
                (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
                (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
                (finEquivTensor (Equiv.refl (Fin n))
                  (finEquivTensor (finEquivBraid 1 (n + n)) (Equiv.refl (Fin 2))))).trans
              (homCast (Hom := fun x y => Fin x ≃ Fin y)
                (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
                (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
                (finEquivTensor (Equiv.refl (Fin (n + n)))
                  (finEquivTensor (finEquivBraid n 2) (Equiv.refl (Fin 1)))))) := by
        let e1 : PermPROP.Hom ((n + 1) + ((n + 1) + (n + 1))) ((n + (n + n)) + (1 + 2)) :=
          homCast (Hom := PermPROP.Hom)
            (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
            (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
            (PermPROP.tensor (PermPROP.id n)
              (PermPROP.tensor (PermPROP.braid 1 (n + n)) (PermPROP.id 2)))
        let e2 : PermPROP.Hom ((n + (n + n)) + (1 + 2)) ((n + 1) + ((n + 1) + (n + 1))) :=
          homCast (Hom := PermPROP.Hom)
            (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
            (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
            (PermPROP.tensor (PermPROP.id (n + n))
              (PermPROP.tensor (PermPROP.braid n 2) (PermPROP.id 1)))
        have hc := ((PermPROP.elim P).map_comp e1 e2).symm
        rw [(PermPROP.elim P).map_homCast, (PermPROP.elim P).map_homCast,
          (PermPROP.elim P).map_tensor, (PermPROP.elim P).map_tensor,
          (PermPROP.elim P).map_tensor, (PermPROP.elim P).map_tensor,
          (PermPROP.elim P).map_id, (PermPROP.elim P).map_id,
          (PermPROP.elim P).map_id, (PermPROP.elim P).map_id,
          (PermPROP.elim P).map_braid, (PermPROP.elim P).map_braid] at hc
        exact hc
      have hσR : ∀ y : Fin ((n + 1) + (n + 1)),
          (σR y).val = if y.val < n then y.val else if y.val < n + n then y.val + 1
            else if y.val = n + n then n else y.val := by
        intro y
        simp only [σR, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Equiv.refl_apply]
        have hy := y.isLt
        split_ifs <;> omega
      have hσL : ∀ y : Fin ((n + 1) + (n + 1)),
          (σL y).val = if y.val < n then y.val else if y.val = n then n + n
            else if y.val < n + n + 1 then y.val - 1 else y.val := by
        intro y
        simp only [σL, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Equiv.refl_apply]
        have hy := y.isLt
        split_ifs <;> omega
      let f1 : Fin ((n + 1) + ((n + 1) + (n + 1))) ≃ Fin ((n + (n + n)) + (1 + 2)) :=
        homCast (Hom := fun x y => Fin x ≃ Fin y)
          (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
          (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
          (finEquivTensor (Equiv.refl (Fin n))
            (finEquivTensor (finEquivBraid 1 (n + n)) (Equiv.refl (Fin 2))))
      let f2 : Fin ((n + (n + n)) + (1 + 2)) ≃ Fin ((n + 1) + ((n + 1) + (n + 1))) :=
        homCast (Hom := fun x y => Fin x ≃ Fin y)
          (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
          (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
          (finEquivTensor (Equiv.refl (Fin (n + n)))
            (finEquivTensor (finEquivBraid n 2) (Equiv.refl (Fin 1))))
      have hf1 : ∀ x : Fin ((n + 1) + ((n + 1) + (n + 1))),
          (f1 x).val = if x.val < n then x.val
            else if x.val = n then n + (n + n)
            else if x.val < n + 1 + (n + n) then x.val - 1
            else x.val := by
        intro x
        simp only [f1, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Equiv.refl_apply]
        have hx := x.isLt
        split_ifs <;> omega
      have hf2 : ∀ y : Fin ((n + (n + n)) + (1 + 2)),
          (f2 y).val = if y.val < n + n then y.val
            else if y.val < n + (n + n) then y.val + 2
            else if y.val < n + (n + n) + 2 then y.val - n
            else y.val := by
        intro y
        simp only [f2, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Equiv.refl_apply]
        have hy := y.isLt
        split_ifs <;> omega
      rw [hLHS, hRHS]
      congr 1
      change _ = f1.trans f2
      ext x
      have hx := x.isLt
      have hLstep :
          (((finEquivTensor (Equiv.refl (Fin (n + 1))) σR).trans
            (homCast (Hom := fun x y => Fin x ≃ Fin y)
              (Nat.add_assoc (n + 1) (n + 1) (n + 1))
              (Nat.add_assoc (n + 1) (n + 1) (n + 1))
              (finEquivTensor σL (Equiv.refl (Fin (n + 1)))))) x).val =
          if x.val < n then x.val
          else if x.val = n then n + n
          else if x.val < n + 1 + n then x.val - 1
          else if x.val < n + 1 + (n + n) then x.val + 1
          else if x.val = n + 1 + (n + n) then n + n + 1
          else x.val := by
        have hstep1 : (finEquivTensor (Equiv.refl (Fin (n + 1))) σR x).val =
            if x.val < n + 1 then x.val
            else if x.val < n + 1 + n then x.val
            else if x.val < n + 1 + (n + n) then x.val + 1
            else if x.val = n + 1 + (n + n) then n + 1 + n
            else x.val := by
          simp only [finEquivTensor_apply_val, Equiv.refl_apply, hσR]
          split_ifs <;> omega
        simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivTensor_apply_val,
          Equiv.refl_apply, hσL, hstep1]
        split_ifs <;> omega
      have hRstep : ((f1.trans f2) x).val =
          if x.val < n then x.val
          else if x.val = n then n + n
          else if x.val < n + 1 + n then x.val - 1
          else if x.val < n + 1 + (n + n) then x.val + 1
          else if x.val = n + 1 + (n + n) then n + n + 1
          else x.val := by
        simp only [Equiv.trans_apply, hf2, hf1]
        split_ifs <;> omega
      exact hLstep.trans hRstep.symm
    rw [P.assoc, ← P.assoc (P.tensor (P.id (n + 1)) (PermPROP.permHom P σR)), hmid]
    have hLpull :
        P.comp
          (P.tensor (P.id (n + 1))
            (homCast (Nat.add_zero 0) (by omega : (n + n) + 2 = (n + 1) + (n + 1))
              (P.tensor (cupN P n) (cup (P := P)))))
          (homCast (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + 1) + (n + 1)))
            (by omega : n + (((n + n) + 1) + 2) = (n + (n + n)) + (1 + 2))
            (P.tensor (P.id n) (P.tensor (P.braid 1 (n + n)) (P.id 2)))) =
        homCast (by omega : (n + 0) + (1 + 0) = (n + 1) + 0) rfl
          (P.tensor (P.tensor (P.id n) (cupN P n)) (P.tensor (P.id 1) (cup (P := P)))) := by
      have hbraid1 : P.comp (P.tensor (P.id 1) (cupN P n)) (P.braid 1 (n + n)) =
          homCast (by omega : 0 + 1 = 1 + 0) rfl (P.tensor (cupN P n) (P.id 1)) := by
        rw [P.braid_natural]
        have hb10 := PermPROP.braid_zero_right P 1
        rw [hb10]
        conv_lhs => rw [← homCast_rfl (P.tensor (cupN P n) (P.id 1))]
        rw [PermPROP.homCast_comp]
        exact congrArg (homCast (by omega : 0 + 1 = 1 + 0) rfl)
          (P.id_comp (P.tensor (cupN P n) (P.id 1)))
      rw [PermPROP.homCast_tensor_right]
      have hreassoc : P.tensor (P.id (n + 1)) (P.tensor (cupN P n) (cup (P := P))) =
          homCast (by omega : n + ((1 + 0) + 0) = (n + 1) + (0 + 0))
            (by omega : n + ((1 + (n + n)) + 2) = (n + 1) + ((n + n) + 2))
            (P.tensor (P.id n) (P.tensor (P.tensor (P.id 1) (cupN P n)) (cup (P := P)))) := by
        have h1 := P.tensor_assoc (P.id n) (P.id 1) (P.tensor (cupN P n) (cup (P := P)))
        have h2 := P.tensor_assoc (P.id 1) (cupN P n) (cup (P := P))
        rw [← P.tensor_id n 1]
        rw [← h2, PermPROP.homCast_tensor_right] at h1
        rw [homCast_eq_iff] at h1
        simpa [homCast_trans] using h1
      have hreassoc2 : P.tensor (P.id n) (P.tensor (P.tensor (cupN P n) (P.id 1)) (cup (P := P))) =
          homCast (by omega : (n + 0) + (1 + 0) = n + ((0 + 1) + 0))
            (by omega : (n + (n + n)) + (1 + 2) = n + (((n + n) + 1) + 2))
            (P.tensor (P.tensor (P.id n) (cupN P n)) (P.tensor (P.id 1) (cup (P := P)))) := by
        have h1 := P.tensor_assoc (P.id n) (cupN P n) (P.tensor (P.id 1) (cup (P := P)))
        have h2 := P.tensor_assoc (cupN P n) (P.id 1) (cup (P := P))
        rw [← h2, PermPROP.homCast_tensor_right] at h1
        rw [homCast_eq_iff] at h1
        simpa [homCast_trans] using h1.symm
      rw [hreassoc, homCast_trans, PermPROP.homCast_comp, P.tensor_comp, P.id_comp,
        P.tensor_comp, hbraid1, P.comp_id, PermPROP.homCast_tensor_left,
        PermPROP.homCast_tensor_right, homCast_trans, hreassoc2, homCast_trans]
    have hRpull :
        P.comp
          (homCast (by omega : (n + n) + ((n + 2) + 1) = (n + (n + n)) + (1 + 2))
            (by omega : (n + n) + ((2 + n) + 1) = (n + 1) + ((n + 1) + (n + 1)))
            (P.tensor (P.id (n + n)) (P.tensor (P.braid n 2) (P.id 1))))
          (homCast (Nat.add_assoc (n + 1) (n + 1) (n + 1)) rfl
            (P.tensor (homCast (by omega : (n + n) + 2 = (n + 1) + (n + 1)) (Nat.add_zero 0)
              (P.tensor (capN P n) (cap (P := P)))) (P.id (n + 1)))) =
        homCast rfl (by omega : (0 + n) + (0 + 1) = 0 + (n + 1))
          (P.tensor (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n)))
            (P.tensor (cap (P := P)) (P.id 1))) := by
      have hbraid2 : P.comp (P.braid n 2) (P.tensor (cap (P := P)) (P.id n)) =
          homCast rfl (by omega : n + 0 = 0 + n) (P.tensor (P.id n) (cap (P := P))) := by
        rw [← P.braid_natural]
        have hb0n := PermPROP.braid_zero_right P n
        rw [hb0n]
        conv_lhs => rw [← homCast_rfl (P.tensor (P.id n) (cap (P := P)))]
        rw [PermPROP.homCast_comp]
        exact congrArg (homCast rfl (by omega : n + 0 = 0 + n))
          (P.comp_id (P.tensor (P.id n) (cap (P := P))))
      rw [PermPROP.homCast_tensor_left, homCast_trans]
      have hreassoc : P.tensor (P.tensor (capN P n) (cap (P := P))) (P.id (n + 1)) =
          homCast (by omega : (n + n) + ((2 + n) + 1) = ((n + n) + 2) + (n + 1))
            (by omega : 0 + ((0 + n) + 1) = (0 + 0) + (n + 1))
            (P.tensor (capN P n) (P.tensor (P.tensor (cap (P := P)) (P.id n)) (P.id 1))) := by
        have h1 := P.tensor_assoc (capN P n) (cap (P := P)) (P.tensor (P.id n) (P.id 1))
        have h2 := P.tensor_assoc (cap (P := P)) (P.id n) (P.id 1)
        rw [← P.tensor_id n 1]
        rw [← h2, PermPROP.homCast_tensor_right] at h1
        rw [homCast_eq_iff] at h1
        simpa [homCast_trans] using h1
      have hreassoc2 :
          P.tensor (capN P n) (P.tensor (P.tensor (P.id n) (cap (P := P))) (P.id 1)) =
          homCast (by omega : ((n + n) + n) + (2 + 1) = (n + n) + ((n + 2) + 1))
            (by omega : (0 + n) + (0 + 1) = 0 + ((n + 0) + 1))
            (P.tensor (P.tensor (capN P n) (P.id n)) (P.tensor (cap (P := P)) (P.id 1))) := by
        have h1 := P.tensor_assoc (capN P n) (P.id n) (P.tensor (cap (P := P)) (P.id 1))
        have h2 := P.tensor_assoc (P.id n) (cap (P := P)) (P.id 1)
        rw [← h2, PermPROP.homCast_tensor_right] at h1
        rw [homCast_eq_iff] at h1
        simpa [homCast_trans] using h1.symm
      rw [hreassoc, homCast_trans, PermPROP.homCast_comp, P.tensor_comp, P.id_comp,
        P.tensor_comp, hbraid2, P.comp_id, PermPROP.homCast_tensor_left,
        PermPROP.homCast_tensor_right, homCast_trans, hreassoc2,
        PermPROP.homCast_tensor_left, homCast_trans, homCast_trans]
    rw [← P.assoc, ← P.assoc, hLpull, P.assoc, hRpull, PermPROP.homCast_comp, P.tensor_comp, ih,
      cup_cap, PermPROP.homCast_tensor_left, homCast_trans, P.tensor_id]

theorem capN_cupN (n : ℕ) :
    P.comp (P.tensor (cupN P n) (P.id n))
      (homCast (Nat.add_assoc n n n).symm rfl (P.tensor (P.id n) (capN P n))) =
      homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n) := by
  have hb0n : P.braid 0 n = homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n) := by
    have hs := P.braid_symm n 0
    rw [PermPROP.braid_zero_right] at hs
    have hs' := congrArg
      (fun f => P.comp (homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n)) f) hs
    rw [← P.assoc, PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_id, P.id_comp,
      P.comp_id] at hs'
    exact hs'
  have h1 : P.tensor (cupN P n) (P.id n) =
      P.comp (P.braid 0 n) (P.comp (P.tensor (P.id n) (cupN P n)) (P.braid n (n + n))) := by
    rw [P.braid_natural, ← P.assoc, P.braid_symm, P.id_comp]
  have h2 : P.tensor (P.id n) (capN P n) =
      P.comp (P.braid n (n + n)) (P.comp (P.tensor (capN P n) (P.id n)) (P.braid 0 n)) := by
    rw [← P.assoc, ← P.braid_natural, P.assoc, P.braid_symm, P.comp_id]
  have hcap_symm : P.comp (P.braid n n) (capN P n) = capN P n := by
    unfold capN
    have hb : P.braid n n = PermPROP.permHom P (finEquivBraid n n) := by
      simpa [homCast_rfl] using (PermPROP.permHom_braid P n n).symm
    rw [hb, ← P.assoc, ← PermPROP.permHom_trans]
    have hconj : (finEquivBraid n n).trans (interleavePerm n).symm =
        (interleavePerm n).symm.trans (pairFlip n) := by
      ext x
      simp only [Equiv.trans_apply, finEquivBraid_apply_val, interleavePerm,
        Equiv.coe_fn_symm_mk, pairFlip, Equiv.coe_fn_mk]
      split_ifs <;> omega
    rw [hconj, PermPROP.permHom_trans, P.assoc,
      caps_precomp_permHom_of_comm P (pairFlip n) (fun _ => rfl)]
  have hbraid_eq :
      P.comp (P.braid n (n + n))
        (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (P.braid n (n + n))) =
      P.comp (P.tensor (P.id n) (P.braid n n))
        (homCast (Nat.add_assoc n n n) (Nat.add_assoc n n n)
          (P.tensor (P.braid n n) (P.id n))) := by
    have hL : P.comp (P.braid n (n + n))
        (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (P.braid n (n + n))) =
        PermPROP.elimMap P
          ((finEquivBraid n (n + n)).trans
            (homCast (Hom := fun a b => Fin a ≃ Fin b)
              (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (finEquivBraid n (n + n)))) := by
      let e1 : PermPROP.Hom (n + (n + n)) ((n + n) + n) := PermPROP.braid n (n + n)
      let e2 : PermPROP.Hom ((n + n) + n) (n + (n + n)) :=
        homCast (Hom := PermPROP.Hom) (Nat.add_assoc n n n).symm (Nat.add_assoc n n n)
          (PermPROP.braid n (n + n))
      have hc := ((PermPROP.elim P).map_comp e1 e2).symm
      rw [(PermPROP.elim P).map_homCast, (PermPROP.elim P).map_braid] at hc
      exact hc
    have hR : P.comp (P.tensor (P.id n) (P.braid n n))
        (homCast (Nat.add_assoc n n n) (Nat.add_assoc n n n)
          (P.tensor (P.braid n n) (P.id n))) =
        PermPROP.elimMap P
          ((finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid n n)).trans
            (homCast (Hom := fun a b => Fin a ≃ Fin b)
              (Nat.add_assoc n n n) (Nat.add_assoc n n n)
              (finEquivTensor (finEquivBraid n n) (Equiv.refl (Fin n))))) := by
      let e1 : PermPROP.Hom (n + (n + n)) (n + (n + n)) :=
        PermPROP.tensor (PermPROP.id n) (PermPROP.braid n n)
      let e2 : PermPROP.Hom (n + (n + n)) (n + (n + n)) :=
        homCast (Hom := PermPROP.Hom) (Nat.add_assoc n n n) (Nat.add_assoc n n n)
          (PermPROP.tensor (PermPROP.braid n n) (PermPROP.id n))
      have hc := ((PermPROP.elim P).map_comp e1 e2).symm
      rw [(PermPROP.elim P).map_homCast, (PermPROP.elim P).map_tensor,
        (PermPROP.elim P).map_tensor, (PermPROP.elim P).map_id,
        (PermPROP.elim P).map_braid] at hc
      exact hc
    rw [hL, hR]
    congr 1
    ext x
    simp only [Equiv.trans_apply, homCast_finEquiv, Fin.val_cast, finEquivBraid_apply_val,
      finEquivTensor_apply_val, Equiv.refl_apply]
    split_ifs <;> omega
  rw [h1, h2]
  have hcast2 : homCast (Nat.add_assoc n n n).symm rfl
      (P.comp (P.braid n (n + n)) (P.comp (P.tensor (capN P n) (P.id n)) (P.braid 0 n))) =
      P.comp (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (P.braid n (n + n)))
        (P.comp (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n)))
          (P.braid 0 n)) := by
    have h := PermPROP.homCast_comp (P := P)
      (hm := (Nat.add_assoc n n n).symm) (hn := Nat.add_assoc n n n) (hk := rfl)
      (P.braid n (n + n)) (P.comp (P.tensor (capN P n) (P.id n)) (P.braid 0 n))
    rw [← h]
    congr 1
    have h' := PermPROP.homCast_comp (P := P)
      (hm := Nat.add_assoc n n n) (hn := rfl) (hk := rfl)
      (P.tensor (capN P n) (P.id n)) (P.braid 0 n)
    simpa [homCast_rfl] using h'.symm
  rw [hcast2]
  have hmid :
      P.comp (P.tensor (P.id n) (cupN P n))
        (P.comp (P.braid n (n + n))
          (P.comp (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (P.braid n (n + n)))
            (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n))))) =
      homCast (Nat.add_zero n).symm (Nat.zero_add n).symm (P.id n) := by
    rw [← P.assoc (P.braid n (n + n)), hbraid_eq]
    rw [P.assoc, ← P.assoc (P.tensor (P.id n) (cupN P n)), P.tensor_comp, P.id_comp, cupN_symm]
    rw [PermPROP.homCast_comp, P.tensor_comp, hcap_symm, P.id_comp]
    exact cupN_capN P n
  calc
    P.comp
        (P.comp (P.braid 0 n) (P.comp (P.tensor (P.id n) (cupN P n)) (P.braid n (n + n))))
        (P.comp (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n) (P.braid n (n + n)))
          (P.comp (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n)))
            (P.braid 0 n)))
      = P.comp (P.braid 0 n)
          (P.comp
            (P.comp (P.tensor (P.id n) (cupN P n))
              (P.comp (P.braid n (n + n))
                (P.comp (homCast (Nat.add_assoc n n n).symm (Nat.add_assoc n n n)
                    (P.braid n (n + n)))
                  (homCast (Nat.add_assoc n n n) rfl (P.tensor (capN P n) (P.id n))))))
            (P.braid 0 n)) := by
        simp only [P.assoc]
    _ = P.comp (P.braid 0 n)
          (P.comp (homCast (Nat.add_zero n).symm (Nat.zero_add n).symm (P.id n))
            (P.braid 0 n)) := by
        rw [hmid]
    _ = homCast (Nat.zero_add n).symm (Nat.add_zero n).symm (P.id n) := by
        rw [hb0n, PermPROP.homCast_comp, P.id_comp, PermPROP.homCast_comp, P.id_comp]

/-- Bridge from `SelfDualPROP P` to `SelfDualCompactCategory P.Obj`. -/
instance toSelfDualCompactCategory : SelfDualCompactCategory P.Obj where
  cup X := cupN P X.val
  cap X := capN P X.val
  cup_cap X := by
    have h := cupN_capN P X.val
    rw [PROP.homCast_eq_eqToHom, PROP.homCast_eq_eqToHom] at h
    have hid : ∀ k, P.id k = (𝟙 (⟨k⟩ : P.Obj) : P.Hom k k) := fun _ => rfl
    change P.comp (P.tensor (P.id X.val) (cupN P X.val))
        ((α_ X X X).inv ≫ P.tensor (capN P X.val) (P.id X.val)) =
      (ρ_ X).hom ≫ (λ_ X).inv
    rw [PROP.associator_eqToIso, PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, hid, Category.id_comp, Category.comp_id]
      at h ⊢
    exact h
  cap_cup X := by
    have h := capN_cupN P X.val
    rw [PROP.homCast_eq_eqToHom, PROP.homCast_eq_eqToHom] at h
    have hid : ∀ k, P.id k = (𝟙 (⟨k⟩ : P.Obj) : P.Hom k k) := fun _ => rfl
    change P.comp (P.tensor (cupN P X.val) (P.id X.val))
        ((α_ X X X).hom ≫ P.tensor (P.id X.val) (capN P X.val)) =
      (λ_ X).hom ≫ (ρ_ X).inv
    rw [PROP.associator_eqToIso, PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl, hid, Category.comp_id] at h ⊢
    exact h
  cup_symm X := cupN_symm P X.val

end SelfDualPROP

namespace SelfDualDaggerPROP

variable (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D]

theorem dagger_cups (k : ℕ) :
    D.dagger (SelfDualPROP.cups D.toPROP k) = SelfDualPROP.caps D.toPROP k := by
  induction k with
  | zero => exact D.dagger_id 0
  | succ k ih =>
    unfold SelfDualPROP.cups SelfDualPROP.caps
    have hdcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (f : D.Hom a₁ b₁),
        D.dagger (homCast ha hb f) = homCast hb ha (D.dagger f) := by
      rintro _ _ _ _ rfl rfl _; rfl
    rw [hdcast, D.dagger_tensor, ih, dagger_cup_eq]

theorem dagger_cupN (n : ℕ) :
    D.dagger (SelfDualPROP.cupN D.toPROP n) = SelfDualPROP.capN D.toPROP n := by
  unfold SelfDualPROP.cupN SelfDualPROP.capN
  rw [D.dagger_comp, dagger_cups]
  have hperm := (PermDaggerPROP.elim D).map_dagger (SelfDualPROP.interleavePerm n)
  exact congrArg (fun f => D.comp f (SelfDualPROP.caps D.toPROP n)) hperm.symm

/-- Bridge from `SelfDualDaggerPROP D` to `SelfDualDaggerCompactCategory D.toPROP.Obj`. -/
instance toSelfDualDaggerCompactCategory : SelfDualDaggerCompactCategory D.toPROP.Obj where
  dagger_cup X := dagger_cupN D X.val

end SelfDualDaggerPROP

/-! ### Brauer Diagrams and Constructive Composition -/

/-- A Brauer diagram from `m` inputs to `n` outputs: a fixed-point-free involution pairing
the `m + n` boundary ports `Fin m ⊕ Fin n`, together with a count `loops : ℕ` of closed loops. -/
@[ext]
structure BrauerDiagram (m n : ℕ) where
  inv : Equiv.Perm (Fin m ⊕ Fin n)
  inv_involutive : ∀ x, inv (inv x) = x
  inv_no_fixed : ∀ x, inv x ≠ x
  loops : ℕ

namespace BrauerDiagram

open FreeTracedBij

theorem inv_symm {m n : ℕ} (d : BrauerDiagram m n) : d.inv.symm = d.inv := by
  ext x
  apply d.inv.injective
  rw [Equiv.apply_symm_apply, d.inv_involutive]

theorem homCast_eq {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (d : BrauerDiagram m₁ n₁) :
    homCast (Hom := BrauerDiagram) hm hn d =
      { inv :=
          ((Equiv.sumCongr (Fin.castOrderIso hm.symm).toEquiv
              (Fin.castOrderIso hn.symm).toEquiv).trans d.inv).trans
            (Equiv.sumCongr (Fin.castOrderIso hm).toEquiv (Fin.castOrderIso hn).toEquiv)
        inv_involutive := by subst hm; subst hn; intro x; simpa using d.inv_involutive x
        inv_no_fixed := by subst hm; subst hn; intro x; simpa using d.inv_no_fixed x
        loops := d.loops } := by
  subst hm; subst hn
  ext x
  · simp
  · rfl

/-! #### General Trace and Involution-Trace Helpers -/

/-- Any finite type with a fixed-point-free involution has even cardinality. -/
theorem even_card_of_fpf_invol {α : Type*} [Fintype α]
    (f : α → α) (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    Even (Fintype.card α) := by
  classical
  have haux : ∀ (n : ℕ) (s : Finset α), s.card = n → (∀ x ∈ s, f x ∈ s) → Even n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · rw [← hcard]; exact ⟨0, rfl⟩
      · have hfa : f a ∈ s := hclosed a ha
        have hne_a : f a ≠ a := hne a
        let s' : Finset α := (s.erase a).erase (f a)
        have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.2 ⟨hne_a, hfa⟩
        have hcard' : s'.card + 2 = n := by
          have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
          have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_mem
          omega
        have hclosed' : ∀ x ∈ s', f x ∈ s' := by
          intro x hx
          have hx1 : x ≠ f a := (Finset.mem_erase.1 hx).1
          have hx2 : x ∈ s.erase a := (Finset.mem_erase.1 hx).2
          have hx3 : x ≠ a := (Finset.mem_erase.1 hx2).1
          have hx4 : x ∈ s := (Finset.mem_erase.1 hx2).2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hclosed x hx4⟩⟩
          · intro hfx; exact hx3 (by rw [← hf x, hfx, hf])
          · intro hfx; exact hx1 (by rw [← hf x, hfx])
        obtain ⟨k, hk⟩ := ih s'.card (by omega) s' rfl hclosed'
        exact ⟨k + 1, by omega⟩
  exact haux (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)

theorem finEquivBraid_inl (a b : ℕ) (i : Fin a) :
    finEquivBraid a b (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
  simp [finEquivBraid]

theorem finEquivBraid_inr (a b : ℕ) (j : Fin b) :
    finEquivBraid a b (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := by
  simp [finEquivBraid]

theorem finEquivTensor_inl {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (i : Fin m₁) :
    finEquivTensor e₁ e₂ (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (e₁ i)) := by
  simp [finEquivTensor]

theorem finEquivTensor_inr {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂)
    (j : Fin m₂) :
    finEquivTensor e₁ e₂ (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inr (e₂ j)) := by
  simp [finEquivTensor]

theorem assocSum_inl_inl (m u v : ℕ) (a : Fin m) :
    assocSum m u v (Sum.inl (finSumFinEquiv (Sum.inl a))) = Sum.inl a := by
  simp [assocSum]

theorem assocSum_inl_inr (m u v : ℕ) (i : Fin u) :
    assocSum m u v (Sum.inl (finSumFinEquiv (Sum.inr i))) =
      Sum.inr (finSumFinEquiv (Sum.inl i)) := by
  simp [assocSum]

theorem assocSum_inr' (m u v : ℕ) (j : Fin v) :
    assocSum m u v (Sum.inr j) = Sum.inr (finSumFinEquiv (Sum.inr j)) := by
  simp [assocSum]

/-- Sliding on `traceEquiv`: `f ≫ (id ⊕ g)` and `(id ⊕ g) ≫ f` have the same traced bijection. -/
theorem traceEquiv_sliding {m n u v : ℕ}
    (f : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin v) (g : Fin v ≃ Fin u) :
    traceEquiv (f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)) =
      traceEquiv ((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f) := by
  let eL := f.trans (Equiv.sumCongr (Equiv.refl (Fin n)) g)
  let eR := (Equiv.sumCongr (Equiv.refl (Fin m)) g).trans f
  have hpath : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
      TracePath eL x y → TracePath eR (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm x) y := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      cases hfx : f x' with
      | inl y'' =>
        simp only [eL, Equiv.trans_apply, hfx] at h0
        have hy : y'' = y' := Sum.inl.inj h0
        subst hy
        apply TracePath.stop
        cases x' <;> simp [eR, hfx]
      | inr v' =>
        simp only [eL, Equiv.trans_apply, hfx] at h0
        exact absurd h0 (by simp)
    | step =>
      rename_i x' u' y' hstep _ ih
      cases hfx : f x' with
      | inl y'' =>
        simp only [eL, Equiv.trans_apply, hfx] at hstep
        exact absurd hstep (by simp)
      | inr v' =>
        simp only [eL, Equiv.trans_apply, hfx] at hstep
        have hv : g v' = u' := Sum.inr.inj hstep
        have hstep' : eR (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm x') = Sum.inr v' := by
          cases x' <;> simp [eR, hfx]
        have ih' : TracePath eR (Sum.inr v') y' := by
          simpa [← hv] using ih
        exact TracePath.step hstep' ih'
  apply Equiv.ext; intro a
  apply Eq.symm
  rw [traceEquiv_apply, traceEquiv_apply, follow_eq_iff]
  simpa using hpath (tracePath_follow eL a)

/-- Conjugating the boundary ports of `e` commutes with `traceEquiv` and preserves `countCycles`. -/
theorem traceEquiv_boundary_conj {m m' n n' u : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') :
    traceEquiv (((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
        (Equiv.sumCongr β (Equiv.refl (Fin u)))) =
      (α.trans (traceEquiv e)).trans β := by
  let e' := ((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
    (Equiv.sumCongr β (Equiv.refl (Fin u)))
  have hpath : ∀ {x : Fin m ⊕ Fin u} {y : Fin n},
      TracePath e x y → TracePath e' (Equiv.sumCongr α.symm (Equiv.refl (Fin u)) x) (β y) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [e', h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := v')
      · cases x' <;> simp [e', hstep]
      · simpa using ih
  apply Equiv.ext; intro a
  rw [traceEquiv_apply, Equiv.trans_apply, Equiv.trans_apply, traceEquiv_apply, follow_eq_iff]
  simpa using hpath (tracePath_follow e (α a))

theorem countCycles_boundary_conj {m m' n n' u : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') :
    countCycles (((Equiv.sumCongr α (Equiv.refl (Fin u))).trans e).trans
        (Equiv.sumCongr β (Equiv.refl (Fin u)))) = countCycles e := by
  refine countCycles_eq_of_inr_eq _ e fun v w => ?_
  cases he : e (Sum.inr v) <;> simp [he]

theorem traceEquiv_interface_conj {m n u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (g : Fin v ≃ Fin u) :
    traceEquiv (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
        (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm)) = traceEquiv e := by
  rw [traceEquiv_sliding]
  have hcancel : (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm).trans
      (Equiv.sumCongr (Equiv.refl (Fin m)) g) = Equiv.refl _ := by
    ext x; cases x <;> simp
  rw [← Equiv.trans_assoc, hcancel, Equiv.refl_trans]

theorem countCycles_interface_conj {m n u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u) (g : Fin v ≃ Fin u) :
    countCycles (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
        (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm)) = countCycles e := by
  rw [countCycles_sliding]
  have hcancel : (Equiv.sumCongr (Equiv.refl (Fin m)) g.symm).trans
      (Equiv.sumCongr (Equiv.refl (Fin m)) g) = Equiv.refl _ := by
    ext x; cases x <;> simp
  rw [← Equiv.trans_assoc, hcancel, Equiv.refl_trans]

theorem traceEquiv_conj {m m' n n' u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') (g : Fin v ≃ Fin u) :
    traceEquiv (((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm)) =
      (α.trans (traceEquiv e)).trans β := by
  have h1 : ((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm) =
      ((Equiv.sumCongr α (Equiv.refl (Fin v))).trans
        (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
          (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm))).trans
        (Equiv.sumCongr β (Equiv.refl (Fin v))) := by
    ext x; cases x <;> simp
  rw [h1, traceEquiv_boundary_conj, traceEquiv_interface_conj]

theorem countCycles_conj {m m' n n' u v : ℕ}
    (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (α : Fin m' ≃ Fin m) (β : Fin n ≃ Fin n') (g : Fin v ≃ Fin u) :
    countCycles (((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm)) =
      countCycles e := by
  have h1 : ((Equiv.sumCongr α g).trans e).trans (Equiv.sumCongr β g.symm) =
      ((Equiv.sumCongr α (Equiv.refl (Fin v))).trans
        (((Equiv.sumCongr (Equiv.refl (Fin m)) g).trans e).trans
          (Equiv.sumCongr (Equiv.refl (Fin n)) g.symm))).trans
        (Equiv.sumCongr β (Equiv.refl (Fin v))) := by
    ext x; cases x <;> simp
  rw [h1, countCycles_boundary_conj, countCycles_interface_conj]

/-- Canonical splitting
`(Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂)) ≃ (Fin m₁ ⊕ Fin u₁) ⊕ (Fin m₂ ⊕ Fin u₂)`. -/
def sumSplit (m₁ m₂ u₁ u₂ : ℕ) :
    Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂) ≃ (Fin m₁ ⊕ Fin u₁) ⊕ (Fin m₂ ⊕ Fin u₂) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin m₁) (Fin m₂) (Fin u₁) (Fin u₂))

/-- Disjoint sum of two traced bijections. -/
def sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    Fin (m₁ + m₂) ⊕ Fin (u₁ + u₂) ≃ Fin (n₁ + n₂) ⊕ Fin (u₁ + u₂) :=
  ((sumSplit m₁ m₂ u₁ u₂).trans (Equiv.sumCongr e₁ e₂)).trans (sumSplit n₁ n₂ u₁ u₂).symm

theorem traceEquiv_sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    traceEquiv (sumGlue e₁ e₂) = finEquivTensor (traceEquiv e₁) (traceEquiv e₂) := by
  have h1 : ∀ {x : Fin m₁ ⊕ Fin u₁} {y : Fin n₁},
      TracePath e₁ x y →
        TracePath (sumGlue e₁ e₂) ((sumSplit m₁ m₂ u₁ u₂).symm (Sum.inl x))
          (finSumFinEquiv (Sum.inl y)) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [sumGlue, sumSplit, h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := finSumFinEquiv (Sum.inl v'))
      · cases x' <;> simp [sumGlue, sumSplit, hstep]
      · simpa [sumSplit] using ih
  have h2 : ∀ {x : Fin m₂ ⊕ Fin u₂} {y : Fin n₂},
      TracePath e₂ x y →
        TracePath (sumGlue e₁ e₂) ((sumSplit m₁ m₂ u₁ u₂).symm (Sum.inr x))
          (finSumFinEquiv (Sum.inr y)) := by
    intro x y h
    induction h with
    | stop =>
      rename_i x' y' h0
      apply TracePath.stop
      cases x' <;> simp [sumGlue, sumSplit, h0]
    | step =>
      rename_i x' v' y' hstep _ ih
      apply TracePath.step (v := finSumFinEquiv (Sum.inr v'))
      · cases x' <;> simp [sumGlue, sumSplit, hstep]
      · simpa [sumSplit] using ih
  apply Equiv.ext; intro a
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective a
  rw [traceEquiv_apply, follow_eq_iff]
  cases z with
  | inl i =>
    have ht := h1 (tracePath_follow e₁ i)
    simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, sumSplit,
      finEquivTensor_inl, traceEquiv_apply] using ht
  | inr j =>
    have ht := h2 (tracePath_follow e₂ j)
    simpa [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, sumSplit,
      finEquivTensor_inr, traceEquiv_apply] using ht

theorem countCycles_sumGlue {m₁ n₁ u₁ m₂ n₂ u₂ : ℕ}
    (e₁ : Fin m₁ ⊕ Fin u₁ ≃ Fin n₁ ⊕ Fin u₁) (e₂ : Fin m₂ ⊕ Fin u₂ ≃ Fin n₂ ⊕ Fin u₂) :
    countCycles (sumGlue e₁ e₂) = countCycles e₁ + countCycles e₂ := by
  rw [countCycles_vanishing_tensor (sumGlue e₁ e₂)]
  let eAssoc : Fin ((m₁ + m₂) + u₁) ⊕ Fin u₂ ≃ Fin ((n₁ + n₂) + u₁) ⊕ Fin u₂ :=
    ((assocSum (m₁ + m₂) u₁ u₂).trans (sumGlue e₁ e₂)).trans (assocSum (n₁ + n₂) u₁ u₂).symm
  have hc2 : countCycles eAssoc = countCycles e₂ := by
    refine countCycles_eq_of_inr_eq eAssoc e₂ fun v w => ?_
    cases h : e₂ (Sum.inr v) <;> simp [eAssoc, sumGlue, sumSplit, assocSum, h]
  have hc1 : countCycles (toSumEquiv (traceEquiv eAssoc)) = countCycles e₁ := by
    refine countCycles_eq_of_inr_eq (toSumEquiv (traceEquiv eAssoc)) e₁ fun v w => ?_
    have hev : eAssoc (Sum.inl (finSumFinEquiv (Sum.inr v))) =
        match e₁ (Sum.inr v) with
        | Sum.inl y => Sum.inl (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl y))))
        | Sum.inr w' => Sum.inl (finSumFinEquiv (Sum.inr w')) := by
      cases h : e₁ (Sum.inr v) <;> simp [eAssoc, sumGlue, sumSplit, assocSum, h]
    cases h : e₁ (Sum.inr v) with
    | inl y =>
      rw [h] at hev
      have htr : traceEquiv eAssoc (finSumFinEquiv (Sum.inr v)) =
          finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl y))) :=
        (follow_eq_iff eAssoc _ _).2 (TracePath.stop hev)
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, htr]
    | inr w' =>
      rw [h] at hev
      have htr : traceEquiv eAssoc (finSumFinEquiv (Sum.inr v)) =
          finSumFinEquiv (Sum.inr w') :=
        (follow_eq_iff eAssoc _ _).2 (TracePath.stop hev)
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, htr]
  rw [hc2, hc1, Nat.add_comm]

/-! #### Involution-Trace Core: Fixed-Point-Freeness, Involutivity, and Even Cycle Count -/

/-- Conjugating `E = D ≫ (id ⊕ F)` by `(id ⊕ F)` yields `E.symm`. -/
theorem invTrace_symm_eq {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) :
    (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)).symm =
      (Equiv.sumCongr (Equiv.refl (Fin b)) F).trans
        ((D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)).trans
          (Equiv.sumCongr (Equiv.refl (Fin b)) F)) := by
  have hD_symm : D.symm = D := by
    apply Equiv.ext; intro x; apply D.injective; rw [Equiv.apply_symm_apply, hD_invol]
  have hF_symm : F.symm = F := by
    apply Equiv.ext; intro v; apply F.injective; rw [Equiv.apply_symm_apply, hF_invol]
  ext x
  cases x with
  | inl a =>
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inl, Equiv.refl_apply, hD_symm, Equiv.trans_apply]
    cases h : D (Sum.inl a) with
    | inl a' => simp
    | inr v => simp [hF_invol]
  | inr v =>
    simp only [Equiv.symm_trans_apply, Equiv.sumCongr_symm, Equiv.refl_symm, Equiv.sumCongr_apply,
      Sum.map_inr, hF_symm, hD_symm, Equiv.trans_apply]
    cases h : D (Sum.inr (F v)) with
    | inl a' => simp
    | inr w => simp [hF_invol]

/-- The traced bijection of `D ≫ (id ⊕ F)` is an involution. -/
theorem invTrace_involutive {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) :
    ∀ a : Fin b,
      traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F))
        (traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) a) = a := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  have hsymm : (traceEquiv E).symm = traceEquiv E := by
    rw [traceEquiv_symm, invTrace_symm_eq D hD_invol F hF_invol]
    have hF_symm : F.symm = F := by
      apply Equiv.ext; intro v; apply F.injective; rw [Equiv.apply_symm_apply, hF_invol]
    have hconj := traceEquiv_interface_conj E F
    rw [hF_symm] at hconj
    rw [← Equiv.trans_assoc, hconj]
  intro a
  calc
    traceEquiv E (traceEquiv E a) = (traceEquiv E).symm (traceEquiv E a) := by rw [hsymm]
    _ = a := Equiv.symm_apply_apply (traceEquiv E) a

/-- **Palindrome Lemma**: starting from any interface port `v : Fin u`, no path inside `Fin u`
under `E = D ≫ (id ⊕ F)` can reach its partner `F v`. -/
theorem no_uPath_flip {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    ∀ (n : ℕ) (v : Fin u),
      iterU (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) n v ≠ some (F v) := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v h
    match n with
    | 0 =>
      simp only [iterU] at h
      exact hF_ne v (Option.some.inj h).symm
    | 1 =>
      simp only [iterU, Equiv.trans_apply] at h
      cases hD : D (Sum.inr v) with
      | inl _ => rw [hD] at h; simp at h
      | inr w =>
        rw [hD] at h
        simp only [Equiv.sumCongr_apply, Sum.map_inr] at h
        have hw : w = v := F.injective (Option.some.inj h)
        rw [hw] at hD
        exact hD_ne (Sum.inr v) hD
    | k + 2 =>
      have hsplit1 : (k + 2) = 1 + (k + 1) := by omega
      have h1 := h
      rw [hsplit1, iterU_add] at h1
      cases hstep1 : iterU E 1 v with
      | none => rw [hstep1] at h1; simp at h1
      | some w₁ =>
        rw [hstep1, Option.bind_some] at h1
        have hEv : E (Sum.inr v) = Sum.inr w₁ := (iterU_one_eq_some E).1 hstep1
        have hDv : D (Sum.inr v) = Sum.inr (F w₁) := by
          cases hD : D (Sum.inr v) with
          | inl _ => simp [E, hD] at hEv
          | inr z =>
            simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inr] at hEv
            have hz : F z = w₁ := Sum.inr.inj hEv
            rw [← hz, hF_invol]
        have hDFw₁ : D (Sum.inr (F w₁)) = Sum.inr v := by
          rw [← hDv, hD_invol]
        have hEFw₁ : E (Sum.inr (F w₁)) = Sum.inr (F v) := by
          simp [E, hDFw₁]
        have hsplit2 : (k + 1) = k + 1 := rfl
        rw [hsplit2, iterU_add] at h1
        cases hstep2 : iterU E k w₁ with
        | none => rw [hstep2] at h1; simp at h1
        | some w₂ =>
          rw [hstep2, Option.bind_some] at h1
          have hEw₂ : E (Sum.inr w₂) = Sum.inr (F v) := (iterU_one_eq_some E).1 h1
          have hw₂ : w₂ = F w₁ := Sum.inr.inj (E.injective (hEw₂.trans hEFw₁.symm))
          rw [hw₂] at hstep2
          exact ih k (by omega) w₁ hstep2

/-- The traced bijection of `D ≫ (id ⊕ F)` has no fixed points. -/
theorem invTrace_no_fixed {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    ∀ a : Fin b, traceEquiv (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)) a ≠ a := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  intro a hfix
  have htp : TracePath E (Sum.inl a) a := (follow_eq_iff E a a).1 hfix
  rcases (tracePath_iff_uPath (e := E)).1 htp with h0 | ⟨v, w, hv, hu, hw⟩
  · cases hD : D (Sum.inl a) with
    | inl a' =>
      simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.refl_apply] at h0
      rw [Sum.inl.inj h0] at hD
      exact hD_ne (Sum.inl a) hD
    | inr _ => simp [E, hD] at h0
  · have hDa : D (Sum.inl a) = Sum.inr (F v) := by
      cases hD : D (Sum.inl a) with
      | inl _ => simp [E, hD] at hv
      | inr z =>
        simp only [E, Equiv.trans_apply, hD, Equiv.sumCongr_apply, Sum.map_inr] at hv
        rw [← Sum.inr.inj hv, hF_invol]
    have hEFv : E (Sum.inr (F v)) = Sum.inl a := by
      have hD2 : D (Sum.inr (F v)) = Sum.inl a := by rw [← hDa, hD_invol]
      simp [E, hD2]
    have hw_eq : w = F v := Sum.inr.inj (E.injective (hw.trans hEFv.symm))
    subst hw_eq
    have hu_iter : ∀ {x y : Fin u}, UPath E x y → ∃ k : ℕ, iterU E k x = some y := by
      intro x y hup
      induction hup with
      | refl _ => exact ⟨0, rfl⟩
      | step hst _ ih =>
        obtain ⟨k, hk⟩ := ih
        exact ⟨k + 1, by simp [iterU, hst, hk]⟩
    obtain ⟨k, hk⟩ := hu_iter hu
    exact no_uPath_flip D hD_invol hD_ne F hF_invol hF_ne k v hk

/-- Every closed cycle of `D ≫ (id ⊕ F)` is paired with its distinct reversed twin under `F`,
so `countCycles (D ≫ (id ⊕ F))` is always even! -/
theorem invTrace_even_cycles {b u : ℕ}
    (D : Equiv.Perm (Fin b ⊕ Fin u)) (hD_invol : ∀ x, D (D x) = x) (hD_ne : ∀ x, D x ≠ x)
    (F : Equiv.Perm (Fin u)) (hF_invol : ∀ v, F (F v) = v) (hF_ne : ∀ v, F v ≠ v) :
    Even (countCycles (D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F))) := by
  let E := D.trans (Equiv.sumCongr (Equiv.refl (Fin b)) F)
  have hiter_symm : ∀ (k : ℕ) (v : Fin u),
      iterU E.symm k (F v) = (iterU E k v).map F := by
    intro k
    induction k with
    | zero => intro v; rfl
    | succ k ih =>
      intro v
      have hstep : E.symm (Sum.inr (F v)) =
          Equiv.sumCongr (Equiv.refl (Fin b)) F (E (Sum.inr v)) := by
        rw [invTrace_symm_eq D hD_invol F hF_invol]
        simp [E, hF_invol]
      simp only [iterU, hstep]
      cases hE : E (Sum.inr v) with
      | inl _ => simp
      | inr w => simp [ih w]
  have hcyc_F : ∀ v : Fin u, isCycleVertex E (F v) = isCycleVertex E v := by
    intro v
    rw [← isCycleVertex_symm_iff E (F v)]
    unfold isCycleVertex
    rw [hiter_symm]
    cases iterU E u v <;> rfl
  let revSet : CycleSet E → CycleSet E := fun x =>
    ⟨F x.val, by rw [hcyc_F]; exact x.property⟩
  have hrev_invol : ∀ x : CycleSet E, revSet (revSet x) = x :=
    fun x => Subtype.ext (hF_invol x.val)
  have hrev_step : ∀ x : CycleSet E,
      cyclePerm E (revSet (cyclePerm E x)) = revSet x := by
    intro x
    apply Subtype.ext
    have hx := cyclePerm_apply_eq E x
    have hstep : E.symm (Sum.inr (F x.val)) = Sum.inr (F (cyclePerm E x).val) := by
      rw [invTrace_symm_eq D hD_invol F hF_invol]
      simp [E, hF_invol, hx]
    have hfwd : E (Sum.inr (F (cyclePerm E x).val)) = Sum.inr (F x.val) :=
      ((Equiv.symm_apply_eq E).1 hstep).symm
    have hcp := cyclePerm_apply_eq E (revSet (cyclePerm E x))
    exact Sum.inr.inj (hcp.symm.trans hfwd)
  have hrev_same : ∀ a b : CycleSet E, SameCycle E a b → SameCycle E (revSet a) (revSet b) := by
    rintro a b ⟨k, rfl⟩
    have haux : ∀ (n : ℕ) (x : CycleSet E),
        SameCycle E (revSet ((cyclePerm E)^[n] x)) (revSet x) := by
      intro n
      induction n with
      | zero => intro x; exact SameCycle.refl E (revSet x)
      | succ n ih =>
        intro x
        rw [Function.iterate_succ_apply]
        exact (ih (cyclePerm E x)).trans ⟨1, hrev_step x⟩
    exact (haux k a).symm
  let revQuot : CycleQuot E → CycleQuot E :=
    Quotient.lift (fun x => Quotient.mk (sameCycleSetoid E) (revSet x))
      (fun a b h => Quotient.sound (hrev_same a b h))
  have hq_invol : ∀ q : CycleQuot E, revQuot (revQuot q) = q := by
    intro q
    refine Quotient.inductionOn q fun x => ?_
    change Quotient.mk (sameCycleSetoid E) (revSet (revSet x)) = Quotient.mk (sameCycleSetoid E) x
    rw [hrev_invol]
  have hq_ne : ∀ q : CycleQuot E, revQuot q ≠ q := by
    intro q hq
    refine Quotient.inductionOn q (fun x hq => ?_) hq
    have hsc : SameCycle E (revSet x) x := Quotient.exact hq
    obtain ⟨k, hk⟩ := hsc.symm
    have hiter := cyclePerm_iterate_val E k x
    rw [hk] at hiter
    exact no_uPath_flip D hD_invol hD_ne F hF_invol hF_ne k x.val hiter
  rw [countCycles_eq_card_quot]
  exact even_card_of_fpf_invol revQuot hq_invol hq_ne

/-! #### Basic Operations and Constructive Composition on `BrauerDiagram` -/

/-- Lift a wire bijection `e : Fin m ≃ Fin n` to a loop-free Brauer diagram pairing
`inl i ↔ inr (e i)`. -/
def ofEquiv {m n : ℕ} (e : Fin m ≃ Fin n) : BrauerDiagram m n where
  inv :=
    { toFun := Sum.elim (fun i => Sum.inr (e i)) (fun j => Sum.inl (e.symm j))
      invFun := Sum.elim (fun i => Sum.inr (e i)) (fun j => Sum.inl (e.symm j))
      left_inv := fun x => by cases x <;> simp
      right_inv := fun x => by cases x <;> simp }
  inv_involutive x := by cases x <;> simp
  inv_no_fixed x := by cases x <;> simp
  loops := 0

/-- Identity Brauer diagram on `n` wires. -/
def id (n : ℕ) : BrauerDiagram n n := ofEquiv (Equiv.refl (Fin n))

/-- Braiding Brauer diagram swapping `m` and `n` wires. -/
def braid (m n : ℕ) : BrauerDiagram (m + n) (n + m) := ofEquiv (finEquivBraid m n)

/-- Generating cup `0 ⟶ 2` pairing output `0` with output `1`. -/
def cup : BrauerDiagram 0 2 where
  inv :=
    { toFun := Sum.elim Fin.elim0 (fun j => Sum.inr (finEquivBraid 1 1 j))
      invFun := Sum.elim Fin.elim0 (fun j => Sum.inr (finEquivBraid 1 1 j))
      left_inv := fun x => by
        cases x with
        | inl i => exact i.elim0
        | inr j =>
          apply congrArg Sum.inr; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hj := j.isLt; split_ifs <;> omega
      right_inv := fun x => by
        cases x with
        | inl i => exact i.elim0
        | inr j =>
          apply congrArg Sum.inr; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hj := j.isLt; split_ifs <;> omega }
  inv_involutive x := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      apply congrArg Sum.inr; apply Fin.ext
      simp only [finEquivBraid_apply_val]
      have hj := j.isLt; split_ifs <;> omega
  inv_no_fixed x := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      intro h
      have hv := congrArg Fin.val (Sum.inr.inj h)
      simp only [finEquivBraid_apply_val] at hv
      have hj := j.isLt; split_ifs at hv <;> omega
  loops := 0

/-- Generating cap `2 ⟶ 0` pairing input `0` with input `1`. -/
def cap : BrauerDiagram 2 0 where
  inv :=
    { toFun := Sum.elim (fun i => Sum.inl (finEquivBraid 1 1 i)) Fin.elim0
      invFun := Sum.elim (fun i => Sum.inl (finEquivBraid 1 1 i)) Fin.elim0
      left_inv := fun x => by
        cases x with
        | inl i =>
          apply congrArg Sum.inl; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hi := i.isLt; split_ifs <;> omega
        | inr j => exact j.elim0
      right_inv := fun x => by
        cases x with
        | inl i =>
          apply congrArg Sum.inl; apply Fin.ext
          simp only [finEquivBraid_apply_val]
          have hi := i.isLt; split_ifs <;> omega
        | inr j => exact j.elim0 }
  inv_involutive x := by
    cases x with
    | inl i =>
      apply congrArg Sum.inl; apply Fin.ext
      simp only [finEquivBraid_apply_val]
      have hi := i.isLt; split_ifs <;> omega
    | inr j => exact j.elim0
  inv_no_fixed x := by
    cases x with
    | inl i =>
      intro h
      have hv := congrArg Fin.val (Sum.inl.inj h)
      simp only [finEquivBraid_apply_val] at hv
      have hi := i.isLt; split_ifs at hv <;> omega
    | inr j => exact j.elim0
  loops := 0

/-- Dagger (vertical reflection) of a Brauer diagram: swaps inputs and outputs. -/
def dagger {m n : ℕ} (d : BrauerDiagram m n) : BrauerDiagram n m where
  inv := ((Equiv.sumComm (Fin n) (Fin m)).trans d.inv).trans (Equiv.sumComm (Fin m) (Fin n))
  inv_involutive x := by simp [d.inv_involutive]
  inv_no_fixed x h := by
    have h' := congrArg (Equiv.sumComm (Fin n) (Fin m)) h
    simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_swap] at h'
    exact d.inv_no_fixed (Sum.swap x) h'
  loops := d.loops

/-- Tensor product (side-by-side placement) of two Brauer diagrams. -/
def tensor {m₁ n₁ m₂ n₂ : ℕ} (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    BrauerDiagram (m₁ + m₂) (n₁ + n₂) where
  inv := ((sumSplit m₁ m₂ n₁ n₂).trans (Equiv.sumCongr d₁.inv d₂.inv)).trans
    (sumSplit m₁ m₂ n₁ n₂).symm
  inv_involutive x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    cases h : sumSplit m₁ m₂ n₁ n₂ x with
    | inl a =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl, d₁.inv_involutive]
      rw [← h, Equiv.symm_apply_apply]
    | inr b =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr, d₂.inv_involutive]
      rw [← h, Equiv.symm_apply_apply]
  inv_no_fixed x h := by
    have h' := congrArg (sumSplit m₁ m₂ n₁ n₂) h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
    cases hs : sumSplit m₁ m₂ n₁ n₂ x with
    | inl a =>
      rw [hs] at h'
      exact d₁.inv_no_fixed a (Sum.inl.inj h')
    | inr b =>
      rw [hs] at h'
      exact d₂.inv_no_fixed b (Sum.inr.inj h')
  loops := d₁.loops + d₂.loops

/-- Canonical port-regrouping for composing `d₁ : m ⟶ k` with `d₂ : k ⟶ l`:
maps outer boundary `Fin (m + l)` and interface `Fin (k + k)` to
`(Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l)`. -/
def compSplit (m k l : ℕ) :
    Fin (m + l) ⊕ Fin (k + k) ≃ (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
        | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
      invFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
        | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
        | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
      left_inv := fun x => by rcases x with (i | j) | (a | b) <;> rfl
      right_inv := fun x => by rcases x with (i | a) | (b | j) <;> rfl }

/-- Disjoint-union involution of `d₁` and `d₂` on `Fin (m + l) ⊕ Fin (k + k)`. -/
def compDisjoint {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Equiv.Perm (Fin (m + l) ⊕ Fin (k + k)) :=
  ((compSplit m k l).trans (Equiv.sumCongr d₁.inv d₂.inv)).trans (compSplit m k l).symm

theorem compDisjoint_involutive {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l)
    (x : Fin (m + l) ⊕ Fin (k + k)) :
    compDisjoint d₁ d₂ (compDisjoint d₁ d₂ x) = x := by
  simp only [compDisjoint, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases h : compSplit m k l x with
  | inl a =>
    simp only [Equiv.sumCongr_apply, Sum.map_inl, d₁.inv_involutive]
    rw [← h, Equiv.symm_apply_apply]
  | inr b =>
    simp only [Equiv.sumCongr_apply, Sum.map_inr, d₂.inv_involutive]
    rw [← h, Equiv.symm_apply_apply]

theorem compDisjoint_no_fixed {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l)
    (x : Fin (m + l) ⊕ Fin (k + k)) :
    compDisjoint d₁ d₂ x ≠ x := by
  intro h
  have h' := congrArg (compSplit m k l) h
  simp only [compDisjoint, Equiv.trans_apply, Equiv.apply_symm_apply] at h'
  cases hs : compSplit m k l x with
  | inl a => rw [hs] at h'; exact d₁.inv_no_fixed a (Sum.inl.inj h')
  | inr b => rw [hs] at h'; exact d₂.inv_no_fixed b (Sum.inr.inj h')

/-- Interface flip `Fin (k + k) ≃ Fin (k + k)` identifying output `a` of `d₁` with input `a` of
`d₂`. -/
def flipU (k : ℕ) : Equiv.Perm (Fin (k + k)) := finEquivBraid k k

theorem flipU_inl (k : ℕ) (a : Fin k) :
    flipU k (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inr a) :=
  finEquivBraid_inl k k a

theorem flipU_inr (k : ℕ) (b : Fin k) :
    flipU k (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inl b) :=
  finEquivBraid_inr k k b

theorem flipU_involutive (k : ℕ) (v : Fin (k + k)) : flipU k (flipU k v) = v := by
  apply Fin.ext
  simp only [flipU, finEquivBraid_apply_val]
  have hv := v.isLt; split_ifs <;> omega

theorem flipU_no_fixed (k : ℕ) (v : Fin (k + k)) : flipU k v ≠ v := by
  intro h
  have hv := congrArg Fin.val h
  simp only [flipU, finEquivBraid_apply_val] at hv
  have hlt := v.isLt; split_ifs at hv <;> omega

/-- Glued bijection on `Fin (m + l) ⊕ Fin (k + k)` for composing `d₁` and `d₂`. -/
def glueEquiv {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Equiv.Perm (Fin (m + l) ⊕ Fin (k + k)) :=
  (compDisjoint d₁ d₂).trans (Equiv.sumCongr (Equiv.refl (Fin (m + l))) (flipU k))

theorem glueEquiv_even_cycles {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    Even (countCycles (glueEquiv d₁ d₂)) :=
  invTrace_even_cycles (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
    (compDisjoint_no_fixed d₁ d₂) (flipU k) (flipU_involutive k) (flipU_no_fixed k)

/-- Constructive composition of Brauer diagrams via `FreeTracedBij.traceEquiv` and
`FreeTracedBij.countCycles / 2`. -/
def comp {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) : BrauerDiagram m l where
  inv := (finSumFinEquiv.trans (traceEquiv (glueEquiv d₁ d₂))).trans finSumFinEquiv.symm
  inv_involutive x := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    dsimp only [glueEquiv]
    rw [invTrace_involutive (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
      (flipU k) (flipU_involutive k)]
    exact Equiv.symm_apply_apply finSumFinEquiv x
  inv_no_fixed x h := by
    have h' := congrArg finSumFinEquiv h
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h'
    exact invTrace_no_fixed (compDisjoint d₁ d₂) (compDisjoint_involutive d₁ d₂)
      (compDisjoint_no_fixed d₁ d₂) (flipU k) (flipU_involutive k) (flipU_no_fixed k)
      (finSumFinEquiv x) h'
  loops := d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2

/-! #### Algebraic Laws of `BrauerDiagram` -/

/-- Helper: if `e` exits `Fin u` in at most 2 steps from every `v : Fin u`,
then `countCycles e = 0`. -/
theorem countCycles_eq_zero_of_iterU_two_none {m n u : ℕ} (e : Fin m ⊕ Fin u ≃ Fin n ⊕ Fin u)
    (h : ∀ v : Fin u, iterU e 2 v = none) : countCycles e = 0 := by
  unfold countCycles
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hmin
  simp only [isCycleMin, Bool.and_eq_true] at hmin
  have h2 := isCycleVertex_forall_isSome e hmin.1 2
  rw [h v] at h2
  simp at h2

/-- Composing a Brauer diagram on the right with a wire permutation `ofEquiv e` simply
re-indexes its outputs by `e` and creates zero loops. -/
theorem comp_ofEquiv {m k l : ℕ} (d : BrauerDiagram m k) (e : Fin k ≃ Fin l) :
    comp d (ofEquiv e) =
      { inv := ((Equiv.sumCongr (Equiv.refl (Fin m)) e.symm).trans d.inv).trans
          (Equiv.sumCongr (Equiv.refl (Fin m)) e)
        inv_involutive := fun x => by simp [d.inv_involutive]
        inv_no_fixed := fun x h => by
          have h' := congrArg (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm) h
          have h'' : d.inv (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x) =
              Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x := by
            simpa [Equiv.trans_apply] using h'
          exact d.inv_no_fixed (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm x) h''
        loops := d.loops } := by
  have hcyc : countCycles (glueEquiv d (ofEquiv e)) = 0 := by
    apply countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl a =>
      cases hda : d.inv (Sum.inr a) with
      | inl i =>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, glueEquiv,
          compDisjoint, compSplit, hda]
      | inr a' =>
        have hstep1 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inl a))) =
            Sum.inr (finSumFinEquiv (Sum.inr a')) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hda, flipU_inl]
        have hstep2 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inr a'))) =
            Sum.inl (finSumFinEquiv (Sum.inr (e a'))) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1, hstep2]
    | inr b =>
      have hstep1 : glueEquiv d (ofEquiv e) (Sum.inr (finSumFinEquiv (Sum.inr b))) =
          Sum.inl (finSumFinEquiv (Sum.inr (e b))) := by
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
          compDisjoint, compSplit, ofEquiv]
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1]
  ext x
  · simp only [comp, Equiv.trans_apply]
    have htr : ∀ z : Fin m ⊕ Fin l,
        traceEquiv (glueEquiv d (ofEquiv e)) (finSumFinEquiv z) =
          finSumFinEquiv (Equiv.sumCongr (Equiv.refl (Fin m)) e
            (d.inv (Equiv.sumCongr (Equiv.refl (Fin m)) e.symm z))) := by
      intro z
      rw [traceEquiv_apply, follow_eq_iff]
      cases z with
      | inl i =>
        cases hdi : d.inv (Sum.inl i) with
        | inl i' =>
          apply TracePath.stop
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdi]
        | inr a =>
          refine TracePath.step (v := finSumFinEquiv (Sum.inr a)) ?_ (TracePath.stop ?_)
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hdi, flipU_inl]
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, ofEquiv, hdi]
      | inr j =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inl (e.symm j))) ?_ ?_
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv, flipU_inr]
        · cases hd : d.inv (Sum.inr (e.symm j)) with
          | inl i' =>
            apply TracePath.stop
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hd]
          | inr a' =>
            refine TracePath.step (v := finSumFinEquiv (Sum.inr a')) ?_ (TracePath.stop ?_)
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, hd, flipU_inl]
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, ofEquiv, hd]
    rw [htr x, Equiv.symm_apply_apply]
  · change d.loops + 0 + countCycles (glueEquiv d (ofEquiv e)) / 2 = d.loops
    rw [hcyc]; simp

/-- Composing a Brauer diagram on the left with a wire permutation `ofEquiv e` simply
re-indexes its inputs by `e.symm` and creates zero loops. -/
theorem ofEquiv_comp {m k l : ℕ} (e : Fin m ≃ Fin k) (d : BrauerDiagram k l) :
    comp (ofEquiv e) d =
      { inv := ((Equiv.sumCongr e (Equiv.refl (Fin l))).trans d.inv).trans
          (Equiv.sumCongr e.symm (Equiv.refl (Fin l)))
        inv_involutive := fun x => by simp [d.inv_involutive]
        inv_no_fixed := fun x h => by
          have h' := congrArg (Equiv.sumCongr e (Equiv.refl (Fin l))) h
          have h'' : d.inv (Equiv.sumCongr e (Equiv.refl (Fin l)) x) =
              Equiv.sumCongr e (Equiv.refl (Fin l)) x := by
            simpa [Equiv.trans_apply] using h'
          exact d.inv_no_fixed (Equiv.sumCongr e (Equiv.refl (Fin l)) x) h''
        loops := d.loops } := by
  have hcyc : countCycles (glueEquiv (ofEquiv e) d) = 0 := by
    apply countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl a =>
      have hstep1 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inl a))) =
          Sum.inl (finSumFinEquiv (Sum.inl (e.symm a))) := by
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
          compDisjoint, compSplit, ofEquiv]
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1]
    | inr b =>
      cases hdb : d.inv (Sum.inl b) with
      | inr j =>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, glueEquiv,
          compDisjoint, compSplit, hdb]
      | inl b' =>
        have hstep1 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inr b))) =
            Sum.inr (finSumFinEquiv (Sum.inl b')) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdb, flipU_inr]
        have hstep2 : glueEquiv (ofEquiv e) d (Sum.inr (finSumFinEquiv (Sum.inl b'))) =
            Sum.inl (finSumFinEquiv (Sum.inl (e.symm b'))) := by
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv]
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU, hstep1, hstep2]
  ext x
  · simp only [comp, Equiv.trans_apply]
    have htr : ∀ z : Fin m ⊕ Fin l,
        traceEquiv (glueEquiv (ofEquiv e) d) (finSumFinEquiv z) =
          finSumFinEquiv (Equiv.sumCongr e.symm (Equiv.refl (Fin l))
            (d.inv (Equiv.sumCongr e (Equiv.refl (Fin l)) z))) := by
      intro z
      rw [traceEquiv_apply, follow_eq_iff]
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inr (e i))) ?_ ?_
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, ofEquiv, flipU_inl]
        · cases hd : d.inv (Sum.inl (e i)) with
          | inr j' =>
            apply TracePath.stop
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hd]
          | inl b' =>
            refine TracePath.step (v := finSumFinEquiv (Sum.inl b')) ?_ (TracePath.stop ?_)
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, hd, flipU_inr]
            · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
                compDisjoint, compSplit, ofEquiv, hd]
      | inr j =>
        cases hdj : d.inv (Sum.inr j) with
        | inr j' =>
          apply TracePath.stop
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
            compDisjoint, compSplit, hdj]
        | inl b =>
          refine TracePath.step (v := finSumFinEquiv (Sum.inl b)) ?_ (TracePath.stop ?_)
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, hdj, flipU_inr]
          · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv,
              compDisjoint, compSplit, ofEquiv, hdj]
    rw [htr x, Equiv.symm_apply_apply]
  · change 0 + d.loops + countCycles (glueEquiv (ofEquiv e) d) / 2 = d.loops
    rw [hcyc]; simp

theorem id_comp {m n : ℕ} (d : BrauerDiagram m n) : comp (id m) d = d := by
  rw [id, ofEquiv_comp]
  ext x <;> simp

theorem comp_id {m n : ℕ} (d : BrauerDiagram m n) : comp d (id n) = d := by
  rw [id, comp_ofEquiv]
  ext x <;> simp

theorem ofEquiv_trans {m k l : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin l) :
    comp (ofEquiv e₁) (ofEquiv e₂) = ofEquiv (e₁.trans e₂) := by
  rw [comp_ofEquiv]
  ext x
  · cases x <;> simp [ofEquiv]
  · rfl

theorem ofEquiv_tensor {m₁ n₁ m₂ n₂ : ℕ} (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    tensor (ofEquiv e₁) (ofEquiv e₂) = ofEquiv (finEquivTensor e₁ e₂) := by
  ext x
  · cases x with
    | inl i =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective i
      cases z <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, ofEquiv,
        sumSplit, finEquivTensor_inl, finEquivTensor_inr]
    | inr j =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective j
      cases z <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, ofEquiv,
        sumSplit, finEquivTensor]
  · rfl

/-- Simultaneous 3-way gluing bijection on `Fin (m + r) ⊕ Fin ((k + k) + (l + l))` used to prove
associativity `(d₁ ≫ d₂) ≫ d₃ = d₁ ≫ (d₂ ≫ d₃)` in one shot via `FreeTracedBij`! -/
def tripleSplit (m k l r : ℕ) :
    Fin (m + r) ⊕ Fin ((k + k) + (l + l)) ≃
      ((Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin l)) ⊕ (Fin l ⊕ Fin r) :=
  (Equiv.sumCongr finSumFinEquiv.symm
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm))).trans
    { toFun := fun
        | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl (Sum.inl i))
        | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
        | Sum.inr (Sum.inl (Sum.inl a)) => Sum.inl (Sum.inl (Sum.inr a))
        | Sum.inr (Sum.inl (Sum.inr b)) => Sum.inl (Sum.inr (Sum.inl b))
        | Sum.inr (Sum.inr (Sum.inl c)) => Sum.inl (Sum.inr (Sum.inr c))
        | Sum.inr (Sum.inr (Sum.inr d)) => Sum.inr (Sum.inl d)
      invFun := fun
        | Sum.inl (Sum.inl (Sum.inl i)) => Sum.inl (Sum.inl i)
        | Sum.inl (Sum.inl (Sum.inr a)) => Sum.inr (Sum.inl (Sum.inl a))
        | Sum.inl (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inl (Sum.inr b))
        | Sum.inl (Sum.inr (Sum.inr c)) => Sum.inr (Sum.inr (Sum.inl c))
        | Sum.inr (Sum.inl d) => Sum.inr (Sum.inr (Sum.inr d))
        | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
      left_inv := fun x => by rcases x with (i | j) | ((a | b) | (c | d)) <;> rfl
      right_inv := fun x => by rcases x with ((i | a) | (b | c)) | (d | j) <;> rfl }

def tripleGlue {m k l r : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) (d₃ : BrauerDiagram l r) :
    Equiv.Perm (Fin (m + r) ⊕ Fin ((k + k) + (l + l))) :=
  (((tripleSplit m k l r).trans
      (Equiv.sumCongr (Equiv.sumCongr d₁.inv d₂.inv) d₃.inv)).trans
    (tripleSplit m k l r).symm).trans
    (Equiv.sumCongr (Equiv.refl (Fin (m + r))) (finEquivTensor (flipU k) (flipU l)))

/-- Associativity of Brauer diagram composition: `(d₁ ≫ d₂) ≫ d₃ = d₁ ≫ (d₂ ≫ d₃)`. -/
theorem comp_assoc {m k l r : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) (d₃ : BrauerDiagram l r) :
    comp (comp d₁ d₂) d₃ = comp d₁ (comp d₂ d₃) := by
  let T := tripleGlue d₁ d₂ d₃
  -- Right view: trace `l + l` first, then `k + k` -> equals `comp d₁ (comp d₂ d₃)`.
  have hRight :
      traceEquiv T = traceEquiv (glueEquiv d₁ (comp d₂ d₃)) ∧
      countCycles T = countCycles (glueEquiv d₂ d₃) + countCycles (glueEquiv d₁ (comp d₂ d₃)) := by
    let TR : Equiv.Perm (Fin ((m + r) + (k + k)) ⊕ Fin (l + l)) :=
      ((assocSum (m + r) (k + k) (l + l)).trans T).trans (assocSum (m + r) (k + k) (l + l)).symm
    let bR : Fin ((m + r) + (k + k)) ≃ Fin ((m + k) + (k + r)) :=
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
        ({ toFun := fun
            | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inl (Sum.inr j) => Sum.inr (Sum.inr j)
            | Sum.inr (Sum.inl a) => Sum.inl (Sum.inr a)
            | Sum.inr (Sum.inr b) => Sum.inr (Sum.inl b)
           invFun := fun
            | Sum.inl (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inl (Sum.inr a) => Sum.inr (Sum.inl a)
            | Sum.inr (Sum.inl b) => Sum.inr (Sum.inr b)
            | Sum.inr (Sum.inr j) => Sum.inl (Sum.inr j)
           left_inv := fun x => by rcases x with (i | j) | (a | b) <;> rfl
           right_inv := fun x => by rcases x with (i | a) | (b | j) <;> rfl } :
          (Fin m ⊕ Fin r) ⊕ (Fin k ⊕ Fin k) ≃ (Fin m ⊕ Fin k) ⊕ (Fin k ⊕ Fin r))).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
    let d₁_fin : Equiv.Perm (Fin (m + k)) :=
      (finSumFinEquiv.symm.trans d₁.inv).trans finSumFinEquiv
    let e1R : Fin (m + k) ⊕ Fin 0 ≃ Fin (m + k) ⊕ Fin 0 :=
      Equiv.sumCongr d₁_fin (Equiv.refl (Fin 0))
    let e2R : Fin (k + r) ⊕ Fin (l + l) ≃ Fin (k + r) ⊕ Fin (l + l) := glueEquiv d₂ d₃
    let uCast : Fin (l + l) ≃ Fin (0 + (l + l)) :=
      (Fin.castOrderIso (Nat.zero_add (l + l)).symm).toEquiv
    let βR : Fin ((m + k) + (k + r)) ≃ Fin ((m + r) + (k + k)) :=
      bR.symm.trans (finEquivTensor (Equiv.refl (Fin (m + r))) (flipU k))
    have hTR_eq :
        TR = ((Equiv.sumCongr bR uCast).trans (sumGlue e1R e2R)).trans
          (Equiv.sumCongr βR uCast.symm) := by
      have huCast : ∀ v : Fin (l + l), uCast v = finSumFinEquiv (Sum.inr v) :=
        fun v => Fin.ext (by simp [uCast])
      have huCast_symm : ∀ v : Fin (l + l), uCast.symm (finSumFinEquiv (Sum.inr v)) = v :=
        fun v => by rw [← huCast v, Equiv.symm_apply_apply]
      ext x
      cases x with
      | inl z =>
        obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
        cases z with
        | inl mr =>
          obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
          cases mr with
          | inl i =>
            cases h1 : d₁.inv (Sum.inl i) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e1R, d₁_fin, h1,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl]
          | inr j =>
            cases h3 : d₃.inv (Sum.inr j) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
                compSplit, huCast_symm, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
        | inr kk =>
          obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
          cases kk with
          | inl a =>
            cases h1 : d₁.inv (Sum.inr a) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e1R, d₁_fin, h1,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl]
          | inr b =>
            cases h2 : d₂.inv (Sum.inl b) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
                tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
                compSplit, huCast_symm, h2, finEquivTensor_inl, finEquivTensor_inr, flipU_inl,
                flipU_inr]
      | inr ll =>
        obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
        cases ll with
        | inl c =>
          cases h2 : d₂.inv (Sum.inr c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
              tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
              compSplit, huCast, huCast_symm, h2, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, flipU_inr]
        | inr d =>
          cases h3 : d₃.inv (Sum.inl d) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TR, T, tripleGlue,
              tripleSplit, assocSum, bR, βR, sumGlue, sumSplit, e2R, glueEquiv, compDisjoint,
              compSplit, huCast, huCast_symm, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
    have hTR_tr : traceEquiv TR = (bR.trans (finEquivTensor d₁_fin (traceEquiv e2R))).trans βR := by
      have h1 : traceEquiv e1R = d₁_fin := by
        apply Equiv.ext; intro a
        rw [traceEquiv_apply, follow_eq_iff]
        apply TracePath.stop
        simp [e1R]
      rw [hTR_eq, traceEquiv_conj, traceEquiv_sumGlue, h1]
    have hTR_cyc : countCycles TR = countCycles (glueEquiv d₂ d₃) := by
      rw [hTR_eq, countCycles_conj, countCycles_sumGlue, countCycles_zero, Nat.zero_add]
    have hGlue : toSumEquiv (traceEquiv TR) = glueEquiv d₁ (comp d₂ d₃) := by
      rw [hTR_tr]
      ext x
      cases x with
      | inl mr =>
        obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
        cases mr with
        | inl i =>
          cases h1 : d₁.inv (Sum.inl i) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              d₁_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, h1]
        | inr j =>
          cases h23 : (comp d₂ d₃).inv (Sum.inr j) with
          | inl b =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inr j)) =
                finSumFinEquiv (Sum.inl b) := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inr, h23, htr]
          | inr j' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inr j)) =
                finSumFinEquiv (Sum.inr j') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h23, htr]
      | inr kk =>
        obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
        cases kk with
        | inl a =>
          cases h1 : d₁.inv (Sum.inr a) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              d₁_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inl, h1]
        | inr b =>
          cases h23 : (comp d₂ d₃).inv (Sum.inl b) with
          | inl b' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inl b)) =
                finSumFinEquiv (Sum.inl b') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inr, h23, htr]
          | inr j' =>
            have htr : traceEquiv e2R (finSumFinEquiv (Sum.inl b)) =
                finSumFinEquiv (Sum.inr j') := by
              have := congrArg finSumFinEquiv h23
              simpa [comp, e2R] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bR, βR,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h23, htr]
    constructor
    · rw [traceEquiv_vanishing_tensor T]; exact congrArg traceEquiv hGlue
    · rw [countCycles_vanishing_tensor T, hTR_cyc, hGlue]
  -- Left view: conjugate `T` by `finEquivBraid (k + k) (l + l)` on interface, trace `k + k` first.
  let sw : Fin ((l + l) + (k + k)) ≃ Fin ((k + k) + (l + l)) := finEquivBraid (l + l) (k + k)
  let T' : Equiv.Perm (Fin (m + r) ⊕ Fin ((l + l) + (k + k))) :=
    ((Equiv.sumCongr (Equiv.refl (Fin (m + r))) sw).trans T).trans
      (Equiv.sumCongr (Equiv.refl (Fin (m + r))) sw.symm)
  have hSwap_tr : traceEquiv T' = traceEquiv T := traceEquiv_interface_conj T sw
  have hSwap_cyc : countCycles T' = countCycles T := countCycles_interface_conj T sw
  have hLeft :
      traceEquiv T' = traceEquiv (glueEquiv (comp d₁ d₂) d₃) ∧
      countCycles T' = countCycles (glueEquiv d₁ d₂) + countCycles (glueEquiv (comp d₁ d₂) d₃) := by
    let TL : Equiv.Perm (Fin ((m + r) + (l + l)) ⊕ Fin (k + k)) :=
      ((assocSum (m + r) (l + l) (k + k)).trans T').trans (assocSum (m + r) (l + l) (k + k)).symm
    let bL : Fin ((m + r) + (l + l)) ≃ Fin ((l + r) + (m + l)) :=
      ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
        ({ toFun := fun
            | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
            | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
            | Sum.inr (Sum.inl c) => Sum.inr (Sum.inr c)
            | Sum.inr (Sum.inr d) => Sum.inl (Sum.inl d)
           invFun := fun
            | Sum.inl (Sum.inl d) => Sum.inr (Sum.inr d)
            | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
            | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
            | Sum.inr (Sum.inr c) => Sum.inr (Sum.inl c)
           left_inv := fun x => by rcases x with (i | j) | (c | d) <;> rfl
           right_inv := fun x => by rcases x with (d | j) | (i | c) <;> rfl } :
          (Fin m ⊕ Fin r) ⊕ (Fin l ⊕ Fin l) ≃ (Fin l ⊕ Fin r) ⊕ (Fin m ⊕ Fin l))).trans
        ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
    let d₃_fin : Equiv.Perm (Fin (l + r)) :=
      (finSumFinEquiv.symm.trans d₃.inv).trans finSumFinEquiv
    let e1L : Fin (l + r) ⊕ Fin 0 ≃ Fin (l + r) ⊕ Fin 0 :=
      Equiv.sumCongr d₃_fin (Equiv.refl (Fin 0))
    let e2L : Fin (m + l) ⊕ Fin (k + k) ≃ Fin (m + l) ⊕ Fin (k + k) := glueEquiv d₁ d₂
    let uCast : Fin (k + k) ≃ Fin (0 + (k + k)) :=
      (Fin.castOrderIso (Nat.zero_add (k + k)).symm).toEquiv
    let βL : Fin ((l + r) + (m + l)) ≃ Fin ((m + r) + (l + l)) :=
      bL.symm.trans (finEquivTensor (Equiv.refl (Fin (m + r))) (flipU l))
    have hTL_eq :
        TL = ((Equiv.sumCongr bL uCast).trans (sumGlue e1L e2L)).trans
          (Equiv.sumCongr βL uCast.symm) := by
      have huCast : ∀ v : Fin (k + k), uCast v = finSumFinEquiv (Sum.inr v) :=
        fun v => Fin.ext (by simp [uCast])
      have huCast_symm : ∀ v : Fin (k + k), uCast.symm (finSumFinEquiv (Sum.inr v)) = v :=
        fun v => by rw [← huCast v, Equiv.symm_apply_apply]
      have hsw_symm_inl : ∀ a : Fin (k + k),
          sw.symm (finSumFinEquiv (Sum.inl a)) = finSumFinEquiv (Sum.inr a) := fun a => by
        apply sw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr _ _ a).symm
      have hsw_symm_inr : ∀ b : Fin (l + l),
          sw.symm (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inl b) := fun b => by
        apply sw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl _ _ b).symm
      ext x
      cases x with
      | inl z =>
        obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective z
        cases z with
        | inl mr =>
          obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
          cases mr with
          | inl i =>
            cases h1 : d₁.inv (Sum.inl i) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, hsw_symm_inl, bL, βL, sumGlue, sumSplit, e2L, glueEquiv,
                compDisjoint, compSplit, huCast_symm, h1, finEquivTensor_inl, flipU_inl]
          | inr j =>
            cases h3 : d₃.inv (Sum.inr j) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, hsw_symm_inr, bL, βL, sumGlue, sumSplit, e1L, d₃_fin,
                h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
        | inr ll =>
          obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
          cases ll with
          | inl c =>
            cases h2 : d₂.inv (Sum.inr c) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, finEquivBraid_inl, hsw_symm_inl, hsw_symm_inr, bL, βL,
                sumGlue, sumSplit, e2L, glueEquiv, compDisjoint, compSplit, huCast_symm, h2,
                finEquivTensor_inl, finEquivTensor_inr, flipU_inl, flipU_inr]
          | inr d =>
            cases h3 : d₃.inv (Sum.inl d) <;>
              simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
                tripleSplit, assocSum, sw, finEquivBraid_inl, hsw_symm_inr, bL, βL, sumGlue,
                sumSplit, e1L, d₃_fin, h3, finEquivTensor_inl, finEquivTensor_inr, flipU_inr]
      | inr kk =>
        obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
        cases kk with
        | inl a =>
          cases h1 : d₁.inv (Sum.inr a) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
              tripleSplit, assocSum, sw, finEquivBraid_inr, hsw_symm_inl, bL, βL, sumGlue, sumSplit,
              e2L, glueEquiv, compDisjoint, compSplit, huCast, huCast_symm, h1, finEquivTensor_inl,
              flipU_inl]
        | inr b =>
          cases h2 : d₂.inv (Sum.inl b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, TL, T', T, tripleGlue,
              tripleSplit, assocSum, sw, finEquivBraid_inr, hsw_symm_inl, hsw_symm_inr, bL, βL,
              sumGlue, sumSplit, e2L, glueEquiv, compDisjoint, compSplit, huCast, huCast_symm, h2,
              finEquivTensor_inl, finEquivTensor_inr, flipU_inl, flipU_inr]
    have hTL_tr : traceEquiv TL = (bL.trans (finEquivTensor d₃_fin (traceEquiv e2L))).trans βL := by
      have h1 : traceEquiv e1L = d₃_fin := by
        apply Equiv.ext; intro a
        rw [traceEquiv_apply, follow_eq_iff]
        apply TracePath.stop
        simp [e1L]
      rw [hTL_eq, traceEquiv_conj, traceEquiv_sumGlue, h1]
    have hTL_cyc : countCycles TL = countCycles (glueEquiv d₁ d₂) := by
      rw [hTL_eq, countCycles_conj, countCycles_sumGlue, countCycles_zero, Nat.zero_add]
    have hGlue : toSumEquiv (traceEquiv TL) = glueEquiv (comp d₁ d₂) d₃ := by
      rw [hTL_tr]
      ext x
      cases x with
      | inl mr =>
        obtain ⟨mr, rfl⟩ := finSumFinEquiv.surjective mr
        cases mr with
        | inl i =>
          cases h12 : (comp d₁ d₂).inv (Sum.inl i) with
          | inl i' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inl i)) =
                finSumFinEquiv (Sum.inl i') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h12, htr]
          | inr c =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inl i)) =
                finSumFinEquiv (Sum.inr c) := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inl, h12, htr]
        | inr j =>
          cases h3 : d₃.inv (Sum.inr j) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              d₃_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inr, h3]
      | inr ll =>
        obtain ⟨ll, rfl⟩ := finSumFinEquiv.surjective ll
        cases ll with
        | inl c =>
          cases h12 : (comp d₁ d₂).inv (Sum.inr c) with
          | inl i' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inr c)) =
                finSumFinEquiv (Sum.inl i') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr, h12, htr]
          | inr c' =>
            have htr : traceEquiv e2L (finSumFinEquiv (Sum.inr c)) =
                finSumFinEquiv (Sum.inr c') := by
              have := congrArg finSumFinEquiv h12
              simpa [comp, e2L] using this
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              glueEquiv, compDisjoint, compSplit, finEquivTensor_inr, flipU_inl, h12, htr]
        | inr d =>
          cases h3 : d₃.inv (Sum.inl d) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, toSumEquiv, bL, βL,
              d₃_fin, glueEquiv, compDisjoint, compSplit, finEquivTensor_inl, finEquivTensor_inr,
              flipU_inr, h3]
    constructor
    · rw [traceEquiv_vanishing_tensor T']; exact congrArg traceEquiv hGlue
    · rw [countCycles_vanishing_tensor T', hTL_cyc, hGlue]
  have htr_eq : traceEquiv (glueEquiv (comp d₁ d₂) d₃) = traceEquiv (glueEquiv d₁ (comp d₂ d₃)) :=
    hLeft.1.symm.trans (hSwap_tr.trans hRight.1)
  have hcyc_eq :
      countCycles (glueEquiv d₁ d₂) + countCycles (glueEquiv (comp d₁ d₂) d₃) =
      countCycles (glueEquiv d₂ d₃) + countCycles (glueEquiv d₁ (comp d₂ d₃)) :=
    hLeft.2.symm.trans (hSwap_cyc.trans hRight.2)
  obtain ⟨a, ha⟩ := glueEquiv_even_cycles d₁ d₂
  obtain ⟨b, hb⟩ := glueEquiv_even_cycles (comp d₁ d₂) d₃
  obtain ⟨c, hc⟩ := glueEquiv_even_cycles d₂ d₃
  obtain ⟨e, he⟩ := glueEquiv_even_cycles d₁ (comp d₂ d₃)
  ext x
  · change finSumFinEquiv.symm (traceEquiv (glueEquiv (comp d₁ d₂) d₃) (finSumFinEquiv x)) =
      finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ (comp d₂ d₃)) (finSumFinEquiv x))
    rw [htr_eq]
  · change (d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2) + d₃.loops +
        countCycles (glueEquiv (comp d₁ d₂) d₃) / 2 =
      d₁.loops + (d₂.loops + d₃.loops + countCycles (glueEquiv d₂ d₃) / 2) +
        countCycles (glueEquiv d₁ (comp d₂ d₃)) / 2
    omega

/-- Interchange law: `(d₁ ⊗ d₂) ≫ (d₃ ⊗ d₄) = (d₁ ≫ d₃) ⊗ (d₂ ≫ d₄)`. -/
theorem tensor_comp {m₁ k₁ l₁ m₂ k₂ l₂ : ℕ}
    (d₁ : BrauerDiagram m₁ k₁) (d₃ : BrauerDiagram k₁ l₁)
    (d₂ : BrauerDiagram m₂ k₂) (d₄ : BrauerDiagram k₂ l₂) :
    comp (tensor d₁ d₂) (tensor d₃ d₄) = tensor (comp d₁ d₃) (comp d₂ d₄) := by
  let bSw : Fin ((m₁ + m₂) + (l₁ + l₂)) ≃ Fin ((m₁ + l₁) + (m₂ + l₂)) :=
    ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
      (Equiv.sumSumSumComm (Fin m₁) (Fin m₂) (Fin l₁) (Fin l₂))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
  let uSw : Fin ((k₁ + k₂) + (k₁ + k₂)) ≃ Fin ((k₁ + k₁) + (k₂ + k₂)) :=
    ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm)).trans
      (Equiv.sumSumSumComm (Fin k₁) (Fin k₂) (Fin k₁) (Fin k₂))).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)
  have hGlue :
      glueEquiv (tensor d₁ d₂) (tensor d₃ d₄) =
        ((Equiv.sumCongr bSw uSw).trans (sumGlue (glueEquiv d₁ d₃) (glueEquiv d₂ d₄))).trans
          (Equiv.sumCongr bSw.symm uSw.symm) := by
    ext x
    cases x with
    | inl ml =>
      obtain ⟨ml, rfl⟩ := finSumFinEquiv.surjective ml
      cases ml with
      | inl m12 =>
        obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
        cases m12 with
        | inl i₁ =>
          cases h : d₁.inv (Sum.inl i₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
        | inr i₂ =>
          cases h : d₂.inv (Sum.inl i₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
      | inr l12 =>
        obtain ⟨l12, rfl⟩ := finSumFinEquiv.surjective l12
        cases l12 with
        | inl j₁ =>
          cases h : d₃.inv (Sum.inr j₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
        | inr j₂ =>
          cases h : d₄.inv (Sum.inr j₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
    | inr kk =>
      obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
      cases kk with
      | inl a12 =>
        obtain ⟨a12, rfl⟩ := finSumFinEquiv.surjective a12
        cases a12 with
        | inl a₁ =>
          cases h : d₁.inv (Sum.inr a₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
        | inr a₂ =>
          cases h : d₂.inv (Sum.inr a₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inl, h]
      | inr b12 =>
        obtain ⟨b12, rfl⟩ := finSumFinEquiv.surjective b12
        cases b12 with
        | inl b₁ =>
          cases h : d₃.inv (Sum.inl b₁) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
        | inr b₂ =>
          cases h : d₄.inv (Sum.inl b₂) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
              compSplit, tensor, sumSplit, sumGlue, bSw, uSw, flipU_inr, h]
  have htr : traceEquiv (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) =
      (bSw.trans
          (finEquivTensor (traceEquiv (glueEquiv d₁ d₃)) (traceEquiv (glueEquiv d₂ d₄)))).trans
        bSw.symm := by
    rw [hGlue, traceEquiv_conj, traceEquiv_sumGlue]
  have hcyc : countCycles (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) =
      countCycles (glueEquiv d₁ d₃) + countCycles (glueEquiv d₂ d₄) := by
    rw [hGlue, countCycles_conj, countCycles_sumGlue]
  obtain ⟨a, ha⟩ := glueEquiv_even_cycles d₁ d₃
  obtain ⟨b, hb⟩ := glueEquiv_even_cycles d₂ d₄
  ext x
  · change finSumFinEquiv.symm
        (traceEquiv (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) (finSumFinEquiv x)) =
      (tensor (comp d₁ d₃) (comp d₂ d₄)).inv x
    rw [htr]
    cases x with
    | inl m12 =>
      obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
      cases m12 with
      | inl i₁ =>
        cases h : (comp d₁ d₃).inv (Sum.inl i₁) with
        | inl i' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inl i₁)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
        | inr j' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inl i₁)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
      | inr i₂ =>
        cases h : (comp d₂ d₄).inv (Sum.inl i₂) with
        | inl i' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inl i₂)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
        | inr j' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inl i₂)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
    | inr l12 =>
      obtain ⟨l12, rfl⟩ := finSumFinEquiv.surjective l12
      cases l12 with
      | inl j₁ =>
        cases h : (comp d₁ d₃).inv (Sum.inr j₁) with
        | inl i' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inr j₁)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
        | inr j' =>
          have htr1 : traceEquiv (glueEquiv d₁ d₃) (finSumFinEquiv (Sum.inr j₁)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inl, h, htr1]
      | inr j₂ =>
        cases h : (comp d₂ d₄).inv (Sum.inr j₂) with
        | inl i' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inr j₂)) =
              finSumFinEquiv (Sum.inl i') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
        | inr j' =>
          have htr2 : traceEquiv (glueEquiv d₂ d₄) (finSumFinEquiv (Sum.inr j₂)) =
              finSumFinEquiv (Sum.inr j') := by
            have := congrArg finSumFinEquiv h; simpa [comp] using this
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, bSw, sumSplit,
            finEquivTensor_inr, h, htr2]
  · change (d₁.loops + d₂.loops) + (d₃.loops + d₄.loops) +
        countCycles (glueEquiv (tensor d₁ d₂) (tensor d₃ d₄)) / 2 =
      (d₁.loops + d₃.loops + countCycles (glueEquiv d₁ d₃) / 2) +
        (d₂.loops + d₄.loops + countCycles (glueEquiv d₂ d₄) / 2)
    rw [hcyc]
    omega

theorem tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) (d₃ : BrauerDiagram m₃ n₃) :
    homCast (Hom := BrauerDiagram) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
      (tensor (tensor d₁ d₂) d₃) = tensor d₁ (tensor d₂ d₃) := by
  have hcastL : ∀ {a b c : ℕ} (x : Fin a),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inl x)) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl x))) := fun x =>
    Fin.ext (by simp)
  have hcastM : ∀ {a b c : ℕ} (y : Fin b),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl y)))) =
        finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr y))) := fun y =>
    Fin.ext (by simp)
  have hcastR : ∀ {a b c : ℕ} (z : Fin c),
      Fin.cast (Nat.add_assoc a b c).symm (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z)))) =
        finSumFinEquiv (Sum.inr z) := fun z =>
    Fin.ext (by simp [Nat.add_assoc])
  have hcastL' : ∀ {a b c : ℕ} (x : Fin a),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl x)))) =
        finSumFinEquiv (Sum.inl x) := fun x =>
    Fin.ext (by simp)
  have hcastM' : ∀ {a b c : ℕ} (y : Fin b),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr y)))) =
        finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl y))) := fun y =>
    Fin.ext (by simp)
  have hcastR' : ∀ {a b c : ℕ} (z : Fin c),
      Fin.cast (Nat.add_assoc a b c) (finSumFinEquiv (Sum.inr z)) =
        finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr z))) := fun z =>
    Fin.ext (by simp [Nat.add_assoc])
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl a =>
        cases h : d₁.inv (Sum.inl a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
            hcastL, hcastL']
      | inr bc =>
        obtain ⟨bc, rfl⟩ := finSumFinEquiv.surjective bc
        cases bc with
        | inl b =>
          cases h : d₂.inv (Sum.inl b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastM, hcastM']
        | inr c =>
          cases h : d₃.inv (Sum.inl c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastR, hcastR']
    | inr j =>
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j with
      | inl a =>
        cases h : d₁.inv (Sum.inr a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
            hcastL, hcastL']
      | inr bc =>
        obtain ⟨bc, rfl⟩ := finSumFinEquiv.surjective bc
        cases bc with
        | inl b =>
          cases h : d₂.inv (Sum.inr b) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastM, hcastM']
        | inr c =>
          cases h : d₃.inv (Sum.inr c) <;>
            simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
              hcastR, hcastR']
  · simp [tensor, Nat.add_assoc]

theorem tensor_zero_left {m n : ℕ} (d : BrauerDiagram m n) :
    homCast (Hom := BrauerDiagram) (Nat.zero_add m) (Nat.zero_add n) (tensor (id 0) d) = d := by
  have hcz : ∀ {k : ℕ} (i : Fin k),
      Fin.cast (Nat.zero_add k).symm i = finSumFinEquiv (Sum.inr i) := fun i =>
    Fin.ext (by simp)
  have hcz' : ∀ {k : ℕ} (i : Fin k),
      Fin.cast (Nat.zero_add k) (finSumFinEquiv (Sum.inr i)) = i := fun i =>
    Fin.ext (by simp)
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      cases h : d.inv (Sum.inl i) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
    | inr j =>
      cases h : d.inv (Sum.inr j) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
  · simp [tensor, id, ofEquiv]

theorem tensor_zero_right {m n : ℕ} (d : BrauerDiagram m n) :
    homCast (Hom := BrauerDiagram) (Nat.add_zero m) (Nat.add_zero n) (tensor d (id 0)) = d := by
  have hcz : ∀ {k : ℕ} (i : Fin k),
      (finSumFinEquiv (m := k) (n := 0)).symm i = Sum.inl i := fun {k} i =>
    (Equiv.symm_apply_eq (finSumFinEquiv (m := k) (n := 0))).2 (Fin.ext rfl)
  have hcz' : ∀ {k : ℕ} (i : Fin k),
      (finSumFinEquiv (m := k) (n := 0)) (Sum.inl i) = i := fun {k} i =>
    Fin.ext rfl
  rw [homCast_eq]
  ext x
  · cases x with
    | inl i =>
      cases h : d.inv (Sum.inl i) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
    | inr j =>
      cases h : d.inv (Sum.inr j) <;>
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit, h,
          hcz, hcz']
  · simp [tensor, id, ofEquiv]

theorem braid_natural {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    comp (tensor d₁ d₂) (braid n₁ n₂) = comp (braid m₁ m₂) (tensor d₂ d₁) := by
  have hsymm_inl : ∀ (a b : ℕ) (i : Fin a),
      (finEquivBraid b a).symm (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := by
    intro a b i; apply (finEquivBraid b a).injective
    rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr b a i).symm
  have hsymm_inr : ∀ (a b : ℕ) (j : Fin b),
      (finEquivBraid b a).symm (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := by
    intro a b j; apply (finEquivBraid b a).injective
    rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl b a j).symm
  rw [braid, braid, comp_ofEquiv, ofEquiv_comp]
  ext x
  · cases x with
    | inl m12 =>
      obtain ⟨m12, rfl⟩ := finSumFinEquiv.surjective m12
      cases m12 with
      | inl i₁ =>
        cases h : d₁.inv (Sum.inl i₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inl, hsymm_inr, h]
      | inr i₂ =>
        cases h : d₂.inv (Sum.inl i₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inr, hsymm_inl, h]
    | inr n21 =>
      obtain ⟨n21, rfl⟩ := finSumFinEquiv.surjective n21
      cases n21 with
      | inl j₂ =>
        cases h : d₂.inv (Sum.inr j₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inr, hsymm_inl, h]
      | inr j₁ =>
        cases h : d₁.inv (Sum.inr j₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, tensor, sumSplit,
            finEquivBraid_inl, hsymm_inr, h]
  · simp [tensor, Nat.add_comm]

theorem dagger_comp {m k l : ℕ} (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    dagger (comp d₁ d₂) = comp (dagger d₂) (dagger d₁) := by
  let bSw : Fin (l + m) ≃ Fin (m + l) := finEquivBraid l m
  have hbSw_symm_inl : ∀ i : Fin m,
      bSw.symm (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inr i) := fun i => by
    apply bSw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inr l m i).symm
  have hbSw_symm_inr : ∀ j : Fin l,
      bSw.symm (finSumFinEquiv (Sum.inr j)) = finSumFinEquiv (Sum.inl j) := fun j => by
    apply bSw.injective; rw [Equiv.apply_symm_apply]; exact (finEquivBraid_inl l m j).symm
  have hflip_symm : (flipU k).symm = flipU k := by
    apply Equiv.ext; intro v; apply (flipU k).injective
    rw [Equiv.apply_symm_apply, flipU_involutive]
  have hGlue :
      glueEquiv (dagger d₂) (dagger d₁) =
        ((Equiv.sumCongr bSw (flipU k)).trans (glueEquiv d₁ d₂)).trans
          (Equiv.sumCongr bSw.symm (flipU k).symm) := by
    rw [hflip_symm]
    ext x
    cases x with
    | inl lm =>
      obtain ⟨lm, rfl⟩ := finSumFinEquiv.surjective lm
      cases lm with
      | inl j =>
        cases h2 : d₂.inv (Sum.inr j) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, finEquivBraid_inl, hbSw_symm_inr, flipU_inl, flipU_inr, h2]
      | inr i =>
        cases h1 : d₁.inv (Sum.inl i) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, finEquivBraid_inr, hbSw_symm_inl, flipU_inl, flipU_inr, h1]
    | inr kk =>
      obtain ⟨kk, rfl⟩ := finSumFinEquiv.surjective kk
      cases kk with
      | inl b =>
        cases h2 : d₂.inv (Sum.inl b) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, hbSw_symm_inr, flipU_inl, flipU_inr, h2]
      | inr a =>
        cases h1 : d₁.inv (Sum.inr a) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, glueEquiv, compDisjoint,
            compSplit, dagger, bSw, hbSw_symm_inl, flipU_inl, flipU_inr, h1]
  have htr : traceEquiv (glueEquiv (dagger d₂) (dagger d₁)) =
      (bSw.trans (traceEquiv (glueEquiv d₁ d₂))).trans bSw.symm := by
    rw [hGlue, traceEquiv_conj]
  have hcyc : countCycles (glueEquiv (dagger d₂) (dagger d₁)) =
      countCycles (glueEquiv d₁ d₂) := by
    rw [hGlue, countCycles_conj]
  ext x
  · change (Equiv.sumComm (Fin m) (Fin l))
        (finSumFinEquiv.symm
          (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv ((Equiv.sumComm (Fin l) (Fin m)) x)))) =
      finSumFinEquiv.symm
        (traceEquiv (glueEquiv (dagger d₂) (dagger d₁)) (finSumFinEquiv x))
    rw [htr]
    cases x with
    | inl j =>
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl]
      have hfin : bSw (finSumFinEquiv (Sum.inl j)) = finSumFinEquiv (Sum.inr j) :=
        finEquivBraid_inl l m j
      rw [hfin]
      cases ht :
          finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j))) with
      | inl i =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j)) =
            finSumFinEquiv (Sum.inl i) := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inl]
        simp
      | inr j' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inr j)) =
            finSumFinEquiv (Sum.inr j') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inr]
        simp
    | inr i =>
      simp only [Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr]
      have hfin : bSw (finSumFinEquiv (Sum.inr i)) = finSumFinEquiv (Sum.inl i) :=
        finEquivBraid_inr l m i
      rw [hfin]
      cases ht :
          finSumFinEquiv.symm (traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i))) with
      | inl i' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i)) =
            finSumFinEquiv (Sum.inl i') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inl]
        simp
      | inr j' =>
        have ht' : traceEquiv (glueEquiv d₁ d₂) (finSumFinEquiv (Sum.inl i)) =
            finSumFinEquiv (Sum.inr j') := (Equiv.symm_apply_eq finSumFinEquiv).1 ht
        rw [ht', hbSw_symm_inr]
        simp
  · change d₁.loops + d₂.loops + countCycles (glueEquiv d₁ d₂) / 2 =
      d₂.loops + d₁.loops + countCycles (glueEquiv (dagger d₂) (dagger d₁)) / 2
    rw [hcyc]
    omega

theorem dagger_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    dagger (tensor d₁ d₂) = tensor (dagger d₁) (dagger d₂) := by
  ext x
  · cases x with
    | inl j =>
      obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
      cases j with
      | inl j₁ =>
        cases h : d₁.inv (Sum.inr j₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
      | inr j₂ =>
        cases h : d₂.inv (Sum.inr j₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
    | inr i =>
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      cases i with
      | inl i₁ =>
        cases h : d₁.inv (Sum.inl i₁) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
      | inr i₂ =>
        cases h : d₂.inv (Sum.inl i₂) <;>
          simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right,
            dagger, tensor, sumSplit, h]
  · rfl

/-- Left snake equation in `BrauerDiagram`: `(id 1 ⊗ cup) ≫ (cap ⊗ id 1) = id 1`. -/
theorem cup_cap :
    comp (tensor (id 1) cup : BrauerDiagram 1 3) (tensor cap (id 1) : BrauerDiagram 3 1) =
      id 1 := by
  let dL : BrauerDiagram 1 3 := tensor (id 1) cup
  let dR : BrauerDiagram 3 1 := tensor cap (id 1)
  let E := glueEquiv dL dR
  have hE : ∀ x : Fin (1 + 1) ⊕ Fin (3 + 3),
      E x = match x with
        | Sum.inl ⟨0, _⟩ => Sum.inr ⟨3, by omega⟩
        | Sum.inl ⟨1, _⟩ => Sum.inr ⟨2, by omega⟩
        | Sum.inr ⟨0, _⟩ => Sum.inl ⟨0, by omega⟩
        | Sum.inr ⟨1, _⟩ => Sum.inr ⟨5, by omega⟩
        | Sum.inr ⟨2, _⟩ => Sum.inr ⟨4, by omega⟩
        | Sum.inr ⟨3, _⟩ => Sum.inr ⟨1, by omega⟩
        | Sum.inr ⟨4, _⟩ => Sum.inr ⟨0, by omega⟩
        | Sum.inr ⟨5, _⟩ => Sum.inl ⟨1, by omega⟩ := by
    rintro (⟨a, ha⟩ | ⟨v, hv⟩)
    · match a, ha with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · match v, hv with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
      | 2, _ => decide +revert
      | 3, _ => decide +revert
      | 4, _ => decide +revert
      | 5, _ => decide +revert
  have hcyc : countCycles E = 0 := by
    unfold countCycles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hmin
    simp only [isCycleMin, Bool.and_eq_true] at hmin
    have h4 := isCycleVertex_forall_isSome E hmin.1 4
    rcases v with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp [iterU, hE] at h4
    | 1, _ => simp [iterU, hE] at h4
    | 2, _ => simp [iterU, hE] at h4
    | 3, _ => simp [iterU, hE] at h4
    | 4, _ => simp [iterU, hE] at h4
    | 5, _ => simp [iterU, hE] at h4
  have htr0 : traceEquiv E ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨3, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨1, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨5, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  have htr1 : traceEquiv E ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨2, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨4, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨0, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  ext x
  · simp only [comp, Equiv.trans_apply]
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · match i, hi with
      | 0, _ =>
        have hf0 : finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin 1)) =
            (⟨0, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf0]
        change finSumFinEquiv.symm (traceEquiv E ⟨0, by omega⟩) = _
        rw [htr0]; rfl
    · match j, hj with
      | 0, _ =>
        have hf1 : finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1)) =
            (⟨1, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf1]
        change finSumFinEquiv.symm (traceEquiv E ⟨1, by omega⟩) = _
        rw [htr1]; rfl
  · change dL.loops + dR.loops + countCycles E / 2 = 0
    rw [hcyc]; rfl

/-- Right snake equation in `BrauerDiagram`: `(cup ⊗ id 1) ≫ (id 1 ⊗ cap) = id 1`. -/
theorem cap_cup :
    comp (tensor cup (id 1) : BrauerDiagram 1 3) (tensor (id 1) cap : BrauerDiagram 3 1) =
      id 1 := by
  let dL : BrauerDiagram 1 3 := tensor cup (id 1)
  let dR : BrauerDiagram 3 1 := tensor (id 1) cap
  let E := glueEquiv dL dR
  have hE : ∀ x : Fin (1 + 1) ⊕ Fin (3 + 3),
      E x = match x with
        | Sum.inl ⟨0, _⟩ => Sum.inr ⟨5, by omega⟩
        | Sum.inl ⟨1, _⟩ => Sum.inr ⟨0, by omega⟩
        | Sum.inr ⟨0, _⟩ => Sum.inr ⟨4, by omega⟩
        | Sum.inr ⟨1, _⟩ => Sum.inr ⟨3, by omega⟩
        | Sum.inr ⟨2, _⟩ => Sum.inl ⟨0, by omega⟩
        | Sum.inr ⟨3, _⟩ => Sum.inl ⟨1, by omega⟩
        | Sum.inr ⟨4, _⟩ => Sum.inr ⟨2, by omega⟩
        | Sum.inr ⟨5, _⟩ => Sum.inr ⟨1, by omega⟩ := by
    rintro (⟨a, ha⟩ | ⟨v, hv⟩)
    · match a, ha with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · match v, hv with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
      | 2, _ => decide +revert
      | 3, _ => decide +revert
      | 4, _ => decide +revert
      | 5, _ => decide +revert
  have hcyc : countCycles E = 0 := by
    unfold countCycles
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v _ hmin
    simp only [isCycleMin, Bool.and_eq_true] at hmin
    have h4 := isCycleVertex_forall_isSome E hmin.1 4
    rcases v with ⟨k, hk⟩
    match k, hk with
    | 0, _ => simp [iterU, hE] at h4
    | 1, _ => simp [iterU, hE] at h4
    | 2, _ => simp [iterU, hE] at h4
    | 3, _ => simp [iterU, hE] at h4
    | 4, _ => simp [iterU, hE] at h4
    | 5, _ => simp [iterU, hE] at h4
  have htr0 : traceEquiv E ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨5, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨1, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨3, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  have htr1 : traceEquiv E ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
    rw [traceEquiv_apply, follow_eq_iff]
    refine TracePath.step (v := ⟨0, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨4, by omega⟩) (hE _) ?_
    refine TracePath.step (v := ⟨2, by omega⟩) (hE _) ?_
    exact TracePath.stop (hE _)
  ext x
  · simp only [comp, Equiv.trans_apply]
    rcases x with ⟨i, hi⟩ | ⟨j, hj⟩
    · match i, hi with
      | 0, _ =>
        have hf0 : finSumFinEquiv (Sum.inl (⟨0, by omega⟩ : Fin 1)) =
            (⟨0, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf0]
        change finSumFinEquiv.symm (traceEquiv E ⟨0, by omega⟩) = _
        rw [htr0]; rfl
    · match j, hj with
      | 0, _ =>
        have hf1 : finSumFinEquiv (Sum.inr (⟨0, by omega⟩ : Fin 1)) =
            (⟨1, by omega⟩ : Fin (1 + 1)) := rfl
        rw [hf1]
        change finSumFinEquiv.symm (traceEquiv E ⟨1, by omega⟩) = _
        rw [htr1]; rfl
  · change dL.loops + dR.loops + countCycles E / 2 = 0
    rw [hcyc]; rfl

/-- Symmetry of the generating cup in `BrauerDiagram`. -/
theorem cup_symm : comp cup (braid 1 1) = cup := by
  rw [braid, comp_ofEquiv]
  ext x
  · rcases x with i | ⟨j, hj⟩
    · exact i.elim0
    · match j, hj with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
  · rfl

/-- Dagger of the generating cup is the generating cap. -/
theorem dagger_cup : dagger cup = cap := by
  ext x
  · rcases x with ⟨i, hi⟩ | j
    · match i, hi with
      | 0, _ => decide +revert
      | 1, _ => decide +revert
    · exact j.elim0
  · rfl

end BrauerDiagram

/-! ### `BrauerPROP : DaggerPROP.{0}` and Self-Dual (Dagger) PROP Instances -/

/-- The free self-dual dagger compact closed PROP (Brauer category): morphisms `m ⟶ n` are
`BrauerDiagram m n` (fixed-point-free involutions on `Fin m ⊕ Fin n` paired with loop counts). -/
def BrauerPROP : DaggerPROP.{0} where
  Hom m n := BrauerDiagram m n
  id := BrauerDiagram.id
  comp := BrauerDiagram.comp
  tensor := BrauerDiagram.tensor
  braid := BrauerDiagram.braid
  id_comp := BrauerDiagram.id_comp
  comp_id := BrauerDiagram.comp_id
  assoc := BrauerDiagram.comp_assoc
  tensor_id m n := by
    change BrauerDiagram.tensor (BrauerDiagram.ofEquiv (Equiv.refl (Fin m)))
        (BrauerDiagram.ofEquiv (Equiv.refl (Fin n))) =
      BrauerDiagram.ofEquiv (Equiv.refl (Fin (m + n)))
    rw [BrauerDiagram.ofEquiv_tensor]
    congr 1
    exact PermPROP.tensor_id m n
  tensor_comp := BrauerDiagram.tensor_comp
  tensor_assoc := BrauerDiagram.tensor_assoc
  tensor_zero_left := BrauerDiagram.tensor_zero_left
  tensor_zero_right := BrauerDiagram.tensor_zero_right
  braid_natural := BrauerDiagram.braid_natural
  braid_symm m n := by
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid m n))
        (BrauerDiagram.ofEquiv (finEquivBraid n m)) =
      BrauerDiagram.ofEquiv (Equiv.refl (Fin (m + n)))
    rw [BrauerDiagram.ofEquiv_trans]
    congr 1
    exact PermPROP.braid_symm m n
  braid_hexagon m n k := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂) (e : Fin a₁ ≃ Fin b₁),
        homCast (Hom := BrauerDiagram) ha hb (BrauerDiagram.ofEquiv e) =
          BrauerDiagram.ofEquiv (homCast (Hom := fun x y => Fin x ≃ Fin y) ha hb e) := by
      rintro _ _ _ _ rfl rfl _; rfl
    simp only [BrauerDiagram.braid, BrauerDiagram.id, BrauerDiagram.ofEquiv_tensor, hcast,
      BrauerDiagram.ofEquiv_trans]
    exact congrArg BrauerDiagram.ofEquiv (PermPROP.braid_hexagon m n k)
  dagger := BrauerDiagram.dagger
  dagger_id n := by
    ext x
    · cases x <;> simp [BrauerDiagram.dagger, BrauerDiagram.id, BrauerDiagram.ofEquiv]
    · rfl
  dagger_comp := BrauerDiagram.dagger_comp
  dagger_dagger d := by
    ext x
    · cases x <;> simp [BrauerDiagram.dagger]
    · rfl
  dagger_tensor := BrauerDiagram.dagger_tensor
  dagger_braid m n := by
    have hsymm : (finEquivBraid m n).symm = finEquivBraid n m := by
      apply Equiv.ext; intro x
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
      apply (finEquivBraid m n).injective
      rw [Equiv.apply_symm_apply]
      cases z with
      | inl j => rw [BrauerDiagram.finEquivBraid_inl, BrauerDiagram.finEquivBraid_inr]
      | inr i => rw [BrauerDiagram.finEquivBraid_inr, BrauerDiagram.finEquivBraid_inl]
    have hsymm' : (finEquivBraid n m).symm = finEquivBraid m n := by
      rw [← hsymm, Equiv.symm_symm]
    ext x
    · cases x <;>
        simp [BrauerDiagram.dagger, BrauerDiagram.braid, BrauerDiagram.ofEquiv, hsymm, hsymm']
    · rfl

instance : SelfDualPROP BrauerPROP.toPROP where
  cup := BrauerDiagram.cup
  cap := BrauerDiagram.cap
  cup_cap := BrauerDiagram.cup_cap
  cap_cup := BrauerDiagram.cap_cup
  cup_symm := BrauerDiagram.cup_symm

instance : SelfDualDaggerPROP BrauerPROP where
  dagger_cup := BrauerDiagram.dagger_cup

/-! ### Self-Dual Brauer Coherence (`BrauerPROP.elim`, `elim_unique`, `elimDagger`) -/

namespace BrauerPROP

open FreeTracedBij

/-! #### `PermPROP` Bridge & Right Scalar Sliding -/

theorem permElimMap_refl (P : PROP.{u}) (n : ℕ) :
    PermPROP.elimMap P (Equiv.refl (Fin n)) = P.id n :=
  (PermPROP.elim P).map_id n

theorem permElimMap_trans (P : PROP.{u}) {m k l : ℕ} (e₁ : Fin m ≃ Fin k) (e₂ : Fin k ≃ Fin l) :
    PermPROP.elimMap P (e₁.trans e₂) =
      P.comp (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) := by
  let f₁ : PermPROP.Hom m k := e₁
  let f₂ : PermPROP.Hom k l := e₂
  exact (PermPROP.elim P).map_comp f₁ f₂

theorem permElimMap_tensor (P : PROP.{u}) {m₁ n₁ m₂ n₂ : ℕ}
    (e₁ : Fin m₁ ≃ Fin n₁) (e₂ : Fin m₂ ≃ Fin n₂) :
    PermPROP.elimMap P (finEquivTensor e₁ e₂) =
      P.tensor (PermPROP.elimMap P e₁) (PermPROP.elimMap P e₂) := by
  let f₁ : PermPROP.Hom m₁ n₁ := e₁
  let f₂ : PermPROP.Hom m₂ n₂ := e₂
  exact (PermPROP.elim P).map_tensor f₁ f₂

theorem permElimMap_braid (P : PROP.{u}) (m n : ℕ) :
    PermPROP.elimMap P (finEquivBraid m n) = P.braid m n :=
  (PermPROP.elim P).map_braid m n

theorem permElimMap_homCast (P : PROP.{u}) {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (e : Fin m₁ ≃ Fin n₁) :
    homCast hm hn (PermPROP.elimMap P e) =
      PermPROP.elimMap P (((Fin.castOrderIso hm.symm).toEquiv.trans e).trans
        (Fin.castOrderIso hn).toEquiv) := by
  subst hm; subst hn
  have h1 : ((Fin.castOrderIso (rfl : m₁ = m₁)).toEquiv.trans e).trans
      (Fin.castOrderIso (rfl : n₁ = n₁)).toEquiv = e := by
    ext x; rfl
  rw [homCast_rfl, h1]

theorem ofEquiv_eq_permElimMap {m n : ℕ} (e : Fin m ≃ Fin n) :
    BrauerDiagram.ofEquiv e = PermPROP.elimMap BrauerPROP.toPROP e := by
  let F : PROPFunctor PermPROP BrauerPROP.toPROP :=
    { map := fun {a b} f => BrauerDiagram.ofEquiv f
      map_id := fun _ => rfl
      map_comp := fun f g => (BrauerDiagram.ofEquiv_trans f g).symm
      map_tensor := fun f g => (BrauerDiagram.ofEquiv_tensor f g).symm
      map_braid := fun _ _ => rfl }
  have hF : F = PermPROP.elim BrauerPROP.toPROP := PermPROP.elim_unique BrauerPROP.toPROP F
  exact congrArg (fun G : PROPFunctor PermPROP BrauerPROP.toPROP => G.map e) hF

theorem scalar_comm_right (P : PROP.{u}) {m n : ℕ} (s : P.Hom 0 0) (f : P.Hom m n) :
    P.comp (P.tensor (P.id m) s) f = P.comp f (P.tensor (P.id n) s) := by
  have hf : P.tensor f (P.id 0) = f := by
    simpa [homCast_rfl] using P.tensor_zero_right f
  have hL : P.comp (P.tensor (P.id m) s) f = P.tensor f s := by
    conv_lhs => rw [← hf]
    rw [P.tensor_comp, P.id_comp, P.comp_id]
  have hR : P.comp f (P.tensor (P.id n) s) = P.tensor f s := by
    conv_lhs => rw [← hf]
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  exact hL.trans hR.symm

theorem glueEquiv_eq_of_inv_eq {m k l : ℕ}
    {d₁ d₁' : BrauerDiagram m k} {d₂ d₂' : BrauerDiagram k l}
    (h₁ : d₁.inv = d₁'.inv) (h₂ : d₂.inv = d₂'.inv) :
    BrauerDiagram.glueEquiv d₁ d₂ = BrauerDiagram.glueEquiv d₁' d₂' := by
  simp only [BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, h₁, h₂]

/-! #### Concrete `BrauerDiagram` Evaluation of `loopPow`, `cups`, `caps`, and `stdDiagram` -/

theorem loop_brauer :
    SelfDualPROP.loop BrauerPROP.toPROP =
      ({ inv := Equiv.refl (Fin 0 ⊕ Fin 0)
         inv_involutive := fun _ => rfl
         inv_no_fixed := fun x => by cases x with | inl i => exact i.elim0 | inr j => exact j.elim0
         loops := 1 } : BrauerDiagram 0 0) := by
  have hcyc : countCycles (BrauerDiagram.glueEquiv BrauerDiagram.cup BrauerDiagram.cap) = 2 := by
    decide
  apply BrauerDiagram.ext
  · apply Equiv.ext; intro x
    cases x with
    | inl i => exact i.elim0
    | inr j => exact j.elim0
  · change 0 + 0 +
      countCycles (BrauerDiagram.glueEquiv BrauerDiagram.cup BrauerDiagram.cap) / 2 = 1
    rw [hcyc]

theorem loopPow_brauer (l : ℕ) :
    SelfDualPROP.loopPow BrauerPROP.toPROP l =
      ({ inv := Equiv.refl (Fin 0 ⊕ Fin 0)
         inv_involutive := fun _ => rfl
         inv_no_fixed := fun x => by cases x with | inl i => exact i.elim0 | inr j => exact j.elim0
         loops := l } : BrauerDiagram 0 0) := by
  induction l with
  | zero =>
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · rfl
  | succ l ih =>
    change BrauerDiagram.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
      (SelfDualPROP.loop BrauerPROP.toPROP) = _
    rw [ih, loop_brauer]
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · change l + 1 + countCycles _ / 2 = l + 1
      rw [countCycles_zero]

theorem comp_id_tensor_loopPow {m n : ℕ} (l : ℕ) (d : BrauerDiagram m n) :
    BrauerDiagram.comp
        (BrauerDiagram.tensor (BrauerDiagram.id m) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
        d =
      { inv := d.inv
        inv_involutive := d.inv_involutive
        inv_no_fixed := d.inv_no_fixed
        loops := l + d.loops } := by
  let L : BrauerDiagram m m :=
    BrauerDiagram.tensor (BrauerDiagram.id m) (SelfDualPROP.loopPow BrauerPROP.toPROP l)
  have hinv : L.inv = (BrauerDiagram.id m).inv := by
    have hcz : ∀ (i : Fin m),
        (finSumFinEquiv (m := m) (n := 0)).symm i = Sum.inl i := fun i =>
      (Equiv.symm_apply_eq (finSumFinEquiv (m := m) (n := 0))).2 (Fin.ext rfl)
    have hcz' : ∀ (i : Fin m),
        (finSumFinEquiv (m := m) (n := 0)) (Sum.inl i) = i := fun _ => Fin.ext rfl
    ext x
    cases x with
    | inl i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, L, BrauerDiagram.tensor,
        BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz, hcz']
    | inr j =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, L, BrauerDiagram.tensor,
        BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz, hcz']
  have hG : BrauerDiagram.glueEquiv L d = BrauerDiagram.glueEquiv (BrauerDiagram.id m) d :=
    glueEquiv_eq_of_inv_eq hinv rfl
  have hid := BrauerDiagram.id_comp d
  have hid_inv : ∀ x, (BrauerDiagram.comp (BrauerDiagram.id m) d).inv x = d.inv x := fun x =>
    congrArg (fun b : BrauerDiagram m n => b.inv x) hid
  have hid_loops : (BrauerDiagram.comp (BrauerDiagram.id m) d).loops = d.loops :=
    congrArg BrauerDiagram.loops hid
  have hcyc_div : countCycles (BrauerDiagram.glueEquiv (BrauerDiagram.id m) d) / 2 = 0 := by
    change 0 + d.loops + countCycles (BrauerDiagram.glueEquiv (BrauerDiagram.id m) d) / 2 =
      d.loops at hid_loops
    omega
  ext x
  · change finSumFinEquiv.symm (traceEquiv (BrauerDiagram.glueEquiv L d) (finSumFinEquiv x)) =
      d.inv x
    rw [hG]
    exact hid_inv x
  · change L.loops + d.loops + countCycles (BrauerDiagram.glueEquiv L d) / 2 = l + d.loops
    have hLloops : L.loops = l := by
      change 0 + (SelfDualPROP.loopPow BrauerPROP.toPROP l).loops = l
      rw [loopPow_brauer]
      simp
    rw [hG, hcyc_div, hLloops]
    omega

/-- Canonical `k` parallel adjacent cups diagram `0 ⟶ k + k`. -/
def cupsDiagram (k : ℕ) : BrauerDiagram 0 (k + k) where
  inv := Equiv.sumCongr (Equiv.refl (Fin 0)) (SelfDualPROP.pairFlip k)
  inv_involutive x := by
    cases x with
    | inl i => exact i.elim0
    | inr j => simp [SelfDualPROP.pairFlip_invol]
  inv_no_fixed x h := by
    cases x with
    | inl i => exact i.elim0
    | inr j =>
      simp only [Equiv.sumCongr_apply, Sum.map_inr] at h
      exact SelfDualPROP.pairFlip_ne k j (Sum.inr.inj h)
  loops := 0

/-- Canonical `c` parallel adjacent caps diagram `c + c ⟶ 0`. -/
def capsDiagram (c : ℕ) : BrauerDiagram (c + c) 0 where
  inv := Equiv.sumCongr (SelfDualPROP.pairFlip c) (Equiv.refl (Fin 0))
  inv_involutive x := by
    cases x with
    | inl i => simp [SelfDualPROP.pairFlip_invol]
    | inr j => exact j.elim0
  inv_no_fixed x h := by
    cases x with
    | inl i =>
      simp only [Equiv.sumCongr_apply, Sum.map_inl] at h
      exact SelfDualPROP.pairFlip_ne c i (Sum.inl.inj h)
    | inr j => exact j.elim0
  loops := 0

theorem cups_brauer (k : ℕ) : SelfDualPROP.cups BrauerPROP.toPROP k = cupsDiagram k := by
  induction k with
  | zero =>
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j => exact j.elim0
    · rfl
  | succ k ih =>
    have hstep : SelfDualPROP.cups BrauerPROP.toPROP (k + 1) =
        homCast (Hom := BrauerDiagram) (Nat.add_zero 0)
          (by omega : (k + k) + 2 = (k + 1) + (k + 1))
          (BrauerDiagram.tensor (SelfDualPROP.cups BrauerPROP.toPROP k) BrauerDiagram.cup) := rfl
    rw [hstep, ih, BrauerDiagram.homCast_eq]
    apply BrauerDiagram.ext
    · apply Equiv.ext; intro x
      cases x with
      | inl i => exact i.elim0
      | inr j =>
        simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.sumCongr_symm,
          Equiv.symm_symm, Equiv.sumCongr_apply, Sum.map_inr, RelIso.coe_fn_toEquiv,
          Fin.castOrderIso_apply, cupsDiagram, BrauerDiagram.tensor, BrauerDiagram.sumSplit,
          BrauerDiagram.cup]
        obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (Fin.cast (by omega) j : Fin ((k + k) + 2))
        rw [← hz, Equiv.symm_apply_apply]
        cases z with
        | inl a =>
          change Sum.inr (Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (finSumFinEquiv (Sum.inl (SelfDualPROP.pairFlip k a)))) =
            Sum.inr (SelfDualPROP.pairFlip (k + 1) j)
          congr 1
          apply Fin.ext
          have hja : j.val = a.val := by
            have := congrArg Fin.val hz
            simpa [finSumFinEquiv_apply_left] using this.symm
          simp only [Fin.val_cast, finSumFinEquiv_apply_left, Fin.val_castAdd,
            SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hja]
        | inr b =>
          change Sum.inr (Fin.cast (by omega : (k + k) + 2 = (k + 1) + (k + 1))
            (finSumFinEquiv (Sum.inr (finEquivBraid 1 1 b)))) =
            Sum.inr (SelfDualPROP.pairFlip (k + 1) j)
          congr 1
          apply Fin.ext
          have hjb : j.val = (k + k) + b.val := by
            have := congrArg Fin.val hz
            simpa [finSumFinEquiv_apply_right] using this.symm
          have hblt : b.val < 2 := b.isLt
          simp only [Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd,
            finEquivBraid_apply_val, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hjb]
          split_ifs <;> omega
    · rfl

theorem caps_brauer (c : ℕ) : SelfDualPROP.caps BrauerPROP.toPROP c = capsDiagram c := by
  have hdag : BrauerDiagram.dagger (SelfDualPROP.cups BrauerPROP.toPROP c) =
      SelfDualPROP.caps BrauerPROP.toPROP c := SelfDualDaggerPROP.dagger_cups BrauerPROP c
  rw [← hdag, cups_brauer]
  apply BrauerDiagram.ext
  · apply Equiv.ext; intro x
    cases x with
    | inl i => simp [BrauerDiagram.dagger, cupsDiagram, capsDiagram]
    | inr j => exact j.elim0
  · rfl

/-- Standard normal-form Brauer diagram `stdDiagram t c k l`:
`t` through-wires on the left, `c` adjacent caps on the remaining inputs, `k` adjacent cups on the
remaining outputs, and `l` closed loops. -/
def stdDiagram (t c k l : ℕ) : BrauerDiagram (t + (c + c)) (t + (k + k)) where
  inv :=
    ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
      { toFun := fun
          | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
          | Sum.inl (Sum.inr a) => Sum.inl (Sum.inr (SelfDualPROP.pairFlip c a))
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr (SelfDualPROP.pairFlip k b))
        invFun := fun
          | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl i)
          | Sum.inl (Sum.inr a) => Sum.inl (Sum.inr (SelfDualPROP.pairFlip c a))
          | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl i)
          | Sum.inr (Sum.inr b) => Sum.inr (Sum.inr (SelfDualPROP.pairFlip k b))
        left_inv := fun x => by
          rcases x with (i | a) | (i | b) <;>
            simp [SelfDualPROP.pairFlip_invol]
        right_inv := fun x => by
          rcases x with (i | a) | (i | b) <;>
            simp [SelfDualPROP.pairFlip_invol] }).trans
      (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)
  inv_involutive x := by
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z <;> simp [SelfDualPROP.pairFlip_invol]
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z <;> simp [SelfDualPROP.pairFlip_invol]
  inv_no_fixed x h := by
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z with
      | inl i => simp at h
      | inr a =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Sum.inl.injEq] at h
        have ha := Sum.inr.inj (finSumFinEquiv.injective h)
        exact SelfDualPROP.pairFlip_ne c a ha
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z with
      | inl i => simp at h
      | inr b =>
        simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Sum.inr.injEq] at h
        have hb := Sum.inr.inj (finSumFinEquiv.injective h)
        exact SelfDualPROP.pairFlip_ne k b hb
  loops := l

/-- Standard normal-form morphism in any `SelfDualPROP P`. -/
def stdHom (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.Hom (t + (c + c)) (t + (k + k)) :=
  P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
    (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
      (P.tensor (P.id t) (SelfDualPROP.cups P k)))

theorem stdDiagram_eq_stdHom (t c k l : ℕ) :
    stdDiagram t c k l = stdHom BrauerPROP.toPROP t c k l := by
  change stdDiagram t c k l =
    BrauerDiagram.comp
      (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.caps BrauerPROP.toPROP c))
      (BrauerDiagram.comp
        (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
        (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k)))
  rw [comp_id_tensor_loopPow, caps_brauer, cups_brauer]
  let dL : BrauerDiagram (t + (c + c)) t :=
    BrauerDiagram.tensor (BrauerDiagram.id t) (capsDiagram c)
  let dR0 : BrauerDiagram t (t + (k + k)) :=
    BrauerDiagram.tensor (BrauerDiagram.id t) (cupsDiagram k)
  let dR : BrauerDiagram t (t + (k + k)) :=
    { inv := dR0.inv
      inv_involutive := dR0.inv_involutive
      inv_no_fixed := dR0.inv_no_fixed
      loops := l + dR0.loops }
  have hcz : ∀ (i : Fin t),
      (finSumFinEquiv (m := t) (n := 0)).symm i = Sum.inl i := fun i =>
    (Equiv.symm_apply_eq (finSumFinEquiv (m := t) (n := 0))).2 (Fin.ext rfl)
  have hcz' : ∀ (i : Fin t),
      (finSumFinEquiv (m := t) (n := 0)) (Sum.inl i) = i := fun _ => Fin.ext rfl
  have hdL_inl_inl : ∀ i : Fin t,
      dL.inv (Sum.inl (finSumFinEquiv (Sum.inl i))) = Sum.inr i := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz']
  have hdL_inl_inr : ∀ a : Fin (c + c),
      dL.inv (Sum.inl (finSumFinEquiv (Sum.inr a))) =
        Sum.inl (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c a))) := fun a => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, capsDiagram]
  have hdL_inr : ∀ i : Fin t,
      dL.inv (Sum.inr i) = Sum.inl (finSumFinEquiv (Sum.inl i)) := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dL, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz]
  have hdR_inl : ∀ i : Fin t,
      dR.inv (Sum.inl i) = Sum.inr (finSumFinEquiv (Sum.inl i)) := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz]
  have hdR_inr_inl : ∀ i : Fin t,
      dR.inv (Sum.inr (finSumFinEquiv (Sum.inl i))) = Sum.inl i := fun i => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, BrauerDiagram.id, BrauerDiagram.ofEquiv, hcz']
  have hdR_inr_inr : ∀ b : Fin (k + k),
      dR.inv (Sum.inr (finSumFinEquiv (Sum.inr b))) =
        Sum.inr (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k b))) := fun b => by
    simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, dR, dR0, BrauerDiagram.tensor,
      BrauerDiagram.sumSplit, cupsDiagram]
  have hcyc : countCycles (BrauerDiagram.glueEquiv dL dR) = 0 := by
    apply BrauerDiagram.countCycles_eq_zero_of_iterU_two_none
    intro v
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
    cases z with
    | inl i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU,
        BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inr]
    | inr i =>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, iterU,
        BrauerDiagram.glueEquiv, BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inl]
  ext x
  · change (stdDiagram t c k l).inv x =
      finSumFinEquiv.symm (traceEquiv (BrauerDiagram.glueEquiv dL dR) (finSumFinEquiv x))
    apply Eq.symm
    rw [Equiv.symm_apply_eq, traceEquiv_apply, follow_eq_iff]
    cases x with
    | inl u =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective u
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inr i)) ?_ (TracePath.stop ?_)
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inl_inl,
            BrauerDiagram.flipU_inl]
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inl, stdDiagram]
      | inr a =>
        apply TracePath.stop
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inl_inr, stdDiagram]
    | inr v =>
      obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective v
      cases z with
      | inl i =>
        refine TracePath.step (v := finSumFinEquiv (Sum.inl i)) ?_ (TracePath.stop ?_)
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inr_inl,
            BrauerDiagram.flipU_inr]
        · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
            BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdL_inr, stdDiagram]
      | inr b =>
        apply TracePath.stop
        simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right, BrauerDiagram.glueEquiv,
          BrauerDiagram.compDisjoint, BrauerDiagram.compSplit, hdR_inr_inr, stdDiagram]
  · change l = dL.loops + (l + dR0.loops) + countCycles (BrauerDiagram.glueEquiv dL dR) / 2
    rw [hcyc]
    change l = (0 + 0) + (l + (0 + 0)) + 0 / 2
    omega

/-! #### Factorization Existence (`exists_factor`) -/

/-- Any finite type with a fixed-point-free involution can be paired with `pairFlip k`
on `Fin (k + k)`. -/
theorem exists_pairEquiv_of_fpf_invol {α : Type*} [Finite α]
    (f : α → α) (hf : ∀ x, f (f x) = x) (hne : ∀ x, f x ≠ x) :
    ∃ (k : ℕ) (e : α ≃ Fin (k + k)), ∀ x, e (f x) = SelfDualPROP.pairFlip k (e x) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  have haux : ∀ (n : ℕ) (s : Finset α), s.card = n → (hclosed : ∀ x ∈ s, f x ∈ s) →
      ∃ (k : ℕ) (e : {x // x ∈ s} ≃ Fin (k + k)),
        ∀ (x : {x // x ∈ s}),
          e ⟨f x.1, hclosed x.1 x.2⟩ = SelfDualPROP.pairFlip k (e x) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s hcard hclosed
      rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · let e0 : {x // x ∈ (∅ : Finset α)} ≃ Fin (0 + 0) :=
          { toFun := fun x => nomatch x.2
            invFun := fun y => Fin.elim0 y
            left_inv := fun x => nomatch x.2
            right_inv := fun y => Fin.elim0 y }
        exact ⟨0, e0, fun x => nomatch x.2⟩
      · have hfa : f a ∈ s := hclosed a ha
        have hne_a : f a ≠ a := hne a
        let s' : Finset α := (s.erase a).erase (f a)
        have hfa_mem : f a ∈ s.erase a := Finset.mem_erase.2 ⟨hne_a, hfa⟩
        have hcard' : s'.card + 2 = n := by
          have h1 : (s.erase a).card + 1 = s.card := Finset.card_erase_add_one ha
          have h2 : s'.card + 1 = (s.erase a).card := Finset.card_erase_add_one hfa_mem
          omega
        have hclosed' : ∀ x ∈ s', f x ∈ s' := by
          intro x hx
          have hx1 : x ≠ f a := (Finset.mem_erase.1 hx).1
          have hx2 : x ∈ s.erase a := (Finset.mem_erase.1 hx).2
          have hx3 : x ≠ a := (Finset.mem_erase.1 hx2).1
          have hx4 : x ∈ s := (Finset.mem_erase.1 hx2).2
          refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, hclosed x hx4⟩⟩
          · intro hfx; exact hx3 (by rw [← hf x, hfx, hf])
          · intro hfx; exact hx1 (by rw [← hf x, hfx])
        have hs'_sub : ∀ x ∈ s', x ∈ s := fun x hx =>
          (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
        obtain ⟨k', e', he'⟩ := ih s'.card (by omega) s' rfl hclosed'
        let toF : {x // x ∈ s} → Fin ((k' + 1) + (k' + 1)) := fun x =>
          if h1 : x.1 = a then ⟨k' + k', by omega⟩
          else if h2 : x.1 = f a then ⟨k' + k' + 1, by omega⟩
          else ⟨(e' ⟨x.1, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, x.2⟩⟩⟩).val,
            by have := (e' ⟨x.1, Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, x.2⟩⟩⟩).isLt
               omega⟩
        let invF : Fin ((k' + 1) + (k' + 1)) → {x // x ∈ s} := fun y =>
          if h1 : y.val = k' + k' then ⟨a, ha⟩
          else if h2 : y.val = k' + k' + 1 then ⟨f a, hfa⟩
          else ⟨(e'.symm ⟨y.val, by omega⟩).1, hs'_sub _ (e'.symm ⟨y.val, by omega⟩).2⟩
        have hleft : Function.LeftInverse invF toF := by
          rintro ⟨x, hx⟩
          dsimp only [toF, invF]
          by_cases h1 : x = a
          · subst h1; simp
          · by_cases h2 : x = f a
            · subst h2; simp [h1]
            · have hx' : x ∈ s' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩
              have hlt : (e' ⟨x, hx'⟩).val < k' + k' := (e' ⟨x, hx'⟩).isLt
              simp only [h1, h2, ↓reduceDIte]
              have hn1 : (e' ⟨x, hx'⟩).val ≠ k' + k' := by omega
              have hn2 : (e' ⟨x, hx'⟩).val ≠ k' + k' + 1 := by omega
              simp only [hn1, hn2, ↓reduceDIte]
              apply Subtype.ext
              simp
        have hright : Function.RightInverse invF toF := by
          intro y
          dsimp only [toF, invF]
          by_cases h1 : y.val = k' + k'
          · simp only [h1, ↓reduceDIte]
            exact Fin.ext h1.symm
          · by_cases h2 : y.val = k' + k' + 1
            · have hneq : k' + k' + 1 ≠ k' + k' := by omega
              simp only [h2, hneq, hne_a, ↓reduceDIte]
              exact Fin.ext h2.symm
            · simp only [h1, h2, ↓reduceDIte]
              have hmem := (e'.symm ⟨y.val, by omega⟩).2
              have hne2 : (e'.symm ⟨y.val, by omega⟩).1 ≠ f a := (Finset.mem_erase.1 hmem).1
              have hne1 : (e'.symm ⟨y.val, by omega⟩).1 ≠ a :=
                (Finset.mem_erase.1 (Finset.mem_erase.1 hmem).2).1
              simp only [hne1, hne2, ↓reduceDIte]
              apply Fin.ext
              simp
        refine ⟨k' + 1, { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright },
          ?_⟩
        rintro ⟨x, hx⟩
        dsimp only [Equiv.coe_fn_mk, toF]
        by_cases h1 : x = a
        · subst h1
          simp only [hne_a, ↓reduceDIte]
          apply Fin.ext
          simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
          split_ifs <;> omega
        · by_cases h2 : x = f a
          · subst h2
            simp only [hf, hne_a, ↓reduceDIte]
            apply Fin.ext
            simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
            split_ifs <;> omega
          · have hx' : x ∈ s' := Finset.mem_erase.2 ⟨h2, Finset.mem_erase.2 ⟨h1, hx⟩⟩
            have hfx' : f x ∈ s' := hclosed' x hx'
            have hfx1 : f x ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hfx').2).1
            have hfx2 : f x ≠ f a := (Finset.mem_erase.1 hfx').1
            simp only [h1, h2, hfx1, hfx2, ↓reduceDIte]
            have hpair := congrArg Fin.val (he' ⟨x, hx'⟩)
            apply Fin.ext
            simpa [SelfDualPROP.pairFlip] using hpair
  obtain ⟨k, e, he⟩ := haux (Fintype.card α) Finset.univ rfl (fun _ _ => Finset.mem_univ _)
  let e' : α ≃ Fin (k + k) := (Equiv.subtypeUnivEquiv Finset.mem_univ).symm.trans e
  refine ⟨k, e', fun x => ?_⟩
  simpa [e'] using he ⟨x, Finset.mem_univ x⟩

/-- A factorization of a Brauer diagram `d : BrauerDiagram m n` into
`ofEquiv σ ≫ stdDiagram t c k d.loops ≫ ofEquiv τ`. -/
structure BrauerFactor {m n : ℕ} (d : BrauerDiagram m n) where
  t : ℕ
  c : ℕ
  k : ℕ
  σ : Fin m ≃ Fin (t + (c + c))
  τ : Fin (t + (k + k)) ≃ Fin n
  eq : d = BrauerDiagram.comp (BrauerDiagram.ofEquiv σ)
    (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ))

theorem exists_factor {m n : ℕ} (d : BrauerDiagram m n) : Nonempty (BrauerFactor d) := by
  classical
  let TL := { i : Fin m // (d.inv (Sum.inl i)).isRight }
  let CL := { i : Fin m // (d.inv (Sum.inl i)).isLeft }
  let TR := { j : Fin n // (d.inv (Sum.inr j)).isLeft }
  let KR := { j : Fin n // (d.inv (Sum.inr j)).isRight }
  -- Bijection `TL ≃ TR` induced by `d.inv`.
  have hTL_inv : ∀ i : TL, ∃ j : Fin n, d.inv (Sum.inl i.1) = Sum.inr j := by
    rintro ⟨i, hi⟩
    cases h : d.inv (Sum.inl i) with
    | inl _ => simp [h] at hi
    | inr j => exact ⟨j, rfl⟩
  have hTR_inv : ∀ j : TR, ∃ i : Fin m, d.inv (Sum.inr j.1) = Sum.inl i := by
    rintro ⟨j, hj⟩
    cases h : d.inv (Sum.inr j) with
    | inl i => exact ⟨i, rfl⟩
    | inr _ => simp [h] at hj
  let toTR : TL → TR := fun i =>
    let j := Classical.choose (hTL_inv i)
    have hj : d.inv (Sum.inl i.1) = Sum.inr j := Classical.choose_spec (hTL_inv i)
    ⟨j, by
      have hback : d.inv (Sum.inr j) = Sum.inl i.1 := by rw [← hj, d.inv_involutive]
      simp [hback]⟩
  let toTL : TR → TL := fun j =>
    let i := Classical.choose (hTR_inv j)
    have hi : d.inv (Sum.inr j.1) = Sum.inl i := Classical.choose_spec (hTR_inv j)
    ⟨i, by
      have hback : d.inv (Sum.inl i) = Sum.inr j.1 := by rw [← hi, d.inv_involutive]
      simp [hback]⟩
  have htoTR_spec : ∀ i : TL, d.inv (Sum.inl i.1) = Sum.inr (toTR i).1 := fun i =>
    Classical.choose_spec (hTL_inv i)
  have htoTL_spec : ∀ j : TR, d.inv (Sum.inr j.1) = Sum.inl (toTL j).1 := fun j =>
    Classical.choose_spec (hTR_inv j)
  let eThrough : TL ≃ TR :=
    { toFun := toTR
      invFun := toTL
      left_inv := fun i => by
        apply Subtype.ext
        have h1 := htoTR_spec i
        have h2 := htoTL_spec (toTR i)
        rw [← h1, d.inv_involutive] at h2
        exact (Sum.inl.inj h2).symm
      right_inv := fun j => by
        apply Subtype.ext
        have h1 := htoTL_spec j
        have h2 := htoTR_spec (toTL j)
        rw [← h1, d.inv_involutive] at h2
        exact (Sum.inr.inj h2).symm }
  -- Fixed-point-free involution on `CL`.
  have hCL_inv : ∀ i : CL, ∃ i' : Fin m, d.inv (Sum.inl i.1) = Sum.inl i' := by
    rintro ⟨i, hi⟩
    cases h : d.inv (Sum.inl i) with
    | inl i' => exact ⟨i', rfl⟩
    | inr _ => simp [h] at hi
  let fCL : CL → CL := fun i =>
    let i' := Classical.choose (hCL_inv i)
    have hi' : d.inv (Sum.inl i.1) = Sum.inl i' := Classical.choose_spec (hCL_inv i)
    ⟨i', by
      have hback : d.inv (Sum.inl i') = Sum.inl i.1 := by rw [← hi', d.inv_involutive]
      simp [hback]⟩
  have hfCL_spec : ∀ i : CL, d.inv (Sum.inl i.1) = Sum.inl (fCL i).1 := fun i =>
    Classical.choose_spec (hCL_inv i)
  have hfCL_invol : ∀ i : CL, fCL (fCL i) = i := fun i => by
    apply Subtype.ext
    have h1 := hfCL_spec i
    have h2 := hfCL_spec (fCL i)
    rw [← h1, d.inv_involutive] at h2
    exact (Sum.inl.inj h2).symm
  have hfCL_ne : ∀ i : CL, fCL i ≠ i := fun i h => by
    have h1 := hfCL_spec i
    rw [h] at h1
    exact d.inv_no_fixed (Sum.inl i.1) h1
  -- Fixed-point-free involution on `KR`.
  have hKR_inv : ∀ j : KR, ∃ j' : Fin n, d.inv (Sum.inr j.1) = Sum.inr j' := by
    rintro ⟨j, hj⟩
    cases h : d.inv (Sum.inr j) with
    | inl _ => simp [h] at hj
    | inr j' => exact ⟨j', rfl⟩
  let fKR : KR → KR := fun j =>
    let j' := Classical.choose (hKR_inv j)
    have hj' : d.inv (Sum.inr j.1) = Sum.inr j' := Classical.choose_spec (hKR_inv j)
    ⟨j', by
      have hback : d.inv (Sum.inr j') = Sum.inr j.1 := by rw [← hj', d.inv_involutive]
      simp [hback]⟩
  have hfKR_spec : ∀ j : KR, d.inv (Sum.inr j.1) = Sum.inr (fKR j).1 := fun j =>
    Classical.choose_spec (hKR_inv j)
  have hfKR_invol : ∀ j : KR, fKR (fKR j) = j := fun j => by
    apply Subtype.ext
    have h1 := hfKR_spec j
    have h2 := hfKR_spec (fKR j)
    rw [← h1, d.inv_involutive] at h2
    exact (Sum.inr.inj h2).symm
  have hfKR_ne : ∀ j : KR, fKR j ≠ j := fun j h => by
    have h1 := hfKR_spec j
    rw [h] at h1
    exact d.inv_no_fixed (Sum.inr j.1) h1
  -- Enumerate `TL`, pair `CL`, pair `KR`.
  let t : ℕ := Fintype.card TL
  let eT : TL ≃ Fin t := Fintype.equivFin TL
  obtain ⟨c, eC, heC⟩ := exists_pairEquiv_of_fpf_invol fCL hfCL_invol hfCL_ne
  obtain ⟨k, eK, heK⟩ := exists_pairEquiv_of_fpf_invol fKR hfKR_invol hfKR_ne
  -- Split `Fin m ≃ TL ⊕ CL` and `Fin n ≃ TR ⊕ KR`.
  let splitL : Fin m ≃ TL ⊕ CL :=
    { toFun := fun i =>
        if h : (d.inv (Sum.inl i)).isRight then Sum.inl ⟨i, h⟩
        else Sum.inr ⟨i, by cases hd : d.inv (Sum.inl i) <;> simp [hd] at h ⊢⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        cases x with
        | inl i => simp [i.2]
        | inr i =>
          have hnot : ¬ (d.inv (Sum.inl i.1)).isRight := by
            rcases i with ⟨i, hi⟩
            cases hd : d.inv (Sum.inl i) <;> simp [hd] at hi ⊢
          simp [hnot] }
  let splitR : Fin n ≃ TR ⊕ KR :=
    { toFun := fun j =>
        if h : (d.inv (Sum.inr j)).isLeft then Sum.inl ⟨j, h⟩
        else Sum.inr ⟨j, by cases hd : d.inv (Sum.inr j) <;> simp [hd] at h ⊢⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun j => by dsimp only; split_ifs <;> rfl
      right_inv := fun x => by
        cases x with
        | inl j => simp [j.2]
        | inr j =>
          have hnot : ¬ (d.inv (Sum.inr j.1)).isLeft := by
            rcases j with ⟨j, hj⟩
            cases hd : d.inv (Sum.inr j) <;> simp [hd] at hj ⊢
          simp [hnot] }
  let σ : Fin m ≃ Fin (t + (c + c)) :=
    (splitL.trans (Equiv.sumCongr eT eC)).trans finSumFinEquiv
  let τ : Fin (t + (k + k)) ≃ Fin n :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (eT.symm.trans eThrough) eK.symm)).trans
      splitR.symm
  refine ⟨⟨t, c, k, σ, τ, ?_⟩⟩
  rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]
  ext x
  · cases x with
    | inl i =>
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
      by_cases hR : (d.inv (Sum.inl i)).isRight
      · have hσ : σ i = finSumFinEquiv (Sum.inl (eT ⟨i, hR⟩)) := by
          simp [σ, splitL, hR]
        rw [hσ]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hτ : τ (finSumFinEquiv (Sum.inl (eT ⟨i, hR⟩))) = (eThrough ⟨i, hR⟩).1 := by
          simp [τ, splitR]
        rw [hτ]
        exact htoTR_spec ⟨i, hR⟩
      · have hL : (d.inv (Sum.inl i)).isLeft := by
          cases hd : d.inv (Sum.inl i) <;> simp [hd] at hR ⊢
        have hσ : σ i = finSumFinEquiv (Sum.inr (eC ⟨i, hL⟩)) := by
          simp [σ, splitL, hR]
        rw [hσ]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hσ_symm : σ.symm (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c (eC ⟨i, hL⟩)))) =
            (fCL ⟨i, hL⟩).1 := by
          rw [← heC ⟨i, hL⟩]
          simp [σ, splitL]
        rw [hσ_symm]
        exact hfCL_spec ⟨i, hL⟩
    | inr j =>
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply]
      by_cases hL : (d.inv (Sum.inr j)).isLeft
      · have hτ_symm : τ.symm j = finSumFinEquiv (Sum.inl (eT (eThrough.symm ⟨j, hL⟩))) := by
          simp [τ, splitR, hL]
        rw [hτ_symm]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hσ_symm : σ.symm (finSumFinEquiv (Sum.inl (eT (eThrough.symm ⟨j, hL⟩)))) =
            (eThrough.symm ⟨j, hL⟩).1 := by
          simp [σ, splitL]
        rw [hσ_symm]
        exact htoTL_spec ⟨j, hL⟩
      · have hR : (d.inv (Sum.inr j)).isRight := by
          cases hd : d.inv (Sum.inr j) <;> simp [hd] at hL ⊢
        have hτ_symm : τ.symm j = finSumFinEquiv (Sum.inr (eK ⟨j, hR⟩)) := by
          simp [τ, splitR, hL]
        rw [hτ_symm]
        simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.symm_apply_apply, Equiv.coe_fn_mk, Equiv.refl_apply]
        have hτ : τ (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k (eK ⟨j, hR⟩)))) =
            (fKR ⟨j, hR⟩).1 := by
          rw [← heK ⟨j, hR⟩]
          simp [τ, splitR]
        rw [hτ]
        exact hfKR_spec ⟨j, hR⟩
  · rfl

/-! #### Factorization Interpretation & Invariance (`interpFactor_eq`) -/

/-- Interpret a factorization `F : BrauerFactor d` in any `SelfDualPROP P`. -/
def interpFactor (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} {d : BrauerDiagram m n}
    (F : BrauerFactor d) : P.Hom m n :=
  P.comp (PermPROP.elimMap P F.σ)
    (P.comp (stdHom P F.t F.c F.k d.loops) (PermPROP.elimMap P F.τ))

/-- Invariance of `interpFactor`: any two factorizations of the same Brauer diagram evaluate to
the exact same morphism in every `SelfDualPROP P`. -/
theorem interpFactor_eq (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} {d : BrauerDiagram m n}
    (F₁ F₂ : BrauerFactor d) : interpFactor P F₁ = interpFactor P F₂ := by
  classical
  -- Step 1: Show `F₁.t = F₂.t`, `F₁.c = F₂.c`, `F₁.k = F₂.k`.
  have hcount : ∀ (F : BrauerFactor d),
      F.t = Fintype.card { i : Fin m // (d.inv (Sum.inl i)).isRight } := by
    intro F
    have hmem : ∀ i : Fin m, (d.inv (Sum.inl i)).isRight ↔
        (finSumFinEquiv.symm (F.σ i)).isLeft := by
      intro i
      have hd := congrArg (fun b : BrauerDiagram m n => b.inv (Sum.inl i)) F.eq
      rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp] at hd
      simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply] at hd
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (F.σ i)
      rw [← hz, Equiv.symm_apply_apply]
      rw [← hz] at hd
      cases z with
      | inl a => simp [stdDiagram] at hd; simp [hd]
      | inr a => simp [stdDiagram] at hd; simp [hd]
    have hex : ∀ x : { i : Fin m // (d.inv (Sum.inl i)).isRight },
        ∃ a : Fin F.t, F.σ x.1 = finSumFinEquiv (Sum.inl a) := by
      rintro ⟨i, hi⟩
      have hL := (hmem i).1 hi
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (F.σ i)
      rw [← hz, Equiv.symm_apply_apply] at hL
      cases z with
      | inl a => exact ⟨a, hz.symm⟩
      | inr _ => simp at hL
    let e : { i : Fin m // (d.inv (Sum.inl i)).isRight } ≃ Fin F.t :=
      { toFun := fun x => Classical.choose (hex x)
        invFun := fun a =>
          ⟨F.σ.symm (finSumFinEquiv (Sum.inl a)), (hmem _).2 (by simp)⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp only
          have hspec : F.σ x.1 = finSumFinEquiv (Sum.inl (Classical.choose (hex x))) :=
            Classical.choose_spec (hex x)
          rw [← hspec, Equiv.symm_apply_apply]
        right_inv := fun a => by
          let x : { i : Fin m // (d.inv (Sum.inl i)).isRight } :=
            ⟨F.σ.symm (finSumFinEquiv (Sum.inl a)), (hmem _).2 (by simp)⟩
          have hspec : F.σ x.1 = finSumFinEquiv (Sum.inl (Classical.choose (hex x))) :=
            Classical.choose_spec (hex x)
          have h1 : F.σ x.1 = finSumFinEquiv (Sum.inl a) := Equiv.apply_symm_apply F.σ _
          exact Sum.inl.inj (finSumFinEquiv.injective (hspec.symm.trans h1)) }
    exact (Fintype.card_fin F.t).symm.trans (Fintype.card_congr e.symm)
  have ht : F₁.t = F₂.t := (hcount F₁).trans (hcount F₂).symm
  have hm1 : m = F₁.t + (F₁.c + F₁.c) := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₁.σ
  have hm2 : m = F₂.t + (F₂.c + F₂.c) := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₂.σ
  have hn1 : F₁.t + (F₁.k + F₁.k) = n := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₁.τ
  have hn2 : F₂.t + (F₂.k + F₂.k) = n := by
    simpa [Fintype.card_fin] using Fintype.card_congr F₂.τ
  have hc : F₁.c = F₂.c := by omega
  have hk : F₁.k = F₂.k := by omega
  rcases F₁ with ⟨t, c, k, σ₁, τ₁, heq₁⟩
  rcases F₂ with ⟨t₂, c₂, k₂, σ₂, τ₂, heq₂⟩
  dsimp only at ht hc hk
  subst ht; subst hc; subst hk
  -- Step 2: Set `α := σ₁.symm.trans σ₂` and `β := τ₂.trans τ₁.symm`.
  let α : Equiv.Perm (Fin (t + (c + c))) := σ₁.symm.trans σ₂
  let β : Equiv.Perm (Fin (t + (k + k))) := τ₂.trans τ₁.symm
  have hstd : stdDiagram t c k d.loops =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv α)
        (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv β)) := by
    have h := heq₁.symm.trans heq₂
    have hL := congrArg (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)) h
    have hR := congrArg (fun b => BrauerDiagram.comp b (BrauerDiagram.ofEquiv τ₁.symm)) hL
    have hLHS :
        BrauerDiagram.comp
            (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁)
                (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₁))))
            (BrauerDiagram.ofEquiv τ₁.symm) =
          stdDiagram t c k d.loops := by
      rw [← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv σ₁.symm),
        BrauerDiagram.ofEquiv_trans, Equiv.symm_trans_self]
      change BrauerDiagram.comp
          (BrauerDiagram.comp (BrauerDiagram.id _)
            (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₁)))
          (BrauerDiagram.ofEquiv τ₁.symm) = stdDiagram t c k d.loops
      rw [BrauerDiagram.id_comp, BrauerDiagram.comp_assoc, BrauerDiagram.ofEquiv_trans,
        Equiv.self_trans_symm]
      exact BrauerDiagram.comp_id _
    have hRHS :
        BrauerDiagram.comp
            (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₁.symm)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₂)
                (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv τ₂))))
            (BrauerDiagram.ofEquiv τ₁.symm) =
          BrauerDiagram.comp (BrauerDiagram.ofEquiv α)
            (BrauerDiagram.comp (stdDiagram t c k d.loops) (BrauerDiagram.ofEquiv β)) := by
      rw [← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv σ₁.symm),
        BrauerDiagram.ofEquiv_trans, BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc,
        BrauerDiagram.ofEquiv_trans]
    exact hLHS.symm.trans (hR.trans hRHS)
  -- Step 3: Extract `α = finEquivTensor α_t α_c` and `β = finEquivTensor α_t.symm β_k`
  -- with `α_c` commuting with `pairFlip c` and `β_k` commuting with `pairFlip k`.
  have hstd_inv : ∀ x,
      (stdDiagram t c k d.loops).inv x =
        Equiv.sumCongr α.symm β
          ((stdDiagram t c k d.loops).inv (Equiv.sumCongr α β.symm x)) := by
    intro x
    have hx := congrArg (fun b => b.inv x) hstd
    rw [BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp] at hx
    simpa [Equiv.trans_apply] using hx
  -- For `i : Fin t`, `α (inl i)` must be `inl (α_t i)` and `β (inl (α_t i)) = inl i`.
  have hα_inl : ∀ i : Fin t, ∃ i' : Fin t, α (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl i') ∧ β (finSumFinEquiv (Sum.inl i')) =
      finSumFinEquiv (Sum.inl i) := by
    intro i
    have hi := hstd_inv (Sum.inl (finSumFinEquiv (Sum.inl i)))
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk] at hi
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (α (finSumFinEquiv (Sum.inl i)))
    rw [← hz, Equiv.symm_apply_apply] at hi
    cases z with
    | inl i' =>
      simp only [Sum.map_inr, Sum.inr.injEq] at hi
      exact ⟨i', hz.symm, hi.symm⟩
    | inr a => simp at hi
  let α_t_fun : Fin t → Fin t := fun i => Classical.choose (hα_inl i)
  have hα_t_spec : ∀ i : Fin t,
      α (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (α_t_fun i)) ∧
      β (finSumFinEquiv (Sum.inl (α_t_fun i))) = finSumFinEquiv (Sum.inl i) := fun i =>
    Classical.choose_spec (hα_inl i)
  have hα_t_inj : Function.Injective α_t_fun := by
    intro i₁ i₂ h
    have h1 := (hα_t_spec i₁).1
    have h2 := (hα_t_spec i₂).1
    rw [h] at h1
    exact Sum.inl.inj (finSumFinEquiv.injective (α.injective (h1.trans h2.symm)))
  let α_t : Equiv.Perm (Fin t) := Equiv.ofBijective α_t_fun
    (Finite.injective_iff_bijective.1 hα_t_inj)
  have hα_inl_eq : ∀ i : Fin t, α (finSumFinEquiv (Sum.inl i)) =
      finSumFinEquiv (Sum.inl (α_t i)) := fun i => (hα_t_spec i).1
  have hβ_inl_eq : ∀ j : Fin t, β (finSumFinEquiv (Sum.inl j)) =
      finSumFinEquiv (Sum.inl (α_t.symm j)) := fun j => by
    have happ : α_t_fun (α_t.symm j) = j := α_t.apply_symm_apply j
    have h2 := (hα_t_spec (α_t.symm j)).2
    rwa [happ] at h2
  -- Since `α` preserves `inl (Fin t)`, it preserves `inr (Fin (c + c))`.
  have hα_inr : ∀ a : Fin (c + c), ∃ a' : Fin (c + c),
      α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr a') := by
    intro a
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (α (finSumFinEquiv (Sum.inr a)))
    cases z with
    | inl j =>
      have hcontra := hα_inl_eq (α_t.symm j)
      simp only [Equiv.apply_symm_apply] at hcontra
      have heq := α.injective (hz.symm.trans hcontra.symm)
      have hsum := finSumFinEquiv.injective heq
      cases hsum
    | inr a' => exact ⟨a', hz.symm⟩
  let α_c_fun : Fin (c + c) → Fin (c + c) := fun a => Classical.choose (hα_inr a)
  have hα_c_spec : ∀ a : Fin (c + c),
      α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (α_c_fun a)) := fun a =>
    Classical.choose_spec (hα_inr a)
  have hα_c_inj : Function.Injective α_c_fun := by
    intro a₁ a₂ h
    have h1 := hα_c_spec a₁
    have h2 := hα_c_spec a₂
    rw [h] at h1
    exact Sum.inr.inj (finSumFinEquiv.injective (α.injective (h1.trans h2.symm)))
  let α_c : Equiv.Perm (Fin (c + c)) := Equiv.ofBijective α_c_fun
    (Finite.injective_iff_bijective.1 hα_c_inj)
  have hα_eq : α = finEquivTensor α_t α_c := by
    apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => rw [hα_inl_eq, BrauerDiagram.finEquivTensor_inl]
    | inr a => rw [hα_c_spec, BrauerDiagram.finEquivTensor_inr]; rfl
  -- Similarly `β` preserves `inr (Fin (k + k))`.
  have hβ_inr : ∀ b : Fin (k + k), ∃ b' : Fin (k + k),
      β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr b') := by
    intro b
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (β (finSumFinEquiv (Sum.inr b)))
    cases z with
    | inl j =>
      have hcontra := hβ_inl_eq (α_t j)
      simp only [Equiv.symm_apply_apply] at hcontra
      have heq := β.injective (hz.symm.trans hcontra.symm)
      have hsum := finSumFinEquiv.injective heq
      cases hsum
    | inr b' => exact ⟨b', hz.symm⟩
  let β_k_fun : Fin (k + k) → Fin (k + k) := fun b => Classical.choose (hβ_inr b)
  have hβ_k_spec : ∀ b : Fin (k + k),
      β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (β_k_fun b)) := fun b =>
    Classical.choose_spec (hβ_inr b)
  have hβ_k_inj : Function.Injective β_k_fun := by
    intro b₁ b₂ h
    have h1 := hβ_k_spec b₁
    have h2 := hβ_k_spec b₂
    rw [h] at h1
    exact Sum.inr.inj (finSumFinEquiv.injective (β.injective (h1.trans h2.symm)))
  let β_k : Equiv.Perm (Fin (k + k)) := Equiv.ofBijective β_k_fun
    (Finite.injective_iff_bijective.1 hβ_k_inj)
  have hβ_eq : β = finEquivTensor α_t.symm β_k := by
    apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => rw [hβ_inl_eq, BrauerDiagram.finEquivTensor_inl]
    | inr b => rw [hβ_k_spec, BrauerDiagram.finEquivTensor_inr]; rfl
  -- Show `α_c` commutes with `pairFlip c` and `β_k` commutes with `pairFlip k`.
  have hα_c_comm : ∀ a : Fin (c + c),
      α_c (SelfDualPROP.pairFlip c a) = SelfDualPROP.pairFlip c (α_c a) := by
    intro a
    have ha := hstd_inv (Sum.inl (finSumFinEquiv (Sum.inr a)))
    have hαa : α (finSumFinEquiv (Sum.inr a)) = finSumFinEquiv (Sum.inr (α_c a)) := hα_c_spec a
    have hαp : α (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip c a))) =
        finSumFinEquiv (Sum.inr (α_c (SelfDualPROP.pairFlip c a))) := hα_c_spec _
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, hαa, Sum.inl.injEq] at ha
    have ha' := congrArg α ha
    rw [Equiv.apply_symm_apply, hαp] at ha'
    exact Sum.inr.inj (finSumFinEquiv.injective ha')
  have hβ_k_comm : ∀ b : Fin (k + k),
      β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b) := by
    intro b
    have hβb : β (finSumFinEquiv (Sum.inr b)) = finSumFinEquiv (Sum.inr (β_k b)) := hβ_k_spec b
    have hβsymm : β.symm (finSumFinEquiv (Sum.inr (β_k b))) = finSumFinEquiv (Sum.inr b) := by
      rw [← hβb, Equiv.symm_apply_apply]
    have hb := hstd_inv (Sum.inr (finSumFinEquiv (Sum.inr (β_k b))))
    simp only [stdDiagram, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.symm_apply_apply, Equiv.coe_fn_mk, hβsymm, Sum.inr.injEq] at hb
    have hβp : β (finSumFinEquiv (Sum.inr (SelfDualPROP.pairFlip k b))) =
        finSumFinEquiv (Sum.inr (β_k (SelfDualPROP.pairFlip k b))) := hβ_k_spec _
    rw [hβp] at hb
    exact (Sum.inr.inj (finSumFinEquiv.injective hb)).symm
  -- Step 4: Algebraic rewrite in `P`!
  have hσ2 : σ₂ = σ₁.trans α := by ext x; simp [α]
  have hτ2 : τ₂ = β.trans τ₁ := by ext x; simp [β]
  simp only [interpFactor, hσ2, hτ2, permElimMap_trans, hα_eq, hβ_eq, permElimMap_tensor]
  have hmid :
      P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
        (P.comp (stdHom P t c k d.loops)
          (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))) =
      stdHom P t c k d.loops := by
    have hcaps : P.comp (PermPROP.elimMap P α_c) (SelfDualPROP.caps P c) =
        SelfDualPROP.caps P c :=
      SelfDualPROP.caps_precomp_permHom_of_comm P α_c hα_c_comm
    have hcups : P.comp (SelfDualPROP.cups P k) (PermPROP.elimMap P β_k) =
        SelfDualPROP.cups P k :=
      SelfDualPROP.cups_comp_permHom_of_comm P β_k hβ_k_comm
    have hαt_cancel : P.comp (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_t.symm) = P.id t := by
      rw [← permElimMap_trans, Equiv.self_trans_symm, permElimMap_refl]
    have hL_split :
        P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.caps P c) =
          P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) := by
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have hR_split :
        P.tensor (PermPROP.elimMap P α_t.symm) (SelfDualPROP.cups P k) =
          P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0))
            (P.tensor (P.id t) (SelfDualPROP.cups P k)) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    unfold stdHom
    calc
      P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
          (P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
                (P.tensor (P.id t) (SelfDualPROP.cups P k))))
            (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k)))
          = P.comp
              (P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
                (P.tensor (P.id t) (SelfDualPROP.caps P c)))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
                (P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
                  (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k)))) := by
            simp only [P.assoc]
      _ = P.comp (P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.tensor (PermPROP.elimMap P α_t.symm) (SelfDualPROP.cups P k))) := by
            rw [P.tensor_comp, P.comp_id, hcaps, P.tensor_comp, P.id_comp, hcups]
      _ = P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
              (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0))
                (P.tensor (P.id t) (SelfDualPROP.cups P k)))) := by
            rw [hL_split, hR_split]
      _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp
              (P.comp
                (P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
                  (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops)))
                (P.tensor (PermPROP.elimMap P α_t.symm) (P.id 0)))
              (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
            simp only [P.assoc]
      _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P d.loops))
              (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
            rw [P.tensor_comp, P.comp_id, P.id_comp, P.tensor_comp, hαt_cancel, P.comp_id]
  calc
    P.comp (PermPROP.elimMap P σ₁)
        (P.comp (stdHom P t c k d.loops) (PermPROP.elimMap P τ₁))
        = P.comp (PermPROP.elimMap P σ₁)
            (P.comp
              (P.comp (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c))
                (P.comp (stdHom P t c k d.loops)
                  (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))))
              (PermPROP.elimMap P τ₁)) := by rw [hmid]
    _ = P.comp (P.comp (PermPROP.elimMap P σ₁)
            (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P α_c)))
          (P.comp (stdHom P t c k d.loops)
            (P.comp (P.tensor (PermPROP.elimMap P α_t.symm) (PermPROP.elimMap P β_k))
              (PermPROP.elimMap P τ₁))) := by
          simp only [P.assoc]

/-- The canonical interpretation of any Brauer diagram `d : BrauerDiagram m n` in any
`SelfDualPROP P`. -/
noncomputable def elimMap (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) : P.Hom m n :=
  interpFactor P (Classical.choice (exists_factor d))

theorem elimMap_eq_interpFactor (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    {d : BrauerDiagram m n} (F : BrauerFactor d) : elimMap P d = interpFactor P F :=
  interpFactor_eq P (Classical.choice (exists_factor d)) F

theorem elimMap_ofEquiv (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} (e : Fin m ≃ Fin n) :
    elimMap P (BrauerDiagram.ofEquiv e) = PermPROP.elimMap P e := by
  let F : BrauerFactor (BrauerDiagram.ofEquiv e) :=
    { t := m
      c := 0
      k := 0
      σ := Equiv.refl (Fin m)
      τ := e
      eq := by
        have hstd : stdDiagram m 0 0 (BrauerDiagram.ofEquiv e).loops = BrauerDiagram.id m := by
          rw [stdDiagram_eq_stdHom]
          have h0 : BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0) =
              BrauerDiagram.id m := by
            simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id m)
          change BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))
            (BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))
              (BrauerDiagram.tensor (BrauerDiagram.id m) (BrauerDiagram.id 0))) = BrauerDiagram.id m
          rw [h0]
          exact (BrauerDiagram.id_comp _).trans (BrauerDiagram.id_comp _)
        rw [hstd]
        change BrauerDiagram.ofEquiv e =
          BrauerDiagram.comp (BrauerDiagram.id m)
            (BrauerDiagram.comp (BrauerDiagram.id m) (BrauerDiagram.ofEquiv e))
        rw [BrauerDiagram.id_comp, BrauerDiagram.id_comp] }
  rw [elimMap_eq_interpFactor P F]
  simp only [interpFactor, F, permElimMap_refl, P.id_comp, stdHom, BrauerDiagram.ofEquiv,
    SelfDualPROP.caps, SelfDualPROP.loopPow, SelfDualPROP.cups]
  have h0 : P.tensor (P.id m) (P.id 0) = P.id m := by
    simpa [homCast_rfl] using P.tensor_zero_right (P.id m)
  rw [h0]
  exact (congrArg (fun f => P.comp f (PermPROP.elimMap P e))
    ((P.id_comp _).trans (P.id_comp _))).trans (P.id_comp _)

theorem elimMap_stdDiagram (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    elimMap P (stdDiagram t c k l) = stdHom P t c k l := by
  let F : BrauerFactor (stdDiagram t c k l) :=
    { t := t, c := c, k := k
      σ := Equiv.refl _
      τ := Equiv.refl _
      eq := by
        change stdDiagram t c k l =
          BrauerDiagram.comp (BrauerDiagram.id _)
            (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.id _))
        rw [BrauerDiagram.comp_id, BrauerDiagram.id_comp] }
  rw [elimMap_eq_interpFactor P F]
  simp only [interpFactor, F, permElimMap_refl, P.id_comp, P.comp_id]
  rfl

theorem elimMap_comp_ofEquiv (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (d : BrauerDiagram m k) (e : Fin k ≃ Fin l) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)) =
      P.comp (elimMap P d) (PermPROP.elimMap P e) := by
  obtain ⟨F⟩ := exists_factor d
  have hloops : (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)).loops = d.loops := by
    rw [BrauerDiagram.comp_ofEquiv]
  let F' : BrauerFactor (BrauerDiagram.comp d (BrauerDiagram.ofEquiv e)) :=
    { t := F.t, c := F.c, k := F.k
      σ := F.σ
      τ := F.τ.trans e
      eq := by
        rw [hloops, ← BrauerDiagram.ofEquiv_trans,
          ← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops),
          ← BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv F.σ), ← F.eq] }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops, permElimMap_trans, P.assoc]

theorem elimMap_ofEquiv_comp (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (e : Fin m ≃ Fin k) (d : BrauerDiagram k l) :
    elimMap P (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d) =
      P.comp (PermPROP.elimMap P e) (elimMap P d) := by
  obtain ⟨F⟩ := exists_factor d
  have hloops : (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d).loops = d.loops := by
    rw [BrauerDiagram.ofEquiv_comp]
  let F' : BrauerFactor (BrauerDiagram.comp (BrauerDiagram.ofEquiv e) d) :=
    { t := F.t, c := F.c, k := F.k
      σ := e.trans F.σ
      τ := F.τ
      eq := by
        rw [hloops, ← BrauerDiagram.ofEquiv_trans, BrauerDiagram.comp_assoc, ← F.eq] }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops, permElimMap_trans, P.assoc]

/-! #### Universal Algebraic Reductions in Any `SelfDualPROP P` -/

theorem homCast_comp_left {P : PROP.{u}} {m₁ m₂ n k : ℕ} (hm : m₁ = m₂)
    (f : P.Hom m₁ n) (g : P.Hom n k) :
    P.comp (homCast hm rfl f) g = homCast hm rfl (P.comp f g) := by
  subst hm; rfl

theorem homCast_comp_right {P : PROP.{u}} {m n k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (f : P.Hom m n) (g : P.Hom n k₁) :
    P.comp f (homCast rfl hk g) = homCast rfl hk (P.comp f g) := by
  subst hk; rfl

theorem homCast_id_comp {P : PROP.{u}} {a b c : ℕ} (h : a = b) (g : P.Hom b c) :
    P.comp (homCast rfl h (P.id a)) g = homCast h.symm rfl g := by
  subst h; exact P.id_comp g

theorem comp_homCast_id {P : PROP.{u}} {a b c : ℕ} (h : b = c) (f : P.Hom a b) :
    P.comp f (homCast rfl h (P.id b)) = homCast rfl h f := by
  subst h; exact P.comp_id f

theorem comp_homCast_id_both {P : PROP.{u}} {a b c d : ℕ} (h1 : c = b) (h2 : c = d)
    (f : P.Hom a b) :
    P.comp f (homCast h1 h2 (P.id c)) = homCast rfl (h1.symm.trans h2) f := by
  subst h1; subst h2; exact P.comp_id f

theorem homCast_id_comp_both {P : PROP.{u}} {a b c d : ℕ} (h1 : b = a) (h2 : b = c)
    (g : P.Hom c d) :
    P.comp (homCast h1 h2 (P.id b)) g = homCast (h2.symm.trans h1) rfl g := by
  subst h1; subst h2; exact P.id_comp g

theorem homCast_tensor_id_left {P : PROP.{u}} {a b m₂ n₂ : ℕ} (h : a = b) (f : P.Hom m₂ n₂) :
    P.tensor (P.id a) f = homCast (congrArg (· + m₂) h.symm) (congrArg (· + n₂) h.symm)
      (P.tensor (P.id b) f) := by
  subst h; rfl

theorem elimMap_castOrderIso (P : PROP.{u}) {a b : ℕ} (h : a = b) :
    PermPROP.elimMap P (Fin.castOrderIso h).toEquiv = homCast rfl h (P.id a) := by
  subst h
  have : (Fin.castOrderIso (rfl : a = a)).toEquiv = Equiv.refl (Fin a) := by ext x; rfl
  rw [this, permElimMap_refl, homCast_rfl]

theorem braid_zero_one (P : PROP.{u}) : P.braid 0 1 = P.id 1 := by
  rw [← permElimMap_braid, ← permElimMap_refl]
  congr 1
  apply Equiv.ext; rintro ⟨i, hi⟩
  match i, hi with
  | 0, _ => decide +revert

theorem braid_two_one_cap (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.braid 2 1) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) =
      P.tensor (SelfDualPROP.cap (P := P)) (P.id 1) := by
  have h := P.braid_natural (SelfDualPROP.cap (P := P)) (P.id 1)
  rw [braid_zero_one, P.comp_id] at h
  exact h.symm

theorem cup_cup_cap_mid (P : PROP.{u}) [SelfDualPROP P] :
    P.comp (P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)))
      (P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
        (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P)))) =
      SelfDualPROP.cup (P := P) := by
  have hL :
      P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)) =
        P.comp (SelfDualPROP.cup (P := P))
          (P.tensor (m₁ := 1) (P.id 1)
            (P.tensor (m₁ := 1) (P.id 1) (SelfDualPROP.cup (P := P)))) := by
    have h1 : P.tensor (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)) =
        P.comp (P.tensor (SelfDualPROP.cup (P := P)) (P.id 0))
          (P.tensor (P.id 2) (SelfDualPROP.cup (P := P))) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    have h2 : P.tensor (SelfDualPROP.cup (P := P)) (P.id 0) = SelfDualPROP.cup (P := P) := by
      simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cup (P := P))
    have h3 : P.tensor (P.id 2) (SelfDualPROP.cup (P := P)) =
        P.tensor (P.id 1) (P.tensor (P.id 1) (SelfDualPROP.cup (P := P))) := by
      have ha := P.tensor_assoc (P.id 1) (P.id 1) (SelfDualPROP.cup (P := P))
      rw [P.tensor_id 1 1] at ha
      simpa [homCast_rfl] using ha
    rw [h1, h2, h3]
  have hR :
      P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
        (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P))) =
      P.tensor (P.id 1) (P.tensor (SelfDualPROP.cap (P := P)) (P.id 1)) := by
    have h3 : P.tensor (P.id 2) (SelfDualPROP.cap (P := P)) =
        P.tensor (P.id 1) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) := by
      have ha := P.tensor_assoc (P.id 1) (P.id 1) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id 1 1] at ha
      simpa [homCast_rfl] using ha
    rw [h3, P.tensor_comp, P.id_comp, braid_two_one_cap]
  rw [hL, hR, P.assoc, P.tensor_comp, P.id_comp, SelfDualPROP.cup_cap, P.tensor_id 1 1, P.comp_id]

theorem stdHom_comp_symm (P : PROP.{u}) [SelfDualPROP P] {t c k l : ℕ}
    (α_t : Equiv.Perm (Fin t)) (β_k : Equiv.Perm (Fin (k + k)))
    (hβ : ∀ b, β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b)) :
    P.comp (stdHom P t c k l) (PermPROP.elimMap P (finEquivTensor α_t β_k)) =
      P.comp (PermPROP.elimMap P (finEquivTensor α_t (Equiv.refl (Fin (c + c)))))
        (stdHom P t c k l) := by
  have hcups : P.comp (SelfDualPROP.cups P k) (PermPROP.elimMap P β_k) =
      SelfDualPROP.cups P k :=
    SelfDualPROP.cups_comp_permHom_of_comm P β_k hβ
  have hL1 :
      P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.cups P k) =
        P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
          (P.tensor (P.id t) (SelfDualPROP.cups P k)) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hL2 :
      P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
        (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) =
      P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id 0))
        (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) := by
    rw [P.tensor_comp, P.id_comp, P.comp_id, P.tensor_comp, P.comp_id, P.id_comp]
  have hL3 :
      P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
        (P.tensor (PermPROP.elimMap P α_t) (P.id 0)) =
      P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id (c + c)))
        (P.tensor (P.id t) (SelfDualPROP.caps P c)) := by
    rw [P.tensor_comp, P.id_comp, P.comp_id, P.tensor_comp, P.comp_id, P.id_comp]
  simp only [permElimMap_tensor, permElimMap_refl, stdHom]
  calc
    P.comp
        (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))))
        (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P β_k))
        = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
                (P.tensor (PermPROP.elimMap P α_t) (PermPROP.elimMap P β_k)))) := by
          simp only [P.assoc]
    _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (PermPROP.elimMap P α_t) (SelfDualPROP.cups P k))) := by
          rw [P.tensor_comp, P.id_comp, hcups]
    _ = P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
          (P.comp
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
          rw [hL1]; simp only [P.assoc]
    _ = P.comp
          (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.tensor (PermPROP.elimMap P α_t) (P.id 0)))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t) (SelfDualPROP.cups P k))) := by
          rw [hL2]; simp only [P.assoc]
    _ = P.comp (P.tensor (PermPROP.elimMap P α_t) (P.id (c + c)))
          (P.comp (P.tensor (P.id t) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id t) (SelfDualPROP.loopPow P l))
              (P.tensor (P.id t) (SelfDualPROP.cups P k)))) := by
          rw [hL3]; simp only [P.assoc]

theorem stdHom_comp_loop (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.comp (stdHom P t c k l)
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.loop P)) =
      stdHom P t c k (l + 1) := by
  unfold stdHom
  rw [P.assoc, P.assoc, ← scalar_comm_right P (SelfDualPROP.loop P)
    (P.tensor (P.id t) (SelfDualPROP.cups P k)),
    ← P.assoc (P.tensor (P.id t) (SelfDualPROP.loopPow P l)), P.tensor_comp, P.id_comp]
  rfl

theorem stdHom_comp_cup (P : PROP.{u}) [SelfDualPROP P] (t c k l : ℕ) :
    P.comp (stdHom P t c k l)
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
      P.comp (stdHom P t c (k + 1) l)
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k + 1) + (k + 1)) = (t + (k + k)) + 2)).toEquiv) := by
  have hcups_step :
      P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
      homCast rfl (by omega : t + ((k + 1) + (k + 1)) = (t + (k + k)) + 2)
        (P.tensor (P.id t) (SelfDualPROP.cups P (k + 1))) := by
    have ha := P.tensor_assoc (P.id t) (SelfDualPROP.cups P k) (SelfDualPROP.cup (P := P))
    have hL : P.comp (P.tensor (P.id t) (SelfDualPROP.cups P k))
        (P.tensor (m₁ := t + (k + k)) (P.id (t + (k + k))) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (SelfDualPROP.cup (P := P)) := by
      have h0 : P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (P.id 0) =
          P.tensor (P.id t) (SelfDualPROP.cups P k) := by
        simpa [homCast_rfl] using P.tensor_zero_right (P.tensor (P.id t) (SelfDualPROP.cups P k))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hL]
    have hsucc : SelfDualPROP.cups P (k + 1) =
        homCast (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
          (P.tensor (SelfDualPROP.cups P k) (SelfDualPROP.cup (P := P))) := rfl
    rw [hsucc, PermPROP.homCast_tensor_right, homCast_trans]
    rw [← ha, homCast_trans, homCast_rfl]
  unfold stdHom
  rw [P.assoc, P.assoc, hcups_step, elimMap_castOrderIso, comp_homCast_id,
    homCast_comp_right, homCast_comp_right]

theorem stdHom_cap_case1 (P : PROP.{u}) [SelfDualPROP P] (t c k' l : ℕ) :
    P.comp (stdHom P t c (k' + 1) l)
      (P.comp
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv)
        (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      stdHom P t c k' (l + 1) := by
  have h1 := stdHom_comp_cup P t c k' l
  have hstep :
      P.comp (stdHom P t c (k' + 1) l)
        (PermPROP.elimMap P
          (Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv) =
      P.comp (stdHom P t c k' l)
        (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))) :=
    h1.symm
  rw [← P.assoc, hstep, P.assoc, P.tensor_comp, P.id_comp]
  exact stdHom_comp_loop P t c k' l

theorem stdHom_cap_case2 (P : PROP.{u}) [SelfDualPROP P] (t c k' l : ℕ) :
    let eA : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + (k' + k')) + 4) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin ((t + (k' + k')) + 4) ≃ Fin ((t + (k' + k')) + (1 + (2 + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eC : Fin ((t + (k' + k')) + (1 + (1 + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₂ : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
      ((eA.trans eB).trans
        (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
          (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC
    P.comp (stdHom P t c (k' + 2) l)
      (P.comp (PermPROP.elimMap P π₂)
        (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P)))) =
      stdHom P t c (k' + 1) l := by
  intro eA eB eC π₂
  let e1 : Fin (t + ((k' + 1) + (k' + 1))) ≃ Fin ((t + (k' + k')) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let e2 : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  have hcup1 := stdHom_comp_cup P t c k' l
  have hcup2 := stdHom_comp_cup P t c (k' + 1) l
  have h2cups :
      P.comp (stdHom P t c (k' + 2) l) (PermPROP.elimMap P eA) =
        P.comp (stdHom P t c k' l)
          (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k')))
            (P.tensor (m₁ := 0) (SelfDualPROP.cup (P := P)) (SelfDualPROP.cup (P := P)))) := by
    have heA : eA = e2.trans (finEquivTensor e1 (Equiv.refl (Fin 2))) := by
      apply Equiv.ext; intro x
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (e2 x)
      rw [Equiv.trans_apply, ← hz]
      cases z with
      | inl a =>
        rw [BrauerDiagram.finEquivTensor_inl]
        apply Fin.ext
        have h1 : x.val = a.val := by
          have := congrArg Fin.val hz
          simpa [e2, finSumFinEquiv_apply_left] using this.symm
        simp [eA, e1, h1]
      | inr b =>
        rw [BrauerDiagram.finEquivTensor_inr]
        apply Fin.ext
        have h1 : x.val = (t + ((k' + 1) + (k' + 1))) + b.val := by
          have := congrArg Fin.val hz
          simpa [e2, finSumFinEquiv_apply_right] using this.symm
        simp [eA, h1]; omega
    rw [heA, permElimMap_trans, ← P.assoc, ← hcup2, P.assoc]
    have hslide :
        P.comp (P.tensor (m₁ := t + ((k' + 1) + (k' + 1)))
            (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cup (P := P)))
          (PermPROP.elimMap P (finEquivTensor e1 (Equiv.refl (Fin 2)))) =
        P.comp (PermPROP.elimMap P e1)
          (P.tensor (m₁ := (t + (k' + k')) + 2)
            (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cup (P := P))) := by
      rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp, P.comp_id]
      have h0 : P.tensor (PermPROP.elimMap P e1) (P.id 0) = PermPROP.elimMap P e1 := by
        simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P e1)
      conv_rhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hslide, ← P.assoc, ← hcup1, P.assoc]
    congr 1
    have ha := P.tensor_assoc (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))
      (SelfDualPROP.cup (P := P))
    have hL :
        P.comp (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
          (P.tensor (m₁ := (t + (k' + k')) + 2)
            (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
          (SelfDualPROP.cup (P := P)) := by
      have h0 : P.tensor (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P))) (P.id 0) =
          P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)) := by
        simpa [homCast_rfl] using
          P.tensor_zero_right (P.tensor (P.id (t + (k' + k'))) (SelfDualPROP.cup (P := P)))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hL]
    simpa [homCast_rfl] using ha
  have hmid_cap :
      P.comp
        (PermPROP.elimMap P
          ((eB.trans (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
            (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC))
        (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P))) =
      P.comp
        (P.tensor (m₁ := t + (k' + k')) (P.id (t + (k' + k')))
          (P.comp (P.tensor (m₁ := 1) (P.id 1) (P.braid 2 1))
            (P.tensor (m₁ := 2) (P.id 2) (SelfDualPROP.cap (P := P)))))
        (PermPROP.elimMap P e1.symm) := by
    have heC : eC = finEquivTensor e1.symm (Equiv.refl (Fin 2)) := by
      apply Equiv.ext; intro x
      apply Fin.ext
      rw [finEquivTensor_apply_val]
      simp only [eC, e1, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        Equiv.refl_apply]
      have hsymm : ∀ (a : Fin ((t + (k' + k')) + 2)),
          ((Fin.castOrderIso
            (by omega : t + ((k' + 1) + (k' + 1)) = (t + (k' + k')) + 2)).toEquiv.symm a).val =
          a.val := fun a => rfl
      split_ifs with h
      · rw [hsymm]
      · omega
    have hcap_slide :
        P.comp (PermPROP.elimMap P (finEquivTensor e1.symm (Equiv.refl (Fin 2))))
          (P.tensor (P.id (t + ((k' + 1) + (k' + 1)))) (SelfDualPROP.cap (P := P))) =
        P.comp (P.tensor (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cap (P := P)))
          (PermPROP.elimMap P e1.symm) := by
      rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.comp_id, P.id_comp]
      have h0 : P.tensor (PermPROP.elimMap P e1.symm) (P.id 0) = PermPROP.elimMap P e1.symm := by
        simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P e1.symm)
      conv_rhs => rw [← h0]
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have heB : eB = Equiv.refl _ := by ext x; rfl
    rw [heC, permElimMap_trans, P.assoc, hcap_slide, ← P.assoc, permElimMap_trans, heB,
      permElimMap_refl, P.id_comp, permElimMap_tensor, permElimMap_refl, permElimMap_tensor,
      permElimMap_refl, permElimMap_braid]
    congr 1
    have ha := P.tensor_assoc (P.id (t + (k' + k'))) (P.id 2) (SelfDualPROP.cap (P := P))
    rw [P.tensor_id] at ha
    have hcap_assoc : P.tensor (P.id ((t + (k' + k')) + 2)) (SelfDualPROP.cap (P := P)) =
        P.tensor (P.id (t + (k' + k'))) (P.tensor (P.id 2) (SelfDualPROP.cap (P := P))) := by
      simpa [homCast_rfl] using ha
    rw [hcap_assoc, P.tensor_comp, P.id_comp]
  have hπ2 : π₂ = eA.trans ((eB.trans
      (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
        (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC) := by
    ext x; rfl
  rw [hπ2, permElimMap_trans, P.assoc, hmid_cap, ← P.assoc, ← P.assoc, h2cups,
    P.assoc (stdHom P t c k' l), P.tensor_comp, P.id_comp, cup_cup_cap_mid, hcup1,
    P.assoc, ← permElimMap_trans, Equiv.self_trans_symm, permElimMap_refl, P.comp_id]

theorem stdHom_cap_case3 (P : PROP.{u}) [SelfDualPROP P] (t' c k' l : ℕ) :
    let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
      ((eA.trans
        (finEquivTensor (Equiv.refl (Fin t'))
          (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
        (eB.trans
          (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
        eC
    let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
      ((Fin.castOrderIso (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
        (Fin.castOrderIso (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
    P.comp (stdHom P (t' + 1) c (k' + 1) l)
      (P.comp (PermPROP.elimMap P π₃)
        (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      P.comp (stdHom P (t' + 1) c k' l) (PermPROP.elimMap P τ₃) := by
  intro eA eB eC π₃ τ₃
  let e1 : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let eSwap : Fin (((t' + 1) + (k' + k')) + 2) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
    finEquivTensor τ₃ (Equiv.refl (Fin 2))
  let eMid : Fin (((t' + 1) + (k' + k')) + 2) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
    (Fin.castOrderIso (by omega)).toEquiv
  have hπ3_eq : π₃ = (e1.trans eSwap).trans
      ((eMid.trans
        (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1))).trans eC) := by
    apply Equiv.ext; intro x
    simp only [π₃, eA, eB, eC, e1, eSwap, eMid, τ₃, Equiv.trans_apply, RelIso.coe_fn_toEquiv,
      Fin.castOrderIso_apply]
    congr 1; congr 1
    apply Fin.ext
    have hcast : ∀ (u : Fin ((t' + 1) + ((k' + 1) + (k' + 1)))),
        (finEquivTensor (Equiv.refl (Fin t'))
          (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2)))
          (Fin.cast (by omega) u)).val =
        (finEquivTensor
          (((Fin.castOrderIso
              (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
            (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
            (Fin.castOrderIso
              (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv)
          (Equiv.refl (Fin 2))
          (Fin.cast (by omega) u)).val := by
      intro u
      obtain ⟨z, hz⟩ := finSumFinEquiv.surjective
        (Fin.cast (by omega) u : Fin (((t' + 1) + (k' + k')) + 2))
      rw [← hz]
      cases z with
      | inl a =>
        rw [BrauerDiagram.finEquivTensor_inl]
        obtain ⟨z2, hz2⟩ := finSumFinEquiv.surjective
          ((Fin.castOrderIso
            (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv a)
        rw [Equiv.trans_apply, Equiv.trans_apply, ← hz2]
        cases z2 with
        | inl i =>
          rw [BrauerDiagram.finEquivTensor_inl]
          have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
              finSumFinEquiv (Sum.inl i) := by
            apply Fin.ext
            have h1 := congrArg Fin.val hz
            have h2 := congrArg Fin.val hz2
            simp [finSumFinEquiv_apply_left] at h1 h2
            simp [h1, h2]
          rw [hu, BrauerDiagram.finEquivTensor_inl]
          simp
        | inr w =>
          rw [BrauerDiagram.finEquivTensor_inr]
          have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl w))) := by
            apply Fin.ext
            have h1 := congrArg Fin.val hz
            have h2 := congrArg Fin.val hz2
            simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at h1 h2
            simp [h1, h2]
          rw [hu, BrauerDiagram.finEquivTensor_inr, BrauerDiagram.finEquivTensor_inl]
          simp
      | inr b =>
        rw [BrauerDiagram.finEquivTensor_inr]
        have hu : (Fin.cast (by omega) u : Fin (t' + ((1 + (k' + k')) + 2))) =
            finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr b))) := by
          apply Fin.ext
          have h1 := congrArg Fin.val hz
          simp [finSumFinEquiv_apply_right] at h1
          simp; omega
        rw [hu, BrauerDiagram.finEquivTensor_inr, BrauerDiagram.finEquivTensor_inr]
        simp; omega
    simpa [Fin.val_cast] using hcast x
  have hcup := stdHom_comp_cup P (t' + 1) c k' l
  have hslide :
      P.comp (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)))
        (PermPROP.elimMap P eSwap) =
      P.comp (PermPROP.elimMap P τ₃)
        (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P))) := by
    rw [permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp, P.comp_id]
    have h0 : P.tensor (PermPROP.elimMap P τ₃) (P.id 0) = PermPROP.elimMap P τ₃ := by
      simpa [homCast_rfl] using P.tensor_zero_right (PermPROP.elimMap P τ₃)
    conv_rhs => rw [← h0]
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  have hsnake :
      P.comp (P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)))
        (P.comp
          (PermPROP.elimMap P
            ((eMid.trans
              (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1))).trans eC))
          (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)))) =
      P.id ((t' + 1) + (k' + k')) := by
    have hcast_n : (t' + 1) + (k' + k') = (t' + (k' + k')) + 1 := by omega
    have hcup_assoc :
        homCast hcast_n (by omega : ((t' + 1) + (k' + k')) + 2 = (t' + (k' + k')) + (1 + 2))
          (P.tensor (m₁ := (t' + 1) + (k' + k'))
            (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P))) =
        P.tensor (P.id (t' + (k' + k'))) (P.tensor (P.id 1) (SelfDualPROP.cup (P := P))) := by
      have ha := P.tensor_assoc (P.id (t' + (k' + k'))) (P.id 1) (SelfDualPROP.cup (P := P))
      rw [P.tensor_id] at ha
      have h1 := homCast_tensor_id_left hcast_n (SelfDualPROP.cup (P := P))
      rw [h1, homCast_trans, ha]
    have hcap_assoc :
        homCast (by omega : ((t' + 1) + (k' + k')) + 2 = (t' + (k' + k')) + (1 + 2)) hcast_n
          (P.tensor (m₁ := (t' + 1) + (k' + k')) (n₁ := (t' + 1) + (k' + k'))
            (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P))) =
        P.tensor (P.id (t' + (k' + k'))) (P.tensor (P.id 1) (SelfDualPROP.cap (P := P))) := by
      have ha := P.tensor_assoc (P.id (t' + (k' + k'))) (P.id 1) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id] at ha
      have h1 := homCast_tensor_id_left hcast_n (SelfDualPROP.cap (P := P))
      rw [h1, homCast_trans, ha]
    have hcap' :
        P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P)) =
          homCast (by omega : (t' + (k' + k')) + (1 + 2) = ((t' + 1) + (k' + k')) + 2)
            hcast_n.symm
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cap (P := P)))) := by
      rw [← hcap_assoc, homCast_trans, homCast_rfl]
    have hcup' :
        P.tensor (m₁ := (t' + 1) + (k' + k'))
          (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cup (P := P)) =
          homCast hcast_n.symm
            (by omega : (t' + (k' + k')) + (1 + 2) = ((t' + 1) + (k' + k')) + 2)
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cup (P := P)))) := by
      rw [← hcup_assoc, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (PermPROP.elimMap P eC)
            (P.tensor (P.id ((t' + 1) + (k' + k'))) (SelfDualPROP.cap (P := P))) =
          homCast rfl hcast_n.symm
            (P.tensor (P.id (t' + (k' + k')))
              (P.tensor (P.id 1) (SelfDualPROP.cap (P := P)))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcap', homCast_trans]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, homCast_comp_right, P.tensor_comp, P.id_comp,
      braid_two_one_cap, elimMap_castOrderIso, homCast_id_comp, homCast_trans, hcup',
      PermPROP.homCast_comp, P.tensor_comp, P.id_comp, SelfDualPROP.cup_cap, P.tensor_id]
    have hid_cast : ∀ {a b : ℕ} (h : a = b), homCast h h (P.id a) = P.id b := by
      rintro a _ rfl; rfl
    exact hid_cast hcast_n.symm
  rw [hπ3_eq, permElimMap_trans, permElimMap_trans, ← P.assoc, ← P.assoc,
    ← P.assoc (stdHom P (t' + 1) c (k' + 1) l), ← hcup, P.assoc (stdHom P (t' + 1) c k' l),
    hslide, ← P.assoc (stdHom P (t' + 1) c k' l), P.assoc (P.comp (stdHom P (t' + 1) c k' l) _),
    P.assoc (P.comp (stdHom P (t' + 1) c k' l) _),
    P.assoc (P.tensor (m₁ := (t' + 1) + (k' + k')) _ _), hsnake, P.comp_id]

theorem stdHom_cap_case4 (P : PROP.{u}) [SelfDualPROP P] (t' c k l : ℕ) :
    let eA : Fin ((t' + 2) + (k + k)) ≃ Fin (t' + (2 + (k + k))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eB : Fin (t' + ((k + k) + 2)) ≃ Fin ((t' + (k + k)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let π₄ : Fin ((t' + 2) + (k + k)) ≃ Fin ((t' + (k + k)) + 2) :=
      (eA.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (k + k)))).trans eB
    let eL1 : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + (2 + (c + c))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let eL2 : Fin (t' + ((c + c) + 2)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    let σ₄ : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
      (eL1.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (c + c)))).trans eL2
    P.comp (stdHom P (t' + 2) c k l)
      (P.comp (PermPROP.elimMap P π₄)
        (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))) =
      P.comp (PermPROP.elimMap P σ₄) (stdHom P t' (c + 1) k l) := by
  intro eA eB π₄ eL1 eL2 σ₄
  have hstep1 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))
        (P.comp (PermPROP.elimMap P π₄)
          (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))) =
      P.comp (P.tensor (P.id t') (SelfDualPROP.cap (P := P)))
        (P.tensor (P.id t') (SelfDualPROP.cups P k)) := by
    have hcups_assoc :
        P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k) =
          homCast rfl (by omega : t' + (2 + (k + k)) = (t' + 2) + (k + k))
            (P.tensor (P.id t') (P.tensor (P.id 2) (SelfDualPROP.cups P k))) := by
      have ha := P.tensor_assoc (P.id t') (P.id 2) (SelfDualPROP.cups P k)
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hcap_assoc :
        P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)) =
          homCast (by omega : t' + ((k + k) + 2) = (t' + (k + k)) + 2) rfl
            (P.tensor (P.id t') (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P)))) := by
      have ha := P.tensor_assoc (P.id t') (P.id (k + k)) (SelfDualPROP.cap (P := P))
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hbn :
        P.comp (P.tensor (P.id 2) (SelfDualPROP.cups P k))
          (P.comp (P.braid 2 (k + k)) (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P)))) =
        P.comp (SelfDualPROP.cap (P := P)) (SelfDualPROP.cups P k) := by
      have h1 := P.braid_natural (P.id 2) (SelfDualPROP.cups P k)
      have hb20 : P.braid 2 0 = homCast rfl (Nat.zero_add 2).symm (P.id 2) := by
        rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
        congr 1; apply Equiv.ext; rintro ⟨i, hi⟩
        match i, hi with | 0, _ => decide +revert | 1, _ => decide +revert
      rw [hb20, homCast_id_comp] at h1
      rw [← P.assoc, h1, homCast_comp_left, P.tensor_comp, P.comp_id, P.id_comp]
      have h2 : P.tensor (SelfDualPROP.cups P k) (SelfDualPROP.cap (P := P)) =
          P.comp (P.tensor (P.id 0) (SelfDualPROP.cap (P := P)))
            (P.tensor (SelfDualPROP.cups P k) (P.id 0)) := by
        rw [P.tensor_comp, P.id_comp, P.comp_id]
      have h3 : P.tensor (SelfDualPROP.cups P k) (P.id 0) = SelfDualPROP.cups P k := by
        simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cups P k)
      have h4 := P.tensor_zero_left (SelfDualPROP.cap (P := P))
      rw [h2, h3, ← homCast_comp_left, h4]
    have hinner :
        P.comp (PermPROP.elimMap P eB)
            (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P))) =
          P.tensor (P.id t') (P.tensor (P.id (k + k)) (SelfDualPROP.cap (P := P))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcap_assoc, homCast_trans, homCast_rfl]
    rw [hcups_assoc, permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, elimMap_castOrderIso, homCast_id_comp,
      PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp, hbn,
      homCast_rfl, P.tensor_comp, P.id_comp]
  have hstep2 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
        (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))) =
      P.comp (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P)))
        (P.tensor (P.id t') (SelfDualPROP.loopPow P l)) :=
    scalar_comm_right P (SelfDualPROP.loopPow P l)
      (P.tensor (P.id t') (SelfDualPROP.cap (P := P)))
  have hstep3 :
      P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
        (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))) =
      P.comp (PermPROP.elimMap P σ₄) (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1))) := by
    have hcaps_succ : SelfDualPROP.caps P (c + 1) =
        homCast (by omega : (c + c) + 2 = (c + 1) + (c + 1)) (Nat.add_zero 0)
          (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P))) := rfl
    have hbn :
        P.comp (P.braid 2 (c + c))
          (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P))) =
        homCast rfl (Nat.zero_add 0).symm
          (P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c)) := by
      have h1 := P.braid_natural (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c)
      have hb00 : P.braid 0 0 = P.id 0 := by
        rw [← permElimMap_braid, ← permElimMap_refl]
        congr 1; apply Equiv.ext; intro x; exact x.elim0
      rw [hb00, P.comp_id] at h1
      exact h1.symm
    have hcaps_assoc :
        P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c) =
          homCast (by omega : t' + (2 + (c + c)) = (t' + 2) + (c + c)) rfl
            (P.tensor (P.id t') (P.tensor (P.id 2) (SelfDualPROP.caps P c))) := by
      have ha := P.tensor_assoc (P.id t') (P.id 2) (SelfDualPROP.caps P c)
      rw [P.tensor_id] at ha
      rw [← ha, homCast_trans, homCast_rfl]
    have hL :
        P.comp (P.tensor (P.id 2) (SelfDualPROP.caps P c)) (SelfDualPROP.cap (P := P)) =
          P.tensor (SelfDualPROP.cap (P := P)) (SelfDualPROP.caps P c) := by
      have h0 : P.tensor (SelfDualPROP.cap (P := P)) (P.id 0) = SelfDualPROP.cap (P := P) := by
        simpa [homCast_rfl] using P.tensor_zero_right (SelfDualPROP.cap (P := P))
      conv_lhs => rw [← h0]
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have hinner :
        P.comp (PermPROP.elimMap P eL2) (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1))) =
          homCast rfl (by omega : t' + (0 + 0) = t' + 0)
            (P.tensor (P.id t')
              (P.tensor (SelfDualPROP.caps P c) (SelfDualPROP.cap (P := P)))) := by
      rw [elimMap_castOrderIso, homCast_id_comp, hcaps_succ, PermPROP.homCast_tensor_right,
        homCast_trans]
    rw [hcaps_assoc, homCast_comp_left, P.tensor_comp, P.id_comp, hL, permElimMap_trans,
      permElimMap_trans, permElimMap_tensor, permElimMap_refl, permElimMap_braid, P.assoc, P.assoc,
      hinner, homCast_comp_right, P.tensor_comp, P.id_comp, hbn, PermPROP.homCast_tensor_right,
      homCast_trans, elimMap_castOrderIso, homCast_id_comp, homCast_trans]
  unfold stdHom
  calc
    P.comp
        (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
          (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
            (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))))
        (P.comp (PermPROP.elimMap P π₄)
          (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P))))
        = P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
            (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
              (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.cups P k))
                (P.comp (PermPROP.elimMap P π₄)
                  (P.tensor (P.id (t' + (k + k))) (SelfDualPROP.cap (P := P)))))) := by
          simp only [P.assoc]
    _ = P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
          (P.comp
            (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.loopPow P l))
              (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))))
            (P.tensor (P.id t') (SelfDualPROP.cups P k))) := by
          rw [hstep1]; simp only [P.assoc]
    _ = P.comp
          (P.comp (P.tensor (P.id (t' + 2)) (SelfDualPROP.caps P c))
            (P.tensor (m₁ := t') (P.id t') (SelfDualPROP.cap (P := P))))
          (P.comp (P.tensor (P.id t') (SelfDualPROP.loopPow P l))
            (P.tensor (P.id t') (SelfDualPROP.cups P k))) := by
          rw [hstep2]; simp only [P.assoc]
    _ = P.comp (PermPROP.elimMap P σ₄)
          (P.comp (P.tensor (P.id t') (SelfDualPROP.caps P (c + 1)))
            (P.comp (P.tensor (P.id t') (SelfDualPROP.loopPow P l))
              (P.tensor (P.id t') (SelfDualPROP.cups P k)))) := by
          rw [hstep3]; simp only [P.assoc]

/-! #### Hyperoctahedral Permutation Placement Helpers -/

theorem blockPerm_comm_pairFlip {k : ℕ} (π : Equiv.Perm (Fin k)) (x : Fin (k + k)) :
    SelfDualPROP.blockPerm π (SelfDualPROP.pairFlip k x) =
      SelfDualPROP.pairFlip k (SelfDualPROP.blockPerm π x) := by
  have hx := x.isLt
  apply Fin.ext
  simp only [SelfDualPROP.blockPerm, SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
  by_cases h1 : x.val % 2 = 0
  · have hq : (x.val + 1) / 2 = x.val / 2 := by omega
    have hr : (x.val + 1) % 2 = 1 := by omega
    have hpar : (2 * (π ⟨x.val / 2, by omega⟩).val + 0) % 2 = 0 := by omega
    have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [h1, ↓reduceIte, hpar, hfin, hr]
  · have hq : (x.val - 1) / 2 = x.val / 2 := by omega
    have hr : (x.val - 1) % 2 = 0 := by omega
    have hpar : (2 * (π ⟨x.val / 2, by omega⟩).val + x.val % 2) % 2 ≠ 0 := by omega
    have hfin : (⟨(x.val - 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [h1, ↓reduceIte, hpar, hfin, hr]
    omega

theorem flipPairsPerm_comm_pairFlip {k : ℕ} (s : Fin k → Bool) (x : Fin (k + k)) :
    SelfDualPROP.flipPairsPerm s (SelfDualPROP.pairFlip k x) =
      SelfDualPROP.pairFlip k (SelfDualPROP.flipPairsPerm s x) := by
  have hx := x.isLt
  apply Fin.ext
  rw [SelfDualPROP.flipPairsPerm_apply_val]
  have h1 := SelfDualPROP.flipPairsPerm_apply_val s x
  by_cases hp : x.val % 2 = 0
  · have hpf : (SelfDualPROP.pairFlip k x).val = x.val + 1 := by
      simp [SelfDualPROP.pairFlip, hp]
    have hq : (x.val + 1) / 2 = x.val / 2 := by omega
    have hfin : (⟨(x.val + 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [hpf, hfin]
    cases hs : s ⟨x.val / 2, by omega⟩ <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    · simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1, hp, ↓reduceIte]
    · have h1' : (SelfDualPROP.flipPairsPerm s x).val = x.val + 1 := by
        simpa [SelfDualPROP.pairFlip, hp] using h1
      have hodd : (x.val + 1) % 2 ≠ 0 := by omega
      simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1', hp, hodd, ↓reduceIte]
  · have hpf : (SelfDualPROP.pairFlip k x).val = x.val - 1 := by
      simp [SelfDualPROP.pairFlip, hp]
    have hq : (x.val - 1) / 2 = x.val / 2 := by omega
    have hfin : (⟨(x.val - 1) / 2, by omega⟩ : Fin k) = ⟨x.val / 2, by omega⟩ := Fin.ext hq
    simp only [hpf, hfin]
    cases hs : s ⟨x.val / 2, by omega⟩ <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at h1 ⊢
    · simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1, hp, ↓reduceIte]
    · have h1' : (SelfDualPROP.flipPairsPerm s x).val = x.val - 1 := by
        simpa [SelfDualPROP.pairFlip, hp] using h1
      have heven : (x.val - 1) % 2 = 0 := by omega
      simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk, h1', hp, heven, ↓reduceIte]

theorem exists_pairFlip_comm_last1 {k' : ℕ} (u : Fin ((k' + 1) + (k' + 1))) :
    ∃ ρ : Equiv.Perm (Fin ((k' + 1) + (k' + 1))),
      (∀ x, ρ (SelfDualPROP.pairFlip (k' + 1) x) = SelfDualPROP.pairFlip (k' + 1) (ρ x)) ∧
      ρ u = ⟨k' + k', by omega⟩ := by
  have hu := u.isLt
  let b : Fin (k' + 1) := ⟨u.val / 2, by omega⟩
  let π : Equiv.Perm (Fin (k' + 1)) := Equiv.swap b ⟨k', by omega⟩
  let s : Fin (k' + 1) → Bool := fun j => if j.val = k' then decide (u.val % 2 = 1) else false
  let ρ : Equiv.Perm (Fin ((k' + 1) + (k' + 1))) :=
    (SelfDualPROP.blockPerm π).trans (SelfDualPROP.flipPairsPerm s)
  refine ⟨ρ, fun x => ?_, ?_⟩
  · simp only [ρ, Equiv.trans_apply, blockPerm_comm_pairFlip, flipPairsPerm_comm_pairFlip]
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u).val = 2 * k' + u.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      have hπ : π ⟨u.val / 2, by omega⟩ = ⟨k', by omega⟩ := Equiv.swap_apply_left b ⟨k', by omega⟩
      rw [hπ]
    have hq : (SelfDualPROP.blockPerm π u).val / 2 = k' := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u).val / 2, by omega⟩ = decide (u.val % 2 = 1) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u.val % 2 = 1
    · have hodd : (SelfDualPROP.blockPerm π u).val % 2 ≠ 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hodd]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

theorem exists_pairFlip_comm_last2 {k' : ℕ} (u₁ u₂ : Fin ((k' + 2) + (k' + 2)))
    (hne_blk : u₁.val / 2 ≠ u₂.val / 2) :
    ∃ ρ : Equiv.Perm (Fin ((k' + 2) + (k' + 2))),
      (∀ x, ρ (SelfDualPROP.pairFlip (k' + 2) x) = SelfDualPROP.pairFlip (k' + 2) (ρ x)) ∧
      ρ u₁ = ⟨k' + k' + 1, by omega⟩ ∧ ρ u₂ = ⟨k' + k' + 2, by omega⟩ := by
  have hu₁ := u₁.isLt
  have hu₂ := u₂.isLt
  let b₁ : Fin (k' + 2) := ⟨u₁.val / 2, by omega⟩
  let b₂ : Fin (k' + 2) := ⟨u₂.val / 2, by omega⟩
  have hbne : b₁ ≠ b₂ := fun h => hne_blk (congrArg Fin.val h)
  let π₁ : Equiv.Perm (Fin (k' + 2)) := Equiv.swap b₁ ⟨k', by omega⟩
  let b₂' : Fin (k' + 2) := π₁ b₂
  have hb2'_ne : b₂' ≠ ⟨k', by omega⟩ := by
    intro h
    have := π₁.injective (h.trans (Equiv.swap_apply_left b₁ ⟨k', by omega⟩).symm)
    exact hbne this.symm
  let π₂ : Equiv.Perm (Fin (k' + 2)) := Equiv.swap b₂' ⟨k' + 1, by omega⟩
  let π : Equiv.Perm (Fin (k' + 2)) := π₁.trans π₂
  have hπ1 : π b₁ = ⟨k', by omega⟩ := by
    simp only [π, Equiv.trans_apply, π₁, Equiv.swap_apply_left, π₂]
    exact Equiv.swap_apply_of_ne_of_ne hb2'_ne.symm
      (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)
  have hπ2 : π b₂ = ⟨k' + 1, by omega⟩ := by
    simp only [π, Equiv.trans_apply, π₂]
    exact Equiv.swap_apply_left b₂' ⟨k' + 1, by omega⟩
  let s : Fin (k' + 2) → Bool := fun j =>
    if j.val = k' then decide (u₁.val % 2 = 0)
    else if j.val = k' + 1 then decide (u₂.val % 2 = 1)
    else false
  let ρ : Equiv.Perm (Fin ((k' + 2) + (k' + 2))) :=
    (SelfDualPROP.blockPerm π).trans (SelfDualPROP.flipPairsPerm s)
  refine ⟨ρ, fun x => ?_, ?_, ?_⟩
  · simp only [ρ, Equiv.trans_apply, blockPerm_comm_pairFlip, flipPairsPerm_comm_pairFlip]
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u₁).val = 2 * k' + u₁.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      change 2 * (π b₁).val + u₁.val % 2 = 2 * k' + u₁.val % 2
      rw [hπ1]
    have hq : (SelfDualPROP.blockPerm π u₁).val / 2 = k' := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u₁).val / 2, by omega⟩ = decide (u₁.val % 2 = 0) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u₁.val % 2 = 0
    · have hev : (SelfDualPROP.blockPerm π u₁).val % 2 = 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hev]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega
  · apply Fin.ext
    simp only [ρ, Equiv.trans_apply]
    rw [SelfDualPROP.flipPairsPerm_apply_val]
    have hbp : (SelfDualPROP.blockPerm π u₂).val = 2 * (k' + 1) + u₂.val % 2 := by
      simp only [SelfDualPROP.blockPerm, Equiv.coe_fn_mk]
      change 2 * (π b₂).val + u₂.val % 2 = 2 * (k' + 1) + u₂.val % 2
      rw [hπ2]
    have hq : (SelfDualPROP.blockPerm π u₂).val / 2 = k' + 1 := by omega
    have hs : s ⟨(SelfDualPROP.blockPerm π u₂).val / 2, by omega⟩ = decide (u₂.val % 2 = 1) := by
      simp [s, hq]
    rw [hs]
    by_cases hp : u₂.val % 2 = 1
    · have hodd : (SelfDualPROP.blockPerm π u₂).val % 2 ≠ 0 := by omega
      simp only [hp, decide_true, ↓reduceIte, SelfDualPROP.pairFlip, Equiv.coe_fn_mk, hodd]
      omega
    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
      omega

theorem equiv_fix_last2 {n : ℕ} (g : Equiv.Perm (Fin (n + 2)))
    (h0 : g (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) = finSumFinEquiv (Sum.inr ⟨0, by omega⟩))
    (h1 : g (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) = finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) :
    ∃ g₀ : Equiv.Perm (Fin n), g = finEquivTensor g₀ (Equiv.refl (Fin 2)) := by
  classical
  have hinl : ∀ i : Fin n, ∃ i' : Fin n,
      g (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl i') := by
    intro i
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (g (finSumFinEquiv (Sum.inl i)))
    cases z with
    | inl i' => exact ⟨i', hz.symm⟩
    | inr b =>
      rcases b with ⟨b, hb⟩
      match b, hb with
      | 0, _ =>
        have := finSumFinEquiv.injective (g.injective (hz.symm.trans h0.symm))
        cases this
      | 1, _ =>
        have := finSumFinEquiv.injective (g.injective (hz.symm.trans h1.symm))
        cases this
  let g₀_fun : Fin n → Fin n := fun i => Classical.choose (hinl i)
  have hg₀_spec : ∀ i : Fin n,
      g (finSumFinEquiv (Sum.inl i)) = finSumFinEquiv (Sum.inl (g₀_fun i)) := fun i =>
    Classical.choose_spec (hinl i)
  have hg₀_inj : Function.Injective g₀_fun := by
    intro i₁ i₂ h
    have h₁ := hg₀_spec i₁
    have h₂ := hg₀_spec i₂
    rw [h] at h₁
    exact Sum.inl.inj (finSumFinEquiv.injective (g.injective (h₁.trans h₂.symm)))
  let g₀ : Equiv.Perm (Fin n) := Equiv.ofBijective g₀_fun (Finite.injective_iff_bijective.1 hg₀_inj)
  refine ⟨g₀, ?_⟩
  apply Equiv.ext; intro x
  obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
  cases z with
  | inl i => rw [hg₀_spec, BrauerDiagram.finEquivTensor_inl]; rfl
  | inr b =>
    rcases b with ⟨b, hb⟩
    rw [BrauerDiagram.finEquivTensor_inr]
    match b, hb with
    | 0, _ => exact h0
    | 1, _ => exact h1

/-! #### Generator Composition Lemmas for `elimMap` -/

theorem slide_cup_perm (Q : PROP.{u}) [SelfDualPROP Q] {a b : ℕ} (e : Fin a ≃ Fin b) :
    Q.comp (PermPROP.elimMap Q e) (Q.tensor (m₁ := b) (Q.id b) (SelfDualPROP.cup (P := Q))) =
      Q.comp (Q.tensor (m₁ := a) (Q.id a) (SelfDualPROP.cup (P := Q)))
        (PermPROP.elimMap Q (finEquivTensor e (Equiv.refl (Fin 2)))) := by
  rw [permElimMap_tensor, permElimMap_refl, Q.tensor_comp, Q.id_comp, Q.comp_id]
  have h0 : Q.tensor (PermPROP.elimMap Q e) (Q.id 0) = PermPROP.elimMap Q e := by
    simpa [homCast_rfl] using Q.tensor_zero_right (PermPROP.elimMap Q e)
  conv_lhs => rw [← h0]
  rw [Q.tensor_comp, Q.comp_id, Q.id_comp]

theorem slide_cap_perm (Q : PROP.{u}) [SelfDualPROP Q] {n : ℕ} (g₀ : Equiv.Perm (Fin n)) :
    Q.comp (PermPROP.elimMap Q (finEquivTensor g₀ (Equiv.refl (Fin 2))))
        (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) =
      Q.comp (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) (PermPROP.elimMap Q g₀) := by
  rw [permElimMap_tensor, permElimMap_refl, Q.tensor_comp, Q.comp_id, Q.id_comp]
  have h0 : Q.tensor (PermPROP.elimMap Q g₀) (Q.id 0) = PermPROP.elimMap Q g₀ := by
    simpa [homCast_rfl] using Q.tensor_zero_right (PermPROP.elimMap Q g₀)
  conv_rhs => rw [← h0]
  rw [Q.tensor_comp, Q.id_comp, Q.comp_id]

theorem cap_swap_last2 (Q : PROP.{u}) [SelfDualPROP Q] (n : ℕ) :
    Q.comp (PermPROP.elimMap Q (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))
        (Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q))) =
      Q.tensor (Q.id n) (SelfDualPROP.cap (P := Q)) := by
  rw [permElimMap_tensor, permElimMap_refl, permElimMap_braid, Q.tensor_comp, Q.id_comp,
    SelfDualPROP.cap_symm]

theorem elimMap_comp_id_tensor_loop (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.comp d
        (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.loop P)) := by
  obtain ⟨F⟩ := exists_factor d
  have hD : BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k (d.loops + 1))
          (BrauerDiagram.ofEquiv F.τ)) := by
    conv_lhs => rw [F.eq]
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc]
    have hslide := scalar_comm_right BrauerPROP.toPROP (SelfDualPROP.loop BrauerPROP.toPROP)
      (BrauerDiagram.ofEquiv F.τ)
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerPROP.toPROP.comp (BrauerDiagram.ofEquiv F.τ)
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loop BrauerPROP.toPROP)))) = _
    rw [← hslide]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerDiagram.id (F.t + (F.k + F.k)))
              (SelfDualPROP.loop BrauerPROP.toPROP))
            (BrauerDiagram.ofEquiv F.τ))) = _
    rw [← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops),
      stdDiagram_eq_stdHom, stdDiagram_eq_stdHom]
    have hstd := stdHom_comp_loop BrauerPROP.toPROP F.t F.c F.k d.loops
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerPROP.toPROP.comp (stdHom BrauerPROP.toPROP F.t F.c F.k d.loops)
            (BrauerPROP.toPROP.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerPROP.toPROP.id (F.t + (F.k + F.k)))
              (SelfDualPROP.loop BrauerPROP.toPROP)))
          (BrauerDiagram.ofEquiv F.τ)) = _
    rw [hstd]
  have hloops : (BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))).loops =
      d.loops + 1 := by
    rw [hD, BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]; rfl
  let F' : BrauerFactor (BrauerDiagram.comp d
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) :=
    { t := F.t, c := F.c, k := F.k, σ := F.σ, τ := F.τ, eq := by rw [hloops]; exact hD }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops]
  rw [P.assoc, P.assoc, ← scalar_comm_right P (SelfDualPROP.loop P) (PermPROP.elimMap P F.τ),
    ← P.assoc (stdHom P F.t F.c F.k d.loops), stdHom_comp_loop]

theorem elimMap_comp_id_tensor_cup (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.cup (P := P))) := by
  obtain ⟨F⟩ := exists_factor d
  let eCup : Fin (F.t + ((F.k + 1) + (F.k + 1))) ≃ Fin ((F.t + (F.k + F.k)) + 2) :=
    (Fin.castOrderIso (by omega)).toEquiv
  let τ' : Fin (F.t + ((F.k + 1) + (F.k + 1))) ≃ Fin (n + 2) :=
    eCup.trans (finEquivTensor F.τ (Equiv.refl (Fin 2)))
  have hD : BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c (F.k + 1) d.loops) (BrauerDiagram.ofEquiv τ')) := by
    conv_lhs => rw [F.eq]
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc]
    have hsl := slide_cup_perm BrauerPROP.toPROP F.τ
    simp only [← ofEquiv_eq_permElimMap] at hsl
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerPROP.toPROP.comp (BrauerDiagram.ofEquiv F.τ)
            (BrauerPROP.toPROP.tensor (m₁ := n) (BrauerPROP.toPROP.id n)
              (SelfDualPROP.cup (P := BrauerPROP.toPROP))))) = _
    rw [hsl]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerDiagram.id (F.t + (F.k + F.k))) BrauerDiagram.cup)
            (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2)))))) = _
    rw [← BrauerDiagram.comp_assoc (stdDiagram F.t F.c F.k d.loops)]
    have hstd := stdHom_comp_cup BrauerPROP.toPROP F.t F.c F.k d.loops
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at hstd
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerPROP.toPROP.comp (stdDiagram F.t F.c F.k d.loops)
            (BrauerPROP.toPROP.tensor (m₁ := F.t + (F.k + F.k))
              (BrauerPROP.toPROP.id (F.t + (F.k + F.k)))
              (SelfDualPROP.cup (P := BrauerPROP.toPROP))))
          (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2))))) = _
    rw [hstd]
    change BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram F.t F.c (F.k + 1) d.loops)
            (BrauerDiagram.ofEquiv eCup))
          (BrauerDiagram.ofEquiv (finEquivTensor F.τ (Equiv.refl (Fin 2))))) = _
    rw [BrauerDiagram.comp_assoc, BrauerDiagram.ofEquiv_trans]
  have hloops :
      (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)).loops =
        d.loops := by
    rw [hD, BrauerDiagram.comp_ofEquiv, BrauerDiagram.ofEquiv_comp]; rfl
  let F' : BrauerFactor
      (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cup)) :=
    { t := F.t, c := F.c, k := F.k + 1, σ := F.σ, τ := τ', eq := by rw [hloops]; exact hD }
  rw [elimMap_eq_interpFactor P F', elimMap_eq_interpFactor P F]
  simp only [interpFactor, F', hloops]
  rw [P.assoc, P.assoc, slide_cup_perm P F.τ, ← P.assoc (stdHom P F.t F.c F.k d.loops),
    stdHom_comp_cup P F.t F.c F.k d.loops, P.assoc, ← permElimMap_trans]

/-- Reduction helper for cap composition: given `π` agreeing with `τ` on the two cap ports,
the remaining `n` outputs factor through `g₀` which slides past `id n ⊗ cap`. -/
theorem elimMap_cap_reduce (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ π : Fin (t + (k + k)) ≃ Fin (n + 2))
    (h0 : π.symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
      τ.symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))
    (h1 : π.symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
      τ.symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)))
    (hbase : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv π))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (P.comp (stdHom P t c k l) (PermPROP.elimMap P π))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hg0 : (π.symm.trans τ) (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
      finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
    simp only [Equiv.trans_apply, h0, Equiv.apply_symm_apply]
  have hg1 : (π.symm.trans τ) (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
      finSumFinEquiv (Sum.inr ⟨1, by omega⟩) := by
    simp only [Equiv.trans_apply, h1, Equiv.apply_symm_apply]
  obtain ⟨g₀, hg⟩ := equiv_fix_last2 (π.symm.trans τ) hg0 hg1
  have hτ : τ = π.trans (finEquivTensor g₀ (Equiv.refl (Fin 2))) := by
    rw [← hg]; ext x; simp
  have hslB : BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivTensor g₀ (Equiv.refl (Fin 2))))
      (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap) =
      BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)
        (BrauerDiagram.ofEquiv g₀) := by
    have h := slide_cap_perm BrauerPROP.toPROP g₀
    simp only [← ofEquiv_eq_permElimMap] at h
    exact h
  rw [hτ, ← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    BrauerDiagram.comp_assoc (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv π)),
    hslB, ← BrauerDiagram.comp_assoc, elimMap_comp_ofEquiv, hbase]
  rw [elimMap_comp_ofEquiv, elimMap_comp_ofEquiv, elimMap_stdDiagram,
    P.assoc (P.comp (stdHom P t c k l) _), ← slide_cap_perm P g₀, ← P.assoc]

/-- Symmetry helper for cap composition: pre-conjugating `τ` by `(α_t ⊗ β_k)` preserves the goal. -/
theorem elimMap_cap_symm_step (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ : Fin (t + (k + k)) ≃ Fin (n + 2))
    (α_t : Equiv.Perm (Fin t)) (β_k : Equiv.Perm (Fin (k + k)))
    (hβ : ∀ b, β_k (SelfDualPROP.pairFlip k b) = SelfDualPROP.pairFlip k (β_k b))
    (hsub : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv ((finEquivTensor α_t β_k).symm.trans τ)))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp
        (elimMap P
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv ((finEquivTensor α_t β_k).symm.trans τ))))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hτ : τ = (finEquivTensor α_t β_k).trans ((finEquivTensor α_t β_k).symm.trans τ) := by
    ext x; simp
  have hsymB : BrauerDiagram.comp (stdDiagram t c k l)
      (BrauerDiagram.ofEquiv (finEquivTensor α_t β_k)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivTensor α_t (Equiv.refl (Fin (c + c)))))
        (stdDiagram t c k l) := by
    have h := stdHom_comp_symm BrauerPROP.toPROP (c := c) (l := l) α_t β_k hβ
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
    exact h
  have hsymP := stdHom_comp_symm P (c := c) (l := l) α_t β_k hβ
  rw [hτ, ← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    hsymB, BrauerDiagram.comp_assoc, BrauerDiagram.comp_assoc, elimMap_ofEquiv_comp,
    ← BrauerDiagram.comp_assoc (stdDiagram t c k l), hsub,
    BrauerDiagram.comp_assoc (BrauerDiagram.ofEquiv _), elimMap_ofEquiv_comp, P.assoc]

/-- Swap helper for cap composition: swapping the last two ports via `id n ⊗ braid 1 1`
preserves the goal by `cap_symm`. -/
theorem elimMap_cap_swap_step (P : PROP.{u}) [SelfDualPROP P] {t c k l n : ℕ}
    (τ : Fin (t + (k + k)) ≃ Fin (n + 2))
    (hsub : elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv
              (τ.trans (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp
        (elimMap P
          (BrauerDiagram.comp (stdDiagram t c k l)
            (BrauerDiagram.ofEquiv
              (τ.trans (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1))))))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P)))) :
    elimMap P
      (BrauerDiagram.comp
        (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
        (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  have hswB : BrauerDiagram.comp
      (BrauerDiagram.ofEquiv (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid 1 1)))
      (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap) =
      BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap := by
    have h := cap_swap_last2 BrauerPROP.toPROP n
    simp only [← ofEquiv_eq_permElimMap] at h
    exact h
  rw [← BrauerDiagram.ofEquiv_trans, ← BrauerDiagram.comp_assoc (stdDiagram t c k l),
    BrauerDiagram.comp_assoc (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)),
    hswB] at hsub
  rw [hsub, elimMap_comp_ofEquiv, P.assoc, cap_swap_last2 P n]

/-- Helper: compose a normal-form diagram `stdDiagram ≫ ofEquiv τ` with `id n ⊗ cap`. -/
theorem elimMap_comp_id_tensor_cap (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m (n + 2)) :
    elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) := by
  obtain ⟨F⟩ := exists_factor d
  suffices hmain : ∀ (t c k l : ℕ) (τ : Fin (t + (k + k)) ≃ Fin (n + 2)),
      elimMap P
        (BrauerDiagram.comp
          (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ))
          (BrauerDiagram.tensor (BrauerDiagram.id n) BrauerDiagram.cap)) =
      P.comp (elimMap P (BrauerDiagram.comp (stdDiagram t c k l) (BrauerDiagram.ofEquiv τ)))
        (P.tensor (P.id n) (SelfDualPROP.cap (P := P))) by
    rw [F.eq, BrauerDiagram.comp_assoc, elimMap_ofEquiv_comp, elimMap_ofEquiv_comp,
      hmain F.t F.c F.k d.loops F.τ, P.assoc]
  intro t c k l τ
  let p₁ : Fin (n + 2) := finSumFinEquiv (Sum.inr ⟨0, by omega⟩)
  let p₂ : Fin (n + 2) := finSumFinEquiv (Sum.inr ⟨1, by omega⟩)
  have hpne : p₁ ≠ p₂ := by
    intro h
    have h1 := Sum.inr.inj (finSumFinEquiv.injective h)
    have h2 : (0 : ℕ) = 1 := congrArg Fin.val h1
    omega
  have hqne : τ.symm p₁ ≠ τ.symm p₂ := fun h => hpne (τ.symm.injective h)
  have hcard_eq : t + (k + k) = n + 2 := by
    simpa [Fintype.card_fin] using Fintype.card_congr τ
  cases hq1 : finSumFinEquiv.symm (τ.symm p₁) with
  | inr u₁ =>
    cases hq2 : finSumFinEquiv.symm (τ.symm p₂) with
    | inr u₂ =>
      have hu₁ : τ.symm p₁ = finSumFinEquiv (Sum.inr u₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hu₂ : τ.symm p₂ = finSumFinEquiv (Sum.inr u₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      have hune : u₁ ≠ u₂ := fun h => hqne (by rw [hu₁, hu₂, h])
      by_cases hsame : u₂ = SelfDualPROP.pairFlip k u₁
      · -- **Case 1**: Same cup (`k = k' + 1`).
        cases k with
        | zero => exact u₁.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₁⟩ := exists_pairFlip_comm_last1 u₁
          have hρ_u₂ : ρ u₂ = ⟨k' + k' + 1, by omega⟩ := by
            rw [hsame, hρ_comm, hρ_u₁]
            apply Fin.ext; simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
            split_ifs <;> omega
          apply elimMap_cap_symm_step P τ (Equiv.refl (Fin t)) ρ hρ_comm
          have hn_eq : t + (k' + k') = n := by omega
          subst hn_eq
          let π₁ : Fin (t + ((k' + 1) + (k' + 1))) ≃ Fin ((t + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          refine elimMap_cap_reduce P _ π₁ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply Fin.ext; simp [π₁, finSumFinEquiv_apply_right]
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply Fin.ext; simp [π₁, finSumFinEquiv_apply_right]; omega
          · have hB : BrauerDiagram.comp (stdDiagram t c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₁)
                  (BrauerDiagram.tensor (BrauerDiagram.id (t + (k' + k'))) BrauerDiagram.cap)) =
                stdDiagram t c k' (l + 1) := by
              have h := stdHom_cap_case1 BrauerPROP.toPROP t c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case1 P t c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_stdDiagram, ← hP, P.assoc]
      · -- **Case 2**: Two different cups (`k = k' + 2`).
        have hblk_ne : u₁.val / 2 ≠ u₂.val / 2 := by
          intro hdiv
          apply hsame
          apply Fin.ext
          have := u₁.isLt; have := u₂.isLt
          have hne_val : u₁.val ≠ u₂.val := fun h => hune (Fin.ext h)
          simp only [SelfDualPROP.pairFlip, Equiv.coe_fn_mk]
          split_ifs <;> omega
        match k with
        | 0 => exact u₁.elim0
        | 1 =>
          have := u₁.isLt; have := u₂.isLt; omega
        | k' + 2 =>
          obtain ⟨ρ, hρ_comm, hρ_u₁, hρ_u₂⟩ := exists_pairFlip_comm_last2 u₁ u₂ hblk_ne
          apply elimMap_cap_symm_step P τ (Equiv.refl (Fin t)) ρ hρ_comm
          have hn_eq : t + ((k' + 1) + (k' + 1)) = n := by omega
          subst hn_eq
          let eA : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + (k' + k')) + 4) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin ((t + (k' + k')) + 4) ≃ Fin ((t + (k' + k')) + (1 + (2 + 1))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t + (k' + k')) + (1 + (1 + 2))) ≃
              Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₂ : Fin (t + ((k' + 2) + (k' + 2))) ≃ Fin ((t + ((k' + 1) + (k' + 1))) + 2) :=
            ((eA.trans eB).trans
              (finEquivTensor (Equiv.refl (Fin (t + (k' + k'))))
                (finEquivTensor (Equiv.refl (Fin 1)) (finEquivBraid 2 1)))).trans eC
          refine elimMap_cap_reduce P _ π₂ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply π₂.injective
            rw [Equiv.apply_symm_apply]
            have h1 : (eA.trans eB) (finSumFinEquiv (Sum.inr ⟨k' + k' + 1, by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, eB, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
                Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd]
              omega
            simp only [π₂, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply π₂.injective
            rw [Equiv.apply_symm_apply]
            have h1 : (eA.trans eB) (finSumFinEquiv (Sum.inr ⟨k' + k' + 2, by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, eB, Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply,
                Fin.val_cast, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
                Fin.val_castAdd, Fin.val_natAdd]
              omega
            simp only [π₂, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · have hB : BrauerDiagram.comp (stdDiagram t c (k' + 2) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₂)
                  (BrauerDiagram.tensor (BrauerDiagram.id (t + ((k' + 1) + (k' + 1))))
                    BrauerDiagram.cap)) =
                stdDiagram t c (k' + 1) l := by
              have h := stdHom_cap_case2 BrauerPROP.toPROP t c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case2 P t c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_stdDiagram, ← hP, P.assoc]
    | inl i₂ =>
      -- **Case 3b**: `p₁` is a cup, `p₂` is a through-wire. Swap `(p₁, p₂)` to reduce to Case 3a!
      apply elimMap_cap_swap_step P τ
      have hu₁ : τ.symm p₁ = finSumFinEquiv (Sum.inr u₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hi₂ : τ.symm p₂ = finSumFinEquiv (Sum.inl i₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      cases t with
      | zero => exact i₂.elim0
      | succ t' =>
        cases k with
        | zero => exact u₁.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₁⟩ := exists_pairFlip_comm_last1 u₁
          let α_t : Equiv.Perm (Fin (t' + 1)) := Equiv.swap i₂ ⟨t', by omega⟩
          apply elimMap_cap_symm_step P _ α_t ρ hρ_comm
          have hn_eq : (t' + 1) + (k' + k') = n := by omega
          subst hn_eq
          let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            ((eA.trans
              (finEquivTensor (Equiv.refl (Fin t'))
                (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
              (eB.trans
                (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
              eC
          have hsw0 : (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).symm (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)) =
              finSumFinEquiv (Sum.inr ⟨1, by omega⟩) := by
            apply (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).injective
            rw [Equiv.apply_symm_apply, BrauerDiagram.finEquivTensor_inr]
            congr 1
          have hsw1 : (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).symm (finSumFinEquiv (Sum.inr ⟨1, by omega⟩)) =
              finSumFinEquiv (Sum.inr ⟨0, by omega⟩) := by
            apply (finEquivTensor (Equiv.refl (Fin ((t' + 1) + (k' + k'))))
              (finEquivBraid 1 1)).injective
            rw [Equiv.apply_symm_apply, BrauerDiagram.finEquivTensor_inr]
            congr 1
          refine elimMap_cap_reduce P _ π₃ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hsw0, hi₂, BrauerDiagram.finEquivTensor_inl]
            have hα : α_t i₂ = ⟨t', by omega⟩ := Equiv.swap_apply_left i₂ ⟨t', by omega⟩
            rw [hα]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr
                (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivTensor_inl, BrauerDiagram.finEquivBraid_inl, h2]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hsw1, hu₁, BrauerDiagram.finEquivTensor_inr, hρ_u₁]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inr ⟨k' + k', by omega⟩)) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              Equiv.refl_apply, h2, BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
              ((Fin.castOrderIso
                (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
                (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
                (Fin.castOrderIso
                  (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
            have hB : BrauerDiagram.comp (stdDiagram (t' + 1) c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₃)
                  (BrauerDiagram.tensor (BrauerDiagram.id ((t' + 1) + (k' + k')))
                    BrauerDiagram.cap)) =
                BrauerDiagram.comp (stdDiagram (t' + 1) c k' l) (BrauerDiagram.ofEquiv τ₃) := by
              have h := stdHom_cap_case3 BrauerPROP.toPROP t' c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case3 P t' c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP,
              P.assoc]
  | inl i₁ =>
    cases hq2 : finSumFinEquiv.symm (τ.symm p₂) with
    | inr u₂ =>
      -- **Case 3a**: `p₁` is a through-wire, `p₂` is a cup.
      have hi₁ : τ.symm p₁ = finSumFinEquiv (Sum.inl i₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hu₂ : τ.symm p₂ = finSumFinEquiv (Sum.inr u₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      cases t with
      | zero => exact i₁.elim0
      | succ t' =>
        cases k with
        | zero => exact u₂.elim0
        | succ k' =>
          obtain ⟨ρ, hρ_comm, hρ_u₂⟩ := exists_pairFlip_comm_last1 u₂
          let α_t : Equiv.Perm (Fin (t' + 1)) := Equiv.swap i₁ ⟨t', by omega⟩
          apply elimMap_cap_symm_step P τ α_t ρ hρ_comm
          have hn_eq : (t' + 1) + (k' + k') = n := by omega
          subst hn_eq
          let eA : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (t' + ((1 + (k' + k')) + 2)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eB : Fin (t' + (((k' + k') + 1) + 2)) ≃ Fin ((t' + (k' + k')) + (2 + 1)) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eC : Fin ((t' + (k' + k')) + (1 + 2)) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let π₃ : Fin ((t' + 1) + ((k' + 1) + (k' + 1))) ≃ Fin (((t' + 1) + (k' + k')) + 2) :=
            ((eA.trans
              (finEquivTensor (Equiv.refl (Fin t'))
                (finEquivTensor (finEquivBraid 1 (k' + k')) (Equiv.refl (Fin 2))))).trans
              (eB.trans
                (finEquivTensor (Equiv.refl (Fin (t' + (k' + k')))) (finEquivBraid 2 1)))).trans
              eC
          refine elimMap_cap_reduce P _ π₃ ?_ ?_ ?_
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hi₁, BrauerDiagram.finEquivTensor_inl]
            have hα : α_t i₁ = ⟨t', by omega⟩ := Equiv.swap_apply_left i₁ ⟨t', by omega⟩
            rw [hα]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
                finSumFinEquiv (Sum.inr
                  (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr
                (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              BrauerDiagram.finEquivTensor_inl, BrauerDiagram.finEquivBraid_inl, h2]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
            rw [hu₂, BrauerDiagram.finEquivTensor_inr, hρ_u₂]
            apply π₃.injective; rw [Equiv.apply_symm_apply]
            have h1 : eA (finSumFinEquiv (Sum.inr ⟨k' + k', by omega⟩)) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩))) := by
              apply Fin.ext
              simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_right, Fin.val_natAdd]
              omega
            have h2 : eB (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr ⟨0, by omega⟩)))) =
                finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
              apply Fin.ext
              simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
                Fin.val_natAdd]
              omega
            simp only [π₃, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
              Equiv.refl_apply, h2, BrauerDiagram.finEquivBraid_inl]
            apply Fin.ext
            simp only [eC, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_right, Fin.val_natAdd]
            omega
          · let τ₃ : Fin ((t' + 1) + (k' + k')) ≃ Fin ((t' + 1) + (k' + k')) :=
              ((Fin.castOrderIso
                (by omega : (t' + 1) + (k' + k') = t' + (1 + (k' + k')))).toEquiv.trans
                (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 1 (k' + k')))).trans
                (Fin.castOrderIso
                  (by omega : t' + ((k' + k') + 1) = (t' + 1) + (k' + k'))).toEquiv
            have hB : BrauerDiagram.comp (stdDiagram (t' + 1) c (k' + 1) l)
                (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₃)
                  (BrauerDiagram.tensor (BrauerDiagram.id ((t' + 1) + (k' + k')))
                    BrauerDiagram.cap)) =
                BrauerDiagram.comp (stdDiagram (t' + 1) c k' l) (BrauerDiagram.ofEquiv τ₃) := by
              have h := stdHom_cap_case3 BrauerPROP.toPROP t' c k' l
              simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
              exact h
            have hP := stdHom_cap_case3 P t' c k' l
            rw [BrauerDiagram.comp_assoc, hB, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP,
              P.assoc]
    | inl i₂ =>
      -- **Case 4**: Both cap ports are through-wires (`t = t' + 2`).
      have hi₁ : τ.symm p₁ = finSumFinEquiv (Sum.inl i₁) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq1
      have hi₂ : τ.symm p₂ = finSumFinEquiv (Sum.inl i₂) :=
        (Equiv.symm_apply_eq finSumFinEquiv).1 hq2
      have hine : i₁ ≠ i₂ := fun h => hqne (by rw [hi₁, hi₂, h])
      match t with
      | 0 => exact i₁.elim0
      | 1 =>
        have := i₁.isLt; have := i₂.isLt
        exact absurd (Fin.ext (by omega)) hine
      | t' + 2 =>
        let α₁ : Equiv.Perm (Fin (t' + 2)) := Equiv.swap i₁ ⟨t', by omega⟩
        let i₂' : Fin (t' + 2) := α₁ i₂
        have hi₂'_ne : i₂' ≠ ⟨t', by omega⟩ := by
          intro h
          have := α₁.injective (h.trans (Equiv.swap_apply_left i₁ ⟨t', by omega⟩).symm)
          exact hine this.symm
        let α₂ : Equiv.Perm (Fin (t' + 2)) := Equiv.swap i₂' ⟨t' + 1, by omega⟩
        let α_t : Equiv.Perm (Fin (t' + 2)) := α₁.trans α₂
        have hα1 : α_t i₁ = ⟨t', by omega⟩ := by
          simp only [α_t, Equiv.trans_apply, α₁, Equiv.swap_apply_left, α₂]
          exact Equiv.swap_apply_of_ne_of_ne hi₂'_ne.symm
            (by intro h; have h' := congrArg Fin.val h; dsimp at h'; omega)
        have hα2 : α_t i₂ = ⟨t' + 1, by omega⟩ := by
          simp only [α_t, Equiv.trans_apply, α₂]
          exact Equiv.swap_apply_left i₂' ⟨t' + 1, by omega⟩
        apply elimMap_cap_symm_step P τ α_t (Equiv.refl (Fin (k + k))) (fun _ => rfl)
        have hn_eq : t' + (k + k) = n := by omega
        subst hn_eq
        let eA : Fin ((t' + 2) + (k + k)) ≃ Fin (t' + (2 + (k + k))) :=
          (Fin.castOrderIso (by omega)).toEquiv
        let eB : Fin (t' + ((k + k) + 2)) ≃ Fin ((t' + (k + k)) + 2) :=
          (Fin.castOrderIso (by omega)).toEquiv
        let π₄ : Fin ((t' + 2) + (k + k)) ≃ Fin ((t' + (k + k)) + 2) :=
          (eA.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (k + k)))).trans eB
        refine elimMap_cap_reduce P _ π₄ ?_ ?_ ?_
        · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          rw [hi₁, BrauerDiagram.finEquivTensor_inl, hα1]
          apply π₄.injective; rw [Equiv.apply_symm_apply]
          have h1 : eA (finSumFinEquiv (Sum.inl ⟨t', by omega⟩)) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨0, by omega⟩))) := by
            apply Fin.ext
            simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
              Fin.val_natAdd]
            omega
          simp only [π₄, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
            BrauerDiagram.finEquivBraid_inl]
          apply Fin.ext
          simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        · simp only [Equiv.symm_trans_apply, Equiv.symm_symm]
          rw [hi₂, BrauerDiagram.finEquivTensor_inl, hα2]
          apply π₄.injective; rw [Equiv.apply_symm_apply]
          have h1 : eA (finSumFinEquiv (Sum.inl ⟨t' + 1, by omega⟩)) =
              finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl ⟨1, by omega⟩))) := by
            apply Fin.ext
            simp only [eA, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
              finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
              Fin.val_natAdd]
          simp only [π₄, Equiv.trans_apply, h1, BrauerDiagram.finEquivTensor_inr,
            BrauerDiagram.finEquivBraid_inl]
          apply Fin.ext
          simp only [eB, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
            finSumFinEquiv_apply_right, Fin.val_natAdd]
          omega
        · let eL1 : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + (2 + (c + c))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let eL2 : Fin (t' + ((c + c) + 2)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
            (Fin.castOrderIso (by omega)).toEquiv
          let σ₄ : Fin ((t' + 2) + (c + c)) ≃ Fin (t' + ((c + 1) + (c + 1))) :=
            (eL1.trans (finEquivTensor (Equiv.refl (Fin t')) (finEquivBraid 2 (c + c)))).trans eL2
          have hB : BrauerDiagram.comp (stdDiagram (t' + 2) c k l)
              (BrauerDiagram.comp (BrauerDiagram.ofEquiv π₄)
                (BrauerDiagram.tensor (BrauerDiagram.id (t' + (k + k))) BrauerDiagram.cap)) =
              BrauerDiagram.comp (BrauerDiagram.ofEquiv σ₄) (stdDiagram t' (c + 1) k l) := by
            have h := stdHom_cap_case4 BrauerPROP.toPROP t' c k l
            simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
            exact h
          have hP := stdHom_cap_case4 P t' c k l
          rw [BrauerDiagram.comp_assoc, hB, elimMap_ofEquiv_comp, elimMap_stdDiagram, ← hP,
            P.assoc]

/-! #### Full Functoriality (`elimMap_comp`, `elimMap_tensor`) -/

theorem id_tensor_caps_succ (Q : PROP.{u}) [SelfDualPROP Q] (t c : ℕ) :
    let eC : Fin (t + ((c + 1) + (c + 1))) ≃ Fin ((t + (c + c)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    Q.tensor (Q.id t) (SelfDualPROP.caps Q (c + 1)) =
      Q.comp (PermPROP.elimMap Q eC)
        (Q.comp (Q.tensor (Q.id (t + (c + c))) (SelfDualPROP.cap (P := Q)))
          (Q.tensor (m₁ := t) (Q.id t) (SelfDualPROP.caps Q c))) := by
  intro eC
  have hsucc : SelfDualPROP.caps Q (c + 1) =
      homCast (by omega : (c + c) + 2 = (c + 1) + (c + 1)) (Nat.add_zero 0)
        (Q.tensor (SelfDualPROP.caps Q c) (SelfDualPROP.cap (P := Q))) := rfl
  have ha := Q.tensor_assoc (Q.id t) (SelfDualPROP.caps Q c) (SelfDualPROP.cap (P := Q))
  have hstep :
      Q.comp (Q.tensor (Q.id (t + (c + c))) (SelfDualPROP.cap (P := Q)))
        (Q.tensor (m₁ := t) (Q.id t) (SelfDualPROP.caps Q c)) =
      Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.caps Q c)) (SelfDualPROP.cap (P := Q)) := by
    have h0 : Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.caps Q c)) (Q.id 0) =
        Q.tensor (Q.id t) (SelfDualPROP.caps Q c) := by
      simpa [homCast_rfl] using Q.tensor_zero_right (Q.tensor (Q.id t) (SelfDualPROP.caps Q c))
    conv_lhs => rw [← h0]
    rw [Q.tensor_comp, Q.id_comp, Q.comp_id]
  rw [hsucc, PermPROP.homCast_tensor_right, elimMap_castOrderIso, hstep, homCast_id_comp,
    ← ha, homCast_trans]

theorem id_tensor_cups_succ (Q : PROP.{u}) [SelfDualPROP Q] (t k : ℕ) :
    let eK : Fin ((t + (k + k)) + 2) ≃ Fin (t + ((k + 1) + (k + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    Q.tensor (Q.id t) (SelfDualPROP.cups Q (k + 1)) =
      Q.comp
        (Q.comp (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
          (Q.tensor (m₁ := t + (k + k)) (Q.id (t + (k + k))) (SelfDualPROP.cup (P := Q))))
        (PermPROP.elimMap Q eK) := by
  intro eK
  have hsucc : SelfDualPROP.cups Q (k + 1) =
      homCast (Nat.add_zero 0) (by omega : (k + k) + 2 = (k + 1) + (k + 1))
        (Q.tensor (SelfDualPROP.cups Q k) (SelfDualPROP.cup (P := Q))) := rfl
  have ha := Q.tensor_assoc (Q.id t) (SelfDualPROP.cups Q k) (SelfDualPROP.cup (P := Q))
  have hstep :
      Q.comp (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
        (Q.tensor (m₁ := t + (k + k)) (Q.id (t + (k + k))) (SelfDualPROP.cup (P := Q))) =
      Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.cups Q k)) (SelfDualPROP.cup (P := Q)) := by
    have h0 : Q.tensor (Q.tensor (Q.id t) (SelfDualPROP.cups Q k)) (Q.id 0) =
        Q.tensor (Q.id t) (SelfDualPROP.cups Q k) := by
      simpa [homCast_rfl] using Q.tensor_zero_right (Q.tensor (Q.id t) (SelfDualPROP.cups Q k))
    conv_lhs => rw [← h0]
    rw [Q.tensor_comp, Q.comp_id, Q.id_comp]
  rw [hsucc, PermPROP.homCast_tensor_right, elimMap_castOrderIso, hstep, comp_homCast_id,
    ← ha, homCast_trans]

theorem elimMap_comp_id_tensor_caps (P : PROP.{u}) [SelfDualPROP P] {m t : ℕ} :
    ∀ (c : ℕ) (d : BrauerDiagram m (t + (c + c))),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.caps BrauerPROP.toPROP c))) =
        P.comp (elimMap P d) (P.tensor (P.id t) (SelfDualPROP.caps P c))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t) (BrauerDiagram.id 0) =
        BrauerDiagram.id t := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id t)
    have hP : P.tensor (P.id t) (P.id 0) = P.id t := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id t)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id t)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id t) (P.id 0))
    rw [hB, hP]
    exact by
      have hcB : BrauerDiagram.comp (d : BrauerDiagram m t) (BrauerDiagram.id t) = d :=
        BrauerDiagram.comp_id d
      have hcP : P.comp (elimMap P (d : BrauerDiagram m t)) (P.id t) = elimMap P d :=
        P.comp_id _
      rw [hcB, hcP]
  | c + 1, d => by
    let eC : Fin (t + ((c + 1) + (c + 1))) ≃ Fin ((t + (c + c)) + 2) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t)
        (SelfDualPROP.caps BrauerPROP.toPROP (c + 1)) =
        BrauerDiagram.comp (BrauerDiagram.ofEquiv eC)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id (t + (c + c))) BrauerDiagram.cap)
            (BrauerDiagram.tensor (m₁ := t) (BrauerDiagram.id t)
              (SelfDualPROP.caps BrauerPROP.toPROP c))) := by
      have h := id_tensor_caps_succ BrauerPROP.toPROP t c
      simp only [← ofEquiv_eq_permElimMap] at h
      exact h
    have hP := id_tensor_caps_succ P t c
    rw [hB, ← BrauerDiagram.comp_assoc, ← BrauerDiagram.comp_assoc,
      elimMap_comp_id_tensor_caps P c, elimMap_comp_id_tensor_cap, elimMap_comp_ofEquiv,
      hP, P.assoc, P.assoc]

theorem elimMap_comp_id_tensor_loopPow (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ} :
    ∀ (l : ℕ) (d : BrauerDiagram m n),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))) =
        P.comp (elimMap P d) (P.tensor (P.id n) (SelfDualPROP.loopPow P l))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id n) (BrauerDiagram.id 0) =
        BrauerDiagram.id n := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id n)
    have hP : P.tensor (P.id n) (P.id 0) = P.id n := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id n)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id n) (P.id 0))
    rw [hB, hP, BrauerDiagram.comp_id, P.comp_id]
  | l + 1, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id n)
        (SelfDualPROP.loopPow BrauerPROP.toPROP (l + 1)) =
        BrauerDiagram.comp
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))
          (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP)) := by
      have h : BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
          (BrauerPROP.toPROP.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
            (SelfDualPROP.loop BrauerPROP.toPROP)) =
          BrauerPROP.toPROP.comp
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loopPow BrauerPROP.toPROP l))
            (BrauerPROP.toPROP.tensor (BrauerPROP.toPROP.id n)
              (SelfDualPROP.loop BrauerPROP.toPROP)) := by
        rw [BrauerPROP.toPROP.tensor_comp, BrauerPROP.toPROP.id_comp]
      exact h
    have hP : P.tensor (P.id n) (SelfDualPROP.loopPow P (l + 1)) =
        P.comp (P.tensor (P.id n) (SelfDualPROP.loopPow P l))
          (P.tensor (P.id n) (SelfDualPROP.loop P)) := by
      change P.tensor (P.id n) (P.comp (SelfDualPROP.loopPow P l) (SelfDualPROP.loop P)) = _
      rw [P.tensor_comp, P.id_comp]
    rw [hB, ← BrauerDiagram.comp_assoc]
    let d' : BrauerDiagram m n :=
      BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id n)
        (SelfDualPROP.loopPow BrauerPROP.toPROP l))
    change elimMap P (BrauerDiagram.comp d'
      (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loop BrauerPROP.toPROP))) = _
    rw [elimMap_comp_id_tensor_loop P d']
    change P.comp (elimMap P (BrauerDiagram.comp d
        (BrauerDiagram.tensor (BrauerDiagram.id n) (SelfDualPROP.loopPow BrauerPROP.toPROP l))))
      (P.tensor (P.id n) (SelfDualPROP.loop P)) = _
    rw [elimMap_comp_id_tensor_loopPow P l, hP, P.assoc]

theorem elimMap_comp_id_tensor_cups (P : PROP.{u}) [SelfDualPROP P] {m t : ℕ} :
    ∀ (k : ℕ) (d : BrauerDiagram m t),
      elimMap P (BrauerDiagram.comp d
          (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k))) =
        P.comp (elimMap P d) (P.tensor (P.id t) (SelfDualPROP.cups P k))
  | 0, d => by
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t) (BrauerDiagram.id 0) =
        BrauerDiagram.id t := by
      simpa [homCast_rfl] using BrauerDiagram.tensor_zero_right (BrauerDiagram.id t)
    have hP : P.tensor (P.id t) (P.id 0) = P.id t := by
      simpa [homCast_rfl] using P.tensor_zero_right (P.id t)
    change elimMap P (BrauerDiagram.comp d (BrauerDiagram.tensor (BrauerDiagram.id t)
      (BrauerDiagram.id 0))) = P.comp (elimMap P d) (P.tensor (P.id t) (P.id 0))
    rw [hB, hP, BrauerDiagram.comp_id, P.comp_id]
  | k + 1, d => by
    let eK : Fin ((t + (k + k)) + 2) ≃ Fin (t + ((k + 1) + (k + 1))) :=
      (Fin.castOrderIso (by omega)).toEquiv
    have hB : BrauerDiagram.tensor (BrauerDiagram.id t)
        (SelfDualPROP.cups BrauerPROP.toPROP (k + 1)) =
        BrauerDiagram.comp
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id t) (SelfDualPROP.cups BrauerPROP.toPROP k))
            (BrauerDiagram.tensor (m₁ := t + (k + k))
              (BrauerDiagram.id (t + (k + k))) BrauerDiagram.cup))
          (BrauerDiagram.ofEquiv eK) := by
      have h := id_tensor_cups_succ BrauerPROP.toPROP t k
      simp only [← ofEquiv_eq_permElimMap] at h
      exact h
    have hP := id_tensor_cups_succ P t k
    rw [hB, ← BrauerDiagram.comp_assoc, ← BrauerDiagram.comp_assoc, elimMap_comp_ofEquiv,
      elimMap_comp_id_tensor_cup, elimMap_comp_id_tensor_cups P k, hP]
    simp only [P.assoc]
    rfl

theorem elimMap_comp (P : PROP.{u}) [SelfDualPROP P] {m k l : ℕ}
    (d₁ : BrauerDiagram m k) (d₂ : BrauerDiagram k l) :
    elimMap P (BrauerDiagram.comp d₁ d₂) = P.comp (elimMap P d₁) (elimMap P d₂) := by
  obtain ⟨F⟩ := exists_factor d₂
  rw [elimMap_eq_interpFactor P F]
  let capsB : BrauerDiagram (F.c + F.c) 0 := SelfDualPROP.caps BrauerPROP.toPROP F.c
  let loopB : BrauerDiagram 0 0 := SelfDualPROP.loopPow BrauerPROP.toPROP d₂.loops
  let cupsB : BrauerDiagram 0 (F.k + F.k) := SelfDualPROP.cups BrauerPROP.toPROP F.k
  have hd2 : d₂ = BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
      (BrauerDiagram.comp
        (BrauerDiagram.comp
          (BrauerDiagram.tensor (BrauerDiagram.id F.t) capsB)
          (BrauerDiagram.comp
            (BrauerDiagram.tensor (BrauerDiagram.id F.t) loopB)
            (BrauerDiagram.tensor (BrauerDiagram.id F.t) cupsB)))
        (BrauerDiagram.ofEquiv F.τ)) := by
    conv_lhs => rw [F.eq, stdDiagram_eq_stdHom]
    rfl
  conv_lhs => rw [hd2]
  simp only [← BrauerDiagram.comp_assoc]
  rw [elimMap_comp_ofEquiv]
  let dmid1 : BrauerDiagram m F.t :=
    BrauerDiagram.comp (BrauerDiagram.comp d₁ (BrauerDiagram.ofEquiv F.σ))
      (BrauerDiagram.tensor (BrauerDiagram.id F.t) capsB)
  let dmid2 : BrauerDiagram m F.t :=
    BrauerDiagram.comp dmid1 (BrauerDiagram.tensor (BrauerDiagram.id F.t) loopB)
  change P.comp (elimMap P (BrauerDiagram.comp dmid2
      (BrauerDiagram.tensor (BrauerDiagram.id F.t) (SelfDualPROP.cups BrauerPROP.toPROP F.k))))
    (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_cups P F.k dmid2]
  change P.comp (P.comp (elimMap P (BrauerDiagram.comp dmid1
      (BrauerDiagram.tensor (BrauerDiagram.id F.t)
        (SelfDualPROP.loopPow BrauerPROP.toPROP d₂.loops))))
    (P.tensor (P.id F.t) (SelfDualPROP.cups P F.k))) (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_loopPow P d₂.loops dmid1]
  change P.comp (P.comp (P.comp (elimMap P
      (BrauerDiagram.comp (BrauerDiagram.comp d₁ (BrauerDiagram.ofEquiv F.σ))
        (BrauerDiagram.tensor (BrauerDiagram.id F.t) (SelfDualPROP.caps BrauerPROP.toPROP F.c))))
    (P.tensor (P.id F.t) (SelfDualPROP.loopPow P d₂.loops)))
    (P.tensor (P.id F.t) (SelfDualPROP.cups P F.k))) (PermPROP.elimMap P F.τ) = _
  rw [elimMap_comp_id_tensor_caps P F.c, elimMap_comp_ofEquiv]
  simp only [interpFactor, stdHom, P.assoc]

theorem stdHom_tensor_id_right (P : PROP.{u}) [SelfDualPROP P] (t c k l r : ℕ) :
    let σ_r : Fin ((t + (c + c)) + r) ≃ Fin ((t + r) + (c + c)) :=
      ((Fin.castOrderIso (Nat.add_assoc t (c + c) r)).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t)) (finEquivBraid (c + c) r))).trans
        (Fin.castOrderIso (Nat.add_assoc t r (c + c)).symm).toEquiv
    let τ_r : Fin ((t + r) + (k + k)) ≃ Fin ((t + (k + k)) + r) :=
      ((Fin.castOrderIso (Nat.add_assoc t r (k + k))).toEquiv.trans
        (finEquivTensor (Equiv.refl (Fin t)) (finEquivBraid r (k + k)))).trans
        (Fin.castOrderIso (Nat.add_assoc t (k + k) r).symm).toEquiv
    P.tensor (stdHom P t c k l) (P.id r) =
      P.comp (PermPROP.elimMap P σ_r)
        (P.comp (stdHom P (t + r) c k l) (PermPROP.elimMap P τ_r)) := by
  intro σ_r τ_r
  have hb0r : P.braid 0 r = homCast (Nat.zero_add r).symm (Nat.add_zero r).symm (P.id r) := by
    rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
    congr 1; apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i => exact i.elim0
    | inr j =>
      rw [BrauerDiagram.finEquivBraid_inr]
      apply Fin.ext
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        Equiv.refl_apply, Nat.zero_add]
  have hbr0 : P.braid r 0 = homCast (Nat.add_zero r).symm (Nat.zero_add r).symm (P.id r) := by
    rw [← permElimMap_braid, ← permElimMap_refl, permElimMap_homCast]
    congr 1; apply Equiv.ext; intro x
    obtain ⟨z, rfl⟩ := finSumFinEquiv.surjective x
    cases z with
    | inl i =>
      rw [BrauerDiagram.finEquivBraid_inl]
      apply Fin.ext
      simp only [Equiv.trans_apply, RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd,
        Equiv.refl_apply, Nat.zero_add]
    | inr j => exact j.elim0
  have hcaps :
      P.comp (PermPROP.elimMap P σ_r) (P.tensor (P.id (t + r)) (SelfDualPROP.caps P c)) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.caps P c)) (P.id r) := by
    have hbn := P.braid_natural (SelfDualPROP.caps P c) (P.id r)
    rw [hb0r, comp_homCast_id_both] at hbn
    have ha1 := P.tensor_assoc (P.id t) (SelfDualPROP.caps P c) (P.id r)
    have ha2 := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.caps P c)
    rw [P.tensor_id] at ha2
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.caps P c) =
        homCast (Nat.add_assoc t r (c + c)).symm rfl
          (P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.caps P c))) := by
      rw [← ha2, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (PermPROP.elimMap P (Fin.castOrderIso (Nat.add_assoc t r (c + c)).symm).toEquiv)
            (P.tensor (P.id (t + r)) (SelfDualPROP.caps P c)) =
          P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.caps P c)) := by
      rw [elimMap_castOrderIso, homCast_id_comp, h2, homCast_trans, homCast_rfl]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, P.assoc, P.assoc, hinner, P.tensor_comp, P.id_comp, ← hbn,
      PermPROP.homCast_tensor_right, elimMap_castOrderIso, homCast_id_comp, homCast_trans,
      ← ha1, homCast_trans, homCast_rfl]
  have hcups :
      P.comp (P.tensor (P.id (t + r)) (SelfDualPROP.cups P k)) (PermPROP.elimMap P τ_r) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.cups P k)) (P.id r) := by
    have hbn := P.braid_natural (P.id r) (SelfDualPROP.cups P k)
    rw [hbr0, homCast_id_comp_both] at hbn
    have ha1 := P.tensor_assoc (P.id t) (SelfDualPROP.cups P k) (P.id r)
    have ha2 := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.cups P k)
    rw [P.tensor_id] at ha2
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.cups P k) =
        homCast rfl (Nat.add_assoc t r (k + k)).symm
          (P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.cups P k))) := by
      rw [← ha2, homCast_trans, homCast_rfl]
    have hinner :
        P.comp (P.tensor (P.id (t + r)) (SelfDualPROP.cups P k))
            (PermPROP.elimMap P (Fin.castOrderIso (Nat.add_assoc t r (k + k))).toEquiv) =
          P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.cups P k)) := by
      rw [elimMap_castOrderIso, comp_homCast_id, h2, homCast_trans, homCast_rfl]
    rw [permElimMap_trans, permElimMap_trans, permElimMap_tensor, permElimMap_refl,
      permElimMap_braid, ← P.assoc, ← P.assoc, hinner, P.tensor_comp, P.id_comp, hbn,
      PermPROP.homCast_tensor_right, elimMap_castOrderIso, comp_homCast_id, homCast_trans,
      ← ha1, homCast_trans, homCast_rfl]
  have hloop :
      P.tensor (P.id (t + r)) (SelfDualPROP.loopPow P l) =
        P.tensor (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) (P.id r) := by
    have h2 : P.tensor (P.id (t + r)) (SelfDualPROP.loopPow P l) =
        P.tensor (P.id t) (P.tensor (P.id r) (SelfDualPROP.loopPow P l)) := by
      have ha := P.tensor_assoc (P.id t) (P.id r) (SelfDualPROP.loopPow P l)
      rw [P.tensor_id] at ha
      simpa [homCast_rfl] using ha
    have h3 : P.tensor (P.tensor (P.id t) (SelfDualPROP.loopPow P l)) (P.id r) =
        homCast (Nat.add_assoc t 0 r).symm (Nat.add_assoc t 0 r).symm
          (P.tensor (P.id t) (P.tensor (SelfDualPROP.loopPow P l) (P.id r))) := by
      have ha := P.tensor_assoc (P.id t) (SelfDualPROP.loopPow P l) (P.id r)
      rw [← ha, homCast_trans, homCast_rfl]
    have hs := P.braid_natural (SelfDualPROP.loopPow P l) (P.id r)
    rw [hb0r, comp_homCast_id_both, homCast_id_comp_both] at hs
    have hswap : P.tensor (SelfDualPROP.loopPow P l) (P.id r) =
        homCast (Nat.zero_add r).symm (Nat.zero_add r).symm
          (P.tensor (P.id r) (SelfDualPROP.loopPow P l)) := by
      have h' : homCast (Nat.zero_add r) (Nat.zero_add r)
          (P.tensor (SelfDualPROP.loopPow P l) (P.id r)) =
          P.tensor (P.id r) (SelfDualPROP.loopPow P l) := by
        simpa [homCast_trans] using congrArg (homCast (Nat.zero_add r) rfl) hs
      rw [← h', homCast_trans, homCast_rfl]
    rw [h2, h3, hswap, PermPROP.homCast_tensor_right, homCast_trans, homCast_rfl]
  unfold stdHom
  conv_rhs =>
    rw [← P.assoc (PermPROP.elimMap P σ_r), ← P.assoc (PermPROP.elimMap P σ_r), hcaps,
      P.assoc (P.tensor (P.tensor (P.id t) _) _), P.assoc (P.tensor (P.id (t + r)) _),
      hcups, hloop, P.tensor_comp, P.id_comp, P.tensor_comp, P.id_comp]

theorem elimMap_tensor_id_right (P : PROP.{u}) [SelfDualPROP P] {m n : ℕ}
    (d : BrauerDiagram m n) (r : ℕ) :
    elimMap P (BrauerDiagram.tensor d (BrauerDiagram.id r)) =
      P.tensor (elimMap P d) (P.id r) := by
  obtain ⟨F⟩ := exists_factor d
  rw [elimMap_eq_interpFactor P F]
  conv_lhs => rw [F.eq]
  have htid : BrauerDiagram.tensor
      (BrauerDiagram.comp (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.comp (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.ofEquiv F.τ)))
      (BrauerDiagram.id r) =
      BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.σ) (BrauerDiagram.id r))
        (BrauerDiagram.comp
          (BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r))
          (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.τ) (BrauerDiagram.id r))) := by
    rw [BrauerDiagram.tensor_comp, BrauerDiagram.id_comp, BrauerDiagram.tensor_comp,
      BrauerDiagram.id_comp]
  rw [htid]
  let σ_r : Fin ((F.t + (F.c + F.c)) + r) ≃ Fin ((F.t + r) + (F.c + F.c)) :=
    ((Fin.castOrderIso (Nat.add_assoc F.t (F.c + F.c) r)).toEquiv.trans
      (finEquivTensor (Equiv.refl (Fin F.t)) (finEquivBraid (F.c + F.c) r))).trans
      (Fin.castOrderIso (Nat.add_assoc F.t r (F.c + F.c)).symm).toEquiv
  let τ_r : Fin ((F.t + r) + (F.k + F.k)) ≃ Fin ((F.t + (F.k + F.k)) + r) :=
    ((Fin.castOrderIso (Nat.add_assoc F.t r (F.k + F.k))).toEquiv.trans
      (finEquivTensor (Equiv.refl (Fin F.t)) (finEquivBraid r (F.k + F.k)))).trans
      (Fin.castOrderIso (Nat.add_assoc F.t (F.k + F.k) r).symm).toEquiv
  have hB : BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv σ_r)
        (BrauerDiagram.comp (stdDiagram (F.t + r) F.c F.k d.loops)
          (BrauerDiagram.ofEquiv τ_r)) := by
    have h := stdHom_tensor_id_right BrauerPROP.toPROP F.t F.c F.k d.loops r
    simp only [← ofEquiv_eq_permElimMap, ← stdDiagram_eq_stdHom] at h
    exact h
  have hP := stdHom_tensor_id_right P F.t F.c F.k d.loops r
  change elimMap P (BrauerDiagram.comp
      (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.σ)
        (BrauerDiagram.ofEquiv (Equiv.refl (Fin r))))
      (BrauerDiagram.comp
        (BrauerDiagram.tensor (stdDiagram F.t F.c F.k d.loops) (BrauerDiagram.id r))
        (BrauerDiagram.tensor (BrauerDiagram.ofEquiv F.τ)
          (BrauerDiagram.ofEquiv (Equiv.refl (Fin r)))))) = _
  rw [BrauerDiagram.ofEquiv_tensor, BrauerDiagram.ofEquiv_tensor, hB, elimMap_ofEquiv_comp,
    elimMap_comp_ofEquiv, elimMap_ofEquiv_comp, elimMap_comp_ofEquiv, elimMap_stdDiagram, ← hP]
  simp only [interpFactor, permElimMap_tensor, permElimMap_refl, P.tensor_comp, P.id_comp]

theorem elimMap_tensor_id_left (P : PROP.{u}) [SelfDualPROP P] (r : ℕ) {m n : ℕ}
    (d : BrauerDiagram m n) :
    elimMap P (BrauerDiagram.tensor (BrauerDiagram.id r) d) =
      P.tensor (P.id r) (elimMap P d) := by
  have hB : BrauerDiagram.tensor (BrauerDiagram.id r) d =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid r m))
        (BrauerDiagram.comp (BrauerDiagram.tensor d (BrauerDiagram.id r))
          (BrauerDiagram.ofEquiv (finEquivBraid n r))) := by
    have hnat := BrauerDiagram.braid_natural (BrauerDiagram.id r) d
    change BrauerDiagram.comp (BrauerDiagram.tensor (BrauerDiagram.id r) d)
        (BrauerDiagram.ofEquiv (finEquivBraid r n)) =
      BrauerDiagram.comp (BrauerDiagram.ofEquiv (finEquivBraid r m))
        (BrauerDiagram.tensor d (BrauerDiagram.id r)) at hnat
    rw [← BrauerDiagram.comp_assoc, ← hnat, BrauerDiagram.comp_assoc,
      BrauerDiagram.ofEquiv_trans]
    have hbr : (finEquivBraid r n).trans (finEquivBraid n r) = Equiv.refl (Fin (r + n)) :=
      PermPROP.braid_symm r n
    rw [hbr]
    exact (BrauerDiagram.comp_id _).symm
  rw [hB, elimMap_ofEquiv_comp, elimMap_comp_ofEquiv, elimMap_tensor_id_right,
    permElimMap_braid, permElimMap_braid, ← P.assoc, ← P.braid_natural, P.assoc, P.braid_symm,
    P.comp_id]

theorem elimMap_tensor (P : PROP.{u}) [SelfDualPROP P] {m₁ n₁ m₂ n₂ : ℕ}
    (d₁ : BrauerDiagram m₁ n₁) (d₂ : BrauerDiagram m₂ n₂) :
    elimMap P (BrauerDiagram.tensor d₁ d₂) = P.tensor (elimMap P d₁) (elimMap P d₂) := by
  have hB : BrauerDiagram.tensor d₁ d₂ =
      BrauerDiagram.comp (BrauerDiagram.tensor d₁ (BrauerDiagram.id m₂))
        (BrauerDiagram.tensor (BrauerDiagram.id n₁) d₂) := by
    rw [BrauerDiagram.tensor_comp, BrauerDiagram.comp_id, BrauerDiagram.id_comp]
  rw [hB, elimMap_comp, elimMap_tensor_id_right, elimMap_tensor_id_left, P.tensor_comp,
    P.comp_id, P.id_comp]

/-! #### Main Coherence Theorems (`BrauerPROP.elim`, `elim_unique`, `elimDagger`) -/

/-- The unique `PROPFunctor` out of `BrauerPROP` into any `SelfDualPROP P` preserving `cup`
and `cap`. -/
noncomputable def elim (P : PROP.{u}) [SelfDualPROP P] : PROPFunctor BrauerPROP.toPROP P where
  map d := elimMap P d
  map_id n := by
    change elimMap P (BrauerDiagram.ofEquiv (Equiv.refl (Fin n))) = P.id n
    rw [elimMap_ofEquiv, permElimMap_refl]
  map_comp d₁ d₂ := elimMap_comp P d₁ d₂
  map_tensor d₁ d₂ := elimMap_tensor P d₁ d₂
  map_braid m n := by
    change elimMap P (BrauerDiagram.ofEquiv (finEquivBraid m n)) = P.braid m n
    rw [elimMap_ofEquiv, permElimMap_braid]

theorem elim_cup (P : PROP.{u}) [SelfDualPROP P] :
    (elim P).map BrauerDiagram.cup = SelfDualPROP.cup (P := P) := by
  have h1 : BrauerDiagram.cup = BrauerDiagram.comp (BrauerDiagram.ofEquiv (Equiv.refl (Fin 0)))
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cup) := by
    change BrauerDiagram.cup = BrauerDiagram.comp (BrauerDiagram.id 0)
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cup)
    rw [BrauerDiagram.id_comp]
    simpa [homCast_rfl] using (BrauerDiagram.tensor_zero_left BrauerDiagram.cup).symm
  change elimMap P BrauerDiagram.cup = _
  rw [h1, elimMap_comp_id_tensor_cup, elimMap_ofEquiv, permElimMap_refl, P.id_comp]
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cup (P := P))

theorem elim_cap (P : PROP.{u}) [SelfDualPROP P] :
    (elim P).map BrauerDiagram.cap = SelfDualPROP.cap (P := P) := by
  have h1 : BrauerDiagram.cap = BrauerDiagram.comp (BrauerDiagram.ofEquiv (Equiv.refl (Fin 2)))
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cap) := by
    change BrauerDiagram.cap = BrauerDiagram.comp (BrauerDiagram.id 2)
      (BrauerDiagram.tensor (BrauerDiagram.id 0) BrauerDiagram.cap)
    rw [BrauerDiagram.id_comp]
    simpa [homCast_rfl] using (BrauerDiagram.tensor_zero_left BrauerDiagram.cap).symm
  change elimMap P BrauerDiagram.cap = _
  rw [h1, elimMap_comp_id_tensor_cap, elimMap_ofEquiv, permElimMap_refl, P.id_comp]
  simpa [homCast_rfl] using P.tensor_zero_left (SelfDualPROP.cap (P := P))

/-- **Uniqueness of Brauer Coherence**: any `PROPFunctor` `F : BrauerPROP ⟶ P` preserving `cup`
and `cap` is equal to `BrauerPROP.elim P`. -/
theorem elim_unique (P : PROP.{u}) [SelfDualPROP P] (F : PROPFunctor BrauerPROP.toPROP P)
    (hcup : F.map BrauerDiagram.cup = SelfDualPROP.cup (P := P))
    (hcap : F.map BrauerDiagram.cap = SelfDualPROP.cap (P := P)) :
    F = elim P := by
  have hcup' : F.map (SelfDualPROP.cup (P := BrauerPROP.toPROP)) = SelfDualPROP.cup (P := P) :=
    hcup
  have hcap' : F.map (SelfDualPROP.cap (P := BrauerPROP.toPROP)) = SelfDualPROP.cap (P := P) :=
    hcap
  have hofEquiv : ∀ {a b : ℕ} (e : Fin a ≃ Fin b),
      F.map (BrauerDiagram.ofEquiv e : BrauerPROP.toPROP.Hom a b) = PermPROP.elimMap P e := by
    let G : PROPFunctor PermPROP P :=
      { map := fun {a b} e => F.map (BrauerDiagram.ofEquiv e)
        map_id := fun n => F.map_id n
        map_comp := fun {a b c} (f : Fin a ≃ Fin b) (g : Fin b ≃ Fin c) => by
          change F.map (BrauerDiagram.ofEquiv (f.trans g)) = _
          rw [← BrauerDiagram.ofEquiv_trans]
          exact F.map_comp (BrauerDiagram.ofEquiv f) (BrauerDiagram.ofEquiv g)
        map_tensor := fun {a₁ b₁ a₂ b₂} (f : Fin a₁ ≃ Fin b₁) (g : Fin a₂ ≃ Fin b₂) => by
          change F.map (BrauerDiagram.ofEquiv (finEquivTensor f g)) = _
          rw [← BrauerDiagram.ofEquiv_tensor]
          exact F.map_tensor (BrauerDiagram.ofEquiv f) (BrauerDiagram.ofEquiv g)
        map_braid := fun m n => F.map_braid m n }
    have hG : G = PermPROP.elim P := PermPROP.elim_unique P G
    intro a b e
    exact congrArg (fun H : PROPFunctor PermPROP P => H.map e) hG
  have hloop : F.map (SelfDualPROP.loop BrauerPROP.toPROP) = SelfDualPROP.loop P := by
    unfold SelfDualPROP.loop
    rw [F.map_comp, hcup', hcap']
  have hloopPow : ∀ l : ℕ,
      F.map (SelfDualPROP.loopPow BrauerPROP.toPROP l) = SelfDualPROP.loopPow P l := by
    intro l
    induction l with
    | zero => exact F.map_id 0
    | succ l ih =>
      change F.map (BrauerPROP.toPROP.comp (SelfDualPROP.loopPow BrauerPROP.toPROP l)
        (SelfDualPROP.loop BrauerPROP.toPROP)) = _
      rw [F.map_comp, ih, hloop]; rfl
  have hcups : ∀ k : ℕ,
      F.map (SelfDualPROP.cups BrauerPROP.toPROP k) = SelfDualPROP.cups P k := by
    intro k
    induction k with
    | zero => exact F.map_id 0
    | succ k ih =>
      change F.map (homCast (Hom := BrauerPROP.toPROP.Hom) (Nat.add_zero 0) (by omega)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.cups BrauerPROP.toPROP k)
          (SelfDualPROP.cup (P := BrauerPROP.toPROP)))) = _
      rw [F.map_homCast, F.map_tensor, ih, hcup']; rfl
  have hcaps : ∀ c : ℕ,
      F.map (SelfDualPROP.caps BrauerPROP.toPROP c) = SelfDualPROP.caps P c := by
    intro c
    induction c with
    | zero => exact F.map_id 0
    | succ c ih =>
      change F.map (homCast (Hom := BrauerPROP.toPROP.Hom) (by omega) (Nat.add_zero 0)
        (BrauerPROP.toPROP.tensor (SelfDualPROP.caps BrauerPROP.toPROP c)
          (SelfDualPROP.cap (P := BrauerPROP.toPROP)))) = _
      rw [F.map_homCast, F.map_tensor, ih, hcap']; rfl
  apply PROPFunctor.ext
  intro m n (d : BrauerDiagram m n)
  obtain ⟨fac⟩ := exists_factor d
  change F.map d = elimMap P d
  rw [elimMap_eq_interpFactor P fac]
  let σB : BrauerPROP.toPROP.Hom m (fac.t + (fac.c + fac.c)) := BrauerDiagram.ofEquiv fac.σ
  let τB : BrauerPROP.toPROP.Hom (fac.t + (fac.k + fac.k)) n := BrauerDiagram.ofEquiv fac.τ
  have hfd : (d : BrauerPROP.toPROP.Hom m n) = BrauerPROP.toPROP.comp σB
      (BrauerPROP.toPROP.comp (stdHom BrauerPROP.toPROP fac.t fac.c fac.k d.loops) τB) := by
    conv_lhs => rw [fac.eq, stdDiagram_eq_stdHom]
    rfl
  conv_lhs => rw [hfd]
  simp only [stdHom, interpFactor]
  rw [F.map_comp, F.map_comp, F.map_comp, F.map_comp, F.map_tensor, F.map_tensor, F.map_tensor,
    F.map_id, hofEquiv fac.σ, hofEquiv fac.τ, hcaps, hloopPow, hcups]

/-- **Dagger Brauer Coherence**: for any `SelfDualDaggerPROP D`, `BrauerPROP.elim D.toPROP`
automatically preserves `†`, yielding the unique `DaggerPROPFunctor BrauerPROP D` preserving
`cup` and `cap`. -/
noncomputable def elimDagger (D : DaggerPROP.{u}) [SelfDualPROP D.toPROP] [SelfDualDaggerPROP D] :
    DaggerPROPFunctor BrauerPROP D where
  toPROPFunctor := elim D.toPROP
  map_dagger {m n} d := by
    let G : PROPFunctor BrauerPROP.toPROP D.toPROP :=
      { map := fun {a b} f => D.dagger ((elim D.toPROP).map (BrauerPROP.dagger f))
        map_id := fun k => by
          rw [BrauerPROP.dagger_id, (elim D.toPROP).map_id, D.dagger_id]
        map_comp := fun f g => by
          rw [BrauerPROP.dagger_comp, (elim D.toPROP).map_comp, D.dagger_comp]
        map_tensor := fun f g => by
          rw [BrauerPROP.dagger_tensor, (elim D.toPROP).map_tensor, D.dagger_tensor]
        map_braid := fun a b => by
          rw [BrauerPROP.dagger_braid, (elim D.toPROP).map_braid, D.dagger_braid] }
    have hG : G = elim D.toPROP := by
      apply elim_unique D.toPROP G
      · change D.dagger ((elim D.toPROP).map BrauerDiagram.cup.dagger) =
          SelfDualPROP.cup (P := D.toPROP)
        rw [BrauerDiagram.dagger_cup, elim_cap, SelfDualDaggerPROP.dagger_cap_eq]
      · change D.dagger ((elim D.toPROP).map BrauerDiagram.cap.dagger) =
          SelfDualPROP.cap (P := D.toPROP)
        have hcap_dag : BrauerDiagram.cap.dagger = BrauerDiagram.cup :=
          SelfDualDaggerPROP.dagger_cap_eq (D := BrauerPROP)
        rw [hcap_dag, elim_cup, SelfDualDaggerPROP.dagger_cup_eq]
    have hGd := congrArg (fun H : PROPFunctor BrauerPROP.toPROP D.toPROP => H.map d) hG
    change D.dagger ((elim D.toPROP).map (BrauerPROP.dagger d)) = (elim D.toPROP).map d at hGd
    have hdag := congrArg D.dagger hGd
    rw [D.dagger_dagger] at hdag
    exact hdag

end BrauerPROP

end CoherenceTheorems


