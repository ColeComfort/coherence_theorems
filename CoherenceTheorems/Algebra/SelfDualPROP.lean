/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Coherence.PermPROP

/-!
# Self-Dual (Dagger) PROPs

Lightweight interface for monochrome self-dual compact closed PROPs (`SelfDualPROP`,
`SelfDualDaggerPROP`), parallel cups/caps, scalar loop powers, hyperoctahedral invariance,
and bidirectional bridges with `SelfDualCompactCategory` / `SelfDualDaggerCompactCategory`.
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


namespace SelfDualPROP

/-- Build a `SelfDualPROP P` from a `SelfDualCompactCategory P.Obj` instance. -/
@[instance_reducible]
def ofObj (P : PROP.{u}) [SelfDualCompactCategory P.Obj] : SelfDualPROP P where
  cup := SelfDualCompactCategory.cup (⟨1⟩ : P.Obj)
  cap := SelfDualCompactCategory.cap (⟨1⟩ : P.Obj)
  cup_cap := by
    have h := SelfDualCompactCategory.cup_cap (⟨1⟩ : P.Obj)
    simp only [PROP.associator_eqToIso, PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso,
      eqToIso.inv, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  cap_cup := by
    have h := SelfDualCompactCategory.cap_cup (⟨1⟩ : P.Obj)
    simp only [PROP.associator_eqToIso, PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso,
      eqToIso.inv, eqToIso.hom, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  cup_symm := SelfDualCompactCategory.cup_symm (⟨1⟩ : P.Obj)

end SelfDualPROP

namespace SelfDualDaggerPROP

/-- Build a `SelfDualDaggerPROP D` from a `SelfDualDaggerCompactCategory D.toPROP.Obj` instance. -/
theorem ofObj (D : DaggerPROP.{u}) [SelfDualCompactCategory D.toPROP.Obj]
    [SelfDualDaggerCompactCategory D.toPROP.Obj] :
    let _ : SelfDualPROP D.toPROP := SelfDualPROP.ofObj D.toPROP
    SelfDualDaggerPROP D :=
  let _ : SelfDualPROP D.toPROP := SelfDualPROP.ofObj D.toPROP
  { dagger_cup := SelfDualDaggerCompactCategory.dagger_cup (⟨1⟩ : D.toPROP.Obj) }

end SelfDualDaggerPROP

end CoherenceTheorems
