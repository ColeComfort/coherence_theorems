/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Scalable
public import CoherenceTheorems.Algebra.Frobenius

/-!
# Scalable Thick-Wire Phased and Frobenius Spiders

This file extracts the thick-wire spider combinators for PROPs:
* `Scalable.thickSpider`: parallel 1-to-1 phase spider `F.phase (α 0) ⊗ ... ⊗ F.phase (α (n - 1))`
  on a thick wire of width `n`, with `thickSpider_zero`, `thickSpider_comp`, `thickSpider_divide`,
  and `thickSpider_const`.
* `SpecialCommFrobInPROP.thickMul`, `thickUnit`, `thickComul`, `thickCounit`, `thickMergeN`,
  `thickSplitN`, `thickSpider`: width-`w` Frobenius combinators aligning with `SelfDualPROP.cupN`
  and `SelfDualPROP.capN` (`thickCup_eq_cupN`, `thickCap_eq_capN`) and reducing to monochrome
  spiders at `w = 1` (`thickMul_one`, `thickUnit_one`, `thickComul_one`, `thickCounit_one`,
  `thickSpider_one`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace CoherenceTheorems

namespace Scalable

/-! ### Thick-Wire Phased Spiders (via `PhaseFrobInPROP`) -/

section PhasedSpiders

/-- Parallel 1-to-1 phase spider `F.phase (α 0) ⊗ ... ⊗ F.phase (α (n - 1))` on a thick wire
of width `n`. -/
def thickSpider {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) {n : ℕ}
    (α : Fin n → G) : (⟨[n]⟩ : ScalableObj P) ⟶ ⟨[n]⟩ :=
  homCast (sum_singleton' n).symm (sum_singleton' n).symm (F.tensorPhase n α)

@[simp]
theorem thickSpider_zero {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (n : ℕ) :
    thickSpider F (0 : Fin n → G) = 𝟙 (⟨[n]⟩ : ScalableObj P) := by
  unfold thickSpider
  change homCast (sum_singleton' n).symm (sum_singleton' n).symm
      (F.tensorPhase n (fun _ => 0)) =
    P.id ([n] : List ℕ).sum
  rw [F.tensorPhase_zero, PermPROP.homCast_id]

/-- Sequential composition of thick-wire phase spiders adds their phase vectors pointwise. -/
@[simp]
theorem thickSpider_comp {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {n : ℕ} (α β : Fin n → G) :
    thickSpider F α ≫ thickSpider F β = thickSpider F (α + β) := by
  change P.comp
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (F.tensorPhase n α))
      (homCast (sum_singleton' n).symm (sum_singleton' n).symm (F.tensorPhase n β)) =
    homCast (sum_singleton' n).symm (sum_singleton' n).symm
      (F.tensorPhase n (fun i => α i + β i))
  rw [PermPROP.homCast_comp, F.tensorPhase_add]

/-- A thick-wire phase spider on concatenated phases slides across a divider. -/
theorem thickSpider_divide {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (α : Fin m → G) (β : Fin n → G) :
    thickSpider F (Fin.addCases α β) ≫ (divide P m n).hom =
      (divide P m n).hom ≫ (thickSpider F α ⊗ₘ thickSpider F β) := by
  apply toObjHom_injective
  rw [toObjHom_comp, toObjHom_comp, toObjHom_divide, toObjHom_tensorHom]
  unfold thickSpider
  rw [toObjHom_homCast, toObjHom_homCast, toObjHom_homCast, eqToHom_tensorHom_both]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have happ : ((F.tensorPhase m α : (⟨m⟩ : P.Obj) ⟶ ⟨m⟩) ⊗ₘ
      (F.tensorPhase n β : (⟨n⟩ : P.Obj) ⟶ ⟨n⟩)) =
      eqToHom (PROP.obj_ext P rfl : ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨m + n⟩) ≫
        (F.tensorPhase (m + n) (Fin.addCases α β) : (⟨m + n⟩ : P.Obj) ⟶ ⟨m + n⟩) ≫
        eqToHom (PROP.obj_ext P rfl : (⟨m + n⟩ : P.Obj) = ⟨m⟩ ⊗ ⟨n⟩) := by
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact (F.tensorPhase_append m n α β).symm
  have happ' := congrArg (fun k =>
    eqToHom (PROP.obj_ext P (sum_singleton' (m + n)) :
      (⟨([m + n] : List ℕ).sum⟩ : P.Obj) = (⟨m⟩ : P.Obj) ⊗ ⟨n⟩) ≫
    k ≫
    eqToHom (PROP.obj_ext P (sum_pair m n).symm :
      ((⟨m⟩ : P.Obj) ⊗ ⟨n⟩) = ⟨([m, n] : List ℕ).sum⟩)) happ.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc] using happ'

/-- Constant-phase thick spider coincides with `thickMap P (F.phase g) n`. -/
theorem thickSpider_const {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (g : G) (n : ℕ) :
    thickSpider F (fun _ : Fin n => g) = thickMap P (F.phase g) n := by
  unfold thickSpider thickMap
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [PhaseFrobInPROP.tensorPhase, iterTensor]
    rw [ih]

end PhasedSpiders

end Scalable

/-! ### Thick-Wire Frobenius Spiders (via `SpecialCommFrobInPROP`) -/

namespace SpecialCommFrobInPROP

section ThickFrobenius

variable {P : PROP.{u}}

/-- Iterated `w`-fold parallel tensor of binary multiplication `F.μ : 2 ⟶ 1`, merging adjacent
pairs `(2i, 2i + 1) ↦ i`. -/
def iterMul (F : SpecialCommFrobInPROP P) : (w : ℕ) → P.Hom (w + w) w
  | 0 => P.id 0
  | w + 1 =>
    homCast (by omega : (w + w) + 2 = (w + 1) + (w + 1)) rfl
      (P.tensor (iterMul F w) F.μ)

/-- Iterated `w`-fold parallel tensor of unit `F.η : 0 ⟶ 1`. -/
def iterUnit (F : SpecialCommFrobInPROP P) : (w : ℕ) → P.Hom 0 w
  | 0 => P.id 0
  | w + 1 => homCast (Nat.add_zero 0) rfl (P.tensor (iterUnit F w) F.η)

/-- Iterated `w`-fold parallel tensor of binary comultiplication `F.δ : 1 ⟶ 2`, splitting wire `i`
into adjacent pair `(2i, 2i + 1)`. -/
def iterComul (F : SpecialCommFrobInPROP P) : (w : ℕ) → P.Hom w (w + w)
  | 0 => P.id 0
  | w + 1 =>
    homCast rfl (by omega : (w + w) + 2 = (w + 1) + (w + 1))
      (P.tensor (iterComul F w) F.δ)

/-- Iterated `w`-fold parallel tensor of counit `F.ε : 1 ⟶ 0`. -/
def iterCounit (F : SpecialCommFrobInPROP P) : (w : ℕ) → P.Hom w 0
  | 0 => P.id 0
  | w + 1 => homCast rfl (Nat.add_zero 0) (P.tensor (iterCounit F w) F.ε)

/-- Thick-wire multiplication `(w + w) ⟶ w`, merging wire `i` with wire `w + i`. -/
def thickMul (F : SpecialCommFrobInPROP P) (w : ℕ) : P.Hom (w + w) w :=
  P.comp (PermPROP.permHom P (SelfDualPROP.interleavePerm w).symm) (F.iterMul w)

/-- Thick-wire unit `0 ⟶ w`. -/
def thickUnit (F : SpecialCommFrobInPROP P) (w : ℕ) : P.Hom 0 w :=
  F.iterUnit w

/-- Thick-wire comultiplication `w ⟶ (w + w)`, splitting wire `i` to `(i, w + i)`. -/
def thickComul (F : SpecialCommFrobInPROP P) (w : ℕ) : P.Hom w (w + w) :=
  P.comp (F.iterComul w) (PermPROP.permHom P (SelfDualPROP.interleavePerm w))

/-- Thick-wire counit `w ⟶ 0`. -/
def thickCounit (F : SpecialCommFrobInPROP P) (w : ℕ) : P.Hom w 0 :=
  F.iterCounit w

/-- Iterated `k`-ary merge `k * w ⟶ w` on a thick wire of width `w`. -/
def thickMergeN (F : SpecialCommFrobInPROP P) (w : ℕ) : (k : ℕ) → P.Hom (k * w) w
  | 0 => homCast (Nat.zero_mul w).symm rfl (F.thickUnit w)
  | k + 1 =>
    homCast (Nat.succ_mul k w).symm rfl
      (P.comp (P.tensor (thickMergeN F w k) (P.id w)) (F.thickMul w))

/-- Iterated `k`-ary split `w ⟶ k * w` on a thick wire of width `w`. -/
def thickSplitN (F : SpecialCommFrobInPROP P) (w : ℕ) : (k : ℕ) → P.Hom w (k * w)
  | 0 => homCast rfl (Nat.zero_mul w).symm (F.thickCounit w)
  | k + 1 =>
    homCast rfl (Nat.succ_mul k w).symm
      (P.comp (F.thickComul w) (P.tensor (thickSplitN F w k) (P.id w)))

/-- Thick-wire `(m, n)` spider `m * w ⟶ n * w`: merge `m` thick wires of width `w` and split into
`n` thick wires of width `w`. -/
def thickSpider (F : SpecialCommFrobInPROP P) (w m n : ℕ) : P.Hom (m * w) (n * w) :=
  P.comp (F.thickMergeN w m) (F.thickSplitN w n)

private theorem interleavePerm_zero :
    SelfDualPROP.interleavePerm 0 = Equiv.refl (Fin 0) := by
  ext x; exact x.elim0

private theorem interleavePerm_one :
    SelfDualPROP.interleavePerm 1 = Equiv.refl (Fin 2) := by
  ext x
  simp only [SelfDualPROP.interleavePerm, Equiv.coe_fn_mk, Equiv.refl_apply]
  fin_cases x <;> rfl

@[simp]
theorem thickUnit_zero (F : SpecialCommFrobInPROP P) : F.thickUnit 0 = P.id 0 := rfl

@[simp]
theorem thickCounit_zero (F : SpecialCommFrobInPROP P) : F.thickCounit 0 = P.id 0 := rfl

@[simp]
theorem thickMul_zero (F : SpecialCommFrobInPROP P) : F.thickMul 0 = P.id 0 := by
  unfold thickMul iterMul
  rw [interleavePerm_zero, Equiv.refl_symm, PermPROP.permHom_refl, P.id_comp]

@[simp]
theorem thickComul_zero (F : SpecialCommFrobInPROP P) : F.thickComul 0 = P.id 0 := by
  unfold thickComul iterComul
  rw [interleavePerm_zero, PermPROP.permHom_refl, P.id_comp]

@[simp]
theorem thickUnit_one (F : SpecialCommFrobInPROP P) : F.thickUnit 1 = F.η := by
  change homCast (Nat.add_zero 0) rfl (P.tensor (P.id 0) F.η) = F.η
  simpa only [homCast_rfl] using P.tensor_zero_left F.η

@[simp]
theorem thickCounit_one (F : SpecialCommFrobInPROP P) : F.thickCounit 1 = F.ε := by
  change homCast rfl (Nat.add_zero 0) (P.tensor (P.id 0) F.ε) = F.ε
  simpa only [homCast_rfl] using P.tensor_zero_left F.ε

@[simp]
theorem thickMul_one (F : SpecialCommFrobInPROP P) : F.thickMul 1 = F.μ := by
  unfold thickMul
  rw [interleavePerm_one, Equiv.refl_symm, PermPROP.permHom_refl, P.id_comp]
  change homCast _ rfl (P.tensor (P.id 0) F.μ) = F.μ
  simpa only [homCast_rfl] using P.tensor_zero_left F.μ

@[simp]
theorem thickComul_one (F : SpecialCommFrobInPROP P) : F.thickComul 1 = F.δ := by
  unfold thickComul
  rw [interleavePerm_one, PermPROP.permHom_refl, P.comp_id]
  change homCast rfl _ (P.tensor (P.id 0) F.δ) = F.δ
  simpa only [homCast_rfl] using P.tensor_zero_left F.δ

theorem thickMergeN_one (F : SpecialCommFrobInPROP P) (k : ℕ) :
    F.thickMergeN 1 k = homCast (Nat.mul_one k).symm rfl (F.toCommMonInPROP.mergeN k) := by
  induction k with
  | zero =>
    change homCast _ rfl (F.thickUnit 1) = homCast _ rfl F.η
    rw [thickUnit_one]
  | succ k ih =>
    change homCast (Nat.succ_mul k 1).symm rfl
        (P.comp (P.tensor (F.thickMergeN 1 k) (P.id 1)) (F.thickMul 1)) =
      homCast (Nat.mul_one (k + 1)).symm rfl
        (P.comp (P.tensor (F.toCommMonInPROP.mergeN k) (P.id 1)) F.μ)
    rw [ih, thickMul_one, PermPROP.homCast_tensor_left]
    have hμ : F.μ = homCast rfl rfl F.μ := rfl
    conv_lhs => rw [hμ, PermPROP.homCast_comp, homCast_trans]

theorem thickSplitN_one (F : SpecialCommFrobInPROP P) (k : ℕ) :
    F.thickSplitN 1 k = homCast rfl (Nat.mul_one k).symm (splitN F.toCommComonInPROP k) := by
  induction k with
  | zero =>
    change homCast rfl _ (F.thickCounit 1) = homCast rfl _ F.ε
    rw [thickCounit_one]
  | succ k ih =>
    change homCast rfl (Nat.succ_mul k 1).symm
        (P.comp (F.thickComul 1) (P.tensor (F.thickSplitN 1 k) (P.id 1))) =
      homCast rfl (Nat.mul_one (k + 1)).symm
        (P.comp F.δ (P.tensor (splitN F.toCommComonInPROP k) (P.id 1)))
    rw [ih, thickComul_one, PermPROP.homCast_tensor_left]
    have hδ : F.δ = homCast rfl rfl F.δ := rfl
    conv_lhs => rw [hδ, PermPROP.homCast_comp, homCast_trans]

/-- At width `w = 1`, `thickSpider F 1 m n` agrees with the monochrome spider `F.spider m n`. -/
theorem thickSpider_one (F : SpecialCommFrobInPROP P) (m n : ℕ) :
    F.thickSpider 1 m n = homCast (Nat.mul_one m).symm (Nat.mul_one n).symm (F.spider m n) := by
  unfold thickSpider spider
  rw [thickMergeN_one, thickSplitN_one, PermPROP.homCast_comp]

private theorem iterUnit_comp_iterComul (F : SpecialCommFrobInPROP P) (w : ℕ) :
    letI := F.toSelfDualPROP
    P.comp (F.iterUnit w) (F.iterComul w) = SelfDualPROP.cups P w := by
  let _ := F.toSelfDualPROP
  induction w with
  | zero => exact P.id_comp (P.id 0)
  | succ w ih =>
    change P.comp (homCast (Nat.add_zero 0) rfl (P.tensor (F.iterUnit w) F.η))
        (homCast rfl (by omega : (w + w) + 2 = (w + 1) + (w + 1))
          (P.tensor (F.iterComul w) F.δ)) =
      homCast (Nat.add_zero 0) (by omega : (w + w) + 2 = (w + 1) + (w + 1))
        (P.tensor (SelfDualPROP.cups P w) (P.comp F.η F.δ))
    rw [PermPROP.homCast_comp, P.tensor_comp, ih]

private theorem iterMul_comp_iterCounit (F : SpecialCommFrobInPROP P) (w : ℕ) :
    letI := F.toSelfDualPROP
    P.comp (F.iterMul w) (F.iterCounit w) = SelfDualPROP.caps P w := by
  let _ := F.toSelfDualPROP
  induction w with
  | zero => exact P.id_comp (P.id 0)
  | succ w ih =>
    change P.comp
        (homCast (by omega : (w + w) + 2 = (w + 1) + (w + 1)) rfl
          (P.tensor (F.iterMul w) F.μ))
        (homCast rfl (Nat.add_zero 0) (P.tensor (F.iterCounit w) F.ε)) =
      homCast (by omega : (w + w) + 2 = (w + 1) + (w + 1)) (Nat.add_zero 0)
        (P.tensor (SelfDualPROP.caps P w) (P.comp F.μ F.ε))
    rw [PermPROP.homCast_comp, P.tensor_comp, ih]

/-- Thick-wire cup `thickUnit w ≫ thickComul w` equals `SelfDualPROP.cupN P w`. -/
theorem thickCup_eq_cupN (F : SpecialCommFrobInPROP P) (w : ℕ) :
    letI := F.toSelfDualPROP
    P.comp (F.thickUnit w) (F.thickComul w) = SelfDualPROP.cupN P w := by
  let _ := F.toSelfDualPROP
  unfold thickUnit thickComul SelfDualPROP.cupN
  rw [← P.assoc, iterUnit_comp_iterComul]

/-- Thick-wire cap `thickMul w ≫ thickCounit w` equals `SelfDualPROP.capN P w`. -/
theorem thickCap_eq_capN (F : SpecialCommFrobInPROP P) (w : ℕ) :
    letI := F.toSelfDualPROP
    P.comp (F.thickMul w) (F.thickCounit w) = SelfDualPROP.capN P w := by
  let _ := F.toSelfDualPROP
  unfold thickMul thickCounit SelfDualPROP.capN
  rw [P.assoc, iterMul_comp_iterCounit]

end ThickFrobenius

end SpecialCommFrobInPROP

end CoherenceTheorems
