/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Scalable
public import CoherenceTheorems.Algebra.Frobenius

/-!
# Scalable Thick-Wire Phased Spiders

This file extracts the phased-spider combinators on `ScalableObj P` for any
`PhaseFrobInPROP G P`:
* `Scalable.thickSpider`: parallel 1-to-1 phase spider `F.phase (α 0) ⊗ ... ⊗ F.phase (α (n - 1))`
  on a thick wire of width `n`.
* `Scalable.thickSpider_zero`: zero phase vector gives the identity on `⟨[n]⟩`.
* `Scalable.thickSpider_comp`: sequential composition adds phase vectors pointwise.
* `Scalable.thickSpider_divide`: concatenated phase vectors slide across `Scalable.divide`.
* `Scalable.thickSpider_const`: constant phase vector agrees with `Scalable.thickMap`.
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

end CoherenceTheorems
