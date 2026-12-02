/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.FinSetPROP
public import CoherenceTheorems.Coherence.ComposingPROPs
public import CoherenceTheorems.Coherence.CospanFinSet
public import Mathlib.Algebra.Group.PUnit

/-!
# `DecoratedCospanPROP G` and Phase-Spider Coherence

For any commutative monoid of phases `(G : Type) [AddCommMonoid G]` (e.g. `PUnit`, `ℕ`, `ZMod 4`,
`ZMod 8`, `ℝ`, `AddCircle`), this file formalizes:

* `PhaseFrobInPROP G P`: a special commutative Frobenius algebra in a PROP `P` equipped with
  1-to-1 phase gates `phase : G → P.Hom 1 1` satisfying `phase 0 = id 1`,
  `phase g₁ ≫ phase g₂ = phase (g₁ + g₂)`, and `(phase g ⊗ id 1) ≫ μ = μ ≫ phase g`, together
  with derived comultiplication sliding (`phase_comul_left`, `phase_comul_right`) and phase
  spiders `spider g m n`.
* `FinSetDecPROP G : PROP.{0}`: finite-set morphisms `Fin m → Fin n` decorated with vertex phases
  `Fin n → G`, composed by function composition and fiberwise summation of phases in `G`, with
  universal property `FinSetDecPROP.elim` and `FinSetDecPROP.elim_unique`.
* `DecoratedCospanPROP G : PROP.{0}`: isomorphism classes of phase-decorated cospans
  `(k, f : Fin m → Fin k, g : Fin n → Fin k, φ : Fin k → G)` composed by finite pushout and
  fiberwise phase summation in `G`, built via Lack's *Composing PROPs*
  (`ComposePROP (FinSetDecPROP G) FinSetOpPROP decCospanDistLaw`).
* **Phase-Spider Coherence**: `DecoratedCospanPROP.elim` and `DecoratedCospanPROP.elim_unique`,
  and the concrete **phase-spider fusion** corollary
  `phase_spider_fusion : 0 < k →`
  `P.comp (F.spider g₁ m k) (F.spider g₂ k n) = F.spider (g₁ + g₂) m n`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Phase-Labeled Special Commutative Frobenius Algebras -/

/-- A special commutative Frobenius algebra in a PROP `P` equipped with a commutative monoid `G`
of 1-to-1 phase gates `phase g : P.Hom 1 1` sliding through multiplication. -/
structure PhaseFrobInPROP (G : Type) [AddCommMonoid G] (P : PROP.{u})
    extends SpecialCommFrobInPROP P where
  /-- Phase gate `1 ⟶ 1` labeled by `g : G`. -/
  phase : G → P.Hom 1 1
  /-- Zero phase is the identity wire: `phase 0 = id 1`. -/
  phase_zero : phase 0 = P.id 1
  /-- Phase composition is addition in `G`: `phase g₁ ≫ phase g₂ = phase (g₁ + g₂)`. -/
  phase_add : ∀ g₁ g₂ : G, P.comp (phase g₁) (phase g₂) = phase (g₁ + g₂)
  /-- Phase slides through left leg of multiplication: `(phase g ⊗ id 1) ≫ μ = μ ≫ phase g`. -/
  phase_mul : ∀ g : G, P.comp (P.tensor (phase g) (P.id 1)) μ = P.comp μ (phase g)

namespace PhaseFrobInPROP

variable {G : Type} [AddCommMonoid G] {P : PROP.{u}}

/-- Phase slides through the right leg of multiplication: `(id 1 ⊗ phase g) ≫ μ = μ ≫ phase g`. -/
theorem phase_mul_right (F : PhaseFrobInPROP G P) (g : G) :
    P.comp (P.tensor (P.id 1) (F.phase g)) F.μ = P.comp F.μ (F.phase g) := by
  calc
    P.comp (P.tensor (P.id 1) (F.phase g)) F.μ
      = P.comp (P.tensor (P.id 1) (F.phase g)) (P.comp (P.braid 1 1) F.μ) := by
        rw [F.mul_comm]
    _ = P.comp (P.comp (P.tensor (P.id 1) (F.phase g)) (P.braid 1 1)) F.μ := by
        rw [P.assoc]
    _ = P.comp (P.comp (P.braid 1 1) (P.tensor (F.phase g) (P.id 1))) F.μ := by
        rw [P.braid_natural]
    _ = P.comp (P.braid 1 1) (P.comp (P.tensor (F.phase g) (P.id 1)) F.μ) := by
        rw [P.assoc]
    _ = P.comp (P.braid 1 1) (P.comp F.μ (F.phase g)) := by
        rw [F.phase_mul]
    _ = P.comp (P.comp (P.braid 1 1) F.μ) (F.phase g) := by
        rw [P.assoc]
    _ = P.comp F.μ (F.phase g) := by
        rw [F.mul_comm]

/-- Helper: `phase g = ((η ≫ phase g) ⊗ id 1) ≫ μ`. -/
private theorem phase_eq_unit_mul (F : PhaseFrobInPROP G P) (g : G) :
    F.phase g = P.comp (P.tensor (P.comp F.η (F.phase g)) (P.id 1)) F.μ := by
  calc
    F.phase g = P.comp (P.id 1) (F.phase g) := (P.id_comp _).symm
    _ = P.comp (P.comp (P.tensor F.η (P.id 1)) F.μ) (F.phase g) := by rw [F.unit_left]
    _ = P.comp (P.tensor F.η (P.id 1)) (P.comp F.μ (F.phase g)) := P.assoc _ _ _
    _ = P.comp (P.tensor F.η (P.id 1)) (P.comp (P.tensor (F.phase g) (P.id 1)) F.μ) := by
        rw [F.phase_mul]
    _ = P.comp (P.comp (P.tensor F.η (P.id 1)) (P.tensor (F.phase g) (P.id 1))) F.μ :=
        (P.assoc _ _ _).symm
    _ = P.comp (P.tensor (P.comp F.η (F.phase g)) (P.id 1)) F.μ := by
        rw [P.tensor_comp, P.id_comp]

/-- Derived phase sliding through left leg of comultiplication:
`δ ≫ (phase g ⊗ id 1) = phase g ≫ δ`. -/
theorem phase_comul_left (F : PhaseFrobInPROP G P) (g : G) :
    P.comp F.δ (P.tensor (F.phase g) (P.id 1)) = P.comp (F.phase g) F.δ := by
  let a : P.Hom 0 1 := P.comp F.η (F.phase g)
  have ha : F.phase g = P.comp (P.tensor a (P.id 1)) F.μ := phase_eq_unit_mul F g
  have hinter : P.comp (P.tensor a (P.id 1)) (P.tensor (P.id 1) F.δ : P.Hom 2 3) =
      P.comp F.δ (P.tensor (P.tensor a (P.id 1) : P.Hom 1 2) (P.id 1) : P.Hom 2 3) := by
    have h1 : P.comp (P.tensor a (P.id 1)) (P.tensor (P.id 1) F.δ : P.Hom 2 3) =
        P.tensor a F.δ := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    have h2 : P.comp (P.tensor (P.id 0) F.δ) (P.tensor a (P.id 2)) = P.tensor a F.δ := by
      rw [P.tensor_comp, P.id_comp, P.comp_id]
    have hzl : (P.tensor (P.id 0) F.δ : P.Hom 1 2) = F.δ := by
      simpa only [homCast_rfl] using P.tensor_zero_left F.δ
    have hassoc : (P.tensor (P.tensor a (P.id 1) : P.Hom 1 2) (P.id 1) : P.Hom 2 3) =
        P.tensor a (P.id 2) := by
      have h := P.tensor_assoc a (P.id 1) (P.id 1)
      rw [P.tensor_id] at h
      simpa only [homCast_rfl] using h
    rw [h1, ← h2, hzl, hassoc]
  calc
    P.comp F.δ (P.tensor (F.phase g) (P.id 1))
      = P.comp F.δ (P.tensor (P.comp (P.tensor a (P.id 1)) F.μ) (P.id 1)) := by rw [ha]
    _ = P.comp F.δ (P.comp (P.tensor (P.tensor a (P.id 1) : P.Hom 1 2) (P.id 1) : P.Hom 2 3)
          (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        rw [P.tensor_comp, P.id_comp]
    _ = P.comp (P.comp F.δ (P.tensor (P.tensor a (P.id 1) : P.Hom 1 2) (P.id 1) : P.Hom 2 3))
          (P.tensor F.μ (P.id 1) : P.Hom 3 2) := (P.assoc _ _ _).symm
    _ = P.comp (P.comp (P.tensor a (P.id 1)) (P.tensor (P.id 1) F.δ : P.Hom 2 3))
          (P.tensor F.μ (P.id 1) : P.Hom 3 2) := by rw [← hinter]
    _ = P.comp (P.tensor a (P.id 1))
          (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2)) :=
        P.assoc _ _ _
    _ = P.comp (P.tensor a (P.id 1)) (P.comp F.μ F.δ) := by
        rw [F.toSpecialCommFrobInPROP.frob_right]
    _ = P.comp (P.comp (P.tensor a (P.id 1)) F.μ) F.δ := (P.assoc _ _ _).symm
    _ = P.comp (F.phase g) F.δ := by rw [← ha]

/-- Derived phase sliding through right leg of comultiplication:
`δ ≫ (id 1 ⊗ phase g) = phase g ≫ δ`. -/
theorem phase_comul_right (F : PhaseFrobInPROP G P) (g : G) :
    P.comp F.δ (P.tensor (P.id 1) (F.phase g)) = P.comp (F.phase g) F.δ := by
  calc
    P.comp F.δ (P.tensor (P.id 1) (F.phase g))
      = P.comp (P.comp F.δ (P.braid 1 1)) (P.tensor (P.id 1) (F.phase g)) := by rw [F.comul_comm]
    _ = P.comp F.δ (P.comp (P.braid 1 1) (P.tensor (P.id 1) (F.phase g))) := P.assoc _ _ _
    _ = P.comp F.δ (P.comp (P.tensor (F.phase g) (P.id 1)) (P.braid 1 1)) := by
        rw [← P.braid_natural]
    _ = P.comp (P.comp F.δ (P.tensor (F.phase g) (P.id 1))) (P.braid 1 1) := (P.assoc _ _ _).symm
    _ = P.comp (P.comp (F.phase g) F.δ) (P.braid 1 1) := by rw [F.phase_comul_left]
    _ = P.comp (F.phase g) (P.comp F.δ (P.braid 1 1)) := P.assoc _ _ _
    _ = P.comp (F.phase g) F.δ := by rw [F.comul_comm]

/-- Phase-labeled `(m, n)` spider `m ⟶ n`: merge `m` wires, apply `phase g`, split into `n`. -/
def spider (F : PhaseFrobInPROP G P) (g : G) (m n : ℕ) : P.Hom m n :=
  P.comp (FinSetPROP.mergeN F.toCommMonInPROP m)
    (P.comp (F.phase g) (SpecialCommFrobInPROP.splitN F.toCommComonInPROP n))

/-- Phase-labeled disconnected closed bone `0 ⟶ 0`: `η ≫ phase g ≫ ε`. -/
def bone (F : PhaseFrobInPROP G P) (g : G) : P.Hom 0 0 :=
  F.spider g 0 0

theorem spider_zero_phase (F : PhaseFrobInPROP G P) (m n : ℕ) :
    F.spider 0 m n = F.toSpecialCommFrobInPROP.spider m n := by
  unfold spider SpecialCommFrobInPROP.spider
  rw [F.phase_zero, P.id_comp]

theorem spider_one_one (F : PhaseFrobInPROP G P) (g : G) :
    F.spider g 1 1 = F.phase g := by
  unfold spider
  rw [FinSetPROP.mergeN_one, SpecialCommFrobInPROP.splitN_one, P.comp_id, P.id_comp]

/-- View `F` in `P.op` (reversing `μ ↔ δ`, `η ↔ ε`, keeping `phase g`). -/
def toOp (F : PhaseFrobInPROP G P) : PhaseFrobInPROP G P.op where
  toCommMonInPROP := F.toCommComonInPROP.toOp
  toCommComonInPROP :=
    { δ := F.μ
      ε := F.η
      comul_assoc := F.mul_assoc
      counit_left := F.unit_left
      counit_right := F.unit_right
      comul_comm := F.mul_comm }
  frob_left := F.frob_right
  special := F.special
  phase := F.phase
  phase_zero := F.phase_zero
  phase_add g₁ g₂ := by
    change P.comp (F.phase g₂) (F.phase g₁) = F.phase (g₁ + g₂)
    rw [F.phase_add, add_comm]
  phase_mul g := F.phase_comul_left g

end PhaseFrobInPROP

/-- Any unphased `SpecialCommFrobInPROP P` is canonically a `PhaseFrobInPROP PUnit P`. -/
def SpecialCommFrobInPROP.toPhaseFrobUnit {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    PhaseFrobInPROP PUnit P where
  toSpecialCommFrobInPROP := F
  phase _ := P.id 1
  phase_zero := rfl
  phase_add _ _ := P.id_comp (P.id 1)
  phase_mul _ := by rw [P.tensor_id, P.id_comp, P.comp_id]

/-! ### `FinSetDecPROP G`: Phase-Decorated Finite Functions -/

section FinSetDec

variable (G : Type) [AddCommMonoid G]

/-- Fiberwise sum of a vertex labeling `φ : Fin m → G` along `f : Fin m → Fin n`. -/
def fiberSum {G : Type} [AddCommMonoid G] {m n : ℕ} (f : Fin m → Fin n) (φ : Fin m → G) :
    Fin n → G :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), φ x

theorem fiberSum_zero {G : Type} [AddCommMonoid G] {m n : ℕ} (f : Fin m → Fin n) :
    fiberSum f (fun _ => (0 : G)) = fun _ => 0 := by
  funext y
  simp [fiberSum]

theorem fiberSum_add {G : Type} [AddCommMonoid G] {m n : ℕ} (f : Fin m → Fin n)
    (φ₁ φ₂ : Fin m → G) :
    fiberSum f (fun x => φ₁ x + φ₂ x) = fun y => fiberSum f φ₁ y + fiberSum f φ₂ y := by
  funext y
  simp [fiberSum, Finset.sum_add_distrib]

theorem fiberSum_id {G : Type} [AddCommMonoid G] {n : ℕ} (φ : Fin n → G) :
    fiberSum (id : Fin n → Fin n) φ = φ := by
  funext y
  simp only [fiberSum, id_eq]
  rw [Finset.sum_eq_single y]
  · intro x hx hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact absurd hx hxy
  · intro h
    exfalso
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)

theorem fiberSum_equiv {G : Type} [AddCommMonoid G] {m n : ℕ} (e : Fin m ≃ Fin n)
    (φ : Fin m → G) (y : Fin n) :
    fiberSum (e : Fin m → Fin n) φ y = φ (e.symm y) := by
  dsimp only [fiberSum]
  rw [Finset.sum_eq_single (e.symm y)]
  · intro x hx hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact absurd (e.injective (by rw [hx, Equiv.apply_symm_apply])) hne
  · intro h
    exfalso
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Equiv.apply_symm_apply e y⟩)

theorem fiberSum_comp {G : Type} [AddCommMonoid G] {l m n : ℕ}
    (f₁ : Fin l → Fin m) (f₂ : Fin m → Fin n) (φ : Fin l → G) :
    fiberSum f₂ (fiberSum f₁ φ) = fiberSum (f₂ ∘ f₁) φ := by
  funext z
  dsimp only [fiberSum]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨y, hy, hx⟩ => hx ▸ hy, fun h => ⟨f₁ x, h, rfl⟩⟩
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)

/-- Helper for `fiberSum_tensor` left branch cleanly via `Fin.castAdd`. -/
theorem fiberSum_tensor_castAdd {G : Type} [AddCommMonoid G] {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (φ₁ : Fin m₁ → G) (φ₂ : Fin m₂ → G)
    (y₁ : Fin n₁) :
    fiberSum (finFunTensor f₁ f₂) (Fin.addCases φ₁ φ₂) (Fin.castAdd n₂ y₁) =
      fiberSum f₁ φ₁ y₁ := by
  dsimp only [fiberSum]
  symm
  refine Finset.sum_nbij (Fin.castAdd m₂) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [finFunTensor_apply_castAdd, ha]
  · intro a₁ _ a₂ _ h
    exact Fin.castAdd_injective m₁ m₂ h
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    revert hx
    refine Fin.addCases (fun a hx => ?_) (fun b hx => ?_) x
    · simp only [finFunTensor_apply_castAdd] at hx
      exact ⟨a, Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Fin.castAdd_injective n₁ n₂ hx⟩), rfl⟩
    · simp only [finFunTensor_apply_natAdd] at hx
      have := congrArg Fin.val hx; simp at this; omega
  · intro a _
    simp only [Fin.addCases_left]

theorem fiberSum_tensor {G : Type} [AddCommMonoid G] {m₁ n₁ m₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin n₁) (f₂ : Fin m₂ → Fin n₂) (φ₁ : Fin m₁ → G) (φ₂ : Fin m₂ → G) :
    fiberSum (finFunTensor f₁ f₂) (Fin.addCases φ₁ φ₂) =
      Fin.addCases (fiberSum f₁ φ₁) (fiberSum f₂ φ₂) := by
  funext y
  refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y
  · simp only [Fin.addCases_left, fiberSum_tensor_castAdd]
  · simp only [Fin.addCases_right, fiberSum]
    symm
    refine Finset.sum_nbij (Fin.natAdd m₁) ?_ ?_ ?_ ?_
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rw [finFunTensor_apply_natAdd, hb]
    · intro b₁ _ b₂ _ h
      exact Fin.natAdd_injective m₂ m₁ h
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      revert hx
      refine Fin.addCases (fun a hx => ?_) (fun b hx => ?_) x
      · simp only [finFunTensor_apply_castAdd] at hx
        have := congrArg Fin.val hx; simp at this; omega
      · simp only [finFunTensor_apply_natAdd] at hx
        exact ⟨b, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Fin.natAdd_injective n₂ n₁ hx⟩), rfl⟩
    · intro b _
      simp only [Fin.addCases_right]

/-- **The PROP `FinSetDecPROP G`** of finite-set functions `Fin m → Fin n` decorated with
codomain phases `Fin n → G`. -/
def FinSetDecPROP (G : Type) [AddCommMonoid G] : PROP.{0} where
  Hom m n := (Fin m → Fin n) × (Fin n → G)
  id n := (id, fun _ => 0)
  comp p₁ p₂ := (p₂.1 ∘ p₁.1, fun y => p₂.2 y + fiberSum p₂.1 p₁.2 y)
  tensor p₁ p₂ := (finFunTensor p₁.1 p₂.1, Fin.addCases p₁.2 p₂.2)
  braid m n := (finEquivBraid m n, fun _ => 0)
  id_comp p := by
    refine Prod.ext rfl ?_
    funext x; simp [fiberSum_zero]
  comp_id p := by
    refine Prod.ext rfl ?_
    funext x; simp [fiberSum_id]
  assoc p₁ p₂ p₃ := by
    refine Prod.ext rfl ?_
    funext x; simp only [fiberSum_add, fiberSum_comp, add_assoc]
  tensor_id m n := by
    refine Prod.ext (FinSetPROP.tensor_id m n) ?_
    funext x
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) x
  tensor_comp p₁ q₁ p₂ q₂ := by
    refine Prod.ext (FinSetPROP.tensor_comp p₁.1 q₁.1 p₂.1 q₂.1) ?_
    funext x
    rw [fiberSum_tensor]
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) x
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} p₁ p₂ p₃ := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (p : (Fin a₁ → Fin b₁) × (Fin b₁ → G)),
        homCast (Hom := fun u v => (Fin u → Fin v) × (Fin v → G)) ha hb p =
          (homCast (Hom := fun u v => Fin u → Fin v) ha hb p.1,
           fun y => p.2 (Fin.cast hb.symm y)) := by
      rintro _ _ _ _ rfl rfl ⟨f, φ⟩; rfl
    rw [hcast]
    refine Prod.ext (FinSetPROP.tensor_assoc p₁.1 p₂.1 p₃.1) ?_
    funext y
    dsimp only
    refine Fin.addCases (fun y₁ => ?_) (fun y₂₃ => ?_) y
    · have h : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.castAdd (n₂ + n₃) y₁) =
          Fin.castAdd n₃ (Fin.castAdd n₂ y₁) := by apply Fin.ext; simp
      rw [h]; simp only [Fin.addCases_left]
    · refine Fin.addCases (fun y₂ => ?_) (fun y₃ => ?_) y₂₃
      · have h : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.castAdd n₃ y₂)) =
            Fin.castAdd n₃ (Fin.natAdd n₁ y₂) := by apply Fin.ext; simp
        rw [h]; simp only [Fin.addCases_left, Fin.addCases_right]
      · have h : Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm (Fin.natAdd n₁ (Fin.natAdd n₂ y₃)) =
            Fin.natAdd (n₁ + n₂) y₃ := by apply Fin.ext; simp [Nat.add_assoc]
        rw [h]; simp only [Fin.addCases_right]
  tensor_zero_left {m n} p := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (q : (Fin a₁ → Fin b₁) × (Fin b₁ → G)),
        homCast (Hom := fun u v => (Fin u → Fin v) × (Fin v → G)) ha hb q =
          (homCast (Hom := fun u v => Fin u → Fin v) ha hb q.1,
           fun y => q.2 (Fin.cast hb.symm y)) := by
      rintro _ _ _ _ rfl rfl ⟨f, φ⟩; rfl
    rw [hcast]
    refine Prod.ext (FinSetPROP.tensor_zero_left p.1) ?_
    funext y
    dsimp only
    have h : Fin.cast (Nat.zero_add n).symm y = Fin.natAdd 0 y := by apply Fin.ext; simp
    rw [h]; simp only [Fin.addCases_right]
  tensor_zero_right {m n} p := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (q : (Fin a₁ → Fin b₁) × (Fin b₁ → G)),
        homCast (Hom := fun u v => (Fin u → Fin v) × (Fin v → G)) ha hb q =
          (homCast (Hom := fun u v => Fin u → Fin v) ha hb q.1,
           fun y => q.2 (Fin.cast hb.symm y)) := by
      rintro _ _ _ _ rfl rfl ⟨f, φ⟩; rfl
    rw [hcast]
    refine Prod.ext (FinSetPROP.tensor_zero_right p.1) ?_
    funext y
    dsimp only
    have h : Fin.cast (Nat.add_zero n).symm y = Fin.castAdd 0 y := by apply Fin.ext; simp
    rw [h]; simp only [Fin.addCases_left]
  braid_natural {m₁ n₁ m₂ n₂} p₁ p₂ := by
    refine Prod.ext (FinSetPROP.braid_natural p₁.1 p₂.1) ?_
    funext y
    simp only [zero_add, fiberSum_zero, add_zero]
    rw [fiberSum_equiv]
    refine Fin.addCases (fun y₂ => ?_) (fun y₁ => ?_) y
    · have h : (finEquivBraid n₁ n₂).symm (Fin.castAdd n₁ y₂) = Fin.natAdd n₁ y₂ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_natAdd]
      rw [h]; simp only [Fin.addCases_left, Fin.addCases_right]
    · have h : (finEquivBraid n₁ n₂).symm (Fin.natAdd n₂ y₁) = Fin.castAdd n₂ y₁ := by
        apply (finEquivBraid n₁ n₂).injective
        rw [Equiv.apply_symm_apply, finEquivBraid_apply_castAdd]
      rw [h]; simp only [Fin.addCases_left, Fin.addCases_right]
  braid_symm m n := by
    refine Prod.ext (FinSetPROP.braid_symm m n) ?_
    funext y; simp [fiberSum_zero]
  braid_hexagon m n k := by
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (q : (Fin a₁ → Fin b₁) × (Fin b₁ → G)),
        homCast (Hom := fun u v => (Fin u → Fin v) × (Fin v → G)) ha hb q =
          (homCast (Hom := fun u v => Fin u → Fin v) ha hb q.1,
           fun y => q.2 (Fin.cast hb.symm y)) := by
      rintro _ _ _ _ rfl rfl ⟨f, φ⟩; rfl
    rw [hcast, hcast]
    refine Prod.ext (FinSetPROP.braid_hexagon m n k) ?_
    funext y
    have hz1 : (Fin.addCases (fun _ : Fin n => (0 : G)) (fun _ : Fin (k + m) => (0 : G))) =
        fun _ => 0 := by
      funext x; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) x
    have hz2 : (Fin.addCases (fun _ : Fin (n + m) => (0 : G)) (fun _ : Fin k => (0 : G))) =
        fun _ => 0 := by
      funext x; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) x
    simp [hz1, hz2, fiberSum_zero]

/-- Explicit constructor for `(FinSetDecPROP G).Hom m n` that stays well-typed at `implicit`
transparency. -/
def FinSetDecPROP.mk {G : Type} [AddCommMonoid G] {m n : ℕ}
    (f : Fin m → Fin n) (φ : Fin n → G) : (FinSetDecPROP G).Hom m n :=
  (f, φ)

theorem permPROP_elim_finSetDecPROP_map {G : Type} [AddCommMonoid G] {m n : ℕ} (e : Fin m ≃ Fin n) :
    PermPROP.elimMap (FinSetDecPROP G) e = FinSetDecPROP.mk (e : Fin m → Fin n) (fun _ => 0) := by
  let F : PROPFunctor PermPROP (FinSetDecPROP G) :=
    { map := fun {a b} e' =>
        let e'' : Fin a ≃ Fin b := e'
        FinSetDecPROP.mk (e'' : Fin a → Fin b) (fun _ => 0)
      map_id := fun _ => rfl
      map_comp := fun {a b c} e₁ e₂ => by
        let e₂' : Fin b ≃ Fin c := e₂
        refine Prod.ext rfl ?_
        funext y
        change (0 : G) = 0 + fiberSum (e₂' : Fin b → Fin c) (fun _ => 0) y
        simp [fiberSum_zero]
      map_tensor := fun {a₁ b₁ a₂ b₂} e₁ e₂ => by
        let e₁' : Fin a₁ ≃ Fin b₁ := e₁
        let e₂' : Fin a₂ ≃ Fin b₂ := e₂
        refine Prod.ext ?_ ?_
        · funext x
          change finEquivTensor e₁' e₂' x = finFunTensor (e₁' : Fin a₁ → Fin b₁) e₂' x
          refine Fin.addCases (fun i => ?_) (fun j => ?_) x
          · simp [finEquivTensor_apply_castAdd, finFunTensor_apply_castAdd]
          · simp [finEquivTensor_apply_natAdd, finFunTensor_apply_natAdd]
        · funext y
          change (0 : G) = Fin.addCases (fun _ : Fin b₁ => (0 : G)) (fun _ : Fin b₂ => (0 : G)) y
          refine Fin.addCases (fun _ => by simp) (fun _ => by simp) y
      map_braid := fun _ _ => rfl }
  have hF : F = PermPROP.elim (FinSetDecPROP G) := PermPROP.elim_unique (FinSetDecPROP G) F
  exact (congrArg (fun H : PROPFunctor PermPROP (FinSetDecPROP G) => H.map e) hF).symm

/-- Canonical zero-phase inclusion `FinSetPROP ⟶ FinSetDecPROP G`. -/
def finSetToDec (G : Type) [AddCommMonoid G] : PROPFunctor FinSetPROP (FinSetDecPROP G) where
  map f := FinSetDecPROP.mk f (fun _ => 0)
  map_id _ := rfl
  map_comp {a b c} _ f₂ := by
    let f₂' : Fin b → Fin c := f₂
    refine Prod.ext rfl ?_
    funext y
    change (0 : G) = 0 + fiberSum f₂' (fun _ => 0) y
    simp [fiberSum_zero]
  map_tensor {a₁ b₁ a₂ b₂} _ _ := by
    refine Prod.ext rfl ?_
    funext y
    change (0 : G) = Fin.addCases (fun _ : Fin b₁ => (0 : G)) (fun _ : Fin b₂ => (0 : G)) y
    refine Fin.addCases (fun _ => by simp) (fun _ => by simp) y
  map_braid _ _ := rfl

/-- Tensor product of `n` phase gates `F.phase (φ 0) ⊗ ... ⊗ F.phase (φ (n - 1))`. -/
def tensorPhase {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    ∀ (n : ℕ), (Fin n → G) → P.Hom n n
  | 0, _ => P.id 0
  | n + 1, φ => P.tensor (tensorPhase F n (fun i => φ i.castSucc)) (F.phase (φ (Fin.last n)))

theorem tensorPhase_zero {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (n : ℕ) : tensorPhase F n (fun _ => 0) = P.id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [tensorPhase]
    rw [ih, F.phase_zero, P.tensor_id]

theorem tensorPhase_add {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (n : ℕ) (φ₁ φ₂ : Fin n → G) :
    P.comp (tensorPhase F n φ₁) (tensorPhase F n φ₂) =
      tensorPhase F n (fun i => φ₁ i + φ₂ i) := by
  induction n with
  | zero => exact P.id_comp (P.id 0)
  | succ n ih =>
    dsimp only [tensorPhase]
    rw [P.tensor_comp, ih, F.phase_add]

theorem tensorPhase_append {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (m n : ℕ) (φ₁ : Fin m → G) (φ₂ : Fin n → G) :
    tensorPhase F (m + n) (Fin.addCases φ₁ φ₂) =
      P.tensor (tensorPhase F m φ₁) (tensorPhase F n φ₂) := by
  induction n with
  | zero =>
    have hz : (Fin.addCases (m := m) (n := 0) φ₁ φ₂ : Fin (m + 0) → G) = φ₁ := by
      funext i; exact Fin.addCases_left i
    change tensorPhase F m (Fin.addCases (m := m) (n := 0) φ₁ φ₂) =
      P.tensor (tensorPhase F m φ₁) (P.id 0)
    rw [hz]
    have hzr := P.tensor_zero_right (tensorPhase F m φ₁)
    simpa only [homCast_rfl] using hzr.symm
  | succ n ih =>
    dsimp only [tensorPhase]
    change P.tensor
        (tensorPhase F (m + n)
          (fun i : Fin (m + n) => Fin.addCases (m := m) (n := n + 1) φ₁ φ₂ i.castSucc))
        (F.phase (Fin.addCases (m := m) (n := n + 1) φ₁ φ₂ (Fin.last (m + n)))) = _
    have hL : (fun i : Fin (m + n) => Fin.addCases (m := m) (n := n + 1) φ₁ φ₂ i.castSucc) =
        Fin.addCases (m := m) (n := n) φ₁ (fun j : Fin n => φ₂ j.castSucc) := by
      funext x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · have h : (Fin.castAdd n a).castSucc = Fin.castAdd (n + 1) a := by apply Fin.ext; simp
        rw [h, Fin.addCases_left, Fin.addCases_left]
      · have h : (Fin.natAdd m b).castSucc = Fin.natAdd m b.castSucc := by apply Fin.ext; simp
        rw [h, Fin.addCases_right, Fin.addCases_right]
    have hR : Fin.addCases (m := m) (n := n + 1) φ₁ φ₂ (Fin.last (m + n)) = φ₂ (Fin.last n) := by
      have : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := by apply Fin.ext; simp
      rw [this, Fin.addCases_right]
    rw [hL, hR, ih]
    simpa only [homCast_rfl] using P.tensor_assoc (tensorPhase F m φ₁)
      (tensorPhase F n (fun j => φ₂ j.castSucc)) (F.phase (φ₂ (Fin.last n)))

private theorem tensorPhase_adjSwap_core {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (a b : ℕ) (φ : Fin ((a + (1 + 1)) + b) → G) :
    let sw : Equiv.Perm (Fin ((a + (1 + 1)) + b)) :=
      finEquivTensor (finEquivTensor (Equiv.refl (Fin a)) (finEquivBraid 1 1)) (Equiv.refl (Fin b))
    P.comp (tensorPhase F ((a + (1 + 1)) + b) φ) (PermPROP.elimMap P sw) =
      P.comp (PermPROP.elimMap P sw)
        (tensorPhase F ((a + (1 + 1)) + b) (fun y => φ (sw.symm y))) := by
  intro sw
  let φL : Fin a → G := fun i => φ (Fin.castAdd b (Fin.castAdd (1 + 1) i))
  let g₀ : G := φ (Fin.castAdd b (Fin.natAdd a (Fin.castAdd 1 0)))
  let g₁ : G := φ (Fin.castAdd b (Fin.natAdd a (Fin.natAdd 1 0)))
  let φR : Fin b → G := fun j => φ (Fin.natAdd (a + (1 + 1)) j)
  have hφ : φ = Fin.addCases (m := a + (1 + 1)) (n := b)
      (Fin.addCases (m := a) (n := 1 + 1) φL
        (Fin.addCases (m := 1) (n := 1) (fun _ => g₀) (fun _ => g₁))) φR := by
    funext x
    refine Fin.addCases (fun x₁₂ => ?_) (fun x₃ => ?_) x
    · refine Fin.addCases (fun x₁ => ?_) (fun x₂ => ?_) x₁₂
      · simp only [Fin.addCases_left, φL]
      · refine Fin.addCases (fun u => ?_) (fun v => ?_) x₂
        · have hu := Fin.eq_zero u; subst hu
          simp only [Fin.addCases_left, Fin.addCases_right, g₀]
        · have hv := Fin.eq_zero v; subst hv
          simp only [Fin.addCases_left, Fin.addCases_right, g₁]
    · simp only [Fin.addCases_right, φR]
  have hφ' : (fun y => φ (sw.symm y)) = Fin.addCases (m := a + (1 + 1)) (n := b)
      (Fin.addCases (m := a) (n := 1 + 1) φL
        (Fin.addCases (m := 1) (n := 1) (fun _ => g₁) (fun _ => g₀))) φR := by
    funext y
    refine Fin.addCases (fun y₁₂ => ?_) (fun y₃ => ?_) y
    · refine Fin.addCases (fun y₁ => ?_) (fun y₂ => ?_) y₁₂
      · have h : sw.symm (Fin.castAdd b (Fin.castAdd (1 + 1) y₁)) =
            Fin.castAdd b (Fin.castAdd (1 + 1) y₁) := by
          apply sw.injective
          rw [Equiv.apply_symm_apply]
          simp only [sw, finEquivTensor_apply_castAdd, Equiv.refl_apply]
        rw [h]; simp only [Fin.addCases_left, φL]
      · refine Fin.addCases (fun u => ?_) (fun v => ?_) y₂
        · have hu := Fin.eq_zero u; subst hu
          have h : sw.symm (Fin.castAdd b (Fin.natAdd a (Fin.castAdd 1 0))) =
              Fin.castAdd b (Fin.natAdd a (Fin.natAdd 1 0)) := by
            apply sw.injective
            rw [Equiv.apply_symm_apply]
            simp only [sw, finEquivTensor_apply_castAdd, finEquivTensor_apply_natAdd,
              finEquivBraid_apply_natAdd]
          rw [h]; simp only [Fin.addCases_left, Fin.addCases_right, g₁]
        · have hv := Fin.eq_zero v; subst hv
          have h : sw.symm (Fin.castAdd b (Fin.natAdd a (Fin.natAdd 1 0))) =
              Fin.castAdd b (Fin.natAdd a (Fin.castAdd 1 0)) := by
            apply sw.injective
            rw [Equiv.apply_symm_apply]
            simp only [sw, finEquivTensor_apply_castAdd, finEquivTensor_apply_natAdd,
              finEquivBraid_apply_castAdd]
          rw [h]; simp only [Fin.addCases_left, Fin.addCases_right, g₀]
    · have h : sw.symm (Fin.natAdd (a + (1 + 1)) y₃) = Fin.natAdd (a + (1 + 1)) y₃ := by
        apply sw.injective
        rw [Equiv.apply_symm_apply]
        simp only [sw, finEquivTensor_apply_natAdd, Equiv.refl_apply]
      rw [h]; simp only [Fin.addCases_right, φR]
  have htp1 : ∀ g : G, tensorPhase F 1 (fun _ => g) = F.phase g := by
    intro g
    dsimp only [tensorPhase]
    simpa only [homCast_rfl] using P.tensor_zero_left (F.phase g)
  have hadj : PermPROP.elimMap P sw =
      P.tensor (P.tensor (P.id a) (P.braid 1 1)) (P.id b) := by
    dsimp only [sw]
    rw [permElimMap_tensor, permElimMap_tensor, permElimMap_refl, permElimMap_refl,
      permElimMap_braid]
  rw [hφ', hadj]
  conv_lhs => rw [hφ]
  rw [tensorPhase_append, tensorPhase_append, tensorPhase_append, tensorPhase_append,
    tensorPhase_append, tensorPhase_append, htp1, htp1, P.tensor_comp, P.tensor_comp,
    P.tensor_comp, P.tensor_comp, P.comp_id, P.id_comp, P.comp_id, P.id_comp,
    P.braid_natural]

theorem tensorPhase_perm {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    {m n : ℕ} (e : Fin m ≃ Fin n) (φ : Fin m → G) :
    P.comp (tensorPhase F m φ) (PermPROP.elimMap P e) =
      P.comp (PermPROP.elimMap P e) (tensorPhase F n (fun y => φ (e.symm y))) := by
  have heq : m = n := by simpa using Fintype.card_congr e
  subst heq
  revert φ
  refine PermPROP.perm_induction_adjSwap
    (fun (σ : Equiv.Perm (Fin m)) => ∀ φ : Fin m → G,
      P.comp (tensorPhase F m φ) (PermPROP.elimMap P σ) =
        P.comp (PermPROP.elimMap P σ) (tensorPhase F m (fun y => φ (σ.symm y))))
    (fun φ => by rw [permElimMap_refl, P.comp_id, P.id_comp]; rfl)
    (fun τ i hi ih φ => by
      have hadj : ∀ ψ : Fin m → G,
          P.comp (tensorPhase F m ψ) (PermPROP.elimMap P (PermPROP.adjSwapPerm m i hi)) =
            P.comp (PermPROP.elimMap P (PermPROP.adjSwapPerm m i hi))
              (tensorPhase F m (fun y => ψ ((PermPROP.adjSwapPerm m i hi).symm y))) := by
        intro ψ
        generalize hb : m - (i + 2) = b
        have hm : (i + (1 + 1)) + b = m := by omega
        subst hm
        have heq_sw : PermPROP.adjSwapPerm ((i + (1 + 1)) + b) i hi =
            finEquivTensor (finEquivTensor (Equiv.refl (Fin i)) (finEquivBraid 1 1))
              (Equiv.refl (Fin b)) := by
          apply Equiv.ext; intro x; apply Fin.ext
          rw [PermPROP.adjSwapPerm_apply_val]
          simp only [finEquivTensor_apply_val, Equiv.refl_apply, finEquivBraid_apply_val]
          split_ifs <;> omega
        rw [heq_sw]
        exact tensorPhase_adjSwap_core F i b ψ
      rw [permElimMap_trans, ← P.assoc, ih, P.assoc, hadj, ← P.assoc]
      rfl)
    e

/-- Phase gates slide forward through any `FinSetPROP` morphism by summing phases fiberwise. -/
theorem tensorPhase_comp_finSet {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (f : FinSetPROP.Hom m n) (φ : Fin m → G) :
    P.comp (tensorPhase F m φ) ((FinSetPROP.elim F.toCommMonInPROP).map f) =
      P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f) (tensorPhase F n (fiberSum f φ)) := by
  set FM := FinSetPROP.elim F.toCommMonInPROP
  revert φ
  refine FinSetPROP.induction_gen
    (fun {a b} f' => ∀ φ : Fin a → G,
      P.comp (tensorPhase F a φ) (FM.map f') =
        P.comp (FM.map f') (tensorPhase F b (fiberSum f' φ)))
    (fun e φ => by
      have he : FM.map (e : Fin _ → Fin _) = PermPROP.elimMap P e :=
        FinSetPROP.elimMap_perm F.toCommMonInPROP e
      have hfs : fiberSum (e : Fin _ → Fin _) φ = fun y => φ (e.symm y) := by
        funext y; exact fiberSum_equiv e φ y
      rw [he, hfs]
      exact tensorPhase_perm F e φ)
    (fun φ => by
      rw [FinSetPROP.elim_map_merge2]
      have htp1 : ∀ g : G, tensorPhase F 1 (fun _ => g) = F.phase g := by
        intro g; dsimp only [tensorPhase]
        simpa only [homCast_rfl] using P.tensor_zero_left (F.phase g)
      have htp2 : tensorPhase F 2 φ = P.tensor (F.phase (φ 0)) (F.phase (φ 1)) := by
        change P.tensor (P.tensor (P.id 0) (F.phase (φ 0))) (F.phase (φ 1)) =
          P.tensor (F.phase (φ 0)) (F.phase (φ 1))
        rw [show (P.tensor (P.id 0) (F.phase (φ 0)) : P.Hom 1 1) = F.phase (φ 0) by
          simpa only [homCast_rfl] using P.tensor_zero_left (F.phase (φ 0))]
      have hfs : fiberSum FinSetPROP.merge2 φ = fun _ => φ 0 + φ 1 := by
        funext y
        have hy := Fin.eq_zero y; subst hy
        simp [fiberSum, FinSetPROP.merge2, Fin.sum_univ_two]
      rw [htp2, hfs, htp1]
      calc
        P.comp (P.tensor (F.phase (φ 0)) (F.phase (φ 1))) F.μ
          = P.comp (P.comp (P.tensor (F.phase (φ 0)) (P.id 1)) (P.tensor (P.id 1) (F.phase (φ 1))))
              F.μ := by rw [P.tensor_comp, P.comp_id, P.id_comp]
        _ = P.comp (P.tensor (F.phase (φ 0)) (P.id 1))
              (P.comp (P.tensor (P.id 1) (F.phase (φ 1))) F.μ) := P.assoc _ _ _
        _ = P.comp (P.tensor (F.phase (φ 0)) (P.id 1)) (P.comp F.μ (F.phase (φ 1))) := by
            rw [F.phase_mul_right]
        _ = P.comp (P.comp (P.tensor (F.phase (φ 0)) (P.id 1)) F.μ) (F.phase (φ 1)) :=
            (P.assoc _ _ _).symm
        _ = P.comp (P.comp F.μ (F.phase (φ 0))) (F.phase (φ 1)) := by rw [F.phase_mul]
        _ = P.comp F.μ (P.comp (F.phase (φ 0)) (F.phase (φ 1))) := P.assoc _ _ _
        _ = P.comp F.μ (F.phase (φ 0 + φ 1)) := by rw [F.phase_add])
    (fun φ => by
      rw [FinSetPROP.elim_map_unit0]
      have hfs : fiberSum FinSetPROP.unit0 φ = fun _ => 0 := by
        funext y; simp [fiberSum]
      rw [hfs, tensorPhase_zero, P.comp_id]
      exact P.id_comp F.η)
    (fun {l a b} {f₁ f₂} ih₁ ih₂ φ => by
      let f₁' : Fin l → Fin a := f₁
      let f₂' : Fin a → Fin b := f₂
      rw [FM.map_comp, ← P.assoc, ih₁, P.assoc, ih₂, ← P.assoc]
      congr 2
      exact fiberSum_comp f₁' f₂' φ)
    (fun {m₁ n₁ m₂ n₂} {f₁ f₂} ih₁ ih₂ φ => by
      let f₁' : Fin m₁ → Fin n₁ := f₁
      let f₂' : Fin m₂ → Fin n₂ := f₂
      let φ₁ : Fin m₁ → G := fun i => φ (Fin.castAdd m₂ i)
      let φ₂ : Fin m₂ → G := fun j => φ (Fin.natAdd m₁ j)
      have hφ : φ = Fin.addCases φ₁ φ₂ := by
        funext x; refine Fin.addCases (fun _ => by simp [φ₁]) (fun _ => by simp [φ₂]) x
      rw [hφ, tensorPhase_append, FM.map_tensor, P.tensor_comp, ih₁, ih₂, ← P.tensor_comp,
        ← tensorPhase_append]
      congr 2
      exact (fiberSum_tensor f₁' f₂' φ₁ φ₂).symm)
    f

private theorem tensorPhase_toOp {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (n : ℕ) (φ : Fin n → G) :
    tensorPhase F.toOp n φ = tensorPhase F n φ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [tensorPhase]
    change P.tensor (tensorPhase F.toOp n (fun i => φ i.castSucc)) (F.phase (φ (Fin.last n))) = _
    rw [ih]

/-- Dual phase sliding: phase gates slide backward through any `FinSetOpPROP` morphism by summing
phases fiberwise. -/
theorem finSetOp_comp_tensorPhase {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m n : ℕ} (g : FinSetOpPROP.Hom m n) (φ : Fin n → G) :
    P.comp ((FinSetOpPROP.elim F.toCommComonInPROP).map g) (tensorPhase F n φ) =
      P.comp (tensorPhase F m (fiberSum g φ)) ((FinSetOpPROP.elim F.toCommComonInPROP).map g) := by
  have h := tensorPhase_comp_finSet F.toOp g φ
  rw [tensorPhase_toOp, tensorPhase_toOp] at h
  exact h

/-- **Universal Property of `FinSetDecPROP G`**: canonical `PROPFunctor (FinSetDecPROP G) P`
induced by any `PhaseFrobInPROP G P`. -/
noncomputable def FinSetDecPROP.elim {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) : PROPFunctor (FinSetDecPROP G) P where
  map p := P.comp ((FinSetPROP.elim F.toCommMonInPROP).map p.1) (tensorPhase F _ p.2)
  map_id n := by
    change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id n))
      (tensorPhase F n (fun _ => 0)) = P.id n
    rw [(FinSetPROP.elim _).map_id, tensorPhase_zero, P.id_comp]
  map_comp {m n k} p₁ p₂ := by
    let f₁ : FinSetPROP.Hom m n := p₁.1
    let φ₁ : Fin n → G := p₁.2
    let f₂ : FinSetPROP.Hom n k := p₂.1
    let f₂' : Fin n → Fin k := f₂
    let φ₂ : Fin k → G := p₂.2
    change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.comp f₁ f₂))
        (tensorPhase F k (fun y => φ₂ y + fiberSum f₂' φ₁ y)) =
      P.comp (P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f₁) (tensorPhase F n φ₁))
        (P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f₂) (tensorPhase F k φ₂))
    rw [(FinSetPROP.elim _).map_comp, P.assoc,
      P.assoc ((FinSetPROP.elim F.toCommMonInPROP).map f₁), ← P.assoc (tensorPhase F n φ₁),
      tensorPhase_comp_finSet F f₂ φ₁, P.assoc]
    congr 2
    rw [tensorPhase_add]
    congr 1
    funext y
    exact add_comm _ _
  map_tensor {m₁ n₁ m₂ n₂} p₁ p₂ := by
    let f₁ : FinSetPROP.Hom m₁ n₁ := p₁.1
    let φ₁ : Fin n₁ → G := p₁.2
    let f₂ : FinSetPROP.Hom m₂ n₂ := p₂.1
    let φ₂ : Fin n₂ → G := p₂.2
    change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.tensor f₁ f₂))
        (tensorPhase F (n₁ + n₂) (Fin.addCases φ₁ φ₂)) =
      P.tensor (P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f₁) (tensorPhase F n₁ φ₁))
        (P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f₂) (tensorPhase F n₂ φ₂))
    rw [(FinSetPROP.elim _).map_tensor, tensorPhase_append, P.tensor_comp]
  map_braid m n := by
    change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.braid m n))
      (tensorPhase F (n + m) (fun _ => 0)) = P.braid m n
    rw [(FinSetPROP.elim _).map_braid, tensorPhase_zero, P.comp_id]

/-- Generator phase gate `1 ⟶ 1` in `FinSetDecPROP G`. -/
def FinSetDecPROP.phaseGen {G : Type} [AddCommMonoid G] (g : G) :
    (FinSetDecPROP G).Hom 1 1 :=
  FinSetDecPROP.mk id (fun _ => g)

theorem FinSetDecPROP.elim_map_phaseGen {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (g : G) :
    (FinSetDecPROP.elim F).map (FinSetDecPROP.phaseGen g) = F.phase g := by
  change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id 1))
    (P.tensor (P.id 0) (F.phase g)) = F.phase g
  rw [(FinSetPROP.elim _).map_id, P.id_comp]
  simpa only [homCast_rfl] using P.tensor_zero_left (F.phase g)

theorem FinSetDecPROP.elim_unique {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (H : PROPFunctor (FinSetDecPROP G) P)
    (hμ : H.map (FinSetDecPROP.mk FinSetPROP.merge2 (fun _ => 0)) = F.μ)
    (hη : H.map (FinSetDecPROP.mk FinSetPROP.unit0 (fun _ => 0)) = F.η)
    (hph : ∀ g : G, H.map (FinSetDecPROP.phaseGen g) = F.phase g) :
    H = FinSetDecPROP.elim F := by
  have hbase : (finSetToDec G).comp H = FinSetPROP.elim F.toCommMonInPROP :=
    FinSetPROP.elim_unique F.toCommMonInPROP ((finSetToDec G).comp H) hμ hη
  have htp : ∀ (n : ℕ) (φ : Fin n → G), H.map (FinSetDecPROP.mk id φ) = tensorPhase F n φ := by
    intro n
    induction n with
    | zero =>
      intro φ
      have h0 : FinSetDecPROP.mk (id : Fin 0 → Fin 0) φ = (FinSetDecPROP G).id 0 :=
        Prod.ext rfl (funext fun x => x.elim0)
      rw [h0, H.map_id]; rfl
    | succ n ih =>
      intro φ
      have hfac : FinSetDecPROP.mk (id : Fin (n + 1) → Fin (n + 1)) φ =
          (FinSetDecPROP G).tensor (FinSetDecPROP.mk id (fun i : Fin n => φ i.castSucc))
            (FinSetDecPROP.phaseGen (φ (Fin.last n))) := by
        refine Prod.ext ?_ ?_
        · funext x
          change x = finFunTensor (id : Fin n → Fin n) (id : Fin 1 → Fin 1) x
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp [finFunTensor_apply_castAdd]
          · have hb := Fin.eq_zero b; subst hb; simp [finFunTensor_apply_natAdd]
        · funext x
          change φ x =
            Fin.addCases (fun i : Fin n => φ i.castSucc) (fun _ : Fin 1 => φ (Fin.last n)) x
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp only [Fin.addCases_left]; rfl
          · have hb := Fin.eq_zero b; subst hb
            simp only [Fin.addCases_right]
            exact congrArg φ (Fin.ext (by simp))
      rw [hfac, H.map_tensor, ih, hph]
      rfl
  ext m n p
  let f : FinSetPROP.Hom m n := p.1
  let φ : Fin n → G := p.2
  have hfac : p = (FinSetDecPROP G).comp ((finSetToDec G).map f) (FinSetDecPROP.mk id φ) := by
    refine Prod.ext rfl ?_
    funext y
    change φ y = φ y + fiberSum id (fun _ => (0 : G)) y
    simp [fiberSum_zero]
  conv_lhs => rw [hfac, H.map_comp]
  have hf : H.map ((finSetToDec G).map f) = (FinSetPROP.elim F.toCommMonInPROP).map f :=
    congrArg (fun K : PROPFunctor FinSetPROP P => K.map f) hbase
  rw [hf, htp]
  rfl

end FinSetDec

/-! ### Phase-Decorated Pushout Distributive Law and `DecoratedCospanPROP G` -/

section DecoratedCospans

variable {G : Type} [AddCommMonoid G]

/-- Helper: `ComposeHom.sound` specialized to `FinSetDecPROP G` and `FinSetOpPROP`. -/
theorem decCospan_sound {m k₁ k₂ n : ℕ} (e : Fin k₁ ≃ Fin k₂)
    {f₁ : Fin m → Fin k₁} {f₂ : Fin m → Fin k₂}
    {φ₁ : Fin k₁ → G} {φ₂ : Fin k₂ → G}
    {g₁ : Fin n → Fin k₁} {g₂ : Fin n → Fin k₂}
    (hf : ∀ i : Fin m, e (f₁ i) = f₂ i)
    (hφ : ∀ z : Fin k₂, φ₁ (e.symm z) = φ₂ z)
    (hg : ∀ j : Fin n, e (g₁ j) = g₂ j) :
    ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk f₁ φ₁) g₁ =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk f₂ φ₂) g₂ := by
  refine ComposeHom.sound e ?_ ?_
  · change (FinSetDecPROP G).comp (FinSetDecPROP.mk f₁ φ₁)
        (PermPROP.elimMap (FinSetDecPROP G) e) = FinSetDecPROP.mk f₂ φ₂
    rw [permPROP_elim_finSetDecPROP_map]
    refine Prod.ext (funext hf) ?_
    funext z
    change (0 : G) + fiberSum (e : Fin k₁ → Fin k₂) φ₁ z = φ₂ z
    simp only [zero_add, fiberSum_equiv, hφ]
  · change FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) g₂ = g₁
    rw [permPROP_elim_finSetOpPROP_map]
    funext j
    change e.symm (g₂ j) = g₁ j
    rw [← hg j, Equiv.symm_apply_apply]

/-- Helper: `ComposeHom.exact` specialized to `FinSetDecPROP G` and `FinSetOpPROP`. -/
theorem decCospan_exact {m k₁ k₂ n : ℕ}
    {f₁ : Fin m → Fin k₁} {f₂ : Fin m → Fin k₂}
    {φ₁ : Fin k₁ → G} {φ₂ : Fin k₂ → G}
    {g₁ : Fin n → Fin k₁} {g₂ : Fin n → Fin k₂}
    (h : ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk f₁ φ₁) g₁ =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk f₂ φ₂) g₂) :
    ∃ e : Fin k₁ ≃ Fin k₂,
      (∀ i : Fin m, e (f₁ i) = f₂ i) ∧
      (∀ z : Fin k₁, φ₂ (e z) = φ₁ z) ∧
      (∀ j : Fin n, e (g₁ j) = g₂ j) := by
  obtain ⟨e, hf, hg⟩ := ComposeHom.exact h
  change (FinSetDecPROP G).comp (FinSetDecPROP.mk f₁ φ₁)
      (PermPROP.elimMap (FinSetDecPROP G) e) = FinSetDecPROP.mk f₂ φ₂ at hf
  rw [permPROP_elim_finSetDecPROP_map] at hf
  change FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e) g₂ = g₁ at hg
  rw [permPROP_elim_finSetOpPROP_map] at hg
  refine ⟨e, fun i => congrFun (congrArg Prod.fst hf) i, ?_, ?_⟩
  · intro z
    have hz : (0 : G) + fiberSum (e : Fin k₁ → Fin k₂) φ₁ (e z) = φ₂ (e z) :=
      congrFun (congrArg Prod.snd hf) (e z)
    simp only [zero_add, fiberSum_equiv, Equiv.symm_apply_apply] at hz
    exact hz.symm
  · intro j
    have hj : e.symm (g₂ j) = g₁ j := congrFun hg j
    rw [← hj, Equiv.apply_symm_apply]

/-- Pushout distributive law `swap` for phase-decorated cospans: takes the pushout `(p, q)` of
`(g, f)` and pushes the phases `φ : Fin n → G` forward along `q` by fiberwise summation. -/
noncomputable def decCospanSwap {m k n : ℕ}
    (g : FinSetOpPROP.Hom m k) (fp : (FinSetDecPROP G).Hom k n) :
    ComposeHom (FinSetDecPROP G) FinSetOpPROP m n :=
  let g' : Fin k → Fin m := g
  let f' : Fin k → Fin n := fp.1
  let e : Pushout g' f' ≃ Fin (Fintype.card (Pushout g' f')) := Fintype.equivFin (Pushout g' f')
  let p : Fin m → Fin (Fintype.card (Pushout g' f')) := fun i => e (pushoutInl g' f' i)
  let q : Fin n → Fin (Fintype.card (Pushout g' f')) := fun j => e (pushoutInr g' f' j)
  ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
    (FinSetDecPROP.mk p (fiberSum q fp.2)) q

/-- Any pushout cocone `(p, q)` of `(g, f)` decorated by `fiberSum q φ` equals
`decCospanSwap g (FinSetDecPROP.mk f φ)`. -/
theorem mk_eq_decCospanSwap_of_isPushout {m k n r : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : Fin k → Fin n) (φ : Fin n → G)
    (p : Fin m → Fin r) (q : Fin n → Fin r)
    (h : IsPushout g f p q) :
    ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        (FinSetDecPROP.mk p (fiberSum q φ)) q =
      decCospanSwap g (FinSetDecPROP.mk f φ) := by
  let g' : Fin k → Fin m := g
  have hc : ComposeHom.mk (P := FinSetPROP) (Q := FinSetOpPROP) p q = cospanSwap g f :=
    mk_eq_cospanSwap_of_isPushout g f p q h
  obtain ⟨e, hp, hq⟩ := cospan_exact hc
  refine decCospan_sound e hp ?_ hq
  intro z
  have hq' : (fun j => e (q j)) = fun j => Fintype.equivFin (Pushout g' f) (pushoutInr g' f j) :=
    funext hq
  change fiberSum q φ (e.symm z) =
    fiberSum (fun j => Fintype.equivFin (Pushout g' f) (pushoutInr g' f j)) φ z
  rw [← hq', ← fiberSum_equiv e (fiberSum q φ) z, fiberSum_comp]
  rfl

/-- If `decCospanSwap g (FinSetDecPROP.mk f φ) = ComposeHom.mk (FinSetDecPROP.mk p ψ) q`,
then `(p, q)` is a pushout cocone of `(g, f)` and `ψ = fiberSum q φ`. -/
theorem isPushout_and_phase_of_decCospanSwap_eq_mk {m k n r : ℕ}
    (g : FinSetOpPROP.Hom m k) (f : Fin k → Fin n) (φ : Fin n → G)
    (p : Fin m → Fin r) (ψ : Fin r → G) (q : Fin n → Fin r)
    (h : decCospanSwap g (FinSetDecPROP.mk f φ) =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p ψ) q) :
    IsPushout g f p q ∧ ψ = fiberSum q φ := by
  let g' : Fin k → Fin m := g
  let q0 : Fin n → Fin (Fintype.card (Pushout g' f)) :=
    fun j => Fintype.equivFin (Pushout g' f) (pushoutInr g' f j)
  obtain ⟨e, hp, hψ, hq⟩ := decCospan_exact h
  let e' : Fin (Fintype.card (Pushout g' f)) ≃ Fin r := e
  refine ⟨(isPushout_canonical g' f).equiv e' hp hq, ?_⟩
  funext z
  have hq' : (e' : Fin _ → Fin r) ∘ q0 = q := funext hq
  have hz : ψ z = fiberSum q0 φ (e'.symm z) := by
    have hψ' : ∀ w, ψ (e' w) = fiberSum q0 φ w := hψ
    have := hψ' (e'.symm z)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hz, ← fiberSum_equiv e' (fiberSum q0 φ) z, fiberSum_comp, hq']

/-- **Phase-Decorated Pushout Distributive Law** of `FinSetOpPROP` over `FinSetDecPROP G`. -/
noncomputable def decCospanDistLaw (G : Type) [AddCommMonoid G] :
    DistributiveLaw (FinSetDecPROP G) FinSetOpPROP where
  swap g fp := decCospanSwap g fp
  swap_id_left {m n} fp := by
    let f : Fin m → Fin n := fp.1
    let φ : Fin n → G := fp.2
    have hpo : IsPushout (FinSetOpPROP.id m) f f id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun _ ⟨_, hr⟩ => funext hr⟩⟩
    have h := mk_eq_decCospanSwap_of_isPushout (FinSetOpPROP.id m) f φ f id hpo
    rw [fiberSum_id] at h
    exact h.symm
  swap_id_right {m n} g := by
    let g' : Fin n → Fin m := g
    have hpo : IsPushout g (id : Fin n → Fin n) id g' :=
      ⟨fun _ => rfl, fun u v huv => ⟨u, ⟨fun _ => rfl, huv⟩, fun _ ⟨hl, _⟩ => funext hl⟩⟩
    have h := mk_eq_decCospanSwap_of_isPushout g id (fun _ : Fin n => (0 : G)) id g' hpo
    rw [fiberSum_zero] at h
    exact h.symm
  swap_perm_left {m m' k n} e g fp := by
    let e' : Fin m ≃ Fin m' := e
    let g' : Fin k → Fin m' := g
    let f : Fin k → Fin n := fp.1
    let φ : Fin n → G := fp.2
    obtain ⟨⟨r, fp_r, q⟩, hrep⟩ := Quotient.exists_rep (decCospanSwap g fp)
    let p : Fin m' → Fin r := fp_r.1
    let ψ : Fin r → G := fp_r.2
    let q' : Fin n → Fin r := q
    have hrep' : decCospanSwap g (FinSetDecPROP.mk f φ) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p ψ) q' :=
      hrep.symm
    obtain ⟨hpo, hψ⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g f φ p ψ q' hrep'
    have hrep'' : decCospanSwap g fp =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p (fiberSum q' φ)) q := by
      rw [← hψ]; exact hrep'
    rw [hrep'', ComposeHom.preCompP_mk]
    change decCospanSwap (FinSetOpPROP.comp (PermPROP.elimMap FinSetOpPROP e') g)
        (FinSetDecPROP.mk f φ) =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        ((FinSetDecPROP G).comp (PermPROP.elimMap (FinSetDecPROP G) e')
          (FinSetDecPROP.mk p (fiberSum q' φ))) q
    rw [permPROP_elim_finSetOpPROP_map, permPROP_elim_finSetDecPROP_map]
    have hpo' : IsPushout (e'.symm ∘ g') f (p ∘ e') q' :=
      { comm := fun x => by
          change p (e' (e'.symm (g' x))) = q' (f x)
          rw [Equiv.apply_symm_apply, hpo.comm x]
        universal := fun u v huv => by
          obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal (u ∘ e'.symm) v huv
          refine ⟨h, ⟨fun i => by change h (p (e' i)) = u i; rw [hl (e' i)]; simp, hr⟩, ?_⟩
          intro φ' ⟨hφl, hφr⟩
          exact huniq φ' ⟨fun i => by
            have := hφl (e'.symm i)
            change φ' (p (e' (e'.symm i))) = u (e'.symm i) at this
            simpa using this, hφr⟩ }
    have h := mk_eq_decCospanSwap_of_isPushout (e'.symm ∘ g') f φ (p ∘ e') q' hpo'
    refine h.symm.trans ?_
    congr 1
    refine Prod.ext rfl ?_
    funext z
    change fiberSum q' φ z = fiberSum q' φ z + fiberSum p (fun _ => (0 : G)) z
    simp [fiberSum_zero]
  swap_perm_right {m k n n'} g fp e := by
    let e' : Fin n ≃ Fin n' := e
    let g' : Fin k → Fin m := g
    let f : Fin k → Fin n := fp.1
    let φ : Fin n → G := fp.2
    obtain ⟨⟨r, fp_r, q⟩, hrep⟩ := Quotient.exists_rep (decCospanSwap g fp)
    let p : Fin m → Fin r := fp_r.1
    let ψ : Fin r → G := fp_r.2
    let q' : Fin n → Fin r := q
    have hrep' : decCospanSwap g (FinSetDecPROP.mk f φ) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p ψ) q' :=
      hrep.symm
    obtain ⟨hpo, hψ⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g f φ p ψ q' hrep'
    have hrep'' : decCospanSwap g fp =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p (fiberSum q' φ)) q := by
      rw [← hψ]; exact hrep'
    rw [hrep'', ComposeHom.postCompQ_mk]
    change decCospanSwap g
        ((FinSetDecPROP G).comp (FinSetDecPROP.mk f φ) (PermPROP.elimMap (FinSetDecPROP G) e')) =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        (FinSetDecPROP.mk p (fiberSum q' φ))
        (FinSetOpPROP.comp q (PermPROP.elimMap FinSetOpPROP e'))
    rw [permPROP_elim_finSetOpPROP_map, permPROP_elim_finSetDecPROP_map]
    have hpo' : IsPushout g' (e' ∘ f) p (q' ∘ e'.symm) :=
      { comm := fun x => by
          change p (g' x) = q' (e'.symm (e' (f x)))
          rw [Equiv.symm_apply_apply, hpo.comm x]
        universal := fun u v huv => by
          obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal u (v ∘ e') huv
          refine ⟨h, ⟨hl, fun j => by
            change h (q' (e'.symm j)) = v j; rw [hr (e'.symm j)]; simp⟩, ?_⟩
          intro φ' ⟨hφl, hφr⟩
          exact huniq φ' ⟨hφl, fun j => by
            have := hφr (e' j)
            change φ' (q' (e'.symm (e' j))) = v (e' j) at this
            simpa using this⟩ }
    have h := mk_eq_decCospanSwap_of_isPushout g (e' ∘ f)
      (fun y => 0 + fiberSum (e' : Fin n → Fin n') φ y) p (q' ∘ e'.symm) hpo'
    refine h.symm.trans ?_
    congr 1
    refine Prod.ext rfl ?_
    funext z
    simp only [zero_add]
    rw [fiberSum_comp]
    have hqe : (q' ∘ e'.symm) ∘ (e' : Fin n → Fin n') = q' := by
      funext x; simp
    rw [hqe]
  swap_comp_left {m k l n r} g₁ g₂ fp f' g' hswap := by
    let g₁' : Fin k → Fin m := g₁
    let g₂' : Fin l → Fin k := g₂
    let f : Fin l → Fin n := fp.1
    let φ : Fin n → G := fp.2
    let p' : Fin k → Fin r := f'.1
    let ψ' : Fin r → G := f'.2
    let g'' : Fin n → Fin r := g'
    obtain ⟨h₂, hψ'⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g₂ f φ p' ψ' g'' hswap
    have hf'_eq : f' = FinSetDecPROP.mk p' (fiberSum g'' φ) := Prod.ext rfl hψ'
    rw [hf'_eq]
    obtain ⟨⟨t, fp_t, q⟩, hrep⟩ :=
      Quotient.exists_rep (decCospanSwap g₁ (FinSetDecPROP.mk p' (fiberSum g'' φ)))
    let p : Fin m → Fin t := fp_t.1
    let ψ : Fin t → G := fp_t.2
    let q' : Fin r → Fin t := q
    have hrep' : decCospanSwap g₁ (FinSetDecPROP.mk p' (fiberSum g'' φ)) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p ψ) q' :=
      hrep.symm
    obtain ⟨h₁, hψ⟩ :=
      isPushout_and_phase_of_decCospanSwap_eq_mk g₁ p' (fiberSum g'' φ) p ψ q' hrep'
    have hrep'' : decCospanSwap g₁ (FinSetDecPROP.mk p' (fiberSum g'' φ)) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p (fiberSum q' (fiberSum g'' φ))) q := by
      rw [← hψ]; exact hrep'
    rw [hrep'', ComposeHom.postCompQ_mk]
    have h := mk_eq_decCospanSwap_of_isPushout (FinSetOpPROP.comp g₁ g₂) f φ p
      (q' ∘ g'') (isPushout_paste_left g₁' g₂' f p' g'' p q' h₂ h₁)
    refine h.symm.trans ?_
    congr 1
    exact Prod.ext rfl (fiberSum_comp g'' q' φ).symm
  swap_comp_right {m k l n r} g fp₁ fp₂ f' g' hswap := by
    let g_fn : Fin k → Fin m := g
    let f₁ : Fin k → Fin l := fp₁.1
    let φ₁ : Fin l → G := fp₁.2
    let f₂ : Fin l → Fin n := fp₂.1
    let φ₂ : Fin n → G := fp₂.2
    let p' : Fin m → Fin r := f'.1
    let ψ' : Fin r → G := f'.2
    let g'' : Fin l → Fin r := g'
    obtain ⟨h₁, hψ'⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g f₁ φ₁ p' ψ' g'' hswap
    have hf'_eq : f' = FinSetDecPROP.mk p' (fiberSum g'' φ₁) := Prod.ext rfl hψ'
    rw [hf'_eq]
    obtain ⟨⟨t, fp_t, q⟩, hrep⟩ := Quotient.exists_rep (decCospanSwap g' fp₂)
    let p : Fin r → Fin t := fp_t.1
    let ψ : Fin t → G := fp_t.2
    let q' : Fin n → Fin t := q
    have hrep' : decCospanSwap g' (FinSetDecPROP.mk f₂ φ₂) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p ψ) q' :=
      hrep.symm
    obtain ⟨h₂, hψ⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g' f₂ φ₂ p ψ q' hrep'
    have hrep'' : decCospanSwap g' fp₂ =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p (fiberSum q' φ₂)) q := by
      rw [← hψ]; exact hrep'
    rw [hrep'', ComposeHom.preCompP_mk]
    have h := mk_eq_decCospanSwap_of_isPushout g (f₂ ∘ f₁)
      (fun y => φ₂ y + fiberSum f₂ φ₁ y) (p ∘ p') q'
      (isPushout_paste_right g_fn f₁ f₂ p' g'' p q' h₁ h₂)
    refine h.symm.trans ?_
    congr 1
    refine Prod.ext rfl ?_
    funext z
    change fiberSum q' (fun y => φ₂ y + fiberSum f₂ φ₁ y) z =
      fiberSum q' φ₂ z + fiberSum p (fiberSum g'' φ₁) z
    simp only [fiberSum_add, fiberSum_comp]
    have hqp : p ∘ g'' = q' ∘ f₂ := funext h₂.comm
    rw [hqp]
  swap_tensor {m₁ k₁ n₁ m₂ k₂ n₂} g₁ g₂ fp₁ fp₂ := by
    let g₁' : Fin k₁ → Fin m₁ := g₁
    let g₂' : Fin k₂ → Fin m₂ := g₂
    let f₁ : Fin k₁ → Fin n₁ := fp₁.1
    let φ₁ : Fin n₁ → G := fp₁.2
    let f₂ : Fin k₂ → Fin n₂ := fp₂.1
    let φ₂ : Fin n₂ → G := fp₂.2
    obtain ⟨⟨r₁, fp_r₁, q₁⟩, hrep₁⟩ := Quotient.exists_rep (decCospanSwap g₁ fp₁)
    obtain ⟨⟨r₂, fp_r₂, q₂⟩, hrep₂⟩ := Quotient.exists_rep (decCospanSwap g₂ fp₂)
    let p₁ : Fin m₁ → Fin r₁ := fp_r₁.1
    let ψ₁ : Fin r₁ → G := fp_r₁.2
    let q₁' : Fin n₁ → Fin r₁ := q₁
    let p₂ : Fin m₂ → Fin r₂ := fp_r₂.1
    let ψ₂ : Fin r₂ → G := fp_r₂.2
    let q₂' : Fin n₂ → Fin r₂ := q₂
    have hrep₁' : decCospanSwap g₁ (FinSetDecPROP.mk f₁ φ₁) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p₁ ψ₁) q₁' :=
      hrep₁.symm
    have hrep₂' : decCospanSwap g₂ (FinSetDecPROP.mk f₂ φ₂) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk p₂ ψ₂) q₂' :=
      hrep₂.symm
    obtain ⟨h₁, hψ₁⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g₁ f₁ φ₁ p₁ ψ₁ q₁' hrep₁'
    obtain ⟨h₂, hψ₂⟩ := isPushout_and_phase_of_decCospanSwap_eq_mk g₂ f₂ φ₂ p₂ ψ₂ q₂' hrep₂'
    have hrep₁'' : decCospanSwap g₁ fp₁ =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p₁ (fiberSum q₁' φ₁)) q₁ := by
      rw [← hψ₁]; exact hrep₁'
    have hrep₂'' : decCospanSwap g₂ fp₂ =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk p₂ (fiberSum q₂' φ₂)) q₂ := by
      rw [← hψ₂]; exact hrep₂'
    rw [hrep₁'', hrep₂'', ComposeHom.tensor_mk]
    have h := mk_eq_decCospanSwap_of_isPushout
      (FinSetOpPROP.tensor g₁ g₂) (finFunTensor f₁ f₂) (Fin.addCases φ₁ φ₂)
      (finFunTensor p₁ p₂) (finFunTensor q₁' q₂')
      (isPushout_tensor g₁' f₁ p₁ q₁' g₂' f₂ p₂ q₂' h₁ h₂)
    refine h.symm.trans ?_
    congr 1
    refine Prod.ext rfl ?_
    exact fiberSum_tensor q₁' q₂' φ₁ φ₂

/-- **The PROP `DecoratedCospanPROP G`** of isomorphism classes of `G`-decorated finite cospans
`(k, f : Fin m → Fin k, g : Fin n → Fin k, φ : Fin k → G)`, composed by finite pushout and
fiberwise phase addition in `G`. -/
noncomputable def DecoratedCospanPROP (G : Type) [AddCommMonoid G] : PROP.{0} :=
  ComposePROP (FinSetDecPROP G) FinSetOpPROP (decCospanDistLaw G)

namespace DecoratedCospanPROP

/-- Canonical inclusion `FinSetDecPROP G ⟶ DecoratedCospanPROP G`. -/
noncomputable def inl (G : Type) [AddCommMonoid G] :
    PROPFunctor (FinSetDecPROP G) (DecoratedCospanPROP G) :=
  ComposePROP.inl (decCospanDistLaw G)

/-- Canonical inclusion `FinSetOpPROP ⟶ DecoratedCospanPROP G`. -/
noncomputable def inr (G : Type) [AddCommMonoid G] :
    PROPFunctor FinSetOpPROP (DecoratedCospanPROP G) :=
  ComposePROP.inr (decCospanDistLaw G)

/-- Construct a decorated cospan morphism from raw data `(k, f, g, φ)`. -/
def ofRaw {G : Type} [AddCommMonoid G] {m k n : ℕ}
    (f : Fin m → Fin k) (g : Fin n → Fin k) (φ : Fin k → G) :
    (DecoratedCospanPROP G).Hom m n :=
  ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP) (FinSetDecPROP.mk f φ) g

/-- Canonical phase-labeled `(m, n)` spider in `DecoratedCospanPROP G`. -/
def spiderCospan {G : Type} [AddCommMonoid G] (g : G) (m n : ℕ) :
    (DecoratedCospanPROP G).Hom m n :=
  ofRaw (fun _ : Fin m => (0 : Fin 1)) (fun _ : Fin n => (0 : Fin 1)) (fun _ => g)

/-- Canonical binary merge `2 ⟶ 1` in `DecoratedCospanPROP G`. -/
def merge2 (G : Type) [AddCommMonoid G] : (DecoratedCospanPROP G).Hom 2 1 :=
  ComposeHom.inl (P := FinSetDecPROP G) (Q := FinSetOpPROP)
    (FinSetDecPROP.mk FinSetPROP.merge2 (fun _ => 0))

/-- Canonical unit `0 ⟶ 1` in `DecoratedCospanPROP G`. -/
def unit0 (G : Type) [AddCommMonoid G] : (DecoratedCospanPROP G).Hom 0 1 :=
  ComposeHom.inl (P := FinSetDecPROP G) (Q := FinSetOpPROP)
    (FinSetDecPROP.mk FinSetPROP.unit0 (fun _ => 0))

/-- Canonical binary split `1 ⟶ 2` in `DecoratedCospanPROP G`. -/
def split2 (G : Type) [AddCommMonoid G] : (DecoratedCospanPROP G).Hom 1 2 :=
  ComposeHom.inr FinSetOpPROP.split2

/-- Canonical counit `1 ⟶ 0` in `DecoratedCospanPROP G`. -/
def counit0 (G : Type) [AddCommMonoid G] : (DecoratedCospanPROP G).Hom 1 0 :=
  ComposeHom.inr FinSetOpPROP.counit0

/-- Canonical phase gate `1 ⟶ 1` in `DecoratedCospanPROP G`. -/
def phaseGen {G : Type} [AddCommMonoid G] (g : G) : (DecoratedCospanPROP G).Hom 1 1 :=
  ComposeHom.inl (FinSetDecPROP.phaseGen g)

/-- Full distributive law compatibility for any `PhaseFrobInPROP G P`:
factors `(f, φ) = (f, 0) ≫ (id, φ)`, combining unphased cospan compatibility (from
`CospanFinSetPROP.compatible_of_specialCommFrob`) with `finSetOp_comp_tensorPhase`. -/
theorem compatible_of_phaseFrob {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m k n : ℕ}
    (g : FinSetOpPROP.Hom m k) (fp : (FinSetDecPROP G).Hom k n) :
    (decCospanDistLaw G).Compatible (FinSetDecPROP.elim F)
      (FinSetOpPROP.elim F.toCommComonInPROP) g fp := by
  let f : Fin k → Fin n := fp.1
  let φ : Fin n → G := fp.2
  set FD := FinSetDecPROP.elim F
  set FC := FinSetOpPROP.elim F.toCommComonInPROP
  have hfac : fp = (FinSetDecPROP G).comp
      (FinSetDecPROP.mk f (fun _ => (0 : G))) (FinSetDecPROP.mk id φ) := by
    refine Prod.ext rfl ?_
    funext y
    change φ y = φ y + fiberSum id (fun _ => (0 : G)) y
    simp [fiberSum_zero]
  rw [hfac]
  obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g f)
  let p' : Fin m → Fin r := p
  let q' : Fin n → Fin r := q
  have hrep' : cospanSwap g f = ComposeHom.mk p q := hrep.symm
  have hpo : IsPushout g f p' q' := isPushout_of_cospanSwap_eq_mk g f p q hrep'
  have hswap0 : (decCospanDistLaw G).swap g (FinSetDecPROP.mk f (fun _ => (0 : G))) =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        (FinSetDecPROP.mk p' (fun _ => (0 : G))) q := by
    have h := mk_eq_decCospanSwap_of_isPushout g f (fun _ : Fin n => (0 : G)) p' q' hpo
    rw [fiberSum_zero] at h
    exact h.symm
  have hcompat0 : (decCospanDistLaw G).Compatible FD FC g
      (FinSetDecPROP.mk f (fun _ => (0 : G))) := by
    unfold DistributiveLaw.Compatible
    rw [hswap0, ComposeHom.evalPair_mk]
    have hbase : FD.map (FinSetDecPROP.mk f (fun _ => (0 : G))) =
        (FinSetPROP.elim F.toCommMonInPROP).map f := by
      change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map f) (tensorPhase F n (fun _ => 0)) = _
      rw [tensorPhase_zero, P.comp_id]
    have hbaseP : FD.map (FinSetDecPROP.mk p' (fun _ => (0 : G))) =
        (FinSetPROP.elim F.toCommMonInPROP).map p := by
      change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map p) (tensorPhase F r (fun _ => 0)) = _
      rw [tensorPhase_zero, P.comp_id]
    rw [hbase, hbaseP]
    have hc := CospanFinSetPROP.compatible_of_specialCommFrob F.toSpecialCommFrobInPROP g f
    unfold DistributiveLaw.Compatible at hc
    change P.comp (FC.map g) ((FinSetPROP.elim F.toCommMonInPROP).map f) =
      ComposeHom.evalPair (FinSetPROP.elim F.toCommMonInPROP) FC (cospanSwap g f) at hc
    rw [hrep', ComposeHom.evalPair_mk] at hc
    exact hc
  have hcompatPh : (decCospanDistLaw G).Compatible FD FC q (FinSetDecPROP.mk id φ) := by
    unfold DistributiveLaw.Compatible
    have hpo_id : IsPushout q (id : Fin n → Fin n) id q' :=
      ⟨fun _ => rfl, fun u v huv => ⟨u, ⟨fun _ => rfl, huv⟩, fun _ ⟨hl, _⟩ => funext hl⟩⟩
    have hsw : (decCospanDistLaw G).swap q (FinSetDecPROP.mk id φ) =
        ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
          (FinSetDecPROP.mk id (fiberSum q' φ)) q :=
      (mk_eq_decCospanSwap_of_isPushout q id φ id q' hpo_id).symm
    rw [hsw, ComposeHom.evalPair_mk]
    have h1 : FD.map (FinSetDecPROP.mk id φ) = tensorPhase F n φ := by
      change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id n))
        (tensorPhase F n φ) = _
      rw [(FinSetPROP.elim _).map_id, P.id_comp]
    have h2 : FD.map (FinSetDecPROP.mk id (fiberSum q' φ)) = tensorPhase F r (fiberSum q' φ) := by
      change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id r))
        (tensorPhase F r (fiberSum q' φ)) = _
      rw [(FinSetPROP.elim _).map_id, P.id_comp]
    rw [h1, h2]
    exact finSetOp_comp_tensorPhase F q φ
  exact CospanFinSetPROP.compatible_comp_right_rep (decCospanDistLaw G) FD FC
    g (FinSetDecPROP.mk f (fun _ => (0 : G))) (FinSetDecPROP.mk id φ)
    (FinSetDecPROP.mk p' (fun _ => (0 : G))) q hswap0 hcompat0 hcompatPh

/-- **Phase-Spider Coherence (Existence)**: for any `PhaseFrobInPROP G P`, there is a canonical
`PROPFunctor (DecoratedCospanPROP G) P` sending `merge2 ↦ F.μ`, `unit0 ↦ F.η`, `split2 ↦ F.δ`,
`counit0 ↦ F.ε`, and `phaseGen g ↦ F.phase g`. -/
noncomputable def elim {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    PROPFunctor (DecoratedCospanPROP G) P :=
  ComposePROP.lift (decCospanDistLaw G)
    (FinSetDecPROP.elim F)
    (FinSetOpPROP.elim F.toCommComonInPROP)
    (fun g fp => compatible_of_phaseFrob F g fp)

@[simp]
theorem elim_map_merge2 {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    (elim F).map (merge2 G) = F.μ := by
  change ComposeHom.evalPair _ _
    (ComposeHom.inl (P := FinSetDecPROP G) (Q := FinSetOpPROP)
      (FinSetDecPROP.mk FinSetPROP.merge2 (fun _ => 0))) = F.μ
  rw [ComposeHom.evalPair_inl]
  change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map FinSetPROP.merge2)
    (tensorPhase F 1 (fun _ => 0)) = F.μ
  rw [FinSetPROP.elim_map_merge2, tensorPhase_zero, P.comp_id]

@[simp]
theorem elim_map_unit0 {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    (elim F).map (unit0 G) = F.η := by
  change ComposeHom.evalPair _ _
    (ComposeHom.inl (P := FinSetDecPROP G) (Q := FinSetOpPROP)
      (FinSetDecPROP.mk FinSetPROP.unit0 (fun _ => 0))) = F.η
  rw [ComposeHom.evalPair_inl]
  change P.comp ((FinSetPROP.elim F.toCommMonInPROP).map FinSetPROP.unit0)
    (tensorPhase F 1 (fun _ => 0)) = F.η
  rw [FinSetPROP.elim_map_unit0, tensorPhase_zero, P.comp_id]

@[simp]
theorem elim_map_split2 {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    (elim F).map (split2 G) = F.δ := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetOpPROP.split2) = F.δ
  rw [ComposeHom.evalPair_inr, FinSetOpPROP.elim_map_split2]

@[simp]
theorem elim_map_counit0 {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P) :
    (elim F).map (counit0 G) = F.ε := by
  change ComposeHom.evalPair _ _ (ComposeHom.inr FinSetOpPROP.counit0) = F.ε
  rw [ComposeHom.evalPair_inr, FinSetOpPROP.elim_map_counit0]

@[simp]
theorem elim_map_phaseGen {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (g : G) :
    (elim F).map (phaseGen g) = F.phase g := by
  change ComposeHom.evalPair _ _ (ComposeHom.inl (FinSetDecPROP.phaseGen g)) = F.phase g
  rw [ComposeHom.evalPair_inl, FinSetDecPROP.elim_map_phaseGen]

/-- **Phase-Spider Coherence (Uniqueness)**: `DecoratedCospanPROP.elim F` is the unique
`PROPFunctor (DecoratedCospanPROP G) P` preserving the Frobenius and phase generators. -/
theorem elim_unique {G : Type} [AddCommMonoid G] {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (H : PROPFunctor (DecoratedCospanPROP G) P)
    (hμ : H.map (merge2 G) = F.μ) (hη : H.map (unit0 G) = F.η)
    (hδ : H.map (split2 G) = F.δ) (hε : H.map (counit0 G) = F.ε)
    (hph : ∀ g : G, H.map (phaseGen g) = F.phase g) :
    H = elim F := by
  apply ComposePROP.lift_unique
  · exact FinSetDecPROP.elim_unique F ((inl G).comp H) hμ hη hph
  · exact FinSetOpPROP.elim_unique F.toCommComonInPROP ((inr G).comp H) hδ hε

theorem elim_map_spiderCospan {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (g : G) (m n : ℕ) :
    (elim F).map (spiderCospan g m n) = F.spider g m n := by
  change P.comp (P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (fun _ : Fin m => (0 : Fin 1)))
        (tensorPhase F 1 (fun _ => g)))
      ((FinSetOpPROP.elim F.toCommComonInPROP).map (fun _ : Fin n => (0 : Fin 1))) =
    P.comp (FinSetPROP.mergeN F.toCommMonInPROP m)
      (P.comp (F.phase g) (SpecialCommFrobInPROP.splitN F.toCommComonInPROP n))
  let z : ∀ k : ℕ, FinSetPROP.Hom k 1 := fun _ _ => 0
  have hmerge : ∀ {R : PROP.{u}} (M : CommMonInPROP R) (k : ℕ),
      (FinSetPROP.elim M).map (z k) = FinSetPROP.mergeN M k := by
    intro R M k
    induction k with
    | zero =>
      have h0 : z 0 = FinSetPROP.unit0 := funext fun x => x.elim0
      rw [h0, FinSetPROP.elim_map_unit0]; rfl
    | succ k ih =>
      have hfac : z (k + 1) =
          FinSetPROP.comp (FinSetPROP.tensor (z k) (FinSetPROP.id 1)) FinSetPROP.merge2 := by
        funext _; rfl
      rw [hfac, (FinSetPROP.elim M).map_comp, (FinSetPROP.elim M).map_tensor, ih,
        (FinSetPROP.elim M).map_id, FinSetPROP.elim_map_merge2]; rfl
  have htp1 : tensorPhase F 1 (fun _ => g) = F.phase g := by
    dsimp only [tensorPhase]
    simpa only [homCast_rfl] using P.tensor_zero_left (F.phase g)
  rw [P.assoc, htp1, hmerge F.toCommMonInPROP m]
  exact congrArg (fun u => P.comp _ (P.comp (F.phase g) u))
    (hmerge F.toCommComonInPROP.toOp n)

/-- **Phase-Spider Fusion**: for any `k ≥ 1` and phases `g₁, g₂ : G`, composing an `(m, k)`
spider of phase `g₁` with a `(k, n)` spider of phase `g₂` along `k` wires fuses into a single
`(m, n)` spider of phase `g₁ + g₂`. -/
theorem phase_spider_fusion {G : Type} [AddCommMonoid G] {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) {m k n : ℕ} (hk : 0 < k) (g₁ g₂ : G) :
    P.comp (F.spider g₁ m k) (F.spider g₂ k n) = F.spider (g₁ + g₂) m n := by
  rw [← elim_map_spiderCospan F g₁ m k, ← elim_map_spiderCospan F g₂ k n,
    ← elim_map_spiderCospan F (g₁ + g₂) m n, ← (elim F).map_comp]
  congr 1
  let fp1 : (FinSetDecPROP G).Hom m 1 := FinSetDecPROP.mk (fun _ => 0) (fun _ => g₁)
  let fp2 : (FinSetDecPROP G).Hom k 1 := FinSetDecPROP.mk (fun _ => 0) (fun _ => g₂)
  let gn : FinSetOpPROP.Hom 1 n := fun _ => 0
  let gk : FinSetOpPROP.Hom 1 k := fun _ => 0
  let g1 : FinSetOpPROP.Hom 1 1 := fun _ => 0
  change ComposeHom.preCompP fp1 (ComposeHom.postCompQ gn (decCospanSwap gk fp2)) =
    spiderCospan (g₁ + g₂) m n
  have hpo : IsPushout gk (fun _ : Fin k => (0 : Fin 1))
      (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) := by
    refine ⟨fun _ => rfl, ?_⟩
    intro s u v huv
    refine ⟨u, ⟨fun i => by have hi := Fin.eq_zero i; subst hi; rfl, fun j => by
      have hj : j = 0 := Fin.eq_zero j; subst hj
      exact huv ⟨0, hk⟩⟩, fun h ⟨hl, _⟩ => funext fun x => by
        have hx := Fin.eq_zero x; subst hx; exact hl 0⟩
  have hsw : decCospanSwap gk fp2 =
      ComposeHom.mk (P := FinSetDecPROP G) (Q := FinSetOpPROP)
        (FinSetDecPROP.mk (fun _ => 0) (fiberSum (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => g₂)))
        g1 :=
    (mk_eq_decCospanSwap_of_isPushout gk (fun _ : Fin k => (0 : Fin 1))
      (fun _ : Fin 1 => g₂) (fun _ : Fin 1 => (0 : Fin 1)) (fun _ : Fin 1 => (0 : Fin 1)) hpo).symm
  rw [hsw, ComposeHom.postCompQ_mk, ComposeHom.preCompP_mk]
  congr 1
  refine Prod.ext rfl ?_
  funext y
  have hy := Fin.eq_zero y; subst hy
  change fiberSum (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => g₂) 0 +
      fiberSum (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => g₁) 0 = g₁ + g₂
  have hid : (fun _ : Fin 1 => (0 : Fin 1)) = id := funext fun x => (Fin.eq_zero x).symm
  rw [hid, fiberSum_id, fiberSum_id]
  exact add_comm g₂ g₁

end DecoratedCospanPROP

end DecoratedCospans

end CoherenceTheorems
