/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Algebra.SelfDualPROP

/-!
# Algebraic Structures in PROPs

Lightweight interface layer for the standard algebraic structures inside an arbitrary `PROP`
or `DaggerPROP`:
* `CommMonInPROP`, `CommComonInPROP` (commutative monoids and comonoids)
* `CommBialgInPROP` (commutative bialgebras)
* `SpecialCommFrobInPROP`, `SpecialCommDaggerFrobInPROP` (special commutative (dagger) Frobenius
  algebras, with spiders `spider m n`, disconnected bones `bone`, and canonical self-dual compact
  closed structure `toSelfDualPROP` / `toSelfDualDaggerPROP`)
* `PhaseFrobInPROP` (phase-decorated special commutative Frobenius algebras over an
  `AddCommMonoid G`)
* Functorial pushforwards `.map` along any `PROPFunctor`.
-/

@[expose] public section

universe u v

namespace CoherenceTheorems

/-! ### Commutative Monoids and Comonoids in a PROP -/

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

namespace CommMonInPROP

/-- View a commutative monoid in `P` as a commutative comonoid in `P.op`. -/
def toOp {P : PROP.{u}} (M : CommMonInPROP P) : CommComonInPROP P.op where
  δ := M.μ
  ε := M.η
  comul_assoc := M.mul_assoc
  counit_left := M.unit_left
  counit_right := M.unit_right
  comul_comm := M.mul_comm

/-- Push forward a commutative monoid along any `PROPFunctor`. -/
def map {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q) (M : CommMonInPROP P) :
    CommMonInPROP Q where
  μ := F.map M.μ
  η := F.map M.η
  mul_assoc := by
    have h := congrArg F.map M.mul_assoc
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  unit_left := by
    have h := congrArg F.map M.unit_left
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  unit_right := by
    have h := congrArg F.map M.unit_right
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  mul_comm := by
    have h := congrArg F.map M.mul_comm
    simpa only [F.map_comp, F.map_braid] using h

end CommMonInPROP

namespace CommComonInPROP

/-- View a commutative comonoid in `P` as a commutative monoid in `P.op`. -/
def toOp {P : PROP.{u}} (C : CommComonInPROP P) : CommMonInPROP P.op where
  μ := C.δ
  η := C.ε
  mul_assoc := C.comul_assoc
  unit_left := C.counit_left
  unit_right := C.counit_right
  mul_comm := C.comul_comm

/-- Push forward a commutative comonoid along any `PROPFunctor`. -/
def map {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q) (C : CommComonInPROP P) :
    CommComonInPROP Q where
  δ := F.map C.δ
  ε := F.map C.ε
  comul_assoc := by
    have h := congrArg F.map C.comul_assoc
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  counit_left := by
    have h := congrArg F.map C.counit_left
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  counit_right := by
    have h := congrArg F.map C.counit_right
    simpa only [F.map_comp, F.map_tensor, F.map_id] using h
  comul_comm := by
    have h := congrArg F.map C.comul_comm
    simpa only [F.map_comp, F.map_braid] using h

end CommComonInPROP

namespace FinSetPROP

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

end FinSetPROP

/-! ### Commutative Bialgebras in a PROP -/

/-- A commutative bialgebra in an arbitrary PROP `P`. -/
structure CommBialgInPROP (P : PROP.{u}) extends CommMonInPROP P, CommComonInPROP P where
  /-- Bialgebra law: `μ ≫ δ = (δ ⊗ δ) ≫ (id 1 ⊗ braid 1 1 ⊗ id 1) ≫ (μ ⊗ μ)`. -/
  bialg : P.comp μ δ =
    P.comp (P.tensor δ δ : P.Hom 2 4)
      (P.comp
        (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3) : P.Hom 4 4)
        (P.tensor μ μ : P.Hom 4 2))
  /-- Multiplication–counit law: `μ ≫ ε = ε ⊗ ε`. -/
  mul_counit : P.comp μ ε = P.tensor ε ε
  /-- Unit–comultiplication law: `η ≫ δ = η ⊗ η`. -/
  unit_comul : P.comp η δ = P.tensor η η
  /-- Unit–counit law: `η ≫ ε = id 0`. -/
  unit_counit : P.comp η ε = P.id 0

namespace CommBialgInPROP

/-- Push forward a commutative bialgebra along any `PROPFunctor`. -/
def map {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q) (B : CommBialgInPROP P) :
    CommBialgInPROP Q where
  toCommMonInPROP := B.toCommMonInPROP.map F
  toCommComonInPROP := B.toCommComonInPROP.map F
  bialg := by
    have h := congrArg F.map B.bialg
    simpa only [CommMonInPROP.map, CommComonInPROP.map, F.map_comp, F.map_tensor, F.map_id,
      F.map_braid] using h
  mul_counit := by
    have h := congrArg F.map B.mul_counit
    simpa only [CommMonInPROP.map, CommComonInPROP.map, F.map_comp, F.map_tensor] using h
  unit_comul := by
    have h := congrArg F.map B.unit_comul
    simpa only [CommMonInPROP.map, CommComonInPROP.map, F.map_comp, F.map_tensor] using h
  unit_counit := by
    have h := congrArg F.map B.unit_counit
    simpa only [CommMonInPROP.map, CommComonInPROP.map, F.map_comp, F.map_id] using h

end CommBialgInPROP

/-! ### Special Commutative Frobenius Algebras in a PROP -/

/-- A special commutative Frobenius algebra in an arbitrary PROP `P`. -/
structure SpecialCommFrobInPROP (P : PROP.{u}) extends CommMonInPROP P, CommComonInPROP P where
  /-- Left Frobenius law: `(δ ⊗ id 1) ≫ (id 1 ⊗ μ) = μ ≫ δ`. -/
  frob_left : P.comp (P.tensor δ (P.id 1) : P.Hom 2 3) (P.tensor (P.id 1) μ : P.Hom 3 2) =
    P.comp μ δ
  /-- Specialness: `δ ≫ μ = id 1`. -/
  special : P.comp δ μ = P.id 1

namespace SpecialCommFrobInPROP

/-- `n`-ary comultiplication `1 ⟶ n` obtained by viewing `C` in `P.op`. -/
def splitN {P : PROP.{u}} (C : CommComonInPROP P) (n : ℕ) : P.Hom 1 n :=
  FinSetPROP.mergeN C.toOp n

@[simp]
theorem splitN_zero {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 0 = C.ε := rfl

theorem splitN_one {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 1 = P.id 1 :=
  FinSetPROP.mergeN_one C.toOp

theorem splitN_two {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 2 = C.δ :=
  FinSetPROP.mergeN_two C.toOp

/-- Derived right Frobenius law: `(id 1 ⊗ δ) ≫ (μ ⊗ id 1) = μ ≫ δ`. -/
theorem frob_right {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2) =
      P.comp F.μ F.δ := by
  have hbr : P.comp (P.braid 1 2) (P.braid 1 2) =
      P.comp (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3)
        (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3) := by
    have hperm : PermPROP.comp (PermPROP.braid 1 2) (PermPROP.braid 1 2) =
        PermPROP.comp
          (PermPROP.tensor (PermPROP.id 1) (PermPROP.braid 1 1) : PermPROP.Hom 3 3)
          (PermPROP.tensor (PermPROP.braid 1 1) (PermPROP.id 1) : PermPROP.Hom 3 3) := by
      apply Equiv.ext
      intro x
      fin_cases x <;> decide
    have h := congrArg (PermPROP.elim P).map hperm
    simpa only [(PermPROP.elim P).map_comp, (PermPROP.elim P).map_tensor,
      (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] using h
  have h1 : P.comp (P.braid 1 1) (P.comp (P.comp F.μ F.δ) (P.braid 1 1)) = P.comp F.μ F.δ := by
    rw [← P.assoc, ← P.assoc, F.mul_comm, P.assoc, F.comul_comm]
  rw [← h1, ← F.frob_left]
  calc
    P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.tensor F.μ (P.id 1) : P.Hom 3 2)
      = P.comp (P.tensor (P.id 1) (P.comp F.δ (P.braid 1 1)) : P.Hom 2 3)
          (P.tensor (P.comp (P.braid 1 1) F.μ) (P.id 1) : P.Hom 3 2) := by
        rw [F.comul_comm, F.mul_comm]
    _ = P.comp (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
            (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3))
          (P.comp (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3)
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        rw [P.tensor_comp, P.tensor_comp, P.id_comp]
    _ = P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
          (P.comp (P.comp (P.tensor (P.id 1) (P.braid 1 1) : P.Hom 3 3)
              (P.tensor (P.braid 1 1) (P.id 1) : P.Hom 3 3))
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        simp only [P.assoc]
    _ = P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
          (P.comp (P.comp (P.braid 1 2) (P.braid 1 2))
            (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        rw [← hbr]
    _ = P.comp (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3) (P.braid 1 2))
          (P.comp (P.braid 1 2) (P.tensor F.μ (P.id 1) : P.Hom 3 2)) := by
        simp only [P.assoc]
    _ = P.comp (P.comp (P.braid 1 1) (P.tensor F.δ (P.id 1) : P.Hom 2 3))
          (P.comp (P.tensor (P.id 1) F.μ : P.Hom 3 2) (P.braid 1 1)) := by
        rw [P.braid_natural (P.id 1) F.δ, ← P.braid_natural (P.id 1) F.μ]
    _ = P.comp (P.braid 1 1)
          (P.comp (P.comp (P.tensor F.δ (P.id 1) : P.Hom 2 3)
            (P.tensor (P.id 1) F.μ : P.Hom 3 2)) (P.braid 1 1)) := by
        simp only [P.assoc]

/-- The `(m, n)` spider `m ⟶ n`: merge `m` inputs into one wire, then split into `n` outputs. -/
def spider {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (m n : ℕ) : P.Hom m n :=
  P.comp (FinSetPROP.mergeN F.toCommMonInPROP m) (splitN F.toCommComonInPROP n)

/-- The closed disconnected "bone" scalar `0 ⟶ 0`: `η ≫ ε`. -/
def bone {P : PROP.{u}} (F : SpecialCommFrobInPROP P) : P.Hom 0 0 :=
  P.comp F.η F.ε

theorem spider_zero_zero {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 0 0 = F.bone := rfl

theorem spider_one_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 1 = P.id 1 := by
  unfold spider
  rw [FinSetPROP.mergeN_one, splitN_one, P.id_comp]

theorem spider_two_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 2 1 = F.μ := by
  unfold spider
  rw [FinSetPROP.mergeN_two, splitN_one, P.comp_id]

theorem spider_one_two {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 2 = F.δ := by
  unfold spider
  rw [FinSetPROP.mergeN_one, splitN_two, P.id_comp]

/-- Push forward a special commutative Frobenius algebra along any `PROPFunctor`. -/
def map {P : PROP.{u}} {Q : PROP.{v}} (G : PROPFunctor P Q) (F : SpecialCommFrobInPROP P) :
    SpecialCommFrobInPROP Q where
  toCommMonInPROP := F.toCommMonInPROP.map G
  toCommComonInPROP := F.toCommComonInPROP.map G
  frob_left := by
    have h := congrArg G.map F.frob_left
    simpa only [CommMonInPROP.map, CommComonInPROP.map, G.map_comp, G.map_tensor, G.map_id] using h
  special := by
    have h := congrArg G.map F.special
    simpa only [CommMonInPROP.map, CommComonInPROP.map, G.map_comp, G.map_id] using h

/-- **Frobenius-to-Self-Dual Bridge**: every special commutative Frobenius algebra canonically
induces a `SelfDualPROP P` structure (`cup := η ≫ δ`, `cap := μ ≫ ε`), unlocking `brauer_wire`
on any Frobenius / ZX PROP. -/
@[instance_reducible]
def toSelfDualPROP {P : PROP.{u}} (F : SpecialCommFrobInPROP P) : SelfDualPROP P where
  cup := P.comp F.η F.δ
  cap := P.comp F.μ F.ε
  cup_cap := by
    calc
      P.comp (P.tensor (P.id 1) (P.comp F.η F.δ) : P.Hom 1 3)
          (P.tensor (P.comp F.μ F.ε) (P.id 1) : P.Hom 3 1)
        = P.comp
            (P.comp (P.tensor (P.id 1) F.η : P.Hom 1 2) (P.tensor (P.id 1) F.δ : P.Hom 2 3))
            (P.comp (P.tensor F.μ (P.id 1) : P.Hom 3 2) (P.tensor F.ε (P.id 1) : P.Hom 2 1)) := by
          rw [P.tensor_comp, P.tensor_comp, P.id_comp]
      _ = P.comp (P.tensor (P.id 1) F.η : P.Hom 1 2)
            (P.comp (P.comp (P.tensor (P.id 1) F.δ : P.Hom 2 3)
                (P.tensor F.μ (P.id 1) : P.Hom 3 2))
              (P.tensor F.ε (P.id 1) : P.Hom 2 1)) := by
          simp only [P.assoc]
      _ = P.comp (P.tensor (P.id 1) F.η : P.Hom 1 2)
            (P.comp (P.comp F.μ F.δ) (P.tensor F.ε (P.id 1) : P.Hom 2 1)) := by
          rw [F.frob_right]
      _ = P.comp (P.comp (P.tensor (P.id 1) F.η : P.Hom 1 2) F.μ)
            (P.comp F.δ (P.tensor F.ε (P.id 1) : P.Hom 2 1)) := by
          simp only [P.assoc]
      _ = P.id 1 := by
          rw [F.unit_right, F.counit_left, P.id_comp]
  cap_cup := by
    calc
      P.comp (P.tensor (P.comp F.η F.δ) (P.id 1) : P.Hom 1 3)
          (P.tensor (P.id 1) (P.comp F.μ F.ε) : P.Hom 3 1)
        = P.comp
            (P.comp (P.tensor F.η (P.id 1) : P.Hom 1 2) (P.tensor F.δ (P.id 1) : P.Hom 2 3))
            (P.comp (P.tensor (P.id 1) F.μ : P.Hom 3 2) (P.tensor (P.id 1) F.ε : P.Hom 2 1)) := by
          rw [P.tensor_comp, P.tensor_comp, P.id_comp]
      _ = P.comp (P.tensor F.η (P.id 1) : P.Hom 1 2)
            (P.comp (P.comp (P.tensor F.δ (P.id 1) : P.Hom 2 3)
                (P.tensor (P.id 1) F.μ : P.Hom 3 2))
              (P.tensor (P.id 1) F.ε : P.Hom 2 1)) := by
          simp only [P.assoc]
      _ = P.comp (P.tensor F.η (P.id 1) : P.Hom 1 2)
            (P.comp (P.comp F.μ F.δ) (P.tensor (P.id 1) F.ε : P.Hom 2 1)) := by
          rw [F.frob_left]
      _ = P.comp (P.comp (P.tensor F.η (P.id 1) : P.Hom 1 2) F.μ)
            (P.comp F.δ (P.tensor (P.id 1) F.ε : P.Hom 2 1)) := by
          simp only [P.assoc]
      _ = P.id 1 := by
          rw [F.unit_left, F.counit_right, P.id_comp]
  cup_symm := by
    rw [P.assoc, F.comul_comm]

end SpecialCommFrobInPROP

/-- A special commutative dagger Frobenius algebra in a dagger PROP `D`. -/
structure SpecialCommDaggerFrobInPROP (D : DaggerPROP.{u})
    extends SpecialCommFrobInPROP D.toPROP where
  /-- The comultiplication is the dagger of multiplication: `μ† = δ`. -/
  dagger_μ : D.dagger μ = δ
  /-- The counit is the dagger of the unit: `η† = ε`. -/
  dagger_η : D.dagger η = ε

namespace SpecialCommDaggerFrobInPROP

/-- Build a `SpecialCommDaggerFrobInPROP D` from a commutative monoid `M` satisfying the
dagger Frobenius and specialness axioms (setting `δ := M.μ†` and `ε := M.η†`). -/
def ofCommMon {D : DaggerPROP.{u}} (M : CommMonInPROP D.toPROP)
    (hfrob : D.comp (D.tensor (D.dagger M.μ) (D.id 1) : D.Hom 2 3)
        (D.tensor (D.id 1) M.μ : D.Hom 3 2) =
      D.comp M.μ (D.dagger M.μ))
    (hspec : D.comp (D.dagger M.μ) M.μ = D.id 1) :
    SpecialCommDaggerFrobInPROP D where
  toCommMonInPROP := M
  δ := D.dagger M.μ
  ε := D.dagger M.η
  comul_assoc := by
    have h := congrArg D.dagger M.mul_assoc
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  counit_left := by
    have h := congrArg D.dagger M.unit_left
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  counit_right := by
    have h := congrArg D.dagger M.unit_right
    simpa only [D.dagger_comp, D.dagger_tensor, D.dagger_id] using h
  comul_comm := by
    have h := congrArg D.dagger M.mul_comm
    simpa only [D.dagger_comp, D.dagger_braid] using h
  frob_left := hfrob
  special := hspec
  dagger_μ := rfl
  dagger_η := rfl

theorem dagger_δ {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D) :
    D.dagger F.δ = F.μ := by
  rw [← F.dagger_μ, D.dagger_dagger]

theorem dagger_ε {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D) :
    D.dagger F.ε = F.η := by
  rw [← F.dagger_η, D.dagger_dagger]

/-- Every special commutative dagger Frobenius algebra canonically induces a
`SelfDualDaggerPROP D` structure with `cup† = cap`. -/
theorem toSelfDualDaggerPROP {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D) :
    let _ : SelfDualPROP D.toPROP := F.toSpecialCommFrobInPROP.toSelfDualPROP
    SelfDualDaggerPROP D :=
  let _ : SelfDualPROP D.toPROP := F.toSpecialCommFrobInPROP.toSelfDualPROP
  { dagger_cup := by
      change D.dagger (D.comp F.η F.δ) = D.comp F.μ F.ε
      rw [D.dagger_comp, F.dagger_δ, F.dagger_η] }

end SpecialCommDaggerFrobInPROP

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
  toCommComonInPROP := F.toCommMonInPROP.toOp
  frob_left := F.frob_right
  special := F.special
  phase := F.phase
  phase_zero := F.phase_zero
  phase_add g₁ g₂ := by
    change P.comp (F.phase g₂) (F.phase g₁) = F.phase (g₁ + g₂)
    rw [F.phase_add, add_comm]
  phase_mul g := F.phase_comul_left g

/-- Push forward a phase-labeled Frobenius algebra along any `PROPFunctor`. -/
def map {Q : PROP.{v}} (H : PROPFunctor P Q) (F : PhaseFrobInPROP G P) :
    PhaseFrobInPROP G Q where
  toSpecialCommFrobInPROP := F.toSpecialCommFrobInPROP.map H
  phase g := H.map (F.phase g)
  phase_zero := by rw [F.phase_zero, H.map_id]
  phase_add g₁ g₂ := by rw [← H.map_comp, F.phase_add]
  phase_mul g := by
    have h := congrArg H.map (F.phase_mul g)
    simpa only [SpecialCommFrobInPROP.map, CommMonInPROP.map, CommComonInPROP.map,
      H.map_comp, H.map_tensor, H.map_id] using h

end PhaseFrobInPROP

/-- Any unphased `SpecialCommFrobInPROP P` is canonically a `PhaseFrobInPROP PUnit P`. -/
def SpecialCommFrobInPROP.toPhaseFrobUnit {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    PhaseFrobInPROP PUnit P where
  toSpecialCommFrobInPROP := F
  phase _ := P.id 1
  phase_zero := rfl
  phase_add _ _ := P.id_comp (P.id 1)
  phase_mul _ := by rw [P.tensor_id, P.id_comp, P.comp_id]

end CoherenceTheorems
