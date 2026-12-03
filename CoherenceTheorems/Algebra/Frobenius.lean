/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.CategoryTheory.Monoidal.Bimon_
public import Mathlib.CategoryTheory.Monoidal.CommComon_
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import CoherenceTheorems.CategoryTheory.PROP.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Perm
public import CoherenceTheorems.CategoryTheory.PROP.SelfDual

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

/-- Iterated `k`-ary merge `k ⟶ 1` built from a commutative monoid `M` in `P`. -/
def mergeN {P : PROP.{u}} (M : CommMonInPROP P) : (k : ℕ) → P.Hom k 1
  | 0 => M.η
  | k + 1 => P.comp (P.tensor (mergeN M k) (P.id 1)) M.μ

@[simp]
theorem mergeN_zero {P : PROP.{u}} (M : CommMonInPROP P) :
    M.mergeN 0 = M.η := rfl

theorem mergeN_succ {P : PROP.{u}} (M : CommMonInPROP P) (k : ℕ) :
    M.mergeN (k + 1) = P.comp (P.tensor (M.mergeN k) (P.id 1)) M.μ := rfl

@[simp]
theorem mergeN_one {P : PROP.{u}} (M : CommMonInPROP P) :
    M.mergeN 1 = P.id 1 :=
  M.unit_left

@[simp]
theorem mergeN_two {P : PROP.{u}} (M : CommMonInPROP P) :
    M.mergeN 2 = M.μ := by
  change P.comp (P.tensor (M.mergeN 1) (P.id 1)) M.μ = M.μ
  rw [mergeN_one, P.tensor_id, P.id_comp]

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
  C.toOp.mergeN n

@[simp]
theorem splitN_zero {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 0 = C.ε := rfl

theorem splitN_one {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 1 = P.id 1 :=
  C.toOp.mergeN_one

theorem splitN_two {P : PROP.{u}} (C : CommComonInPROP P) : splitN C 2 = C.δ :=
  C.toOp.mergeN_two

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
  P.comp (F.toCommMonInPROP.mergeN m) (splitN F.toCommComonInPROP n)

/-- The closed disconnected "bone" scalar `0 ⟶ 0`: `η ≫ ε`. -/
def bone {P : PROP.{u}} (F : SpecialCommFrobInPROP P) : P.Hom 0 0 :=
  P.comp F.η F.ε

theorem spider_zero_zero {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 0 0 = F.bone := rfl

theorem spider_one_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 1 = P.id 1 := by
  unfold spider
  rw [CommMonInPROP.mergeN_one, splitN_one, P.id_comp]

theorem spider_two_one {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 2 1 = F.μ := by
  unfold spider
  rw [CommMonInPROP.mergeN_two, splitN_one, P.comp_id]

theorem spider_one_two {P : PROP.{u}} (F : SpecialCommFrobInPROP P) :
    F.spider 1 2 = F.δ := by
  unfold spider
  rw [CommMonInPROP.mergeN_one, splitN_two, P.id_comp]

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
  P.comp (F.toCommMonInPROP.mergeN m)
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
  rw [CommMonInPROP.mergeN_one, SpecialCommFrobInPROP.splitN_one, P.comp_id, P.id_comp]

/-- Tensor product of `n` phase gates `F.phase (φ 0) ⊗ ... ⊗ F.phase (φ (n - 1))`. -/
def tensorPhase (F : PhaseFrobInPROP G P) : ∀ (n : ℕ), (Fin n → G) → P.Hom n n
  | 0, _ => P.id 0
  | n + 1, φ => P.tensor (tensorPhase F n (fun i => φ i.castSucc)) (F.phase (φ (Fin.last n)))

theorem tensorPhase_zero (F : PhaseFrobInPROP G P) (n : ℕ) :
    F.tensorPhase n (fun _ => 0) = P.id n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [tensorPhase]
    rw [ih, F.phase_zero, P.tensor_id]

theorem tensorPhase_add (F : PhaseFrobInPROP G P) (n : ℕ) (φ₁ φ₂ : Fin n → G) :
    P.comp (F.tensorPhase n φ₁) (F.tensorPhase n φ₂) =
      F.tensorPhase n (fun i => φ₁ i + φ₂ i) := by
  induction n with
  | zero => exact P.id_comp (P.id 0)
  | succ n ih =>
    dsimp only [tensorPhase]
    rw [P.tensor_comp, ih, F.phase_add]

theorem tensorPhase_append (F : PhaseFrobInPROP G P) (m n : ℕ)
    (φ₁ : Fin m → G) (φ₂ : Fin n → G) :
    F.tensorPhase (m + n) (Fin.addCases φ₁ φ₂) =
      P.tensor (F.tensorPhase m φ₁) (F.tensorPhase n φ₂) := by
  induction n with
  | zero =>
    have hz : (Fin.addCases (m := m) (n := 0) φ₁ φ₂ : Fin (m + 0) → G) = φ₁ := by
      funext i; exact Fin.addCases_left i
    change F.tensorPhase m (Fin.addCases (m := m) (n := 0) φ₁ φ₂) =
      P.tensor (F.tensorPhase m φ₁) (P.id 0)
    rw [hz]
    have hzr := P.tensor_zero_right (F.tensorPhase m φ₁)
    simpa only [homCast_rfl] using hzr.symm
  | succ n ih =>
    dsimp only [tensorPhase]
    change P.tensor
        (F.tensorPhase (m + n)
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
    simpa only [homCast_rfl] using P.tensor_assoc (F.tensorPhase m φ₁)
      (F.tensorPhase n (fun j => φ₂ j.castSucc)) (F.phase (φ₂ (Fin.last n)))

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

/-! ### Compatibility with Mathlib's `MonObj`, `ComonObj`, and `BimonObj`

These conversions are intentionally `def`s rather than global `instance`s, because PROPs in
graphical calculi routinely carry multiple distinct monoids, comonoids, or Frobenius algebras on
the same generating object `⟨1⟩ : P.Obj` (e.g. black/white or Z/X spiders). -/

section MathlibInterop

open CategoryTheory MonoidalCategory BraidedCategory

/-- View a `CommMonInPROP P` as a Mathlib `MonObj` on `⟨1⟩ : P.Obj`. -/
@[instance_reducible]
def CommMonInPROP.toMonObj {P : PROP.{u}} (M : CommMonInPROP P) : MonObj (⟨1⟩ : P.Obj) where
  one := M.η
  mul := M.μ
  one_mul := M.unit_left
  mul_one := M.unit_right
  mul_assoc := by
    change P.comp (P.tensor M.μ (P.id 1)) M.μ =
      P.comp (P.id 3) (P.comp (P.tensor (P.id 1) M.μ) M.μ)
    rw [P.id_comp]
    exact M.mul_assoc

/-- View a `CommMonInPROP P` as a Mathlib `IsCommMonObj` on `⟨1⟩ : P.Obj`. -/
theorem CommMonInPROP.toIsCommMonObj {P : PROP.{u}} (M : CommMonInPROP P) :
    @IsCommMonObj P.Obj _ _ _ (⟨1⟩ : P.Obj) M.toMonObj :=
  @IsCommMonObj.mk P.Obj _ _ _ (⟨1⟩ : P.Obj) M.toMonObj M.mul_comm

/-- Package a `CommMonInPROP P` as an object of Mathlib's `CommMon P.Obj`. -/
def CommMonInPROP.toCommMon {P : PROP.{u}} (M : CommMonInPROP P) : CommMon P.Obj :=
  @CommMon.mk P.Obj _ _ _ (⟨1⟩ : P.Obj) M.toMonObj M.toIsCommMonObj

/-- Recover a `CommMonInPROP P` from a Mathlib commutative monoid object on `⟨1⟩ : P.Obj`. -/
def CommMonInPROP.ofMonObj {P : PROP.{u}} [MonObj (⟨1⟩ : P.Obj)]
    [IsCommMonObj (⟨1⟩ : P.Obj)] : CommMonInPROP P where
  μ := MonObj.mul (X := (⟨1⟩ : P.Obj))
  η := MonObj.one (X := (⟨1⟩ : P.Obj))
  mul_assoc := by
    let m : P.Hom 2 1 := MonObj.mul (X := (⟨1⟩ : P.Obj))
    have h : P.comp (P.tensor m (P.id 1)) m =
        P.comp (P.id 3) (P.comp (P.tensor (P.id 1) m) m) :=
      MonObj.mul_assoc (X := (⟨1⟩ : P.Obj))
    rwa [P.id_comp] at h
  mul_comm := IsCommMonObj.mul_comm (X := (⟨1⟩ : P.Obj))
  unit_left := MonObj.one_mul (X := (⟨1⟩ : P.Obj))
  unit_right := MonObj.mul_one (X := (⟨1⟩ : P.Obj))

/-- View a `CommComonInPROP P` as a Mathlib `ComonObj` on `⟨1⟩ : P.Obj`. -/
@[instance_reducible]
def CommComonInPROP.toComonObj {P : PROP.{u}} (C : CommComonInPROP P) :
    ComonObj (⟨1⟩ : P.Obj) where
  counit := C.ε
  comul := C.δ
  counit_comul := C.counit_left
  comul_counit := C.counit_right
  comul_assoc := by
    change P.comp C.δ (P.tensor (P.id 1) C.δ) =
      P.comp C.δ (P.comp (P.tensor C.δ (P.id 1)) (P.id 3))
    rw [P.comp_id]
    exact C.comul_assoc.symm

/-- View a `CommComonInPROP P` as a Mathlib `IsCommComonObj` on `⟨1⟩ : P.Obj`. -/
theorem CommComonInPROP.toIsCommComonObj {P : PROP.{u}} (C : CommComonInPROP P) :
    @IsCommComonObj P.Obj _ _ _ (⟨1⟩ : P.Obj) C.toComonObj :=
  @IsCommComonObj.mk P.Obj _ _ _ (⟨1⟩ : P.Obj) C.toComonObj C.comul_comm

/-- Package a `CommComonInPROP P` as an object of Mathlib's `CommComon P.Obj`. -/
def CommComonInPROP.toCommComon {P : PROP.{u}} (C : CommComonInPROP P) : CommComon P.Obj :=
  @CommComon.mk P.Obj _ _ _ (⟨1⟩ : P.Obj) C.toComonObj C.toIsCommComonObj

/-- Recover a `CommComonInPROP P` from a Mathlib commutative comonoid object on `⟨1⟩ : P.Obj`. -/
def CommComonInPROP.ofComonObj {P : PROP.{u}} [ComonObj (⟨1⟩ : P.Obj)]
    [IsCommComonObj (⟨1⟩ : P.Obj)] : CommComonInPROP P where
  δ := ComonObj.comul (X := (⟨1⟩ : P.Obj))
  ε := ComonObj.counit (X := (⟨1⟩ : P.Obj))
  comul_assoc := by
    let d : P.Hom 1 2 := ComonObj.comul (X := (⟨1⟩ : P.Obj))
    have h : P.comp d (P.tensor (P.id 1) d) =
        P.comp d (P.comp (P.tensor d (P.id 1)) (P.id 3)) :=
      ComonObj.comul_assoc (X := (⟨1⟩ : P.Obj))
    rw [P.comp_id] at h
    exact h.symm
  comul_comm := IsCommComonObj.comul_comm (X := (⟨1⟩ : P.Obj))
  counit_left := ComonObj.counit_comul (X := (⟨1⟩ : P.Obj))
  counit_right := ComonObj.comul_counit (X := (⟨1⟩ : P.Obj))

private theorem tensorμ_one_eq_midSwap {P : PROP.{u}} :
    (tensorμ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩ ⟨1⟩ : P.Hom 4 4) =
      P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1)) := by
  dsimp only [tensorμ, MonoidalCategory.whiskerLeft, MonoidalCategory.whiskerRight,
    MonoidalCategory.associator, MonoidalCategory.tensorObj, BraidedCategory.braiding,
    PROP.braidIso]
  simp only [eqToIso.hom, eqToIso.inv, eqToHom_refl]
  change P.comp (P.id 4)
      (P.comp (P.tensor (P.id 1) (P.id 3))
        (P.comp (P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1)))
          (P.comp (P.tensor (P.id 1) (P.id 3)) (P.id 4)))) =
    P.tensor (P.id 1) (P.tensor (P.braid 1 1) (P.id 1))
  rw [P.tensor_id, P.id_comp, P.id_comp, P.comp_id, P.comp_id]

/-- View a `CommBialgInPROP P` as a Mathlib `BimonObj` on `⟨1⟩ : P.Obj`. -/
@[instance_reducible]
def CommBialgInPROP.toBimonObj {P : PROP.{u}} (B : CommBialgInPROP P) :
    BimonObj (⟨1⟩ : P.Obj) where
  toMonObj := B.toCommMonInPROP.toMonObj
  toComonObj := B.toCommComonInPROP.toComonObj
  mul_comul := by
    let _ : MonObj (⟨1⟩ : P.Obj) := B.toCommMonInPROP.toMonObj
    let _ : ComonObj (⟨1⟩ : P.Obj) := B.toCommComonInPROP.toComonObj
    change P.comp B.μ B.δ =
      P.comp (P.tensor B.δ B.δ) (P.comp (tensorμ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩ ⟨1⟩) (P.tensor B.μ B.μ))
    rw [tensorμ_one_eq_midSwap]
    exact B.bialg
  one_comul := by
    let _ : MonObj (⟨1⟩ : P.Obj) := B.toCommMonInPROP.toMonObj
    let _ : ComonObj (⟨1⟩ : P.Obj) := B.toCommComonInPROP.toComonObj
    change P.comp B.η B.δ = P.comp (P.id 0) (P.tensor B.η B.η)
    rw [P.id_comp]
    exact B.unit_comul
  mul_counit := by
    let _ : MonObj (⟨1⟩ : P.Obj) := B.toCommMonInPROP.toMonObj
    let _ : ComonObj (⟨1⟩ : P.Obj) := B.toCommComonInPROP.toComonObj
    change P.comp B.μ B.ε = P.comp (P.tensor B.ε B.ε) (P.id 0)
    rw [P.comp_id]
    exact B.mul_counit
  one_counit := B.unit_counit

/-- Package a `CommBialgInPROP P` as an object of Mathlib's `Bimon P.Obj`. -/
def CommBialgInPROP.toBimon {P : PROP.{u}} (B : CommBialgInPROP P) : Bimon P.Obj :=
  letI : BimonObj (⟨1⟩ : P.Obj) := B.toBimonObj
  .mk' (⟨1⟩ : P.Obj)

/-- Recover a `CommBialgInPROP P` from a commutative/cocommutative Mathlib `BimonObj` on `⟨1⟩`. -/
def CommBialgInPROP.ofBimonObj {P : PROP.{u}} [BimonObj (⟨1⟩ : P.Obj)]
    [IsCommMonObj (⟨1⟩ : P.Obj)] [IsCommComonObj (⟨1⟩ : P.Obj)] : CommBialgInPROP P where
  toCommMonInPROP := CommMonInPROP.ofMonObj
  toCommComonInPROP := CommComonInPROP.ofComonObj
  bialg := by
    let m : P.Hom 2 1 := MonObj.mul (X := (⟨1⟩ : P.Obj))
    let d : P.Hom 1 2 := ComonObj.comul (X := (⟨1⟩ : P.Obj))
    have h : P.comp m d =
        P.comp (P.tensor d d) (P.comp (tensorμ (⟨1⟩ : P.Obj) ⟨1⟩ ⟨1⟩ ⟨1⟩) (P.tensor m m)) :=
      BimonObj.mul_comul (M := (⟨1⟩ : P.Obj))
    rw [tensorμ_one_eq_midSwap] at h
    exact h
  unit_comul := by
    let u : P.Hom 0 1 := MonObj.one (X := (⟨1⟩ : P.Obj))
    let d : P.Hom 1 2 := ComonObj.comul (X := (⟨1⟩ : P.Obj))
    have h : P.comp u d = P.comp (P.id 0) (P.tensor u u) :=
      BimonObj.one_comul (M := (⟨1⟩ : P.Obj))
    rw [P.id_comp] at h
    exact h
  mul_counit := by
    let m : P.Hom 2 1 := MonObj.mul (X := (⟨1⟩ : P.Obj))
    let e : P.Hom 1 0 := ComonObj.counit (X := (⟨1⟩ : P.Obj))
    have h : P.comp m e = P.comp (P.tensor e e) (P.id 0) :=
      BimonObj.mul_counit (M := (⟨1⟩ : P.Obj))
    rw [P.comp_id] at h
    exact h
  unit_counit := BimonObj.one_counit (M := (⟨1⟩ : P.Obj))

end MathlibInterop

end CoherenceTheorems
