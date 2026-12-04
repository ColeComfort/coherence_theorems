/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Universal
public import CoherenceTheorems.Coherence.DecoratedCospan

/-!
# Phase-Decorated Open Hypergraphs and Canonical State-Attachment Reduction

For any commutative monoid of phases `(G : Type) [AddCommMonoid G]` and PROP signature
`S : PROPSignature.{0}`, this file formalizes:

* `PhaseRawOpenHypergraph G S m n`, `PhaseHypergraphIso`, `PhaseRawOpenHypergraph.Equiv`, and the
  quotient `PhaseOpenHypergraph G S m n`.
* Composition (`phaseComp`), tensor (`phaseTensor`), identities (`phaseId`), braidings
  (`phaseBraid`), decorated cospan embedding (`phaseOfDecoratedCospan`), generator embedding
  (`phaseOfGen`), and phase spiders (`phaseSpider`).
* The canonical state-attachment reduction `PhaseRawOpenHypergraph.toPlain` into the extended
  signature `PROPSignature.withPhaseStates S G` adjoining `0 → 1` phase states `phaseState g`.
* Algebraic phase-state laws (`PhaseFrobInPROP.phaseState_zero`, `phaseState_attach`,
  `phaseState_fuse`), the master vertex-merging lemma `eval_attachPhaseStates_eq`, and full
  functoriality of `evalPhase` (`evalPhase_respects_iso`, `evalPhase_id`, `evalPhase_braid`,
  `evalPhase_ofGen`, `evalPhase_ofDecoratedCospan`, `evalPhase_spider`, `evalPhase_tensor`,
  `evalPhase_comp`).
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Auxiliary Combinators: `fiberSum_addCases` and `midSwapEquiv` -/

/-- Fiberwise sum along `Fin.addCases f₁ f₂` splits as the sum of the two fiberwise sums. -/
theorem fiberSum_addCases {G : Type} [AddCommMonoid G] {m n r : ℕ}
    (f₁ : Fin m → Fin r) (f₂ : Fin n → Fin r)
    (φ₁ : Fin m → G) (φ₂ : Fin n → G) (y : Fin r) :
    fiberSum (Fin.addCases f₁ f₂) (Fin.addCases φ₁ φ₂) y =
      fiberSum f₁ φ₁ y + fiberSum f₂ φ₂ y := by
  simp only [fiberSum, Finset.sum_filter, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]

/-- Middle-block transposition equivalence
`Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d))`. -/
def midSwapEquiv (a b c d : ℕ) : Fin ((a + b) + (c + d)) ≃ Fin ((a + c) + (b + d)) where
  toFun := Fin.addCases
    (Fin.addCases (fun x => Fin.castAdd (b + d) (Fin.castAdd c x))
      (fun y => Fin.natAdd (a + c) (Fin.castAdd d y)))
    (Fin.addCases (fun z => Fin.castAdd (b + d) (Fin.natAdd a z))
      (fun w => Fin.natAdd (a + c) (Fin.natAdd b w)))
  invFun := Fin.addCases
    (Fin.addCases (fun x => Fin.castAdd (c + d) (Fin.castAdd b x))
      (fun z => Fin.natAdd (a + b) (Fin.castAdd d z)))
    (Fin.addCases (fun y => Fin.castAdd (c + d) (Fin.natAdd a y))
      (fun w => Fin.natAdd (a + b) (Fin.natAdd c w)))
  left_inv x := by
    refine Fin.addCases (fun ab => ?_) (fun cd => ?_) x
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) ab <;>
        simp only [Fin.addCases_left, Fin.addCases_right]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) cd <;>
        simp only [Fin.addCases_left, Fin.addCases_right]
  right_inv x := by
    refine Fin.addCases (fun ac => ?_) (fun bd => ?_) x
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) ac <;>
        simp only [Fin.addCases_left, Fin.addCases_right]
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) bd <;>
        simp only [Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem midSwapEquiv_ll (a b c d : ℕ) (x : Fin a) :
    midSwapEquiv a b c d (Fin.castAdd (c + d) (Fin.castAdd b x)) =
      Fin.castAdd (b + d) (Fin.castAdd c x) := by
  simp only [midSwapEquiv, Equiv.coe_fn_mk, Fin.addCases_left]

@[simp]
theorem midSwapEquiv_lr (a b c d : ℕ) (y : Fin b) :
    midSwapEquiv a b c d (Fin.castAdd (c + d) (Fin.natAdd a y)) =
      Fin.natAdd (a + c) (Fin.castAdd d y) := by
  simp only [midSwapEquiv, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem midSwapEquiv_rl (a b c d : ℕ) (z : Fin c) :
    midSwapEquiv a b c d (Fin.natAdd (a + b) (Fin.castAdd d z)) =
      Fin.castAdd (b + d) (Fin.natAdd a z) := by
  simp only [midSwapEquiv, Equiv.coe_fn_mk, Fin.addCases_left, Fin.addCases_right]

@[simp]
theorem midSwapEquiv_rr (a b c d : ℕ) (w : Fin d) :
    midSwapEquiv a b c d (Fin.natAdd (a + b) (Fin.natAdd c w)) =
      Fin.natAdd (a + c) (Fin.natAdd b w) := by
  simp only [midSwapEquiv, Equiv.coe_fn_mk, Fin.addCases_right]

/-! ### Phase-State Lemmas in `PhaseFrobInPROP` -/

namespace PhaseFrobInPROP

variable {G : Type} [AddCommMonoid G] {P : PROP.{u}}

/-- Zero-phase state equals the Frobenius unit: `η ≫ phase 0 = η`. -/
theorem phaseState_zero (F : PhaseFrobInPROP G P) :
    P.comp F.η (F.phase 0) = F.η := by
  rw [F.phase_zero, P.comp_id]

/-- Attaching a phase state `η ≫ phase g` onto a wire via `μ` yields `phase g`. -/
theorem phaseState_attach (F : PhaseFrobInPROP G P) (g : G) :
    P.comp (P.tensor (P.id 1) (P.comp F.η (F.phase g))) F.μ = F.phase g := by
  calc
    P.comp (P.tensor (P.id 1) (P.comp F.η (F.phase g))) F.μ
      = P.comp (P.comp (P.tensor (P.id 1) F.η) (P.tensor (P.id 1) (F.phase g))) F.μ := by
        rw [P.tensor_comp, P.id_comp]
    _ = P.comp (P.tensor (P.id 1) F.η) (P.comp (P.tensor (P.id 1) (F.phase g)) F.μ) :=
        P.assoc _ _ _
    _ = P.comp (P.tensor (P.id 1) F.η) (P.comp F.μ (F.phase g)) := by rw [F.phase_mul_right]
    _ = P.comp (P.comp (P.tensor (P.id 1) F.η) F.μ) (F.phase g) := (P.assoc _ _ _).symm
    _ = F.phase g := by rw [F.unit_right, P.id_comp]

/-- Merging two phase states via `μ` adds their phases:
`((η ≫ phase a) ⊗ (η ≫ phase b)) ≫ μ = η ≫ phase (a + b)`. -/
theorem phaseState_fuse (F : PhaseFrobInPROP G P) (a b : G) :
    P.comp (P.tensor (P.comp F.η (F.phase a)) (P.comp F.η (F.phase b))) F.μ =
      P.comp F.η (F.phase (a + b)) := by
  have hzr : (P.tensor (P.comp F.η (F.phase a)) (P.id 0) : P.Hom 0 1) =
      P.comp F.η (F.phase a) := by
    simpa only [homCast_rfl] using P.tensor_zero_right (P.comp F.η (F.phase a))
  calc
    P.comp (P.tensor (P.comp F.η (F.phase a)) (P.comp F.η (F.phase b))) F.μ
      = P.comp (P.comp (P.tensor (P.comp F.η (F.phase a)) (P.id 0))
          (P.tensor (P.id 1) (P.comp F.η (F.phase b)))) F.μ := by
        rw [P.tensor_comp, P.comp_id, P.id_comp]
    _ = P.comp (P.comp (P.comp F.η (F.phase a))
          (P.tensor (P.id 1) (P.comp F.η (F.phase b)))) F.μ := by rw [hzr]
    _ = P.comp (P.comp F.η (F.phase a))
          (P.comp (P.tensor (P.id 1) (P.comp F.η (F.phase b))) F.μ) := P.assoc _ _ _
    _ = P.comp (P.comp F.η (F.phase a)) (F.phase b) := by rw [F.phaseState_attach]
    _ = P.comp F.η (F.phase (a + b)) := by rw [P.assoc, F.phase_add]

end PhaseFrobInPROP

/-! ### Phase-Decorated Open Hypergraphs, Isomorphisms, and Operations -/

/-- A raw open hypergraph decorated with vertex phases in `M`. -/
structure PhaseRawOpenHypergraph (M : Type) (S : PROPSignature.{0}) (m n : ℕ)
    extends RawOpenHypergraph S m n where
  /-- Phase label attached to each vertex of the underlying hypergraph. -/
  phase : Fin G.V → M

/-- A hypergraph isomorphism between phase-decorated open hypergraphs preserving vertex phases. -/
structure PhaseHypergraphIso {G : Type} {S : PROPSignature.{0}} {m n : ℕ}
    (A B : PhaseRawOpenHypergraph G S m n) extends HypergraphIso A.G B.G where
  /-- Vertex phases are preserved along `vEquiv`. -/
  phase_eq : ∀ v : Fin A.G.V, B.phase (vEquiv v) = A.phase v

namespace PhaseHypergraphIso

variable {G : Type} {S : PROPSignature.{0}}

/-- Reflexive phase-preserving hypergraph isomorphism. -/
def refl {m n : ℕ} (A : PhaseRawOpenHypergraph G S m n) : PhaseHypergraphIso A A where
  toHypergraphIso := HypergraphIso.refl A.G
  phase_eq _ := rfl

/-- Inverse of a phase-preserving hypergraph isomorphism. -/
def symm {m n : ℕ} {A B : PhaseRawOpenHypergraph G S m n} (φ : PhaseHypergraphIso A B) :
    PhaseHypergraphIso B A where
  toHypergraphIso := φ.toHypergraphIso.symm
  phase_eq v := by
    change A.phase (φ.vEquiv.symm v) = B.phase v
    rw [← φ.phase_eq (φ.vEquiv.symm v), Equiv.apply_symm_apply]

/-- Composition of phase-preserving hypergraph isomorphisms. -/
def trans {m n : ℕ} {A B C : PhaseRawOpenHypergraph G S m n}
    (φ : PhaseHypergraphIso A B) (ψ : PhaseHypergraphIso B C) : PhaseHypergraphIso A C where
  toHypergraphIso := φ.toHypergraphIso.trans ψ.toHypergraphIso
  phase_eq v := by
    change C.phase (ψ.vEquiv (φ.vEquiv v)) = A.phase v
    rw [ψ.phase_eq, φ.phase_eq]

end PhaseHypergraphIso

namespace PhaseRawOpenHypergraph

variable {G : Type} {S : PROPSignature.{0}}

/-- Boundary- and phase-preserving isomorphism of phase-decorated raw open hypergraphs. -/
def Equiv {m n : ℕ} (A B : PhaseRawOpenHypergraph G S m n) : Prop :=
  ∃ φ : PhaseHypergraphIso A B,
    (∀ i : Fin m, φ.vEquiv (A.left i) = B.left i) ∧
    (∀ j : Fin n, φ.vEquiv (A.right j) = B.right j)

theorem Equiv.refl {m n : ℕ} (A : PhaseRawOpenHypergraph G S m n) : Equiv A A :=
  ⟨PhaseHypergraphIso.refl A, fun _ => rfl, fun _ => rfl⟩

theorem Equiv.symm {m n : ℕ} {A B : PhaseRawOpenHypergraph G S m n}
    (h : Equiv A B) : Equiv B A := by
  obtain ⟨φ, hl, hr⟩ := h
  refine ⟨φ.symm, fun i => ?_, fun j => ?_⟩
  · change φ.vEquiv.symm (B.left i) = A.left i
    rw [← hl i, _root_.Equiv.symm_apply_apply]
  · change φ.vEquiv.symm (B.right j) = A.right j
    rw [← hr j, _root_.Equiv.symm_apply_apply]

theorem Equiv.trans {m n : ℕ} {A B C : PhaseRawOpenHypergraph G S m n}
    (h₁ : Equiv A B) (h₂ : Equiv B C) : Equiv A C := by
  obtain ⟨φ, hl₁, hr₁⟩ := h₁
  obtain ⟨ψ, hl₂, hr₂⟩ := h₂
  exact ⟨φ.trans ψ, fun i => by simp [PhaseHypergraphIso.trans, HypergraphIso.trans, hl₁, hl₂],
    fun j => by simp [PhaseHypergraphIso.trans, HypergraphIso.trans, hr₁, hr₂]⟩

end PhaseRawOpenHypergraph

/-- Quotient of phase-decorated raw open hypergraphs by boundary- and phase-preserving
isomorphism. -/
def PhaseOpenHypergraph (G : Type) (S : PROPSignature.{0}) (m n : ℕ) : Type :=
  Quot (@PhaseRawOpenHypergraph.Equiv G S m n)

namespace PhaseOpenHypergraph

variable {G : Type} {S : PROPSignature.{0}}

/-- Construct a `PhaseOpenHypergraph` from a raw representative. -/
def mk {m n : ℕ} (A : PhaseRawOpenHypergraph G S m n) : PhaseOpenHypergraph G S m n :=
  Quot.mk _ A

/-- Isomorphic representatives determine the same `PhaseOpenHypergraph`. -/
theorem sound {m n : ℕ} {A B : PhaseRawOpenHypergraph G S m n}
    (h : PhaseRawOpenHypergraph.Equiv A B) : mk A = mk B :=
  Quot.sound h

/-- Equal `PhaseOpenHypergraph`s have isomorphic representatives. -/
theorem exact {m n : ℕ} {A B : PhaseRawOpenHypergraph G S m n}
    (h : mk A = mk B) : PhaseRawOpenHypergraph.Equiv A B := by
  have heq := Quot.eq.mp h
  clear h
  induction heq with
  | rel _ _ r => exact r
  | refl _ => exact PhaseRawOpenHypergraph.Equiv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Lift an isomorphism-invariant function to `PhaseOpenHypergraph`. -/
def lift {m n : ℕ} {α : Sort*} (f : PhaseRawOpenHypergraph G S m n → α)
    (hf : ∀ A B, PhaseRawOpenHypergraph.Equiv A B → f A = f B) :
    PhaseOpenHypergraph G S m n → α :=
  Quot.lift f hf

@[simp]
theorem lift_mk {m n : ℕ} {α : Sort*} (f : PhaseRawOpenHypergraph G S m n → α)
    (hf : ∀ A B, PhaseRawOpenHypergraph.Equiv A B → f A = f B)
    (A : PhaseRawOpenHypergraph G S m n) :
    lift f hf (mk A) = f A := rfl

/-- Induction principle for `PhaseOpenHypergraph`. -/
theorem inductionOn {m n : ℕ} {motive : PhaseOpenHypergraph G S m n → Prop}
    (f : PhaseOpenHypergraph G S m n) (h : ∀ A : PhaseRawOpenHypergraph G S m n, motive (mk A)) :
    motive f :=
  Quot.inductionOn f h

end PhaseOpenHypergraph

section PhaseOperations

variable {G : Type} [AddCommMonoid G] {S : PROPSignature.{0}}

/-- Discrete phase-decorated open hypergraph from a decorated cospan `(f, g, φ)`. -/
@[reducible]
def phaseOfDecoratedCospan {m k n : ℕ}
    (f : Fin m → Fin k) (g : Fin n → Fin k) (φ : Fin k → G) :
    PhaseRawOpenHypergraph G S m n where
  toRawOpenHypergraph := RawOpenHypergraph.ofCospan f g
  phase := φ

/-- Identity phase-decorated open hypergraph on `n` wires (zero phases). -/
@[reducible]
def phaseId (n : ℕ) : PhaseRawOpenHypergraph G S n n :=
  phaseOfDecoratedCospan _root_.id _root_.id (fun _ => 0)

/-- Braiding phase-decorated open hypergraph `m + n → n + m` (zero phases). -/
def phaseBraid (m n : ℕ) : PhaseRawOpenHypergraph G S (m + n) (n + m) :=
  phaseOfDecoratedCospan _root_.id (finEquivBraid n m) (fun _ => 0)

/-- Single-hyperedge phase-decorated open hypergraph for generator `g` (zero vertex phases). -/
@[reducible]
def phaseOfGen {m n : ℕ} (g : S.Gen m n) : PhaseRawOpenHypergraph G S m n where
  toRawOpenHypergraph := RawOpenHypergraph.ofGen g
  phase := fun _ => 0

/-- Single-vertex phase spider of phase `g` with `m` inputs and `n` outputs. -/
@[reducible]
def phaseSpider (g : G) (m n : ℕ) : PhaseRawOpenHypergraph G S m n :=
  phaseOfDecoratedCospan (fun _ : Fin m => (0 : Fin 1)) (fun _ : Fin n => (0 : Fin 1)) (fun _ => g)

/-- Parallel composition (tensor product) of phase-decorated open hypergraphs. -/
@[reducible]
def phaseTensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : PhaseRawOpenHypergraph G S m₁ n₁) (B : PhaseRawOpenHypergraph G S m₂ n₂) :
    PhaseRawOpenHypergraph G S (m₁ + m₂) (n₁ + n₂) where
  toRawOpenHypergraph := A.toRawOpenHypergraph.tensor B.toRawOpenHypergraph
  phase := Fin.addCases A.phase B.phase

/-- Sequential composition of phase-decorated open hypergraphs by pushout with fiberwise phase
summation in `G`. -/
@[reducible]
noncomputable def phaseComp {m n k : ℕ}
    (A : PhaseRawOpenHypergraph G S m n) (B : PhaseRawOpenHypergraph G S n k) :
    PhaseRawOpenHypergraph G S m k where
  toRawOpenHypergraph := A.toRawOpenHypergraph.comp B.toRawOpenHypergraph
  phase :=
    fiberSum
      (Fin.addCases
        (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap
        (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap)
      (Fin.addCases A.phase B.phase)

end PhaseOperations

/-! ### Canonical State-Attachment Signature and Reduction `toPlain` -/

/-- Generators of `S` extended with a `0 → 1` phase-state generator `phaseState g` for each
`g : G`. -/
inductive WithPhaseStateGen (S : PROPSignature.{0}) (G : Type) : ℕ → ℕ → Type
  /-- Original generator from `S`. -/
  | orig {m n : ℕ} (g : S.Gen m n) : WithPhaseStateGen S G m n
  /-- Phase state `0 → 1` representing `η ≫ phase g`. -/
  | phaseState (g : G) : WithPhaseStateGen S G 0 1

/-- Signature `S` extended with `0 → 1` phase-state generators indexed by `G`. -/
@[reducible]
def PROPSignature.withPhaseStates (S : PROPSignature.{0}) (G : Type) : PROPSignature.{0} where
  Gen := WithPhaseStateGen S G

/-- Interpretation of `S.withPhaseStates G` in any `PhaseFrobInPROP G P` sending `.orig g` to
`interp g` and `.phaseState a` to `P.comp F.η (F.phase a)`. -/
def withPhaseInterp {G : Type} [AddCommMonoid G] {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    ∀ {m n : ℕ}, (S.withPhaseStates G).Gen m n → P.Hom m n
  | _, _, .orig g => interp g
  | _, _, .phaseState a => P.comp F.η (F.phase a)

/-- Lift a `SigLabel S` into `S.withPhaseStates G`. -/
@[reducible]
def SigLabel.liftPhase (G : Type) {S : PROPSignature.{0}} (l : SigLabel S) :
    SigLabel (S.withPhaseStates G) where
  dom := l.dom
  cod := l.cod
  gen := .orig l.gen

/-- Lift a `FinHypergraph S` into `S.withPhaseStates G` without adding phase states. -/
@[reducible]
def FinHypergraph.liftPhase (G : Type) {S : PROPSignature.{0}} (H : FinHypergraph S) :
    FinHypergraph (S.withPhaseStates G) where
  V := H.V
  E := H.E
  lbl e := (H.lbl e).liftPhase G
  src := H.src
  tgt := H.tgt

/-- Pure phase-state hypergraph on `W` vertices with `k` state edges, where edge `x` has label
`phaseState (φ x)` targeting vertex `f x`. -/
@[reducible]
def phaseStateGraph {S : PROPSignature.{0}} {G : Type} {W k : ℕ}
    (f : Fin k → Fin W) (φ : Fin k → G) : FinHypergraph (S.withPhaseStates G) where
  V := W
  E := k
  lbl x := ⟨0, 1, .phaseState (φ x)⟩
  src _ i := i.elim0
  tgt x _ := f x

/-- Pure phase-state open hypergraph `0 → W` whose `k` edges attach `phaseState (φ x)` to `f x`. -/
@[reducible]
def phaseStateBundle {S : PROPSignature.{0}} {G : Type} {W k : ℕ}
    (f : Fin k → Fin W) (φ : Fin k → G) : RawOpenHypergraph (S.withPhaseStates G) 0 W where
  G := phaseStateGraph f φ
  left := Fin.elim0
  right := _root_.id

/-- Attach `k` phase-state edges `(phaseState (φ x) ↦ f x)` onto a finite `Σ`-hypergraph `H`. -/
@[reducible]
def attachPhaseStatesGraph {S : PROPSignature.{0}} {G : Type} (H : FinHypergraph S)
    {k : ℕ} (f : Fin k → Fin H.V) (φ : Fin k → G) : FinHypergraph (S.withPhaseStates G) :=
  ((H.liftPhase G).disjUnion (phaseStateGraph f φ)).mapVertices (Fin.addCases _root_.id _root_.id)

section AttachHelpers

variable {S : PROPSignature.{0}} {G : Type}

theorem attachPhaseStatesGraph_lbl_castAdd (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (e : Fin H.E) :
    (attachPhaseStatesGraph H f φ).lbl (Fin.castAdd k e) = (H.lbl e).liftPhase G :=
  FinHypergraph.disjUnion_lbl_castAdd (H.liftPhase G) (phaseStateGraph f φ) e

theorem attachPhaseStatesGraph_lbl_natAdd (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (x : Fin k) :
    (attachPhaseStatesGraph H f φ).lbl (Fin.natAdd H.E x) = ⟨0, 1, .phaseState (φ x)⟩ :=
  FinHypergraph.disjUnion_lbl_natAdd (H.liftPhase G) (phaseStateGraph f φ) x

theorem attachPhaseStatesGraph_src_castAdd (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (e : Fin H.E)
    (i : Fin ((attachPhaseStatesGraph H f φ).lbl (Fin.castAdd k e)).dom) :
    (attachPhaseStatesGraph H f φ).src (Fin.castAdd k e) i =
      H.src e (Fin.cast (congrArg (SigLabel.dom (S := S.withPhaseStates G))
        (attachPhaseStatesGraph_lbl_castAdd H f φ e)) i) := by
  dsimp only [attachPhaseStatesGraph, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
  rw [FinHypergraph.disjUnionSrc_castAdd, Fin.addCases_left]; rfl

theorem attachPhaseStatesGraph_src_natAdd_elim0 (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (x : Fin k)
    (i : Fin ((attachPhaseStatesGraph H f φ).lbl (Fin.natAdd H.E x)).dom) {P : Prop} : P :=
  (Fin.cast (congrArg (SigLabel.dom (S := S.withPhaseStates G))
    (attachPhaseStatesGraph_lbl_natAdd H f φ x)) i : Fin 0).elim0

theorem attachPhaseStatesGraph_tgt_castAdd (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (e : Fin H.E)
    (j : Fin ((attachPhaseStatesGraph H f φ).lbl (Fin.castAdd k e)).cod) :
    (attachPhaseStatesGraph H f φ).tgt (Fin.castAdd k e) j =
      H.tgt e (Fin.cast (congrArg (SigLabel.cod (S := S.withPhaseStates G))
        (attachPhaseStatesGraph_lbl_castAdd H f φ e)) j) := by
  dsimp only [attachPhaseStatesGraph, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
  rw [FinHypergraph.disjUnionTgt_castAdd, Fin.addCases_left]; rfl

theorem attachPhaseStatesGraph_tgt_natAdd (H : FinHypergraph S) {k : ℕ}
    (f : Fin k → Fin H.V) (φ : Fin k → G) (x : Fin k)
    (j : Fin ((attachPhaseStatesGraph H f φ).lbl (Fin.natAdd H.E x)).cod) :
    (attachPhaseStatesGraph H f φ).tgt (Fin.natAdd H.E x) j = f x := by
  dsimp only [attachPhaseStatesGraph, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
  rw [FinHypergraph.disjUnionTgt_natAdd, Fin.addCases_right]; rfl

end AttachHelpers

/-- Attach `k` phase-state edges `(phaseState (φ x) ↦ f x)` onto a `RawOpenHypergraph S m n`. -/
@[reducible]
def RawOpenHypergraph.attachPhaseStates {S : PROPSignature.{0}} {G : Type} {m n k : ℕ}
    (H : RawOpenHypergraph S m n) (f : Fin k → Fin H.G.V) (φ : Fin k → G) :
    RawOpenHypergraph (S.withPhaseStates G) m n where
  G := attachPhaseStatesGraph H.G f φ
  left := H.left
  right := H.right

/-- **Canonical State-Attachment Reduction**: translates a `PhaseRawOpenHypergraph G S m n` into
a plain `RawOpenHypergraph (S.withPhaseStates G) m n` by attaching one `0 → 1` edge
`phaseState (A.phase v)` targeting each vertex `v : Fin A.G.V`. -/
@[reducible]
def PhaseRawOpenHypergraph.toPlain {G : Type} {S : PROPSignature.{0}} {m n : ℕ}
    (A : PhaseRawOpenHypergraph G S m n) : RawOpenHypergraph (S.withPhaseStates G) m n :=
  A.toRawOpenHypergraph.attachPhaseStates _root_.id A.phase

/-- Semantic evaluation of a phase-decorated raw open hypergraph in any PROP `P` equipped with a
`PhaseFrobInPROP G P` and generator interpretation `interp`, defined via `toPlain` and
`OpenHypergraphPROP.elim`. -/
noncomputable def evalPhase {G : Type} [AddCommMonoid G] {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : PhaseFrobInPROP G P) (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    {m n : ℕ} (A : PhaseRawOpenHypergraph G S m n) : P.Hom m n :=
  (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map
    (OpenHypergraph.mk A.toPlain)

/-! ### Factoring, Vertex Merging, and Functoriality of `evalPhase` -/

section EvalPhaseTheorems

variable {G : Type} [AddCommMonoid G] {S : PROPSignature.{0}}

/-- Construct a morphism in `OpenHypergraphPROP S` from a `RawOpenHypergraph`, preserving
`(OpenHypergraphPROP S).Hom` at `implicit` transparency for `PROPFunctor` rewrites. -/
def mkOpenHom {S : PROPSignature.{0}} {m n : ℕ} (A : RawOpenHypergraph S m n) :
    (OpenHypergraphPROP S).Hom m n :=
  OpenHypergraph.mk A

omit [AddCommMonoid G] in
/-- Factor `H.attachPhaseStates f φ` in `OpenHypergraphPROP (S.withPhaseStates G)` as
`(id m ⊗ phaseStateBundle f φ) ≫ openVertices H`. -/
theorem attachPhaseStates_eq_comp {m n k : ℕ} (H : RawOpenHypergraph S m n)
    (f : Fin k → Fin H.G.V) (φ : Fin k → G) :
    mkOpenHom (H.attachPhaseStates f φ) =
      (OpenHypergraphPROP (S.withPhaseStates G)).comp
        (homCast (Hom := (OpenHypergraphPROP (S.withPhaseStates G)).Hom) (Nat.add_zero m) rfl
          ((OpenHypergraphPROP (S.withPhaseStates G)).tensor
            ((OpenHypergraphPROP (S.withPhaseStates G)).id m)
            (mkOpenHom (phaseStateBundle f φ))))
        (mkOpenHom ⟨H.G.liftPhase G, Fin.addCases H.left _root_.id, H.right⟩) := by
  let LHS : RawOpenHypergraph (S.withPhaseStates G) m (m + H.G.V) :=
    ⟨(FinHypergraph.discrete (S.withPhaseStates G) m).disjUnion (phaseStateGraph f φ),
     Fin.castAdd H.G.V, _root_.id⟩
  let RHS : RawOpenHypergraph (S.withPhaseStates G) (m + H.G.V) n :=
    ⟨H.G.liftPhase G, Fin.addCases H.left _root_.id, H.right⟩
  have hLHS : homCast (Hom := RawOpenHypergraph (S.withPhaseStates G)) (Nat.add_zero m) rfl
      ((RawOpenHypergraph.id m).tensor (phaseStateBundle f φ)) = LHS := by
    rw [RawOpenHypergraph.homCast_raw]
    simp only [RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
      phaseStateBundle, LHS, RawOpenHypergraph.mk.injEq, true_and]
    refine ⟨heq_of_eq (funext fun i => ?_), heq_of_eq (funext fun x => ?_)⟩
    · dsimp only [Function.comp_apply]
      have hc : Fin.cast (Nat.add_zero m).symm i = Fin.castAdd 0 i := Fin.ext (by simp)
      rw [hc, finFunTensor_apply_castAdd]; rfl
    · dsimp only [Function.comp_apply, Fin.cast_eq_self]
      exact congrFun (FinSetPROP.tensor_id m H.G.V) x
  change OpenHypergraph.mk (H.attachPhaseStates f φ) =
    (OpenHypergraphPROP (S.withPhaseStates G)).comp
      (homCast (Hom := OpenHypergraph (S.withPhaseStates G)) (Nat.add_zero m) rfl
        ((OpenHypergraphPROP (S.withPhaseStates G)).tensor
          (OpenHypergraph.mk (RawOpenHypergraph.id m))
          (OpenHypergraph.mk (phaseStateBundle f φ))))
      (OpenHypergraph.mk RHS)
  rw [OpenHypergraphPROP.tensor_mk, OpenHypergraph.homCast_mk, hLHS, OpenHypergraphPROP.comp_mk]
  have hpoV : IsPushout LHS.right RHS.left (Fin.addCases H.left _root_.id) _root_.id :=
    ⟨fun _ => rfl, fun {s} u v huv => ⟨v, ⟨fun x => (huv x).symm, fun _ => rfl⟩,
      fun h ⟨_, hr⟩ => funext hr⟩⟩
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout LHS.G RHS.G LHS.right RHS.left
    (Fin.addCases H.left _root_.id) _root_.id hpoV
  have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare LHS RHS _ _ _ hsq
  refine OpenHypergraph.sound (RawOpenHypergraph.Equiv.trans ?_ hEq)
  let eE : Fin (H.G.E + k) ≃ Fin ((0 + k) + H.G.E) :=
    (finEquivBraid H.G.E k).trans
      (finEquivTensor (finCongr (Nat.zero_add k).symm) (Equiv.refl (Fin H.G.E)))
  have heE_cast : ∀ e₁ : Fin H.G.E, eE (Fin.castAdd k e₁) = Fin.natAdd (0 + k) e₁ := fun e₁ => by
    dsimp only [eE, Equiv.trans_apply]
    rw [finEquivBraid_apply_castAdd, finEquivTensor_apply_natAdd]; rfl
  have heE_nat : ∀ x : Fin k,
      eE (Fin.natAdd H.G.E x) = Fin.castAdd H.G.E (Fin.natAdd 0 x) := fun x => by
    dsimp only [eE, Equiv.trans_apply]
    rw [finEquivBraid_apply_natAdd, finEquivTensor_apply_castAdd]
    apply Fin.ext; simp
  have hlbl_cast : ∀ e₁ : Fin H.G.E,
      (LHS.G.disjUnion RHS.G).lbl (Fin.natAdd LHS.G.E e₁) =
        (attachPhaseStatesGraph H.G f φ).lbl (Fin.castAdd k e₁) := fun e₁ => by
    rw [attachPhaseStatesGraph_lbl_castAdd]
    exact FinHypergraph.disjUnion_lbl_natAdd LHS.G RHS.G e₁
  have hlbl_nat : ∀ x : Fin k,
      (LHS.G.disjUnion RHS.G).lbl (Fin.castAdd RHS.G.E (Fin.natAdd 0 x)) =
        (attachPhaseStatesGraph H.G f φ).lbl (Fin.natAdd H.G.E x) := fun x => by
    rw [attachPhaseStatesGraph_lbl_natAdd]
    change FinHypergraph.disjUnionLbl LHS.G RHS.G (Fin.castAdd RHS.G.E (Fin.natAdd 0 x)) = _
    rw [FinHypergraph.disjUnion_lbl_castAdd LHS.G RHS.G]
    exact FinHypergraph.disjUnion_lbl_natAdd
      (FinHypergraph.discrete (S.withPhaseStates G) m) (phaseStateGraph f φ) x
  let iso : HypergraphIso (attachPhaseStatesGraph H.G f φ)
      ((LHS.G.disjUnion RHS.G).mapVertices
        (Fin.addCases (Fin.addCases H.left _root_.id) _root_.id)) :=
    { vEquiv := Equiv.refl (Fin H.G.V)
      eEquiv := eE
      lbl_eq := fun e => by
        refine Fin.addCases (m := H.G.E) (n := k) (fun e₁ => ?_) (fun x => ?_) e
        · change (LHS.G.disjUnion RHS.G).lbl (eE (Fin.castAdd k e₁)) = _
          rw [heE_cast, hlbl_cast]
        · change (LHS.G.disjUnion RHS.G).lbl (eE (Fin.natAdd H.G.E x)) = _
          rw [heE_nat, hlbl_nat]
      src_eq := fun e i => by
        revert i
        refine Fin.addCases (m := H.G.E) (n := k) (fun e₁ i => ?_) (fun x i => ?_) e
        · rw [attachPhaseStatesGraph_src_castAdd]
          dsimp only [FinHypergraph.mapVertices, Equiv.refl_apply]
          have hs := FinHypergraph.src_congr (G := LHS.G.disjUnion RHS.G) (heE_cast e₁)
            (congrArg SigLabel.dom (by rw [heE_cast, hlbl_cast])).symm
            (congrArg SigLabel.dom (hlbl_cast e₁)).symm i
          dsimp only [FinHypergraph.disjUnion] at hs
          rw [hs, FinHypergraph.disjUnionSrc_natAdd LHS.G RHS.G, Fin.addCases_right]
          dsimp only [RHS, FinHypergraph.liftPhase, id_eq]
          congr 1
        · exact attachPhaseStatesGraph_src_natAdd_elim0 H.G f φ x i
      tgt_eq := fun e j => by
        revert j
        refine Fin.addCases (m := H.G.E) (n := k) (fun e₁ j => ?_) (fun x j => ?_) e
        · rw [attachPhaseStatesGraph_tgt_castAdd]
          dsimp only [FinHypergraph.mapVertices, Equiv.refl_apply]
          have ht := FinHypergraph.tgt_congr (G := LHS.G.disjUnion RHS.G) (heE_cast e₁)
            (congrArg SigLabel.cod (by rw [heE_cast, hlbl_cast])).symm
            (congrArg SigLabel.cod (hlbl_cast e₁)).symm j
          dsimp only [FinHypergraph.disjUnion] at ht
          rw [ht, FinHypergraph.disjUnionTgt_natAdd LHS.G RHS.G, Fin.addCases_right]
          dsimp only [RHS, FinHypergraph.liftPhase, id_eq]
          congr 1
        · rw [attachPhaseStatesGraph_tgt_natAdd]
          dsimp only [FinHypergraph.mapVertices, Equiv.refl_apply]
          have ht := FinHypergraph.tgt_congr (G := LHS.G.disjUnion RHS.G) (heE_nat x)
            (congrArg SigLabel.cod (by rw [heE_nat, hlbl_nat])).symm
            (congrArg SigLabel.cod (hlbl_nat x)).symm j
          dsimp only [FinHypergraph.disjUnion] at ht
          rw [ht, FinHypergraph.disjUnionTgt_castAdd LHS.G RHS.G, Fin.addCases_left]
          dsimp only [LHS, FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnionTgt_natAdd
            (FinHypergraph.discrete (S.withPhaseStates G) m) (phaseStateGraph f φ),
            Fin.addCases_right]
          rfl }
  refine ⟨iso, fun i => ?_, fun j => ?_⟩
  · dsimp only [iso, LHS, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
      Function.comp_apply, Equiv.refl_apply]
    rw [Fin.addCases_left, Fin.addCases_left]
  · dsimp only [iso, RHS, HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
      Function.comp_apply, Equiv.refl_apply]
    rw [Fin.addCases_right]; rfl

/-- Evaluating the identity phase-state bundle `phaseStateBundle id φ` yields
`FM.map Fin.elim0 ≫ tensorPhase F k φ`. -/
theorem eval_phaseStateBundle_id {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b) (k : ℕ) (φ : Fin k → G) :
    (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map
      (mkOpenHom (phaseStateBundle (S := S) _root_.id φ)) =
    P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (Fin.elim0 : FinSetPROP.Hom 0 k))
      (tensorPhase F k φ) := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  let FM := FinSetPROP.elim F.toCommMonInPROP
  induction k with
  | zero =>
    have h0 : mkOpenHom (phaseStateBundle (S := S) (W := 0) _root_.id φ) =
        (OpenHypergraphPROP (S.withPhaseStates G)).id 0 := by
      refine OpenHypergraph.sound ⟨{
        vEquiv := Equiv.refl _
        eEquiv := Equiv.refl _
        lbl_eq := fun e => e.elim0
        src_eq := fun e => e.elim0
        tgt_eq := fun e => e.elim0 }, fun i => i.elim0, fun j => j.elim0⟩
    change E.map (mkOpenHom (phaseStateBundle _root_.id φ)) =
      P.comp (FM.map (Fin.elim0 : FinSetPROP.Hom 0 0)) (P.id 0)
    have hf0 : (Fin.elim0 : FinSetPROP.Hom 0 0) = FinSetPROP.id 0 := funext fun x => x.elim0
    rw [h0, E.map_id, hf0, FM.map_id, P.id_comp]
  | succ k ih =>
    let φ' : Fin k → G := fun i => φ i.castSucc
    let gLast : G := φ (Fin.last k)
    let G₁ := phaseStateGraph (S := S) _root_.id φ'
    let G₂ := (RawOpenHypergraph.ofGen (S := S.withPhaseStates G) (.phaseState gLast)).G
    have hsplit : mkOpenHom (phaseStateBundle (S := S) _root_.id φ) =
        (OpenHypergraphPROP (S.withPhaseStates G)).tensor
          (mkOpenHom (phaseStateBundle (S := S) _root_.id φ'))
          (OpenHypergraphPROP.ofGen (.phaseState gLast)) := by
      change OpenHypergraph.mk (phaseStateBundle _root_.id φ) =
        OpenHypergraph.mk ((phaseStateBundle _root_.id φ').tensor
          (RawOpenHypergraph.ofGen (.phaseState gLast)))
      refine OpenHypergraph.sound ⟨{
        vEquiv := Equiv.refl _
        eEquiv := Equiv.refl _
        lbl_eq := fun e => by
          refine Fin.lastCases ?_ (fun i => ?_) e
          · change FinHypergraph.disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E (0 : Fin 1)) = _
            rw [FinHypergraph.disjUnion_lbl_natAdd G₁ G₂]
          · change FinHypergraph.disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E i) = _
            rw [FinHypergraph.disjUnion_lbl_castAdd G₁ G₂]
        src_eq := fun _ i => i.elim0
        tgt_eq := fun e j => by
          revert j
          refine Fin.lastCases (fun j => ?_) (fun i j => ?_) e
          · dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Equiv.refl_apply]
            change FinHypergraph.disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E (0 : Fin 1)) _ = Fin.last k
            rw [FinHypergraph.disjUnionTgt_natAdd G₁ G₂]
            apply Fin.ext; simp [G₁, G₂]
          · dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Equiv.refl_apply]
            change FinHypergraph.disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E i) _ = i.castSucc
            rw [FinHypergraph.disjUnionTgt_castAdd G₁ G₂]; rfl },
        fun i => i.elim0,
        fun j => by
          refine Fin.lastCases ?_ (fun i => ?_) j
          · change Fin.last k = finFunTensor _root_.id (Fin.natAdd 0) (Fin.natAdd k (0 : Fin 1))
            rw [finFunTensor_apply_natAdd]; rfl
          · change i.castSucc = finFunTensor _root_.id (Fin.natAdd 0) (Fin.castAdd 1 i)
            rw [finFunTensor_apply_castAdd]; rfl⟩
    change E.map (mkOpenHom (phaseStateBundle _root_.id φ)) =
      P.comp (FM.map (Fin.elim0 : FinSetPROP.Hom 0 (k + 1)))
        (P.tensor (tensorPhase F k φ') (F.phase gLast))
    rw [hsplit, E.map_tensor, ih φ']
    have hgen : E.map (OpenHypergraphPROP.ofGen (.phaseState gLast)) =
        P.comp F.η (F.phase gLast) :=
      OpenHypergraphPROP.elim_map_ofGen F.toSpecialCommFrobInPROP
        (withPhaseInterp F interp) (.phaseState gLast)
    rw [hgen, ← FinSetPROP.elim_map_unit0 F.toCommMonInPROP, ← P.tensor_comp]
    have hten : P.tensor (FM.map (Fin.elim0 : FinSetPROP.Hom 0 k)) (FM.map FinSetPROP.unit0) =
        FM.map (FinSetPROP.tensor (Fin.elim0 : FinSetPROP.Hom 0 k) FinSetPROP.unit0) :=
      (FM.map_tensor (Fin.elim0 : FinSetPROP.Hom 0 k) FinSetPROP.unit0).symm
    rw [hten]
    congr 2
    funext x; exact x.elim0

/-- Evaluating any phase-state bundle `phaseStateBundle f φ` yields
`FM.map Fin.elim0 ≫ tensorPhase F W (fiberSum f φ)`. -/
theorem eval_phaseStateBundle {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {W k : ℕ} (f : Fin k → Fin W) (φ : Fin k → G) :
    (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map
      (mkOpenHom (phaseStateBundle (S := S) f φ)) =
    P.comp ((FinSetPROP.elim F.toCommMonInPROP).map (Fin.elim0 : FinSetPROP.Hom 0 W))
      (tensorPhase F W (fiberSum f φ)) := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  let FM := FinSetPROP.elim F.toCommMonInPROP
  let f' : FinSetPROP.Hom k W := f
  let z₀ : FinSetPROP.Hom 0 k := Fin.elim0
  let zW : FinSetPROP.Hom 0 W := Fin.elim0
  have hcomp : mkOpenHom (phaseStateBundle (S := S) f φ) =
      (OpenHypergraphPROP (S.withPhaseStates G)).comp
        (mkOpenHom (phaseStateBundle (S := S) _root_.id φ))
        ((OpenHypergraphPROP.ofCospanFunctor (S.withPhaseStates G)).map
          (CospanFinSetPROP.ofCospan f _root_.id)) := by
    rw [OpenHypergraphPROP.ofCospanFunctor_ofCospan]
    change OpenHypergraph.mk (phaseStateBundle f φ) =
      OpenHypergraph.mk
        ((phaseStateBundle _root_.id φ).comp (RawOpenHypergraph.ofCospan f _root_.id))
    let G₁ := phaseStateGraph (S := S) _root_.id φ
    let G₂ := FinHypergraph.discrete (S.withPhaseStates G) W
    have hpoV : IsPushout (_root_.id : Fin k → Fin k) f f _root_.id :=
      ⟨fun _ => rfl, fun {s} u v huv => ⟨v, ⟨fun x => (huv x).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout G₁ G₂ _root_.id f f _root_.id hpoV
    have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
      (phaseStateBundle (S := S) _root_.id φ) (RawOpenHypergraph.ofCospan f _root_.id) _ _ _ hsq
    refine OpenHypergraph.sound (RawOpenHypergraph.Equiv.trans ?_ hEq)
    have hcast : ∀ x : Fin k, finCongr (Nat.add_zero k).symm x = Fin.castAdd G₂.E x :=
      fun _ => Fin.ext rfl
    refine ⟨{
      vEquiv := Equiv.refl (Fin W)
      eEquiv := finCongr (Nat.add_zero k).symm
      lbl_eq := fun x => by
        change (G₁.disjUnion G₂).lbl (finCongr (Nat.add_zero k).symm x) = _
        rw [hcast x]
        exact FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ x
      src_eq := fun _ i => i.elim0
      tgt_eq := fun x j => by
        change Fin.addCases f _root_.id
            ((G₁.disjUnion G₂).tgt (finCongr (Nat.add_zero k).symm x) _) = f x
        have ht := FinHypergraph.tgt_congr (G := G₁.disjUnion G₂) (hcast x)
          (congrArg SigLabel.cod (by
            rw [hcast x]; exact FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ x)).symm
          (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ x)).symm j
        rw [ht]
        dsimp only [FinHypergraph.disjUnion]
        rw [FinHypergraph.disjUnionTgt_castAdd G₁ G₂, Fin.addCases_left]; rfl },
      fun i => i.elim0,
      fun j => by
        dsimp only [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
          Function.comp_apply, Equiv.refl_apply]
        rw [Fin.addCases_right]; rfl⟩
  change E.map (mkOpenHom (phaseStateBundle f φ)) =
    P.comp (FM.map zW) (tensorPhase F W (fiberSum f φ))
  rw [hcomp, E.map_comp, eval_phaseStateBundle_id]
  have hcos : E.map ((OpenHypergraphPROP.ofCospanFunctor (S.withPhaseStates G)).map
      (CospanFinSetPROP.ofCospan f _root_.id)) =
      (CospanFinSetPROP.elim F.toSpecialCommFrobInPROP).map
        (CospanFinSetPROP.ofCospan f _root_.id) :=
    OpenHypergraphPROP.elim_map_ofCospan F.toSpecialCommFrobInPROP (withPhaseInterp F interp) _
  have hfm : (CospanFinSetPROP.elim F.toSpecialCommFrobInPROP).map
      (CospanFinSetPROP.ofCospan f _root_.id) = FM.map f' := by
    change ComposeHom.evalPair FM (FinSetOpPROP.elim F.toCommComonInPROP)
      (ComposeHom.mk f' (FinSetOpPROP.id W)) = FM.map f'
    rw [ComposeHom.evalPair_mk, (FinSetOpPROP.elim _).map_id, P.comp_id]
  change P.comp (P.comp (FM.map z₀) (tensorPhase F k φ))
      (E.map ((OpenHypergraphPROP.ofCospanFunctor (S.withPhaseStates G)).map
        (CospanFinSetPROP.ofCospan f _root_.id))) = _
  rw [hcos, hfm, P.assoc, tensorPhase_comp_finSet F f' φ, ← P.assoc, ← FM.map_comp]
  congr 2
  funext x; exact x.elim0

/-- **Master Vertex-Merging Lemma**: attaching `k` phase states `(phaseState (φ x) ↦ f x)` onto
`H` has the exact same `evalPhase` semantics as assigning vertex phases `fiberSum f φ` to `H`. -/
theorem eval_attachPhaseStates_eq {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m n k : ℕ} (H : RawOpenHypergraph S m n) (f : Fin k → Fin H.G.V) (φ : Fin k → G) :
    (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map
      (OpenHypergraph.mk (H.attachPhaseStates f φ)) =
    evalPhase F interp ⟨H, fiberSum f φ⟩ := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  change E.map (mkOpenHom (H.attachPhaseStates f φ)) =
    E.map (mkOpenHom (H.attachPhaseStates _root_.id (fiberSum f φ)))
  rw [attachPhaseStates_eq_comp H f φ, attachPhaseStates_eq_comp H _root_.id (fiberSum f φ),
    E.map_comp, E.map_comp, E.map_homCast, E.map_homCast, E.map_tensor, E.map_tensor]
  congr 3
  rw [eval_phaseStateBundle, eval_phaseStateBundle, fiberSum_id]

/-- `evalPhase` respects boundary- and phase-preserving hypergraph isomorphisms. -/
theorem evalPhase_respects_iso {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m n : ℕ} {A B : PhaseRawOpenHypergraph G S m n}
    (h : PhaseRawOpenHypergraph.Equiv A B) :
    evalPhase F interp A = evalPhase F interp B := by
  obtain ⟨φ, hl, hr⟩ := h
  unfold evalPhase
  congr 1
  apply OpenHypergraph.sound
  refine ⟨{
    vEquiv := φ.vEquiv
    eEquiv := finEquivTensor φ.eEquiv φ.vEquiv
    lbl_eq := fun e => by
      refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ => ?_) (fun v => ?_) e
      · rw [finEquivTensor_apply_castAdd, attachPhaseStatesGraph_lbl_castAdd,
          attachPhaseStatesGraph_lbl_castAdd]
        exact congrArg (SigLabel.liftPhase G) (φ.lbl_eq e₁)
      · rw [finEquivTensor_apply_natAdd, attachPhaseStatesGraph_lbl_natAdd,
          attachPhaseStatesGraph_lbl_natAdd, φ.phase_eq v]
    src_eq := fun e i => by
      revert i
      refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ i => ?_) (fun v i => ?_) e
      · rw [attachPhaseStatesGraph_src_castAdd]
        rw [FinHypergraph.src_congr (G := attachPhaseStatesGraph B.G _root_.id B.phase)
          (finEquivTensor_apply_castAdd φ.eEquiv φ.vEquiv e₁) _
          (by rw [attachPhaseStatesGraph_lbl_castAdd, attachPhaseStatesGraph_lbl_castAdd]
              exact congrArg (SigLabel.dom (S := S.withPhaseStates G))
                (congrArg (SigLabel.liftPhase G) (φ.lbl_eq e₁).symm))]
        rw [attachPhaseStatesGraph_src_castAdd, ← φ.src_eq e₁]
        congr 1
      · exact attachPhaseStatesGraph_src_natAdd_elim0 A.G _root_.id A.phase v i
    tgt_eq := fun e j => by
      revert j
      refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ j => ?_) (fun v j => ?_) e
      · rw [attachPhaseStatesGraph_tgt_castAdd]
        rw [FinHypergraph.tgt_congr (G := attachPhaseStatesGraph B.G _root_.id B.phase)
          (finEquivTensor_apply_castAdd φ.eEquiv φ.vEquiv e₁) _
          (by rw [attachPhaseStatesGraph_lbl_castAdd, attachPhaseStatesGraph_lbl_castAdd]
              exact congrArg (SigLabel.cod (S := S.withPhaseStates G))
                (congrArg (SigLabel.liftPhase G) (φ.lbl_eq e₁).symm))]
        rw [attachPhaseStatesGraph_tgt_castAdd, ← φ.tgt_eq e₁]
        congr 1
      · rw [attachPhaseStatesGraph_tgt_natAdd]
        rw [FinHypergraph.tgt_congr (G := attachPhaseStatesGraph B.G _root_.id B.phase)
          (finEquivTensor_apply_natAdd φ.eEquiv φ.vEquiv v) _
          (by rw [attachPhaseStatesGraph_lbl_natAdd, attachPhaseStatesGraph_lbl_natAdd])]
        rw [attachPhaseStatesGraph_tgt_natAdd]; rfl }, hl, hr⟩

/-- Evaluating `H` with zero vertex phases equals evaluating `H.liftPhase G` directly. -/
theorem evalPhase_zero_phases {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m n : ℕ} (H : RawOpenHypergraph S m n) :
    evalPhase F interp ⟨H, fun _ => 0⟩ =
      (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map
        (OpenHypergraph.mk ⟨H.G.liftPhase G, H.left, H.right⟩) := by
  have hfs : fiberSum (Fin.elim0 : Fin 0 → Fin H.G.V) (Fin.elim0 : Fin 0 → G) = fun _ => 0 := by
    funext v; simp [fiberSum]
  rw [← hfs, ← eval_attachPhaseStates_eq]
  congr 1
  apply OpenHypergraph.sound
  refine ⟨{
    vEquiv := Equiv.refl _
    eEquiv := finCongr (Nat.add_zero H.G.E)
    lbl_eq := fun e => by
      have hcast : e = Fin.castAdd 0 (Fin.cast (Nat.add_zero H.G.E) e) := Fin.ext (by simp)
      change (H.G.lbl (Fin.cast (Nat.add_zero H.G.E) e)).liftPhase G =
        (attachPhaseStatesGraph H.G Fin.elim0 Fin.elim0).lbl e
      conv_rhs => rw [hcast]
      rw [attachPhaseStatesGraph_lbl_castAdd]
    src_eq := fun e i => by
      have hcast : e = Fin.castAdd 0 (Fin.cast (Nat.add_zero H.G.E) e) := Fin.ext (by simp)
      change H.G.src (Fin.cast (Nat.add_zero H.G.E) e) _ =
        (attachPhaseStatesGraph H.G Fin.elim0 Fin.elim0).src e (Fin.cast rfl i)
      rw [FinHypergraph.src_congr hcast rfl (by rw [← hcast])]
      rw [attachPhaseStatesGraph_src_castAdd]
      congr 1
    tgt_eq := fun e j => by
      have hcast : e = Fin.castAdd 0 (Fin.cast (Nat.add_zero H.G.E) e) := Fin.ext (by simp)
      change H.G.tgt (Fin.cast (Nat.add_zero H.G.E) e) _ =
        (attachPhaseStatesGraph H.G Fin.elim0 Fin.elim0).tgt e (Fin.cast rfl j)
      rw [FinHypergraph.tgt_congr hcast rfl (by rw [← hcast])]
      rw [attachPhaseStatesGraph_tgt_castAdd]
      congr 1 }, fun _ => rfl, fun _ => rfl⟩

/-- `evalPhase` preserves identities. -/
theorem evalPhase_id {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b) (n : ℕ) :
    evalPhase F interp (phaseId (G := G) (S := S) n) = P.id n := by
  rw [phaseId, phaseOfDecoratedCospan, evalPhase_zero_phases]
  have hid : OpenHypergraph.mk
      (⟨(FinHypergraph.discrete S n).liftPhase G, _root_.id, _root_.id⟩ :
        RawOpenHypergraph (S.withPhaseStates G) n n) =
      (OpenHypergraphPROP (S.withPhaseStates G)).id n := by
    refine OpenHypergraph.sound ⟨{
      vEquiv := Equiv.refl _
      eEquiv := Equiv.refl _
      lbl_eq := fun e => e.elim0
      src_eq := fun e => e.elim0
      tgt_eq := fun e => e.elim0 }, fun _ => rfl, fun _ => rfl⟩
  rw [hid]
  exact (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)).map_id n

/-- `evalPhase` preserves braidings. -/
theorem evalPhase_braid {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b) (m n : ℕ) :
    evalPhase F interp (phaseBraid (G := G) (S := S) m n) = P.braid m n := by
  rw [phaseBraid, phaseOfDecoratedCospan, evalPhase_zero_phases]
  have hbr : OpenHypergraph.mk
      (⟨(FinHypergraph.discrete S (m + n)).liftPhase G, _root_.id, finEquivBraid n m⟩ :
        RawOpenHypergraph (S.withPhaseStates G) (m + n) (n + m)) =
      (OpenHypergraphPROP (S.withPhaseStates G)).braid m n := by
    refine OpenHypergraph.sound ⟨{
      vEquiv := Equiv.refl _
      eEquiv := Equiv.refl _
      lbl_eq := fun e => e.elim0
      src_eq := fun e => e.elim0
      tgt_eq := fun e => e.elim0 }, fun _ => rfl, fun _ => rfl⟩
  rw [hbr]
  exact (OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP
    (withPhaseInterp F interp)).map_braid m n

/-- `evalPhase` sends `phaseOfGen g` to `interp g`. -/
theorem evalPhase_ofGen {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b) {m n : ℕ} (g : S.Gen m n) :
    evalPhase F interp (phaseOfGen (G := G) g) = interp g := by
  rw [phaseOfGen, evalPhase_zero_phases]
  exact OpenHypergraphPROP.elim_map_ofGen F.toSpecialCommFrobInPROP
    (withPhaseInterp F interp) (.orig g)

/-- `evalPhase` on a decorated cospan agrees with `DecoratedCospanPROP.elim F`. -/
theorem evalPhase_ofDecoratedCospan {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) (φ : Fin k → G) :
    evalPhase F interp (phaseOfDecoratedCospan (S := S) f g φ) =
      (DecoratedCospanPROP.elim F).map (DecoratedCospanPROP.ofRaw f g φ) := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  let FM := FinSetPROP.elim F.toCommMonInPROP
  let FC := FinSetOpPROP.elim F.toCommComonInPROP
  let f' : FinSetPROP.Hom m k := f
  let g' : FinSetOpPROP.Hom k n := g
  let zK : FinSetPROP.Hom 0 k := Fin.elim0
  let fi : FinSetPROP.Hom (m + k) k := Fin.addCases f _root_.id
  have hdec : (DecoratedCospanPROP.elim F).map (DecoratedCospanPROP.ofRaw f g φ) =
      P.comp (P.comp (FM.map f') (tensorPhase F k φ)) (FC.map g') :=
    ComposeHom.evalPair_mk (FinSetDecPROP.elim F) FC (FinSetDecPROP.mk f φ) g'
  rw [hdec]
  change E.map (mkOpenHom ((RawOpenHypergraph.ofCospan f g).attachPhaseStates _root_.id φ)) =
    P.comp (P.comp (FM.map f') (tensorPhase F k φ)) (FC.map g')
  rw [attachPhaseStates_eq_comp, E.map_comp, E.map_homCast, E.map_tensor, E.map_id,
    eval_phaseStateBundle_id]
  have hopen : E.map (mkOpenHom
      (⟨(FinHypergraph.discrete S k).liftPhase G, Fin.addCases f _root_.id, g⟩ :
        RawOpenHypergraph (S.withPhaseStates G) (m + k) n)) =
      P.comp (FM.map fi) (FC.map g') := by
    have heq : mkOpenHom
        (⟨(FinHypergraph.discrete S k).liftPhase G, Fin.addCases f _root_.id, g⟩ :
          RawOpenHypergraph (S.withPhaseStates G) (m + k) n) =
        (OpenHypergraphPROP.ofCospanFunctor (S.withPhaseStates G)).map
          (CospanFinSetPROP.ofCospan fi g') := by
      refine OpenHypergraph.sound ⟨{
        vEquiv := Equiv.refl _
        eEquiv := Equiv.refl _
        lbl_eq := fun e => e.elim0
        src_eq := fun e => e.elim0
        tgt_eq := fun e => e.elim0 }, fun _ => rfl, fun _ => rfl⟩
    rw [heq]
    have hc := OpenHypergraphPROP.elim_map_ofCospan F.toSpecialCommFrobInPROP
      (withPhaseInterp F interp) (CospanFinSetPROP.ofCospan fi g')
    exact hc.trans (ComposeHom.evalPair_mk FM FC fi g')
  rw [hopen]
  have hfac : P.tensor (P.id m) (P.comp (FM.map zK) (tensorPhase F k φ)) =
      P.comp (P.tensor (P.id m) (FM.map zK))
        (tensorPhase F (m + k) (Fin.addCases (fun _ => 0) φ)) := by
    rw [tensorPhase_append, tensorPhase_zero, P.tensor_comp, P.id_comp]
  have hhc : homCast (Nat.add_zero m) rfl
      (P.comp (P.tensor (P.id m) (FM.map zK))
        (tensorPhase F (m + k) (Fin.addCases (fun _ => 0) φ))) =
      P.comp (homCast (Nat.add_zero m) rfl (P.tensor (P.id m) (FM.map zK)))
        (tensorPhase F (m + k) (Fin.addCases (fun _ => 0) φ)) := by
    simp only [homCast_rfl]
  rw [hfac, hhc, ← P.assoc _ (FM.map fi) (FC.map g'), P.assoc (homCast _ _ _),
    tensorPhase_comp_finSet F fi]
  have hfs : fiberSum fi (Fin.addCases (fun _ : Fin m => (0 : G)) φ) = φ := by
    funext y
    dsimp only [fi]
    rw [fiberSum_addCases, fiberSum_zero, fiberSum_id, zero_add]
  rw [hfs, ← P.assoc]
  congr 2
  have hfm : P.comp
      (homCast (Nat.add_zero m) rfl (P.tensor (P.id m) (FM.map zK))) (FM.map fi) = FM.map f' := by
    rw [← FM.map_id m, ← FM.map_tensor, ← FM.map_homCast, ← FM.map_comp]
    congr 1
    funext i
    let ft : FinSetPROP.Hom (m + 0) (m + k) :=
      finFunTensor (_root_.id : Fin m → Fin m) (Fin.elim0 : Fin 0 → Fin k)
    change Fin.addCases f _root_.id (homCast (Hom := FinSetPROP.Hom) (Nat.add_zero m) rfl ft i) =
      f i
    rw [homCast_rfl]
    have h1 : (i : Fin (m + 0)) = Fin.castAdd 0 i := Fin.ext rfl
    change Fin.addCases f _root_.id
      (finFunTensor (_root_.id : Fin m → Fin m) (Fin.elim0 : Fin 0 → Fin k) i) = f i
    rw [h1, finFunTensor_apply_castAdd, id_eq, Fin.addCases_left, ← h1]
  rw [hfm]

/-- `evalPhase` sends `phaseSpider g m n` to `F.spider g m n`. -/
theorem evalPhase_spider {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b) (g : G) (m n : ℕ) :
    evalPhase F interp (phaseSpider (S := S) g m n) = F.spider g m n := by
  rw [phaseSpider, evalPhase_ofDecoratedCospan]
  exact DecoratedCospanPROP.elim_map_spiderCospan F g m n

/-- `evalPhase` preserves tensor products (`phaseTensor`). -/
theorem evalPhase_tensor {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m₁ n₁ m₂ n₂ : ℕ}
    (A : PhaseRawOpenHypergraph G S m₁ n₁) (B : PhaseRawOpenHypergraph G S m₂ n₂) :
    evalPhase F interp (phaseTensor A B) =
      P.tensor (evalPhase F interp A) (evalPhase F interp B) := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  have ht : P.tensor (evalPhase F interp A) (evalPhase F interp B) =
      E.map (OpenHypergraph.mk (A.toPlain.tensor B.toPlain)) :=
    (E.map_tensor (OpenHypergraph.mk A.toPlain) (OpenHypergraph.mk B.toPlain)).symm
  rw [ht]
  unfold evalPhase
  congr 1
  apply OpenHypergraph.sound
  let GA := attachPhaseStatesGraph A.G _root_.id A.phase
  let GB := attachPhaseStatesGraph B.G _root_.id B.phase
  let GAB := attachPhaseStatesGraph (A.G.disjUnion B.G) _root_.id (Fin.addCases A.phase B.phase)
  let iso : HypergraphIso (GA.disjUnion GB) GAB :=
    { vEquiv := Equiv.refl (Fin (A.G.V + B.G.V))
      eEquiv := midSwapEquiv A.G.E A.G.V B.G.E B.G.V
      lbl_eq := fun e => by
        refine Fin.addCases (m := A.G.E + A.G.V) (n := B.G.E + B.G.V)
          (fun eA => ?_) (fun eB => ?_) e
        · refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ => ?_) (fun v₁ => ?_) eA
          · rw [midSwapEquiv_ll, attachPhaseStatesGraph_lbl_castAdd]
            change _ = FinHypergraph.disjUnionLbl GA GB
              (Fin.castAdd (B.G.E + B.G.V) (Fin.castAdd A.G.V e₁))
            rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd]
            dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd]
          · rw [midSwapEquiv_lr, attachPhaseStatesGraph_lbl_natAdd]
            change _ = FinHypergraph.disjUnionLbl GA GB
              (Fin.castAdd (B.G.E + B.G.V) (Fin.natAdd A.G.E v₁))
            rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
              Fin.addCases_left]
        · refine Fin.addCases (m := B.G.E) (n := B.G.V) (fun e₂ => ?_) (fun v₂ => ?_) eB
          · rw [midSwapEquiv_rl, attachPhaseStatesGraph_lbl_castAdd]
            change _ = FinHypergraph.disjUnionLbl GA GB
              (Fin.natAdd (A.G.E + A.G.V) (Fin.castAdd B.G.V e₂))
            rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd]
            dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd]
          · rw [midSwapEquiv_rr, attachPhaseStatesGraph_lbl_natAdd]
            change _ = FinHypergraph.disjUnionLbl GA GB
              (Fin.natAdd (A.G.E + A.G.V) (Fin.natAdd B.G.E v₂))
            rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
              Fin.addCases_right]
      src_eq := fun e i => by
        revert i
        refine Fin.addCases (m := A.G.E + A.G.V) (n := B.G.E + B.G.V)
          (fun eA => ?_) (fun eB => ?_) e
        · refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ i => ?_) (fun v₁ i => ?_) eA
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_castAdd GA GB, attachPhaseStatesGraph_src_castAdd]
            rw [FinHypergraph.src_congr (G := GAB) (midSwapEquiv_ll A.G.E A.G.V B.G.E B.G.V e₁) _
              (by rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                    attachPhaseStatesGraph_lbl_castAdd]
                  dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd])]
            rw [attachPhaseStatesGraph_src_castAdd]
            dsimp only [FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_castAdd]
            congr 2
          · exact attachPhaseStatesGraph_src_natAdd_elim0 A.G _root_.id A.phase v₁
              (Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd GA GB _)) i)
        · refine Fin.addCases (m := B.G.E) (n := B.G.V) (fun e₂ i => ?_) (fun v₂ i => ?_) eB
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_natAdd GA GB, attachPhaseStatesGraph_src_castAdd]
            rw [FinHypergraph.src_congr (G := GAB) (midSwapEquiv_rl A.G.E A.G.V B.G.E B.G.V e₂) _
              (by rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                    attachPhaseStatesGraph_lbl_castAdd]
                  dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd])]
            rw [attachPhaseStatesGraph_src_castAdd]
            dsimp only [FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_natAdd]
            congr 2
          · exact attachPhaseStatesGraph_src_natAdd_elim0 B.G _root_.id B.phase v₂
              (Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd GA GB _)) i)
      tgt_eq := fun e j => by
        revert j
        refine Fin.addCases (m := A.G.E + A.G.V) (n := B.G.E + B.G.V)
          (fun eA => ?_) (fun eB => ?_) e
        · refine Fin.addCases (m := A.G.E) (n := A.G.V) (fun e₁ j => ?_) (fun v₁ j => ?_) eA
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_castAdd GA GB, attachPhaseStatesGraph_tgt_castAdd]
            rw [FinHypergraph.tgt_congr (G := GAB) (midSwapEquiv_ll A.G.E A.G.V B.G.E B.G.V e₁) _
              (by rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                    attachPhaseStatesGraph_lbl_castAdd]
                  dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd])]
            rw [attachPhaseStatesGraph_tgt_castAdd]
            dsimp only [FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_castAdd]
            congr 2
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_castAdd GA GB, attachPhaseStatesGraph_tgt_natAdd]
            rw [FinHypergraph.tgt_congr (G := GAB) (midSwapEquiv_lr A.G.E A.G.V B.G.E B.G.V v₁) _
              (by rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
                    attachPhaseStatesGraph_lbl_natAdd, Fin.addCases_left])]
            rw [attachPhaseStatesGraph_tgt_natAdd]; rfl
        · refine Fin.addCases (m := B.G.E) (n := B.G.V) (fun e₂ j => ?_) (fun v₂ j => ?_) eB
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_natAdd GA GB, attachPhaseStatesGraph_tgt_castAdd]
            rw [FinHypergraph.tgt_congr (G := GAB) (midSwapEquiv_rl A.G.E A.G.V B.G.E B.G.V e₂) _
              (by rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                    attachPhaseStatesGraph_lbl_castAdd]
                  dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd])]
            rw [attachPhaseStatesGraph_tgt_castAdd]
            dsimp only [FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_natAdd]
            congr 2
          · dsimp only [Equiv.refl_apply, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_natAdd GA GB, attachPhaseStatesGraph_tgt_natAdd]
            rw [FinHypergraph.tgt_congr (G := GAB) (midSwapEquiv_rr A.G.E A.G.V B.G.E B.G.V v₂) _
              (by rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
                    attachPhaseStatesGraph_lbl_natAdd, Fin.addCases_right])]
            rw [attachPhaseStatesGraph_tgt_natAdd]; rfl }
  exact ⟨iso.symm, fun _ => rfl, fun _ => rfl⟩

/-- Canonical isomorphism between `pushoutDiscrete` of phase-state-attached hypergraphs and
`attachPhaseStatesGraph` of the underlying `pushoutDiscrete` hypergraph. -/
noncomputable def pushoutAttachPhaseStatesIso {k : ℕ}
    (G₁ G₂ : FinHypergraph S) (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (φ₁ : Fin G₁.V → G) (φ₂ : Fin G₂.V → G) :
    HypergraphIso
      (FinHypergraph.pushoutDiscrete
        (attachPhaseStatesGraph G₁ _root_.id φ₁)
        (attachPhaseStatesGraph G₂ _root_.id φ₂) f₁ f₂)
      (attachPhaseStatesGraph
        (FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂)
        (Fin.addCases
          (FinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂).vMap
          (FinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂).vMap)
        (Fin.addCases φ₁ φ₂)) :=
  let GA := attachPhaseStatesGraph G₁ _root_.id φ₁
  let GB := attachPhaseStatesGraph G₂ _root_.id φ₂
  let qIn : Fin (G₁.V + G₂.V) → Fin (FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂).V :=
    Fin.addCases
      (FinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂).vMap
      (FinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂).vMap
  let GP := attachPhaseStatesGraph
    (FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂) qIn (Fin.addCases φ₁ φ₂)
  { vEquiv := Equiv.refl _
    eEquiv := midSwapEquiv G₁.E G₁.V G₂.E G₂.V
    lbl_eq := fun e => by
      refine Fin.addCases (m := G₁.E + G₁.V) (n := G₂.E + G₂.V)
        (fun eA => ?_) (fun eB => ?_) e
      · refine Fin.addCases (m := G₁.E) (n := G₁.V) (fun e₁ => ?_) (fun v₁ => ?_) eA
        · rw [midSwapEquiv_ll, attachPhaseStatesGraph_lbl_castAdd]
          change _ = FinHypergraph.disjUnionLbl GA GB
            (Fin.castAdd (G₂.E + G₂.V) (Fin.castAdd G₁.V e₁))
          rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd]
          dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnion_lbl_castAdd]
        · rw [midSwapEquiv_lr, attachPhaseStatesGraph_lbl_natAdd]
          change _ = FinHypergraph.disjUnionLbl GA GB
            (Fin.castAdd (G₂.E + G₂.V) (Fin.natAdd G₁.E v₁))
          rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
            Fin.addCases_left]
      · refine Fin.addCases (m := G₂.E) (n := G₂.V) (fun e₂ => ?_) (fun v₂ => ?_) eB
        · rw [midSwapEquiv_rl, attachPhaseStatesGraph_lbl_castAdd]
          change _ = FinHypergraph.disjUnionLbl GA GB
            (Fin.natAdd (G₁.E + G₁.V) (Fin.castAdd G₂.V e₂))
          rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd]
          dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnion_lbl_natAdd]
        · rw [midSwapEquiv_rr, attachPhaseStatesGraph_lbl_natAdd]
          change _ = FinHypergraph.disjUnionLbl GA GB
            (Fin.natAdd (G₁.E + G₁.V) (Fin.natAdd G₂.E v₂))
          rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_natAdd,
            Fin.addCases_right]
    src_eq := fun e i => by
      revert i
      refine Fin.addCases (m := G₁.E + G₁.V) (n := G₂.E + G₂.V)
        (fun eA => ?_) (fun eB => ?_) e
      · refine Fin.addCases (m := G₁.E) (n := G₁.V) (fun e₁ i => ?_) (fun v₁ i => ?_) eA
        · rw [FinHypergraph.src_congr (G := GP) (midSwapEquiv_ll G₁.E G₁.V G₂.E G₂.V e₁) _
            (by rw [attachPhaseStatesGraph_lbl_castAdd]
                change _ = ((FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂).lbl
                  (Fin.castAdd G₂.E e₁)).dom
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                  FinHypergraph.disjUnion_lbl_castAdd])]
          rw [attachPhaseStatesGraph_src_castAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnionSrc_castAdd GA GB, attachPhaseStatesGraph_src_castAdd,
            FinHypergraph.disjUnionSrc_castAdd]
          congr 3
        · exact attachPhaseStatesGraph_src_natAdd_elim0 G₁ _root_.id φ₁ v₁
            (Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd GA GB _)) i)
      · refine Fin.addCases (m := G₂.E) (n := G₂.V) (fun e₂ i => ?_) (fun v₂ i => ?_) eB
        · rw [FinHypergraph.src_congr (G := GP) (midSwapEquiv_rl G₁.E G₁.V G₂.E G₂.V e₂) _
            (by rw [attachPhaseStatesGraph_lbl_castAdd]
                change _ = ((FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂).lbl
                  (Fin.natAdd G₁.E e₂)).dom
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                  FinHypergraph.disjUnion_lbl_natAdd])]
          rw [attachPhaseStatesGraph_src_castAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnionSrc_natAdd GA GB, attachPhaseStatesGraph_src_castAdd,
            FinHypergraph.disjUnionSrc_natAdd]
          congr 3
        · exact attachPhaseStatesGraph_src_natAdd_elim0 G₂ _root_.id φ₂ v₂
            (Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd GA GB _)) i)
    tgt_eq := fun e j => by
      revert j
      refine Fin.addCases (m := G₁.E + G₁.V) (n := G₂.E + G₂.V)
        (fun eA => ?_) (fun eB => ?_) e
      · refine Fin.addCases (m := G₁.E) (n := G₁.V) (fun e₁ j => ?_) (fun v₁ j => ?_) eA
        · rw [FinHypergraph.tgt_congr (G := GP) (midSwapEquiv_ll G₁.E G₁.V G₂.E G₂.V e₁) _
            (by rw [attachPhaseStatesGraph_lbl_castAdd]
                change _ = ((FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂).lbl
                  (Fin.castAdd G₂.E e₁)).cod
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                  FinHypergraph.disjUnion_lbl_castAdd])]
          rw [attachPhaseStatesGraph_tgt_castAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnionTgt_castAdd GA GB, attachPhaseStatesGraph_tgt_castAdd,
            FinHypergraph.disjUnionTgt_castAdd]
          congr 3
        · rw [FinHypergraph.tgt_congr (G := GP) (midSwapEquiv_lr G₁.E G₁.V G₂.E G₂.V v₁) _
            (by rw [attachPhaseStatesGraph_lbl_natAdd]
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_castAdd GA GB, attachPhaseStatesGraph_lbl_natAdd])]
          rw [attachPhaseStatesGraph_tgt_natAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion, qIn]
          rw [FinHypergraph.disjUnionTgt_castAdd GA GB, attachPhaseStatesGraph_tgt_natAdd,
            Fin.addCases_left, Fin.addCases_left, FinHypergraph.pushoutInlHom_vMap]; rfl
      · refine Fin.addCases (m := G₂.E) (n := G₂.V) (fun e₂ j => ?_) (fun v₂ j => ?_) eB
        · rw [FinHypergraph.tgt_congr (G := GP) (midSwapEquiv_rl G₁.E G₁.V G₂.E G₂.V e₂) _
            (by rw [attachPhaseStatesGraph_lbl_castAdd]
                change _ = ((FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂).lbl
                  (Fin.natAdd G₁.E e₂)).cod
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_castAdd,
                  FinHypergraph.disjUnion_lbl_natAdd])]
          rw [attachPhaseStatesGraph_tgt_castAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion]
          rw [FinHypergraph.disjUnionTgt_natAdd GA GB, attachPhaseStatesGraph_tgt_castAdd,
            FinHypergraph.disjUnionTgt_natAdd]
          congr 3
        · rw [FinHypergraph.tgt_congr (G := GP) (midSwapEquiv_rr G₁.E G₁.V G₂.E G₂.V v₂) _
            (by rw [attachPhaseStatesGraph_lbl_natAdd]
                dsimp only [FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
                  FinHypergraph.disjUnion]
                rw [FinHypergraph.disjUnion_lbl_natAdd GA GB, attachPhaseStatesGraph_lbl_natAdd])]
          rw [attachPhaseStatesGraph_tgt_natAdd]
          dsimp only [Equiv.refl_apply, FinHypergraph.pushoutDiscrete, FinHypergraph.mapVertices,
            FinHypergraph.disjUnion, qIn]
          rw [FinHypergraph.disjUnionTgt_natAdd GA GB, attachPhaseStatesGraph_tgt_natAdd,
            Fin.addCases_right, Fin.addCases_right, FinHypergraph.pushoutInrHom_vMap]; rfl }

/-- `evalPhase` preserves sequential composition (`phaseComp`), fusing phases of merged vertices
by addition in `G`. -/
theorem evalPhase_comp {P : PROP.{u}} (F : PhaseFrobInPROP G P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {m n k : ℕ}
    (A : PhaseRawOpenHypergraph G S m n) (B : PhaseRawOpenHypergraph G S n k) :
    evalPhase F interp (phaseComp A B) =
      P.comp (evalPhase F interp A) (evalPhase F interp B) := by
  let E : PROPFunctor (OpenHypergraphPROP (S.withPhaseStates G)) P :=
    OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP (withPhaseInterp F interp)
  have hc : P.comp (evalPhase F interp A) (evalPhase F interp B) =
      E.map (OpenHypergraph.mk (A.toPlain.comp B.toPlain)) :=
    (E.map_comp (OpenHypergraph.mk A.toPlain) (OpenHypergraph.mk B.toPlain)).symm
  rw [hc, phaseComp, ← eval_attachPhaseStates_eq]
  congr 1
  apply OpenHypergraph.sound
  refine ⟨(pushoutAttachPhaseStatesIso A.G B.G A.right B.left A.phase B.phase).symm,
    fun i => ?_, fun j => ?_⟩
  · dsimp only [pushoutAttachPhaseStatesIso, HypergraphIso.symm, Equiv.refl_symm, Equiv.refl_apply,
      RawOpenHypergraph.comp, PhaseRawOpenHypergraph.toPlain, RawOpenHypergraph.attachPhaseStates,
      Function.comp_apply]
    rw [FinHypergraph.pushoutInlHom_vMap, FinHypergraph.pushoutInlHom_vMap]
  · dsimp only [pushoutAttachPhaseStatesIso, HypergraphIso.symm, Equiv.refl_symm, Equiv.refl_apply,
      RawOpenHypergraph.comp, PhaseRawOpenHypergraph.toPlain, RawOpenHypergraph.attachPhaseStates,
      Function.comp_apply]
    rw [FinHypergraph.pushoutInrHom_vMap, FinHypergraph.pushoutInrHom_vMap]

end EvalPhaseTheorems

end CoherenceTheorems
