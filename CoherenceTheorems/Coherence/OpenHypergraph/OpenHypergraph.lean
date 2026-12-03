/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Pushout

/-!
# Open Hypergraphs and `OpenHypergraphPROP`

Defines raw open hypergraphs `RawOpenHypergraph S m n`, their boundary-preserving isomorphism
relation `RawOpenHypergraph.Equiv`, the quotient `OpenHypergraph S m n`, the bundled PROP
`OpenHypergraphPROP S`, the canonical embedding `OpenHypergraphPROP.ofCospanFunctor`, the
special commutative Frobenius structure `OpenHypergraphPROP.frob`, and generator embeddings
`OpenHypergraphPROP.ofGen`.
-/

@[expose] public section

namespace CoherenceTheorems

/-! ### Raw Open Hypergraphs, Quotient, and `OpenHypergraphPROP` -/

/-- A raw open hypergraph (cospan `Fin m → G ← Fin n` with discrete boundaries). -/
structure RawOpenHypergraph (S : PROPSignature.{0}) (m n : ℕ) where
  /-- Underlying finite `Σ`-hypergraph. -/
  G : FinHypergraph S
  /-- Left boundary interface. -/
  left : Fin m → Fin G.V
  /-- Right boundary interface. -/
  right : Fin n → Fin G.V

namespace RawOpenHypergraph

variable {S : PROPSignature.{0}}

/-- Boundary-preserving isomorphism of raw open hypergraphs. -/
def Equiv {m n : ℕ} (A B : RawOpenHypergraph S m n) : Prop :=
  ∃ φ : HypergraphIso A.G B.G,
    (∀ i : Fin m, φ.vEquiv (A.left i) = B.left i) ∧
    (∀ j : Fin n, φ.vEquiv (A.right j) = B.right j)

theorem Equiv.refl {m n : ℕ} (A : RawOpenHypergraph S m n) : Equiv A A :=
  ⟨HypergraphIso.refl A.G, fun _ => rfl, fun _ => rfl⟩

theorem Equiv.symm {m n : ℕ} {A B : RawOpenHypergraph S m n} (h : Equiv A B) : Equiv B A := by
  obtain ⟨φ, hl, hr⟩ := h
  refine ⟨φ.symm, fun i => ?_, fun j => ?_⟩
  · change φ.vEquiv.symm (B.left i) = A.left i
    rw [← hl i, Equiv.symm_apply_apply]
  · change φ.vEquiv.symm (B.right j) = A.right j
    rw [← hr j, Equiv.symm_apply_apply]

theorem Equiv.trans {m n : ℕ} {A B C : RawOpenHypergraph S m n}
    (h₁ : Equiv A B) (h₂ : Equiv B C) : Equiv A C := by
  obtain ⟨φ, hl₁, hr₁⟩ := h₁
  obtain ⟨ψ, hl₂, hr₂⟩ := h₂
  exact ⟨φ.trans ψ, fun i => by simp [HypergraphIso.trans, hl₁, hl₂],
    fun j => by simp [HypergraphIso.trans, hr₁, hr₂]⟩

/-- Discrete open hypergraph from a finite cospan `Fin m → Fin k ← Fin n`. -/
@[reducible]
def ofCospan {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    RawOpenHypergraph S m n where
  G := FinHypergraph.discrete S k
  left := f
  right := g

/-- Identity raw open hypergraph on `n` wires. -/
@[reducible]
def id (n : ℕ) : RawOpenHypergraph S n n :=
  ofCospan _root_.id _root_.id

/-- Braiding raw open hypergraph `m + n → n + m`. -/
def braid (m n : ℕ) : RawOpenHypergraph S (m + n) (n + m) :=
  ofCospan _root_.id (finEquivBraid n m)

/-- Single-hyperedge raw open hypergraph for a generator `g : S.Gen m n`. -/
@[reducible]
def ofGen {m n : ℕ} (g : S.Gen m n) : RawOpenHypergraph S m n where
  G :=
    { V := m + n
      E := 1
      lbl := fun _ => ⟨m, n, g⟩
      src := fun _ i => Fin.castAdd n i
      tgt := fun _ j => Fin.natAdd m j }
  left := Fin.castAdd n
  right := Fin.natAdd m

/-- Sequential composition of raw open hypergraphs by pushout along the middle interface. -/
@[reducible]
noncomputable def comp {m n k : ℕ} (A : RawOpenHypergraph S m n) (B : RawOpenHypergraph S n k) :
    RawOpenHypergraph S m k where
  G := FinHypergraph.pushoutDiscrete A.G B.G A.right B.left
  left := (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap ∘ A.left
  right := (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap ∘ B.right

/-- Parallel composition (tensor product) of raw open hypergraphs by disjoint union. -/
@[reducible]
def tensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : RawOpenHypergraph S m₁ n₁) (B : RawOpenHypergraph S m₂ n₂) :
    RawOpenHypergraph S (m₁ + m₂) (n₁ + n₂) where
  G := FinHypergraph.disjUnion A.G B.G
  left := finFunTensor A.left B.left
  right := finFunTensor A.right B.right

/-- Helper: any pushout square for `(A.right, B.left)` yields a raw open hypergraph equivalent
to `A.comp B`. -/
theorem equiv_comp_of_isPushoutSquare {m n k : ℕ}
    (A : RawOpenHypergraph S m n) (B : RawOpenHypergraph S n k)
    (P : FinHypergraph S) (p₁ : HypergraphHom A.G P) (p₂ : HypergraphHom B.G P)
    (hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom A.right) (FinHypergraph.discreteHom B.left) p₁ p₂) :
    Equiv ⟨P, p₁.vMap ∘ A.left, p₂.vMap ∘ B.right⟩ (A.comp B) := by
  obtain ⟨φ, hφl, hφr⟩ :=
    hpo.iso (FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left)
  refine ⟨φ, fun i => ?_, fun j => ?_⟩
  · exact congrFun (congrArg HypergraphHom.vMap hφl) (A.left i)
  · exact congrFun (congrArg HypergraphHom.vMap hφr) (B.right j)

theorem comp_congr {m n k : ℕ} {A₁ A₂ : RawOpenHypergraph S m n} {B₁ B₂ : RawOpenHypergraph S n k}
    (hA : Equiv A₁ A₂) (hB : Equiv B₁ B₂) : Equiv (A₁.comp B₁) (A₂.comp B₂) := by
  obtain ⟨φ, hφl, hφr⟩ := hA
  obtain ⟨ψ, hψl, hψr⟩ := hB
  let p₁ := φ.toHom.comp (FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left)
  let p₂ := ψ.toHom.comp (FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left)
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom A₁.right) (FinHypergraph.discreteHom B₁.left) p₁ p₂ := by
    have h2 := FinHypergraph.isPushoutSquare_pushoutDiscrete A₂.G B₂.G A₂.right B₂.left
    refine ⟨?_, ?_⟩
    · have hL : (FinHypergraph.discreteHom A₁.right).comp φ.toHom =
          FinHypergraph.discreteHom A₂.right := by
        rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_eq_iff]
        exact hφr
      have hR : (FinHypergraph.discreteHom B₁.left).comp ψ.toHom =
          FinHypergraph.discreteHom B₂.left := by
        rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_eq_iff]
        exact hψl
      dsimp only [p₁, p₂]
      rw [← HypergraphHom.assoc, ← HypergraphHom.assoc, hL, hR]
      exact h2.comm
    · intro H u v huv
      have huv' : (FinHypergraph.discreteHom A₂.right).comp (φ.invHom.comp u) =
          (FinHypergraph.discreteHom B₂.left).comp (ψ.invHom.comp v) := by
        rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_comp,
          FinHypergraph.discreteHom_eq_iff]
        intro x
        have hx := congrFun (congrArg HypergraphHom.vMap huv) x
        dsimp only [HypergraphHom.comp, Function.comp_apply, FinHypergraph.discreteHom,
          HypergraphIso.invHom, HypergraphIso.symm, HypergraphIso.toHom] at hx ⊢
        rw [← hφr x, ← hψl x, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hx
      obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := h2.universal H (φ.invHom.comp u) (ψ.invHom.comp v) huv'
      refine ⟨h, ⟨?_, ?_⟩, ?_⟩
      · dsimp only [p₁]
        rw [HypergraphHom.assoc, hl, ← HypergraphHom.assoc, φ.toHom_comp_invHom,
          HypergraphHom.id_comp]
      · dsimp only [p₂]
        rw [HypergraphHom.assoc, hr, ← HypergraphHom.assoc, ψ.toHom_comp_invHom,
          HypergraphHom.id_comp]
      · intro g ⟨hgl, hgr⟩
        apply huniq g
        constructor
        · dsimp only [p₁] at hgl
          rw [HypergraphHom.assoc] at hgl
          calc (FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp g
            _ = (HypergraphHom.id A₂.G).comp
                ((FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp g) :=
                (HypergraphHom.id_comp _).symm
            _ = (φ.invHom.comp φ.toHom).comp
                ((FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp g) := by
                rw [φ.invHom_comp_toHom]
            _ = φ.invHom.comp u := by rw [HypergraphHom.assoc, hgl]
        · dsimp only [p₂] at hgr
          rw [HypergraphHom.assoc] at hgr
          calc (FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp g
            _ = (HypergraphHom.id B₂.G).comp
                ((FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp g) :=
                (HypergraphHom.id_comp _).symm
            _ = (ψ.invHom.comp ψ.toHom).comp
                ((FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp g) := by
                rw [ψ.invHom_comp_toHom]
            _ = ψ.invHom.comp v := by rw [HypergraphHom.assoc, hgr]
  have hEq := equiv_comp_of_isPushoutSquare A₁ B₁ _ p₁ p₂ hpo
  refine hEq.symm.trans ⟨HypergraphIso.refl _, fun i => ?_, fun j => ?_⟩
  · change (FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).vMap (φ.vEquiv (A₁.left i)) = _
    rw [hφl i]
    rfl
  · change (FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).vMap (ψ.vEquiv (B₁.right j)) = _
    rw [hψr j]
    rfl

theorem tensor_congr {m₁ n₁ m₂ n₂ : ℕ}
    {A₁ A₂ : RawOpenHypergraph S m₁ n₁} {B₁ B₂ : RawOpenHypergraph S m₂ n₂}
    (hA : Equiv A₁ A₂) (hB : Equiv B₁ B₂) : Equiv (A₁.tensor B₁) (A₂.tensor B₂) := by
  obtain ⟨φ, hφl, hφr⟩ := hA
  obtain ⟨ψ, hψl, hψr⟩ := hB
  let iso : HypergraphIso (FinHypergraph.disjUnion A₁.G B₁.G)
      (FinHypergraph.disjUnion A₂.G B₂.G) :=
    { vEquiv := finEquivTensor φ.vEquiv ψ.vEquiv
      eEquiv := finEquivTensor φ.eEquiv ψ.eEquiv
      lbl_eq := fun e => by
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · simp only [finEquivTensor_apply_castAdd, FinHypergraph.disjUnion_lbl_castAdd, φ.lbl_eq]
        · simp only [finEquivTensor_apply_natAdd, FinHypergraph.disjUnion_lbl_natAdd, ψ.lbl_eq]
      src_eq := fun e i => by
        revert i
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro i
          change FinHypergraph.disjUnionSrc A₂.G B₂.G
              (finEquivTensor φ.eEquiv ψ.eEquiv (Fin.castAdd B₁.G.E e₁)) _ =
            finEquivTensor φ.vEquiv ψ.vEquiv
              (FinHypergraph.disjUnionSrc A₁.G B₁.G (Fin.castAdd B₁.G.E e₁) i)
          rw [FinHypergraph.disjUnionSrc_castAdd,
            finEquivTensor_apply_castAdd (e₁ := φ.vEquiv) (e₂ := ψ.vEquiv), ← φ.src_eq]
          change (A₂.G.disjUnion B₂.G).src _ _ = _
          rw [FinHypergraph.src_congr (finEquivTensor_apply_castAdd φ.eEquiv ψ.eEquiv e₁) _
            (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd,
              FinHypergraph.disjUnion_lbl_castAdd, φ.lbl_eq]) i]
          change FinHypergraph.disjUnionSrc A₂.G B₂.G (Fin.castAdd B₂.G.E (φ.eEquiv e₁)) _ = _
          rw [FinHypergraph.disjUnionSrc_castAdd, Fin.cast_cast, Fin.cast_cast]
        · intro i
          change FinHypergraph.disjUnionSrc A₂.G B₂.G
              (finEquivTensor φ.eEquiv ψ.eEquiv (Fin.natAdd A₁.G.E e₂)) _ =
            finEquivTensor φ.vEquiv ψ.vEquiv
              (FinHypergraph.disjUnionSrc A₁.G B₁.G (Fin.natAdd A₁.G.E e₂) i)
          rw [FinHypergraph.disjUnionSrc_natAdd,
            finEquivTensor_apply_natAdd (e₁ := φ.vEquiv) (e₂ := ψ.vEquiv), ← ψ.src_eq]
          change (A₂.G.disjUnion B₂.G).src _ _ = _
          rw [FinHypergraph.src_congr (finEquivTensor_apply_natAdd φ.eEquiv ψ.eEquiv e₂) _
            (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd,
              FinHypergraph.disjUnion_lbl_natAdd, ψ.lbl_eq]) i]
          change FinHypergraph.disjUnionSrc A₂.G B₂.G (Fin.natAdd A₂.G.E (ψ.eEquiv e₂)) _ = _
          rw [FinHypergraph.disjUnionSrc_natAdd, Fin.cast_cast, Fin.cast_cast]
      tgt_eq := fun e j => by
        revert j
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro j
          change FinHypergraph.disjUnionTgt A₂.G B₂.G
              (finEquivTensor φ.eEquiv ψ.eEquiv (Fin.castAdd B₁.G.E e₁)) _ =
            finEquivTensor φ.vEquiv ψ.vEquiv
              (FinHypergraph.disjUnionTgt A₁.G B₁.G (Fin.castAdd B₁.G.E e₁) j)
          rw [FinHypergraph.disjUnionTgt_castAdd,
            finEquivTensor_apply_castAdd (e₁ := φ.vEquiv) (e₂ := ψ.vEquiv), ← φ.tgt_eq]
          change (A₂.G.disjUnion B₂.G).tgt _ _ = _
          rw [FinHypergraph.tgt_congr (finEquivTensor_apply_castAdd φ.eEquiv ψ.eEquiv e₁) _
            (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd,
              FinHypergraph.disjUnion_lbl_castAdd, φ.lbl_eq]) j]
          change FinHypergraph.disjUnionTgt A₂.G B₂.G (Fin.castAdd B₂.G.E (φ.eEquiv e₁)) _ = _
          rw [FinHypergraph.disjUnionTgt_castAdd, Fin.cast_cast, Fin.cast_cast]
        · intro j
          change FinHypergraph.disjUnionTgt A₂.G B₂.G
              (finEquivTensor φ.eEquiv ψ.eEquiv (Fin.natAdd A₁.G.E e₂)) _ =
            finEquivTensor φ.vEquiv ψ.vEquiv
              (FinHypergraph.disjUnionTgt A₁.G B₁.G (Fin.natAdd A₁.G.E e₂) j)
          rw [FinHypergraph.disjUnionTgt_natAdd,
            finEquivTensor_apply_natAdd (e₁ := φ.vEquiv) (e₂ := ψ.vEquiv), ← ψ.tgt_eq]
          change (A₂.G.disjUnion B₂.G).tgt _ _ = _
          rw [FinHypergraph.tgt_congr (finEquivTensor_apply_natAdd φ.eEquiv ψ.eEquiv e₂) _
            (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd,
              FinHypergraph.disjUnion_lbl_natAdd, ψ.lbl_eq]) j]
          change FinHypergraph.disjUnionTgt A₂.G B₂.G (Fin.natAdd A₂.G.E (ψ.eEquiv e₂)) _ = _
          rw [FinHypergraph.disjUnionTgt_natAdd, Fin.cast_cast, Fin.cast_cast] }
  refine ⟨iso, fun i => ?_, fun j => ?_⟩
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · change finEquivTensor φ.vEquiv ψ.vEquiv (finFunTensor A₁.left B₁.left (Fin.castAdd m₂ a)) =
        finFunTensor A₂.left B₂.left (Fin.castAdd m₂ a)
      rw [finFunTensor_apply_castAdd, finFunTensor_apply_castAdd, finEquivTensor_apply_castAdd, hφl]
    · change finEquivTensor φ.vEquiv ψ.vEquiv (finFunTensor A₁.left B₁.left (Fin.natAdd m₁ b)) =
        finFunTensor A₂.left B₂.left (Fin.natAdd m₁ b)
      rw [finFunTensor_apply_natAdd, finFunTensor_apply_natAdd, finEquivTensor_apply_natAdd, hψl]
  · refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · change finEquivTensor φ.vEquiv ψ.vEquiv (finFunTensor A₁.right B₁.right (Fin.castAdd n₂ a)) =
        finFunTensor A₂.right B₂.right (Fin.castAdd n₂ a)
      rw [finFunTensor_apply_castAdd, finFunTensor_apply_castAdd, finEquivTensor_apply_castAdd, hφr]
    · change finEquivTensor φ.vEquiv ψ.vEquiv (finFunTensor A₁.right B₁.right (Fin.natAdd n₁ b)) =
        finFunTensor A₂.right B₂.right (Fin.natAdd n₁ b)
      rw [finFunTensor_apply_natAdd, finFunTensor_apply_natAdd, finEquivTensor_apply_natAdd, hψr]

theorem homCast_raw {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : RawOpenHypergraph S m₁ n₁) :
    homCast (Hom := RawOpenHypergraph S) hm hn A =
      ⟨A.G, A.left ∘ Fin.cast hm.symm, A.right ∘ Fin.cast hn.symm⟩ := by
  subst hm; subst hn; rfl

end RawOpenHypergraph

/-- Quotient of raw open hypergraphs by boundary-preserving hypergraph isomorphism. -/
def OpenHypergraph (S : PROPSignature.{0}) (m n : ℕ) : Type :=
  Quot (@RawOpenHypergraph.Equiv S m n)

namespace OpenHypergraph

variable {S : PROPSignature.{0}}

/-- Construct an open hypergraph from a raw open hypergraph. -/
def mk {m n : ℕ} (A : RawOpenHypergraph S m n) : OpenHypergraph S m n :=
  Quot.mk _ A

/-- Equivalent raw open hypergraphs represent the same open hypergraph. -/
theorem sound {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (h : RawOpenHypergraph.Equiv A B) : mk A = mk B :=
  Quot.sound h

/-- Equality of open hypergraphs implies isomorphism of representatives. -/
theorem exact {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (h : mk A = mk B) : RawOpenHypergraph.Equiv A B := by
  have heq := Quot.eq.mp h
  clear h
  induction heq with
  | rel _ _ r => exact r
  | refl _ => exact RawOpenHypergraph.Equiv.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Lift a function invariant under `RawOpenHypergraph.Equiv` to `OpenHypergraph`. -/
def lift {m n : ℕ} {α : Sort*} (f : RawOpenHypergraph S m n → α)
    (hf : ∀ A B, RawOpenHypergraph.Equiv A B → f A = f B) :
    OpenHypergraph S m n → α :=
  Quot.lift f hf

@[simp]
theorem lift_mk {m n : ℕ} {α : Sort*} (f : RawOpenHypergraph S m n → α)
    (hf : ∀ A B, RawOpenHypergraph.Equiv A B → f A = f B) (A : RawOpenHypergraph S m n) :
    lift f hf (mk A) = f A := rfl

/-- Induction principle for `OpenHypergraph S m n` sealing `Quot`. -/
theorem inductionOn {m n : ℕ} {motive : OpenHypergraph S m n → Prop}
    (f : OpenHypergraph S m n) (h : ∀ A : RawOpenHypergraph S m n, motive (mk A)) :
    motive f :=
  Quot.inductionOn f h

theorem homCast_mk {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (A : RawOpenHypergraph S m₁ n₁) :
    homCast (Hom := OpenHypergraph S) hm hn (mk A) =
      mk (homCast (Hom := RawOpenHypergraph S) hm hn A) := by
  subst hm; subst hn; rfl

end OpenHypergraph

/-! ### PROP Axioms for `OpenHypergraphPROP` -/

namespace OpenHypergraphs

variable {S : PROPSignature.{0}}

/-- `id m ≫ A ≃ A`. -/
theorem raw_id_comp {m n : ℕ} (A : RawOpenHypergraph S m n) :
    RawOpenHypergraph.Equiv ((RawOpenHypergraph.id m).comp A) A := by
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := FinHypergraph.discrete S m) id)
      (FinHypergraph.discreteHom A.left)
      (FinHypergraph.discreteHom A.left)
      (HypergraphHom.id A.G) := by
    refine ⟨by rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp, HypergraphHom.comp_id], ?_⟩
    intro H u v huv
    rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp] at huv
    refine ⟨v, ⟨huv.symm, HypergraphHom.id_comp v⟩,
      fun h ⟨_, hr⟩ => (HypergraphHom.id_comp h).symm.trans hr⟩
  exact (RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    (RawOpenHypergraph.id m) A A.G _ _ hpo).symm

/-- `A ≫ id n ≃ A`. -/
theorem raw_comp_id {m n : ℕ} (A : RawOpenHypergraph S m n) :
    RawOpenHypergraph.Equiv (A.comp (RawOpenHypergraph.id n)) A := by
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom A.right)
      (FinHypergraph.discreteHom (G := FinHypergraph.discrete S n) id)
      (HypergraphHom.id A.G)
      (FinHypergraph.discreteHom A.right) := by
    refine ⟨by rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp, HypergraphHom.comp_id], ?_⟩
    intro H u v huv
    rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp] at huv
    refine ⟨u, ⟨HypergraphHom.id_comp u, huv⟩,
      fun h ⟨hl, _⟩ => (HypergraphHom.id_comp h).symm.trans hl⟩
  exact (RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    A (RawOpenHypergraph.id n) A.G _ _ hpo).symm

/-- Associativity `(A ≫ B) ≫ C ≃ A ≫ (B ≫ C)` via pushout pasting. -/
theorem raw_assoc {m n k l : ℕ}
    (A : RawOpenHypergraph S m n) (B : RawOpenHypergraph S n k) (C : RawOpenHypergraph S k l) :
    RawOpenHypergraph.Equiv ((A.comp B).comp C) (A.comp (B.comp C)) := by
  let AB := A.comp B
  let BC := B.comp C
  let L := AB.comp C
  let R := A.comp BC
  let iA_L : HypergraphHom A.G L.G :=
    (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).comp
      (FinHypergraph.pushoutInlHom AB.G C.G AB.right C.left)
  let iB_L : HypergraphHom B.G L.G :=
    (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).comp
      (FinHypergraph.pushoutInlHom AB.G C.G AB.right C.left)
  let iC_L : HypergraphHom C.G L.G :=
    FinHypergraph.pushoutInrHom AB.G C.G AB.right C.left
  let iA_R : HypergraphHom A.G R.G :=
    FinHypergraph.pushoutInlHom A.G BC.G A.right BC.left
  let iB_R : HypergraphHom B.G R.G :=
    (FinHypergraph.pushoutInlHom B.G C.G B.right C.left).comp
      (FinHypergraph.pushoutInrHom A.G BC.G A.right BC.left)
  let iC_R : HypergraphHom C.G R.G :=
    (FinHypergraph.pushoutInrHom B.G C.G B.right C.left).comp
      (FinHypergraph.pushoutInrHom A.G BC.G A.right BC.left)
  have hL_comm1 : ∀ x : Fin n, iA_L.vMap (A.right x) = iB_L.vMap (B.left x) := fun x => by
    dsimp only [iA_L, iB_L, HypergraphHom.comp, Function.comp_apply]
    rw [FinHypergraph.pushout_comm A.G B.G A.right B.left x]
  have hL_comm2 : ∀ y : Fin k, iB_L.vMap (B.right y) = iC_L.vMap (C.left y) := fun y =>
    FinHypergraph.pushout_comm AB.G C.G AB.right C.left y
  have hR_comm1 : ∀ x : Fin n, iA_R.vMap (A.right x) = iB_R.vMap (B.left x) := fun x =>
    FinHypergraph.pushout_comm A.G BC.G A.right BC.left x
  have hR_comm2 : ∀ y : Fin k, iB_R.vMap (B.right y) = iC_R.vMap (C.left y) := fun y => by
    dsimp only [iB_R, iC_R, HypergraphHom.comp, Function.comp_apply]
    rw [FinHypergraph.pushout_comm B.G C.G B.right C.left y]
  let uAB : HypergraphHom AB.G R.G := FinHypergraph.pushout_lift A.right B.left iA_R iB_R hR_comm1
  let φ : HypergraphHom L.G R.G := FinHypergraph.pushout_lift AB.right C.left uAB iC_R (fun y => by
    have h := congrFun (congrArg HypergraphHom.vMap
      (FinHypergraph.pushout_lift_inr A.right B.left iA_R iB_R hR_comm1)) (B.right y)
    exact h.trans (hR_comm2 y))
  let vBC : HypergraphHom BC.G L.G := FinHypergraph.pushout_lift B.right C.left iB_L iC_L hL_comm2
  let ψ : HypergraphHom R.G L.G := FinHypergraph.pushout_lift A.right BC.left iA_L vBC (fun x => by
    have h := congrFun (congrArg HypergraphHom.vMap
      (FinHypergraph.pushout_lift_inl B.right C.left iB_L iC_L hL_comm2)) (B.left x)
    exact (hL_comm1 x).trans h.symm)
  have hφA : iA_L.comp φ = iA_R := by
    have h1 : (FinHypergraph.pushoutInlHom AB.G C.G AB.right C.left).comp φ = uAB :=
      FinHypergraph.pushout_lift_inl _ _ _ _ _
    dsimp only [iA_L]
    rw [HypergraphHom.assoc, h1]
    exact FinHypergraph.pushout_lift_inl A.right B.left iA_R iB_R hR_comm1
  have hφB : iB_L.comp φ = iB_R := by
    have h1 : (FinHypergraph.pushoutInlHom AB.G C.G AB.right C.left).comp φ = uAB :=
      FinHypergraph.pushout_lift_inl _ _ _ _ _
    dsimp only [iB_L]
    rw [HypergraphHom.assoc, h1]
    exact FinHypergraph.pushout_lift_inr A.right B.left iA_R iB_R hR_comm1
  have hφC : iC_L.comp φ = iC_R := FinHypergraph.pushout_lift_inr _ _ _ _ _
  have hψA : iA_R.comp ψ = iA_L := FinHypergraph.pushout_lift_inl _ _ _ _ _
  have hψB : iB_R.comp ψ = iB_L := by
    have h1 : (FinHypergraph.pushoutInrHom A.G BC.G A.right BC.left).comp ψ = vBC :=
      FinHypergraph.pushout_lift_inr _ _ _ _ _
    dsimp only [iB_R]
    rw [HypergraphHom.assoc, h1]
    exact FinHypergraph.pushout_lift_inl B.right C.left iB_L iC_L hL_comm2
  have hψC : iC_R.comp ψ = iC_L := by
    have h1 : (FinHypergraph.pushoutInrHom A.G BC.G A.right BC.left).comp ψ = vBC :=
      FinHypergraph.pushout_lift_inr _ _ _ _ _
    dsimp only [iC_R]
    rw [HypergraphHom.assoc, h1]
    exact FinHypergraph.pushout_lift_inr B.right C.left iB_L iC_L hL_comm2
  have hφψ : φ.comp ψ = HypergraphHom.id L.G := by
    apply FinHypergraph.pushout_unique AB.right C.left
    · apply FinHypergraph.pushout_unique A.right B.left
      · change iA_L.comp (φ.comp ψ) = iA_L.comp (HypergraphHom.id L.G)
        rw [← HypergraphHom.assoc, hφA, hψA, HypergraphHom.comp_id]
      · change iB_L.comp (φ.comp ψ) = iB_L.comp (HypergraphHom.id L.G)
        rw [← HypergraphHom.assoc, hφB, hψB, HypergraphHom.comp_id]
    · change iC_L.comp (φ.comp ψ) = iC_L.comp (HypergraphHom.id L.G)
      rw [← HypergraphHom.assoc, hφC, hψC, HypergraphHom.comp_id]
  have hψφ : ψ.comp φ = HypergraphHom.id R.G := by
    apply FinHypergraph.pushout_unique A.right BC.left
    · change iA_R.comp (ψ.comp φ) = iA_R.comp (HypergraphHom.id R.G)
      rw [← HypergraphHom.assoc, hψA, hφA, HypergraphHom.comp_id]
    · apply FinHypergraph.pushout_unique B.right C.left
      · change iB_R.comp (ψ.comp φ) = iB_R.comp (HypergraphHom.id R.G)
        rw [← HypergraphHom.assoc, hψB, hφB, HypergraphHom.comp_id]
      · change iC_R.comp (ψ.comp φ) = iC_R.comp (HypergraphHom.id R.G)
        rw [← HypergraphHom.assoc, hψC, hφC, HypergraphHom.comp_id]
  refine ⟨HypergraphIso.ofHomInv φ ψ hφψ hψφ, fun i => ?_, fun j => ?_⟩
  · exact congrFun (congrArg HypergraphHom.vMap hφA) (A.left i)
  · exact congrFun (congrArg HypergraphHom.vMap hφC) (C.right j)

/-- `id m ⊗ id n ≃ id (m + n)`. -/
theorem raw_tensor_id (m n : ℕ) :
    RawOpenHypergraph.Equiv ((RawOpenHypergraph.id m (S := S)).tensor (RawOpenHypergraph.id n))
      (RawOpenHypergraph.id (m + n)) := by
  refine ⟨{ vEquiv := Equiv.refl _
            eEquiv := Equiv.refl _
            lbl_eq := fun e => e.elim0
            src_eq := fun e => e.elim0
            tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
  · exact congrFun (FinSetPROP.tensor_id m n) i
  · exact congrFun (FinSetPROP.tensor_id m n) j

/-- Interchange law `(A₁ ⊗ A₂) ≫ (B₁ ⊗ B₂) ≃ (A₁ ≫ B₁) ⊗ (A₂ ≫ B₂)`. -/
theorem raw_tensor_comp {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    (A₁ : RawOpenHypergraph S m₁ n₁) (B₁ : RawOpenHypergraph S n₁ k₁)
    (A₂ : RawOpenHypergraph S m₂ n₂) (B₂ : RawOpenHypergraph S n₂ k₂) :
    RawOpenHypergraph.Equiv
      ((A₁.tensor A₂).comp (B₁.tensor B₂)) ((A₁.comp B₁).tensor (A₂.comp B₂)) := by
  let P₁ := (A₁.comp B₁).G
  let P₂ := (A₂.comp B₂).G
  let P := FinHypergraph.disjUnion P₁ P₂
  let p₁ : HypergraphHom (FinHypergraph.disjUnion A₁.G A₂.G) P :=
    FinHypergraph.disjElim
      ((FinHypergraph.pushoutInlHom A₁.G B₁.G A₁.right B₁.left).comp (FinHypergraph.disjInl P₁ P₂))
      ((FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp (FinHypergraph.disjInr P₁ P₂))
  let p₂ : HypergraphHom (FinHypergraph.disjUnion B₁.G B₂.G) P :=
    FinHypergraph.disjElim
      ((FinHypergraph.pushoutInrHom A₁.G B₁.G A₁.right B₁.left).comp (FinHypergraph.disjInl P₁ P₂))
      ((FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp (FinHypergraph.disjInr P₁ P₂))
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (A₁.tensor A₂).right)
      (FinHypergraph.discreteHom (B₁.tensor B₂).left) p₁ p₂ := by
    refine ⟨?_, ?_⟩
    · rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_comp,
        FinHypergraph.discreteHom_eq_iff]
      intro x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · simp only [finFunTensor_apply_castAdd, Function.comp_apply,
          p₁, p₂, FinHypergraph.disjElim, Fin.addCases_left, HypergraphHom.comp,
          FinHypergraph.disjInl]
        exact congrArg (Fin.castAdd P₂.V) (FinHypergraph.pushout_comm A₁.G B₁.G A₁.right B₁.left i)
      · simp only [finFunTensor_apply_natAdd, Function.comp_apply,
          p₁, p₂, FinHypergraph.disjElim, Fin.addCases_right, HypergraphHom.comp,
          FinHypergraph.disjInr]
        exact congrArg (Fin.natAdd P₁.V) (FinHypergraph.pushout_comm A₂.G B₂.G A₂.right B₂.left j)
    · intro H u v huv
      rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_comp,
        FinHypergraph.discreteHom_eq_iff] at huv
      have hcomm₁ : ∀ i : Fin n₁,
          ((FinHypergraph.disjInl A₁.G A₂.G).comp u).vMap (A₁.right i) =
          ((FinHypergraph.disjInl B₁.G B₂.G).comp v).vMap (B₁.left i) := fun i => by
        have h := huv (Fin.castAdd n₂ i)
        simpa [finFunTensor_apply_castAdd, HypergraphHom.comp,
          FinHypergraph.disjInl] using h
      have hcomm₂ : ∀ j : Fin n₂,
          ((FinHypergraph.disjInr A₁.G A₂.G).comp u).vMap (A₂.right j) =
          ((FinHypergraph.disjInr B₁.G B₂.G).comp v).vMap (B₂.left j) := fun j => by
        have h := huv (Fin.natAdd n₁ j)
        simpa [finFunTensor_apply_natAdd, HypergraphHom.comp,
          FinHypergraph.disjInr] using h
      let h₁ : HypergraphHom P₁ H :=
        FinHypergraph.pushout_lift A₁.right B₁.left
          ((FinHypergraph.disjInl A₁.G A₂.G).comp u)
          ((FinHypergraph.disjInl B₁.G B₂.G).comp v) hcomm₁
      let h₂ : HypergraphHom P₂ H :=
        FinHypergraph.pushout_lift A₂.right B₂.left
          ((FinHypergraph.disjInr A₁.G A₂.G).comp u)
          ((FinHypergraph.disjInr B₁.G B₂.G).comp v) hcomm₂
      let h := FinHypergraph.disjElim h₁ h₂
      have hhl : p₁.comp h = u := by
        apply HypergraphHom.ext <;> funext x
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · have h1 := congrFun (congrArg HypergraphHom.vMap
              (FinHypergraph.pushout_lift_inl A₁.right B₁.left _ _ hcomm₁)) a
            dsimp only [h, p₁, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
              Function.comp_apply]
            rw [Fin.addCases_left, Function.comp_apply, Fin.addCases_left]
            exact h1
          · have h2 := congrFun (congrArg HypergraphHom.vMap
              (FinHypergraph.pushout_lift_inl A₂.right B₂.left _ _ hcomm₂)) b
            dsimp only [h, p₁, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInr,
              Function.comp_apply]
            rw [Fin.addCases_right, Function.comp_apply, Fin.addCases_right]
            exact h2
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · have h1 := congrFun (congrArg HypergraphHom.eMap
              (FinHypergraph.pushout_lift_inl A₁.right B₁.left _ _ hcomm₁)) a
            dsimp only [h, p₁, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
              Function.comp_apply]
            rw [Fin.addCases_left, Function.comp_apply, Fin.addCases_left]
            exact h1
          · have h2 := congrFun (congrArg HypergraphHom.eMap
              (FinHypergraph.pushout_lift_inl A₂.right B₂.left _ _ hcomm₂)) b
            dsimp only [h, p₁, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInr,
              Function.comp_apply]
            rw [Fin.addCases_right, Function.comp_apply, Fin.addCases_right]
            exact h2
      have hhr : p₂.comp h = v := by
        apply HypergraphHom.ext <;> funext x
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · have h1 := congrFun (congrArg HypergraphHom.vMap
              (FinHypergraph.pushout_lift_inr A₁.right B₁.left _ _ hcomm₁)) a
            dsimp only [h, p₂, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
              Function.comp_apply]
            rw [Fin.addCases_left, Function.comp_apply, Fin.addCases_left]
            exact h1
          · have h2 := congrFun (congrArg HypergraphHom.vMap
              (FinHypergraph.pushout_lift_inr A₂.right B₂.left _ _ hcomm₂)) b
            dsimp only [h, p₂, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInr,
              Function.comp_apply]
            rw [Fin.addCases_right, Function.comp_apply, Fin.addCases_right]
            exact h2
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · have h1 := congrFun (congrArg HypergraphHom.eMap
              (FinHypergraph.pushout_lift_inr A₁.right B₁.left _ _ hcomm₁)) a
            dsimp only [h, p₂, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
              Function.comp_apply]
            rw [Fin.addCases_left, Function.comp_apply, Fin.addCases_left]
            exact h1
          · have h2 := congrFun (congrArg HypergraphHom.eMap
              (FinHypergraph.pushout_lift_inr A₂.right B₂.left _ _ hcomm₂)) b
            dsimp only [h, p₂, HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInr,
              Function.comp_apply]
            rw [Fin.addCases_right, Function.comp_apply, Fin.addCases_right]
            exact h2
      refine ⟨h, ⟨hhl, hhr⟩, ?_⟩
      intro g ⟨hgl, hgr⟩
      have hg₁ : (FinHypergraph.disjInl P₁ P₂).comp g = h₁ := by
        apply FinHypergraph.pushout_unique A₁.right B₁.left
        · have hl1 : (FinHypergraph.pushoutInlHom A₁.G B₁.G A₁.right B₁.left).comp h₁ =
              (FinHypergraph.disjInl A₁.G A₂.G).comp u :=
            FinHypergraph.pushout_lift_inl A₁.right B₁.left _ _ hcomm₁
          rw [hl1, ← HypergraphHom.assoc]
          have h1 : (FinHypergraph.pushoutInlHom A₁.G B₁.G A₁.right B₁.left).comp
              (FinHypergraph.disjInl P₁ P₂) = (FinHypergraph.disjInl A₁.G A₂.G).comp p₁ := by
            apply HypergraphHom.ext <;> funext x <;>
              simp [p₁, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.disjElim]
          rw [h1, HypergraphHom.assoc, hgl]
        · have hr1 : (FinHypergraph.pushoutInrHom A₁.G B₁.G A₁.right B₁.left).comp h₁ =
              (FinHypergraph.disjInl B₁.G B₂.G).comp v :=
            FinHypergraph.pushout_lift_inr A₁.right B₁.left _ _ hcomm₁
          rw [hr1, ← HypergraphHom.assoc]
          have h2 : (FinHypergraph.pushoutInrHom A₁.G B₁.G A₁.right B₁.left).comp
              (FinHypergraph.disjInl P₁ P₂) = (FinHypergraph.disjInl B₁.G B₂.G).comp p₂ := by
            apply HypergraphHom.ext <;> funext x <;>
              simp [p₂, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.disjElim]
          rw [h2, HypergraphHom.assoc, hgr]
      have hg₂ : (FinHypergraph.disjInr P₁ P₂).comp g = h₂ := by
        apply FinHypergraph.pushout_unique A₂.right B₂.left
        · have hl2 : (FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp h₂ =
              (FinHypergraph.disjInr A₁.G A₂.G).comp u :=
            FinHypergraph.pushout_lift_inl A₂.right B₂.left _ _ hcomm₂
          rw [hl2, ← HypergraphHom.assoc]
          have h1 : (FinHypergraph.pushoutInlHom A₂.G B₂.G A₂.right B₂.left).comp
              (FinHypergraph.disjInr P₁ P₂) = (FinHypergraph.disjInr A₁.G A₂.G).comp p₁ := by
            apply HypergraphHom.ext <;> funext x <;>
              simp [p₁, HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.disjElim]
          rw [h1, HypergraphHom.assoc, hgl]
        · have hr2 : (FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp h₂ =
              (FinHypergraph.disjInr B₁.G B₂.G).comp v :=
            FinHypergraph.pushout_lift_inr A₂.right B₂.left _ _ hcomm₂
          rw [hr2, ← HypergraphHom.assoc]
          have h2 : (FinHypergraph.pushoutInrHom A₂.G B₂.G A₂.right B₂.left).comp
              (FinHypergraph.disjInr P₁ P₂) = (FinHypergraph.disjInr B₁.G B₂.G).comp p₂ := by
            apply HypergraphHom.ext <;> funext x <;>
              simp [p₂, HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.disjElim]
          rw [h2, HypergraphHom.assoc, hgr]
      apply HypergraphHom.ext <;> funext x
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · simpa [h, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInl] using
            congrFun (congrArg HypergraphHom.vMap hg₁) a
        · simpa [h, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInr] using
            congrFun (congrArg HypergraphHom.vMap hg₂) b
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · simpa [h, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInl] using
            congrFun (congrArg HypergraphHom.eMap hg₁) a
        · simpa [h, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInr] using
            congrFun (congrArg HypergraphHom.eMap hg₂) b
  have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    (A₁.tensor A₂) (B₁.tensor B₂) P p₁ p₂ hpo
  refine hEq.symm.trans ⟨HypergraphIso.refl P, fun x => ?_, fun x => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · change p₁.vMap (finFunTensor A₁.left A₂.left (Fin.castAdd m₂ i)) =
        finFunTensor (A₁.comp B₁).left (A₂.comp B₂).left (Fin.castAdd m₂ i)
      rw [finFunTensor_apply_castAdd, finFunTensor_apply_castAdd]
      dsimp only [p₁, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInl,
        RawOpenHypergraph.comp, Function.comp_apply]
      exact Fin.addCases_left (m := A₁.G.V) (n := A₂.G.V) (A₁.left i)
    · change p₁.vMap (finFunTensor A₁.left A₂.left (Fin.natAdd m₁ j)) =
        finFunTensor (A₁.comp B₁).left (A₂.comp B₂).left (Fin.natAdd m₁ j)
      rw [finFunTensor_apply_natAdd, finFunTensor_apply_natAdd]
      dsimp only [p₁, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInr,
        RawOpenHypergraph.comp, Function.comp_apply]
      exact Fin.addCases_right (m := A₁.G.V) (n := A₂.G.V) (A₂.left j)
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · change p₂.vMap (finFunTensor B₁.right B₂.right (Fin.castAdd k₂ i)) =
        finFunTensor (A₁.comp B₁).right (A₂.comp B₂).right (Fin.castAdd k₂ i)
      rw [finFunTensor_apply_castAdd, finFunTensor_apply_castAdd]
      dsimp only [p₂, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInl,
        RawOpenHypergraph.comp, Function.comp_apply]
      exact Fin.addCases_left (m := B₁.G.V) (n := B₂.G.V) (B₁.right i)
    · change p₂.vMap (finFunTensor B₁.right B₂.right (Fin.natAdd k₁ j)) =
        finFunTensor (A₁.comp B₁).right (A₂.comp B₂).right (Fin.natAdd k₁ j)
      rw [finFunTensor_apply_natAdd, finFunTensor_apply_natAdd]
      dsimp only [p₂, FinHypergraph.disjElim, HypergraphHom.comp, FinHypergraph.disjInr,
        RawOpenHypergraph.comp, Function.comp_apply]
      exact Fin.addCases_right (m := B₁.G.V) (n := B₂.G.V) (B₂.right j)

/-- Associativity of disjoint union on `FinHypergraph`. -/
def disjAssocIso (G₁ G₂ G₃ : FinHypergraph S) :
    HypergraphIso (FinHypergraph.disjUnion (FinHypergraph.disjUnion G₁ G₂) G₃)
      (FinHypergraph.disjUnion G₁ (FinHypergraph.disjUnion G₂ G₃)) where
  vEquiv := finCongr (Nat.add_assoc G₁.V G₂.V G₃.V)
  eEquiv := finCongr (Nat.add_assoc G₁.E G₂.E G₃.E)
  lbl_eq e := by
    change FinHypergraph.disjUnionLbl G₁ (FinHypergraph.disjUnion G₂ G₃)
        (Fin.cast (Nat.add_assoc G₁.E G₂.E G₃.E) e) =
      FinHypergraph.disjUnionLbl (FinHypergraph.disjUnion G₁ G₂) G₃ e
    simp only [FinHypergraph.disjUnionLbl, Fin.val_cast]
    by_cases h1 : e.val < G₁.E
    · have h12 : e.val < G₁.E + G₂.E := by omega
      simp only [h1, h12, ↓reduceDIte]
    · by_cases h12 : e.val < G₁.E + G₂.E
      · have h2 : e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte]
      · have h2 : ¬ e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp only; omega
  src_eq e i := by
    apply Fin.ext
    change (FinHypergraph.disjUnionSrc G₁ (FinHypergraph.disjUnion G₂ G₃)
        (Fin.cast (Nat.add_assoc G₁.E G₂.E G₃.E) e) _).val =
      (Fin.cast (Nat.add_assoc G₁.V G₂.V G₃.V)
        (FinHypergraph.disjUnionSrc (FinHypergraph.disjUnion G₁ G₂) G₃ e i)).val
    simp only [FinHypergraph.disjUnionSrc, Fin.val_cast]
    by_cases h1 : e.val < G₁.E
    · have h12 : e.val < G₁.E + G₂.E := by omega
      simp only [h1, h12, ↓reduceDIte, Fin.val_castAdd]
      congr 2
    · by_cases h12 : e.val < G₁.E + G₂.E
      · have h2 : e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd]
        congr 2
      · have h2 : ¬ e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte, Fin.val_natAdd]
        rw [Nat.add_assoc G₁.V G₂.V]
        congr 2
        have hlt := e.isLt
        dsimp only [FinHypergraph.disjUnion] at hlt
        have he : (⟨e.val - G₁.E - G₂.E, by omega⟩ : Fin G₃.E) =
            ⟨e.val - (G₁.E + G₂.E), by omega⟩ := Fin.ext (by dsimp only; omega)
        have hsrc : ∀ {e₁ e₂ : Fin G₃.E} (he : e₁ = e₂)
            (a : Fin (G₃.lbl e₁).dom) (b : Fin (G₃.lbl e₂).dom),
            a.val = b.val → G₃.src e₁ a = G₃.src e₂ b := by
          rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
        exact congrArg Fin.val (hsrc he _ _ rfl)
  tgt_eq e j := by
    apply Fin.ext
    change (FinHypergraph.disjUnionTgt G₁ (FinHypergraph.disjUnion G₂ G₃)
        (Fin.cast (Nat.add_assoc G₁.E G₂.E G₃.E) e) _).val =
      (Fin.cast (Nat.add_assoc G₁.V G₂.V G₃.V)
        (FinHypergraph.disjUnionTgt (FinHypergraph.disjUnion G₁ G₂) G₃ e j)).val
    simp only [FinHypergraph.disjUnionTgt, Fin.val_cast]
    by_cases h1 : e.val < G₁.E
    · have h12 : e.val < G₁.E + G₂.E := by omega
      simp only [h1, h12, ↓reduceDIte, Fin.val_castAdd]
      congr 2
    · by_cases h12 : e.val < G₁.E + G₂.E
      · have h2 : e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd]
        congr 2
      · have h2 : ¬ e.val - G₁.E < G₂.E := by omega
        simp only [h1, h12, h2, ↓reduceDIte, Fin.val_natAdd]
        rw [Nat.add_assoc G₁.V G₂.V]
        congr 2
        have hlt := e.isLt
        dsimp only [FinHypergraph.disjUnion] at hlt
        have he : (⟨e.val - G₁.E - G₂.E, by omega⟩ : Fin G₃.E) =
            ⟨e.val - (G₁.E + G₂.E), by omega⟩ := Fin.ext (by dsimp only; omega)
        have htgt : ∀ {e₁ e₂ : Fin G₃.E} (he : e₁ = e₂)
            (a : Fin (G₃.lbl e₁).cod) (b : Fin (G₃.lbl e₂).cod),
            a.val = b.val → G₃.tgt e₁ a = G₃.tgt e₂ b := by
          rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
        exact congrArg Fin.val (htgt he _ _ rfl)

theorem raw_tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
    (A₁ : RawOpenHypergraph S m₁ n₁) (A₂ : RawOpenHypergraph S m₂ n₂)
    (A₃ : RawOpenHypergraph S m₃ n₃) :
    RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
        ((A₁.tensor A₂).tensor A₃))
      (A₁.tensor (A₂.tensor A₃)) := by
  rw [RawOpenHypergraph.homCast_raw]
  refine ⟨disjAssocIso A₁.G A₂.G A₃.G, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    change (Fin.cast (Nat.add_assoc A₁.G.V A₂.G.V A₃.G.V)
        (finFunTensor (finFunTensor A₁.left A₂.left) A₃.left
          (Fin.cast (Nat.add_assoc m₁ m₂ m₃).symm i))).val =
      (finFunTensor A₁.left (finFunTensor A₂.left A₃.left) i).val
    simp only [Fin.val_cast, finFunTensor_apply_val]
    split_ifs <;> first | rfl | omega | (rw [Nat.add_assoc]; congr 4; apply Fin.ext; dsimp; omega)
  · apply Fin.ext
    change (Fin.cast (Nat.add_assoc A₁.G.V A₂.G.V A₃.G.V)
        (finFunTensor (finFunTensor A₁.right A₂.right) A₃.right
          (Fin.cast (Nat.add_assoc n₁ n₂ n₃).symm j))).val =
      (finFunTensor A₁.right (finFunTensor A₂.right A₃.right) j).val
    simp only [Fin.val_cast, finFunTensor_apply_val]
    split_ifs <;> first | rfl | omega | (rw [Nat.add_assoc]; congr 4; apply Fin.ext; dsimp; omega)

theorem raw_tensor_zero_left {m n : ℕ} (A : RawOpenHypergraph S m n) :
    RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.zero_add m) (Nat.zero_add n)
        ((RawOpenHypergraph.id 0).tensor A)) A := by
  rw [RawOpenHypergraph.homCast_raw]
  let iso : HypergraphIso (FinHypergraph.disjUnion (FinHypergraph.discrete S 0) A.G) A.G :=
    { vEquiv := finCongr (Nat.zero_add A.G.V)
      eEquiv := finCongr (Nat.zero_add A.G.E)
      lbl_eq := fun e => by
        change A.G.lbl (Fin.cast (Nat.zero_add A.G.E) e) =
          FinHypergraph.disjUnionLbl (FinHypergraph.discrete S 0) A.G e
        unfold FinHypergraph.disjUnionLbl
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
        rfl
      src_eq := fun e i => by
        apply Fin.ext
        change (A.G.src (Fin.cast (Nat.zero_add A.G.E) e) _).val =
          (Fin.cast (Nat.zero_add A.G.V)
            (FinHypergraph.disjUnionSrc (FinHypergraph.discrete S 0) A.G e i)).val
        unfold FinHypergraph.disjUnionSrc
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.val_cast, Fin.val_natAdd,
          Nat.zero_add]
        exact congrArg Fin.val (FinHypergraph.src_congr (Fin.ext rfl) _ _ i)
      tgt_eq := fun e j => by
        apply Fin.ext
        change (A.G.tgt (Fin.cast (Nat.zero_add A.G.E) e) _).val =
          (Fin.cast (Nat.zero_add A.G.V)
            (FinHypergraph.disjUnionTgt (FinHypergraph.discrete S 0) A.G e j)).val
        unfold FinHypergraph.disjUnionTgt
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.val_cast, Fin.val_natAdd,
          Nat.zero_add]
        exact congrArg Fin.val (FinHypergraph.tgt_congr (Fin.ext rfl) _ _ j) }
  refine ⟨iso, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    change (Fin.cast (Nat.zero_add A.G.V)
        (finFunTensor id A.left (Fin.cast (Nat.zero_add m).symm i))).val = (A.left i).val
    simp [finFunTensor_apply_val]
  · apply Fin.ext
    change (Fin.cast (Nat.zero_add A.G.V)
        (finFunTensor id A.right (Fin.cast (Nat.zero_add n).symm j))).val = (A.right j).val
    simp [finFunTensor_apply_val]

theorem raw_tensor_zero_right {m n : ℕ} (A : RawOpenHypergraph S m n) :
    RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.add_zero m) (Nat.add_zero n)
        (A.tensor (RawOpenHypergraph.id 0))) A := by
  rw [RawOpenHypergraph.homCast_raw]
  let iso : HypergraphIso (FinHypergraph.disjUnion A.G (FinHypergraph.discrete S 0)) A.G :=
    { vEquiv := finCongr (Nat.add_zero A.G.V)
      eEquiv := finCongr (Nat.add_zero A.G.E)
      lbl_eq := fun e => by
        change A.G.lbl (Fin.cast (Nat.add_zero A.G.E) e) =
          FinHypergraph.disjUnionLbl A.G (FinHypergraph.discrete S 0) e
        unfold FinHypergraph.disjUnionLbl
        have he : e.val < A.G.E := e.isLt
        simp only [he, ↓reduceDIte]
        rfl
      src_eq := fun e i => by
        apply Fin.ext
        change (A.G.src (Fin.cast (Nat.add_zero A.G.E) e) _).val =
          (Fin.cast (Nat.add_zero A.G.V)
            (FinHypergraph.disjUnionSrc A.G (FinHypergraph.discrete S 0) e i)).val
        unfold FinHypergraph.disjUnionSrc
        have he : e.val < A.G.E := e.isLt
        simp only [he, ↓reduceDIte, Fin.val_cast, Fin.val_castAdd]
        exact congrArg Fin.val (FinHypergraph.src_congr (Fin.ext rfl) _ _ i)
      tgt_eq := fun e j => by
        apply Fin.ext
        change (A.G.tgt (Fin.cast (Nat.add_zero A.G.E) e) _).val =
          (Fin.cast (Nat.add_zero A.G.V)
            (FinHypergraph.disjUnionTgt A.G (FinHypergraph.discrete S 0) e j)).val
        unfold FinHypergraph.disjUnionTgt
        have he : e.val < A.G.E := e.isLt
        simp only [he, ↓reduceDIte, Fin.val_cast, Fin.val_castAdd]
        exact congrArg Fin.val (FinHypergraph.tgt_congr (Fin.ext rfl) _ _ j) }
  refine ⟨iso, fun i => ?_, fun j => ?_⟩
  · apply Fin.ext
    change (Fin.cast (Nat.add_zero A.G.V)
        (finFunTensor A.left id (Fin.cast (Nat.add_zero m).symm i))).val = (A.left i).val
    simp [finFunTensor_apply_val, i.isLt]
  · apply Fin.ext
    change (Fin.cast (Nat.add_zero A.G.V)
        (finFunTensor A.right id (Fin.cast (Nat.add_zero n).symm j))).val = (A.right j).val
    simp [finFunTensor_apply_val, j.isLt]

/-- Pre-composition with a discrete bijection `e : Fin m ≃ Fin k` just reindexes `left`. -/
theorem raw_perm_comp {m k n : ℕ} (e : Fin m ≃ Fin k) (A : RawOpenHypergraph S k n) :
    RawOpenHypergraph.Equiv
      ((RawOpenHypergraph.ofCospan (S := S) id e.symm).comp A)
      ⟨A.G, A.left ∘ e, A.right⟩ := by
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := FinHypergraph.discrete S m) e.symm)
      (FinHypergraph.discreteHom A.left)
      (FinHypergraph.discreteHom (A.left ∘ e))
      (HypergraphHom.id A.G) := by
    refine ⟨?_, ?_⟩
    · rw [FinHypergraph.discreteHom_comp, HypergraphHom.comp_id, FinHypergraph.discreteHom_eq_iff]
      intro x
      change A.left (e (e.symm x)) = A.left x
      rw [Equiv.apply_symm_apply]
    · intro H u v huv
      rw [FinHypergraph.discreteHom_comp, FinHypergraph.discreteHom_comp,
        FinHypergraph.discreteHom_eq_iff] at huv
      refine ⟨v, ⟨?_, HypergraphHom.id_comp v⟩,
        fun h ⟨_, hr⟩ => (HypergraphHom.id_comp h).symm.trans hr⟩
      apply HypergraphHom.ext <;> funext x
      · have h := huv (e x)
        simpa [HypergraphHom.comp, FinHypergraph.discreteHom] using h.symm
      · exact x.elim0
  exact (RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    (RawOpenHypergraph.ofCospan id e.symm) A A.G _ _ hpo).symm

/-- Post-composition with a discrete bijection `e : Fin n ≃ Fin k` just reindexes `right`. -/
theorem raw_comp_perm {m n k : ℕ} (A : RawOpenHypergraph S m n) (e : Fin n ≃ Fin k) :
    RawOpenHypergraph.Equiv
      (A.comp (RawOpenHypergraph.ofCospan (S := S) id e.symm))
      ⟨A.G, A.left, A.right ∘ e.symm⟩ := by
  have hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom A.right)
      (FinHypergraph.discreteHom (G := FinHypergraph.discrete S n) id)
      (HypergraphHom.id A.G)
      (FinHypergraph.discreteHom A.right) := by
    refine ⟨by rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp, HypergraphHom.comp_id], ?_⟩
    intro H u v huv
    rw [FinHypergraph.discreteHom_id, HypergraphHom.id_comp] at huv
    refine ⟨u, ⟨HypergraphHom.id_comp u, huv⟩,
      fun h ⟨hl, _⟩ => (HypergraphHom.id_comp h).symm.trans hl⟩
  exact (RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    A (RawOpenHypergraph.ofCospan id e.symm) A.G _ _ hpo).symm

/-- Swap isomorphism `disjUnion G₁ G₂ ≃ disjUnion G₂ G₁`. -/
def disjSwapIso (G₁ G₂ : FinHypergraph S) :
    HypergraphIso (FinHypergraph.disjUnion G₁ G₂) (FinHypergraph.disjUnion G₂ G₁) where
  vEquiv := finEquivBraid G₁.V G₂.V
  eEquiv := finEquivBraid G₁.E G₂.E
  lbl_eq e := by
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · simp only [finEquivBraid_apply_castAdd, FinHypergraph.disjUnion_lbl_natAdd,
        FinHypergraph.disjUnion_lbl_castAdd]
    · simp only [finEquivBraid_apply_natAdd, FinHypergraph.disjUnion_lbl_castAdd,
        FinHypergraph.disjUnion_lbl_natAdd]
  src_eq e i := by
    revert i
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · intro i
      change FinHypergraph.disjUnionSrc G₂ G₁ (finEquivBraid G₁.E G₂.E (Fin.castAdd G₂.E e₁)) _ =
        finEquivBraid G₁.V G₂.V (FinHypergraph.disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) i)
      rw [FinHypergraph.disjUnionSrc_castAdd,
        finEquivBraid_apply_castAdd (m := G₁.V) (n := G₂.V)]
      change (G₂.disjUnion G₁).src _ _ = _
      rw [FinHypergraph.src_congr (finEquivBraid_apply_castAdd G₁.E G₂.E e₁) _
        (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd,
          FinHypergraph.disjUnion_lbl_castAdd]) i]
      change FinHypergraph.disjUnionSrc G₂ G₁ (Fin.natAdd G₂.E e₁) _ = _
      rw [FinHypergraph.disjUnionSrc_natAdd, Fin.cast_cast]
    · intro i
      change FinHypergraph.disjUnionSrc G₂ G₁ (finEquivBraid G₁.E G₂.E (Fin.natAdd G₁.E e₂)) _ =
        finEquivBraid G₁.V G₂.V (FinHypergraph.disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) i)
      rw [FinHypergraph.disjUnionSrc_natAdd,
        finEquivBraid_apply_natAdd (m := G₁.V) (n := G₂.V)]
      change (G₂.disjUnion G₁).src _ _ = _
      rw [FinHypergraph.src_congr (finEquivBraid_apply_natAdd G₁.E G₂.E e₂) _
        (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd,
          FinHypergraph.disjUnion_lbl_natAdd]) i]
      change FinHypergraph.disjUnionSrc G₂ G₁ (Fin.castAdd G₁.E e₂) _ = _
      rw [FinHypergraph.disjUnionSrc_castAdd, Fin.cast_cast]
  tgt_eq e j := by
    revert j
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · intro j
      change FinHypergraph.disjUnionTgt G₂ G₁ (finEquivBraid G₁.E G₂.E (Fin.castAdd G₂.E e₁)) _ =
        finEquivBraid G₁.V G₂.V (FinHypergraph.disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) j)
      rw [FinHypergraph.disjUnionTgt_castAdd,
        finEquivBraid_apply_castAdd (m := G₁.V) (n := G₂.V)]
      change (G₂.disjUnion G₁).tgt _ _ = _
      rw [FinHypergraph.tgt_congr (finEquivBraid_apply_castAdd G₁.E G₂.E e₁) _
        (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_natAdd,
          FinHypergraph.disjUnion_lbl_castAdd]) j]
      change FinHypergraph.disjUnionTgt G₂ G₁ (Fin.natAdd G₂.E e₁) _ = _
      rw [FinHypergraph.disjUnionTgt_natAdd, Fin.cast_cast]
    · intro j
      change FinHypergraph.disjUnionTgt G₂ G₁ (finEquivBraid G₁.E G₂.E (Fin.natAdd G₁.E e₂)) _ =
        finEquivBraid G₁.V G₂.V (FinHypergraph.disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) j)
      rw [FinHypergraph.disjUnionTgt_natAdd,
        finEquivBraid_apply_natAdd (m := G₁.V) (n := G₂.V)]
      change (G₂.disjUnion G₁).tgt _ _ = _
      rw [FinHypergraph.tgt_congr (finEquivBraid_apply_natAdd G₁.E G₂.E e₂) _
        (by dsimp only [FinHypergraph.disjUnion]; rw [FinHypergraph.disjUnion_lbl_castAdd,
          FinHypergraph.disjUnion_lbl_natAdd]) j]
      change FinHypergraph.disjUnionTgt G₂ G₁ (Fin.castAdd G₁.E e₂) _ = _
      rw [FinHypergraph.disjUnionTgt_castAdd, Fin.cast_cast]

private theorem finEquivBraid_symm_eq (m n : ℕ) :
    ((finEquivBraid m n).symm : Fin (n + m) → Fin (m + n)) = finEquivBraid n m := by
  funext x
  refine Fin.addCases (fun i => ?_) (fun j => ?_) x
  · apply (finEquivBraid m n).injective
    rw [Equiv.apply_symm_apply, finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
  · apply (finEquivBraid m n).injective
    rw [Equiv.apply_symm_apply, finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]

theorem raw_braid_natural {m₁ n₁ m₂ n₂ : ℕ}
    (A : RawOpenHypergraph S m₁ n₁) (B : RawOpenHypergraph S m₂ n₂) :
    RawOpenHypergraph.Equiv
      ((A.tensor B).comp (RawOpenHypergraph.braid n₁ n₂))
      ((RawOpenHypergraph.braid m₁ m₂).comp (B.tensor A)) := by
  have h1 : RawOpenHypergraph.Equiv ((A.tensor B).comp (RawOpenHypergraph.braid n₁ n₂))
      ⟨(A.tensor B).G, (A.tensor B).left, (A.tensor B).right ∘ finEquivBraid n₂ n₁⟩ := by
    have hbr : (RawOpenHypergraph.braid n₁ n₂ (S := S)) =
        RawOpenHypergraph.ofCospan id (finEquivBraid n₁ n₂).symm := by
      unfold RawOpenHypergraph.braid RawOpenHypergraph.ofCospan
      rw [finEquivBraid_symm_eq]
    rw [hbr]
    have hc := raw_comp_perm (A.tensor B) (finEquivBraid n₁ n₂)
    rw [finEquivBraid_symm_eq] at hc
    exact hc
  have h2 : RawOpenHypergraph.Equiv ((RawOpenHypergraph.braid m₁ m₂).comp (B.tensor A))
      ⟨(B.tensor A).G, (B.tensor A).left ∘ finEquivBraid m₁ m₂, (B.tensor A).right⟩ := by
    have hbr : (RawOpenHypergraph.braid m₁ m₂ (S := S)) =
        RawOpenHypergraph.ofCospan id (finEquivBraid m₁ m₂).symm := by
      unfold RawOpenHypergraph.braid RawOpenHypergraph.ofCospan
      rw [finEquivBraid_symm_eq]
    rw [hbr]
    exact raw_perm_comp (finEquivBraid m₁ m₂) (B.tensor A)
  refine h1.trans (RawOpenHypergraph.Equiv.trans ?_ h2.symm)
  refine ⟨disjSwapIso A.G B.G, fun i => ?_, fun j => ?_⟩
  · change finEquivBraid A.G.V B.G.V (finFunTensor A.left B.left i) =
      finFunTensor B.left A.left (finEquivBraid m₁ m₂ i)
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [finFunTensor_apply_castAdd, finEquivBraid_apply_castAdd, finEquivBraid_apply_castAdd,
        finFunTensor_apply_natAdd]
    · rw [finFunTensor_apply_natAdd, finEquivBraid_apply_natAdd, finEquivBraid_apply_natAdd,
        finFunTensor_apply_castAdd]
  · change finEquivBraid A.G.V B.G.V (finFunTensor A.right B.right (finEquivBraid n₂ n₁ j)) =
      finFunTensor B.right A.right j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · rw [finEquivBraid_apply_castAdd, finFunTensor_apply_natAdd, finEquivBraid_apply_natAdd,
        finFunTensor_apply_castAdd]
    · rw [finEquivBraid_apply_natAdd, finFunTensor_apply_castAdd, finEquivBraid_apply_castAdd,
        finFunTensor_apply_natAdd]

theorem raw_braid_symm (m n : ℕ) :
    RawOpenHypergraph.Equiv
      ((RawOpenHypergraph.braid m n (S := S)).comp (RawOpenHypergraph.braid n m))
      (RawOpenHypergraph.id (m + n)) := by
  have hbr : (RawOpenHypergraph.braid n m (S := S)) =
      RawOpenHypergraph.ofCospan id (finEquivBraid n m).symm := by
    unfold RawOpenHypergraph.braid RawOpenHypergraph.ofCospan
    rw [finEquivBraid_symm_eq]
  rw [hbr]
  refine (raw_comp_perm (RawOpenHypergraph.braid m n) (finEquivBraid n m)).trans ?_
  have heq : (⟨(RawOpenHypergraph.braid m n (S := S)).G,
      (RawOpenHypergraph.braid m n).left,
      (RawOpenHypergraph.braid m n).right ∘ (finEquivBraid n m).symm⟩ :
      RawOpenHypergraph S (m + n) (m + n)) = RawOpenHypergraph.id (m + n) := by
    unfold RawOpenHypergraph.braid RawOpenHypergraph.id RawOpenHypergraph.ofCospan
    congr 1
    funext x
    exact Equiv.apply_symm_apply (finEquivBraid n m) x
  rw [heq]
  exact RawOpenHypergraph.Equiv.refl _

theorem raw_braid_hexagon (m n k : ℕ) :
    RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.add_assoc m n k).symm (Nat.add_assoc n k m)
        (RawOpenHypergraph.braid m (n + k)))
      (((RawOpenHypergraph.braid m n).tensor (RawOpenHypergraph.id k)).comp
        (homCast (Hom := RawOpenHypergraph S) (Nat.add_assoc n m k).symm rfl
          ((RawOpenHypergraph.id n).tensor (RawOpenHypergraph.braid m k)))) := by
  let e1 : Fin (m + n + k) ≃ Fin (n + m + k) :=
    finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))
  let e2 : Fin (n + m + k) ≃ Fin (n + (k + m)) :=
    (finCongr (Nat.add_assoc n m k)).trans
      (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k))
  have hleft : RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.add_assoc m n k).symm (Nat.add_assoc n k m)
        (RawOpenHypergraph.braid m (n + k)))
      (RawOpenHypergraph.ofCospan id (e1.trans e2).symm) := by
    rw [RawOpenHypergraph.homCast_raw]
    refine ⟨{ vEquiv := finCongr (Nat.add_assoc m n k).symm
              eEquiv := Equiv.refl _
              lbl_eq := fun e => e.elim0
              src_eq := fun e => e.elim0
              tgt_eq := fun e => e.elim0 }, fun i => by
                apply Fin.ext
                change (Fin.cast (Nat.add_assoc m n k).symm
                  (Fin.cast (Nat.add_assoc m n k) i)).val = i.val
                simp,
      fun j => ?_⟩
    apply Fin.ext
    change (Fin.cast (Nat.add_assoc m n k).symm
        (finEquivBraid (n + k) m (Fin.cast (Nat.add_assoc n k m).symm j))).val =
      ((e1.trans e2).symm j).val
    have hsym : (e1.trans e2) (Fin.cast (Nat.add_assoc m n k).symm
        (finEquivBraid (n + k) m (Fin.cast (Nat.add_assoc n k m).symm j))) = j := by
      apply Fin.ext
      dsimp only [e1, e2, Equiv.trans_apply]
      simp only [finEquivTensor_apply_val, finEquivBraid_apply_val, finCongr_apply, Fin.val_cast,
        Equiv.refl_apply]
      split_ifs <;> omega
    have h := congrArg (e1.trans e2).symm hsym
    rw [Equiv.symm_apply_apply] at h
    exact congrArg Fin.val h
  have h1 : RawOpenHypergraph.Equiv
      ((RawOpenHypergraph.braid m n (S := S)).tensor (RawOpenHypergraph.id k))
      (RawOpenHypergraph.ofCospan id e1.symm) := by
    refine ⟨{ vEquiv := Equiv.refl _
              eEquiv := Equiv.refl _
              lbl_eq := fun e => e.elim0
              src_eq := fun e => e.elim0
              tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
    · exact congrFun (FinSetPROP.tensor_id (m + n) k) i
    · change finFunTensor (finEquivBraid n m) id j = e1.symm j
      apply e1.injective
      rw [Equiv.apply_symm_apply]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · apply Fin.ext
        simp only [e1, finFunTensor_apply_castAdd, finEquivTensor_apply_castAdd,
          Fin.val_castAdd, finEquivBraid_apply_val]
        split_ifs <;> omega
      · simp [e1, finFunTensor_apply_natAdd, finEquivTensor_apply_natAdd]
  have h2 : RawOpenHypergraph.Equiv
      (homCast (Hom := RawOpenHypergraph S) (Nat.add_assoc n m k).symm rfl
        ((RawOpenHypergraph.id n).tensor (RawOpenHypergraph.braid m k)))
      (RawOpenHypergraph.ofCospan id e2.symm) := by
    rw [RawOpenHypergraph.homCast_raw]
    refine ⟨{ vEquiv := finCongr (Nat.add_assoc n m k).symm
              eEquiv := Equiv.refl _
              lbl_eq := fun e => e.elim0
              src_eq := fun e => e.elim0
              tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => ?_⟩
    · apply Fin.ext
      change (Fin.cast (Nat.add_assoc n m k).symm
          (finFunTensor id id (Fin.cast (Nat.add_assoc n m k) i))).val = i.val
      simp [finFunTensor_apply_val]; omega
    · apply Fin.ext
      change (Fin.cast (Nat.add_assoc n m k).symm
          (finFunTensor id (finEquivBraid k m) j)).val = (e2.symm j).val
      have hsym : e2 (Fin.cast (Nat.add_assoc n m k).symm
          (finFunTensor id (finEquivBraid k m) j)) = j := by
        apply Fin.ext
        dsimp only [e2, Equiv.trans_apply]
        simp only [finEquivTensor_apply_val, finFunTensor_apply_val, finEquivBraid_apply_val,
          finCongr_apply, Fin.val_cast, Equiv.refl_apply, id_eq]
        split_ifs <;> omega
      have h := congrArg e2.symm hsym
      rw [Equiv.symm_apply_apply] at h
      exact congrArg Fin.val h
  have hcomp : RawOpenHypergraph.Equiv
      ((RawOpenHypergraph.ofCospan (S := S) id e1.symm).comp
        (RawOpenHypergraph.ofCospan id e2.symm))
      (RawOpenHypergraph.ofCospan id (e1.trans e2).symm) := by
    refine (raw_comp_perm (RawOpenHypergraph.ofCospan id e1.symm) e2).trans ?_
    exact RawOpenHypergraph.Equiv.refl _
  exact hleft.trans (hcomp.symm.trans (RawOpenHypergraph.comp_congr h1 h2).symm)

end OpenHypergraphs

/-- **The Open Hypergraph PROP `OpenHypergraphPROP S`**: morphisms `m ⟶ n` are isomorphism classes
of finite `Σ`-hypergraph cospans `Fin m → G ← Fin n`, composed by finite pushout along the middle
discrete interface and tensored by disjoint union. -/
noncomputable def OpenHypergraphPROP (S : PROPSignature.{0}) : PROP.{0} where
  Hom m n := OpenHypergraph S m n
  id n := OpenHypergraph.mk (RawOpenHypergraph.id n)
  comp := Quot.lift₂ (fun A B => OpenHypergraph.mk (A.comp B))
    (fun _ _ _ h => OpenHypergraph.sound (RawOpenHypergraph.comp_congr (.refl _) h))
    (fun _ _ _ h => OpenHypergraph.sound (RawOpenHypergraph.comp_congr h (.refl _)))
  tensor := Quot.lift₂ (fun A B => OpenHypergraph.mk (A.tensor B))
    (fun _ _ _ h => OpenHypergraph.sound (RawOpenHypergraph.tensor_congr (.refl _) h))
    (fun _ _ _ h => OpenHypergraph.sound (RawOpenHypergraph.tensor_congr h (.refl _)))
  braid m n := OpenHypergraph.mk (RawOpenHypergraph.braid m n)
  id_comp f := Quot.inductionOn f fun A =>
    OpenHypergraph.sound (OpenHypergraphs.raw_id_comp A)
  comp_id f := Quot.inductionOn f fun A =>
    OpenHypergraph.sound (OpenHypergraphs.raw_comp_id A)
  assoc f g h :=
    Quot.inductionOn f fun A => Quot.inductionOn g fun B => Quot.inductionOn h fun C =>
      OpenHypergraph.sound (OpenHypergraphs.raw_assoc A B C)
  tensor_id m n := OpenHypergraph.sound (OpenHypergraphs.raw_tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ :=
    Quot.inductionOn f₁ fun A₁ => Quot.inductionOn g₁ fun B₁ =>
      Quot.inductionOn f₂ fun A₂ => Quot.inductionOn g₂ fun B₂ =>
        OpenHypergraph.sound (OpenHypergraphs.raw_tensor_comp A₁ B₁ A₂ B₂)
  tensor_assoc f₁ f₂ f₃ :=
    Quot.inductionOn f₁ fun A₁ => Quot.inductionOn f₂ fun A₂ => Quot.inductionOn f₃ fun A₃ => by
      change homCast (Hom := OpenHypergraph S) _ _
        (OpenHypergraph.mk ((A₁.tensor A₂).tensor A₃)) =
        OpenHypergraph.mk (A₁.tensor (A₂.tensor A₃))
      rw [OpenHypergraph.homCast_mk]
      exact OpenHypergraph.sound (OpenHypergraphs.raw_tensor_assoc A₁ A₂ A₃)
  tensor_zero_left f := Quot.inductionOn f fun A => by
    change homCast (Hom := OpenHypergraph S) _ _
      (OpenHypergraph.mk ((RawOpenHypergraph.id 0).tensor A)) = OpenHypergraph.mk A
    rw [OpenHypergraph.homCast_mk]
    exact OpenHypergraph.sound (OpenHypergraphs.raw_tensor_zero_left A)
  tensor_zero_right f := Quot.inductionOn f fun A => by
    change homCast (Hom := OpenHypergraph S) _ _
      (OpenHypergraph.mk (A.tensor (RawOpenHypergraph.id 0))) = OpenHypergraph.mk A
    rw [OpenHypergraph.homCast_mk]
    exact OpenHypergraph.sound (OpenHypergraphs.raw_tensor_zero_right A)
  braid_natural f g :=
    Quot.inductionOn f fun A => Quot.inductionOn g fun B =>
      OpenHypergraph.sound (OpenHypergraphs.raw_braid_natural A B)
  braid_symm m n := OpenHypergraph.sound (OpenHypergraphs.raw_braid_symm m n)
  braid_hexagon m n k := by
    change homCast (Hom := OpenHypergraph S) _ _
        (OpenHypergraph.mk (RawOpenHypergraph.braid m (n + k))) =
      Quot.lift₂ (fun A B => OpenHypergraph.mk (A.comp B)) _ _
        (OpenHypergraph.mk ((RawOpenHypergraph.braid m n).tensor (RawOpenHypergraph.id k)))
        (homCast (Hom := OpenHypergraph S) _ _
          (OpenHypergraph.mk ((RawOpenHypergraph.id n).tensor (RawOpenHypergraph.braid m k))))
    rw [OpenHypergraph.homCast_mk, OpenHypergraph.homCast_mk]
    exact OpenHypergraph.sound (OpenHypergraphs.raw_braid_hexagon m n k)

/-! ### Embedding `CospanFinSetPROP`, Frobenius Structure, and Generators -/

namespace OpenHypergraphPROP

variable {S : PROPSignature.{0}}

@[simp]
theorem comp_mk {m n k : ℕ} (A : RawOpenHypergraph S m n) (B : RawOpenHypergraph S n k) :
    (OpenHypergraphPROP S).comp (OpenHypergraph.mk A) (OpenHypergraph.mk B) =
      OpenHypergraph.mk (A.comp B) := rfl

@[simp]
theorem tensor_mk {m₁ n₁ m₂ n₂ : ℕ}
    (A : RawOpenHypergraph S m₁ n₁) (B : RawOpenHypergraph S m₂ n₂) :
    (OpenHypergraphPROP S).tensor (OpenHypergraph.mk A) (OpenHypergraph.mk B) =
      OpenHypergraph.mk (A.tensor B) := rfl

/-- Embed a generator `g : S.Gen m n` as a single-hyperedge open hypergraph. -/
def ofGen {m n : ℕ} (g : S.Gen m n) : (OpenHypergraphPROP S).Hom m n :=
  OpenHypergraph.mk (RawOpenHypergraph.ofGen g)

/-- Canonical discrete-hypergraph embedding `CospanFinSetPROP ⟶ OpenHypergraphPROP S`. -/
noncomputable def ofCospanFunctor (S : PROPSignature.{0}) :
    PROPFunctor CospanFinSetPROP.toPROP (OpenHypergraphPROP S) where
  map {m n} c :=
    Quotient.lift (fun x => OpenHypergraph.mk (RawOpenHypergraph.ofCospan x.left x.right))
      (by
        intro x y hxy
        obtain ⟨e, hf, hg⟩ := cospan_exact (Quotient.sound hxy)
        refine OpenHypergraph.sound ⟨{
          vEquiv := e
          eEquiv := Equiv.refl _
          lbl_eq := fun z => z.elim0
          src_eq := fun z => z.elim0
          tgt_eq := fun z => z.elim0 }, hf, hg⟩) c
  map_id _ := rfl
  map_comp {m n k} c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        change Quotient.lift _ _
            (cospanDistLaw.compHom (ComposeHom.mk f₁ g₁) (ComposeHom.mk f₂ g₂)) =
          OpenHypergraph.mk
            ((RawOpenHypergraph.ofCospan f₁ g₁).comp (RawOpenHypergraph.ofCospan f₂ g₂))
        rw [DistributiveLaw.compHom_mk]
        dsimp only [cospanDistLaw]
        obtain ⟨⟨r, p, q⟩, hrep⟩ := Quotient.exists_rep (cospanSwap g₁ f₂)
        have hrep' : cospanSwap g₁ f₂ = ComposeHom.mk p q := hrep.symm
        have hpo : IsPushout g₁ f₂ p q := isPushout_of_cospanSwap_eq_mk g₁ f₂ p q hrep'
        rw [hrep']
        change OpenHypergraph.mk (RawOpenHypergraph.ofCospan (p ∘ f₁) (q ∘ g₂)) = _
        have hsq : FinHypergraph.IsPushoutSquare
            (FinHypergraph.discreteHom (G := FinHypergraph.discrete S _) (g₁ : Fin n → Fin _))
            (FinHypergraph.discreteHom (G := FinHypergraph.discrete S _) (f₂ : Fin n → Fin _))
            (FinHypergraph.discreteHom (G := FinHypergraph.discrete S r) (p : Fin _ → Fin r))
            (FinHypergraph.discreteHom (G := FinHypergraph.discrete S r) (q : Fin _ → Fin r)) := by
          refine ⟨?_, ?_⟩
          · apply HypergraphHom.ext <;> funext x
            · exact hpo.comm x
            · exact x.elim0
          · intro H u v huv
            have huv' : ∀ x : Fin n, u.vMap (g₁ x) = v.vMap (f₂ x) := fun x =>
              congrFun (congrArg HypergraphHom.vMap huv) x
            obtain ⟨h, ⟨hl, hr⟩, huniq⟩ := hpo.universal u.vMap v.vMap huv'
            refine ⟨FinHypergraph.discreteHom h, ⟨?_, ?_⟩, ?_⟩
            · apply HypergraphHom.ext <;> funext x
              · exact hl x
              · exact x.elim0
            · apply HypergraphHom.ext <;> funext x
              · exact hr x
              · exact x.elim0
            · intro φ ⟨hφl, hφr⟩
              have hv : φ.vMap = h := huniq φ.vMap
                ⟨fun i => congrFun (congrArg HypergraphHom.vMap hφl) i,
                 fun j => congrFun (congrArg HypergraphHom.vMap hφr) j⟩
              apply HypergraphHom.ext <;> funext x
              · exact congrFun hv x
              · exact x.elim0
        exact OpenHypergraph.sound (RawOpenHypergraph.equiv_comp_of_isPushoutSquare
          (RawOpenHypergraph.ofCospan f₁ g₁) (RawOpenHypergraph.ofCospan f₂ g₂)
          (FinHypergraph.discrete S r) _ _ hsq)
  map_tensor {m₁ n₁ m₂ n₂} c₁ c₂ := by
    induction c₁ using ComposeHom.ind with
    | h f₁ g₁ =>
      induction c₂ using ComposeHom.ind with
      | h f₂ g₂ =>
        change OpenHypergraph.mk (RawOpenHypergraph.ofCospan (finFunTensor f₁ f₂)
          (finFunTensor g₁ g₂)) =
          OpenHypergraph.mk
            ((RawOpenHypergraph.ofCospan f₁ g₁).tensor (RawOpenHypergraph.ofCospan f₂ g₂))
        refine OpenHypergraph.sound ⟨{
          vEquiv := Equiv.refl _
          eEquiv := Equiv.refl _
          lbl_eq := fun z => z.elim0
          src_eq := fun z => z.elim0
          tgt_eq := fun z => z.elim0 }, fun _ => rfl, fun _ => rfl⟩
  map_braid m n := by
    change OpenHypergraph.mk (RawOpenHypergraph.ofCospan (finEquivBraid m n) id) =
      OpenHypergraph.mk (RawOpenHypergraph.braid m n)
    refine OpenHypergraph.sound ⟨{
      vEquiv := finEquivBraid n m
      eEquiv := Equiv.refl _
      lbl_eq := fun z => z.elim0
      src_eq := fun z => z.elim0
      tgt_eq := fun z => z.elim0 }, fun i => ?_, fun _ => rfl⟩
    change finEquivBraid n m (finEquivBraid m n i) = i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · rw [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
    · rw [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]

@[simp]
theorem ofCospanFunctor_ofCospan {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    (ofCospanFunctor S).map (CospanFinSetPROP.ofCospan f g) =
      OpenHypergraph.mk (RawOpenHypergraph.ofCospan f g) := rfl

/-- The canonical special commutative Frobenius algebra in `OpenHypergraphPROP S`, pushed forward
from `CospanFinSetPROP` along `ofCospanFunctor S`. -/
noncomputable def frob (S : PROPSignature.{0}) : SpecialCommFrobInPROP (OpenHypergraphPROP S) where
  μ := (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.μ
  η := (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.η
  δ := (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.δ
  ε := (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.ε
  mul_assoc := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.mul_assoc
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  unit_left := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.unit_left
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  unit_right := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.unit_right
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  mul_comm := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.mul_comm
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_braid] using h
  comul_assoc := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.comul_assoc
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  counit_left := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.counit_left
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  counit_right := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.counit_right
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  comul_comm := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.comul_comm
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_braid] using h
  frob_left := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.frob_left
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_tensor,
      (ofCospanFunctor S).map_id] using h
  special := by
    have h := congrArg (ofCospanFunctor S).map CospanFinSetPROP.commDaggerFrob.special
    simpa only [(ofCospanFunctor S).map_comp, (ofCospanFunctor S).map_id] using h

end OpenHypergraphPROP

end CoherenceTheorems
