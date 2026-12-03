/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Presented

/-!
# Finite `Σ`-Hypergraphs, Morphisms, and Isomorphisms

Defines generator labels `SigLabel S`, finite `Σ`-hypergraphs `FinHypergraph S`, hypergraph
homomorphisms `HypergraphHom`, and hypergraph isomorphisms `HypergraphIso`.
-/

@[expose] public section

namespace CoherenceTheorems

/-! ### Finite `Σ`-Hypergraphs, Morphisms, and Isomorphisms -/

/-- A bundled generator label of `S : PROPSignature.{0}` with its input and output arities. -/
structure SigLabel (S : PROPSignature.{0}) where
  /-- Input arity of the generator. -/
  dom : ℕ
  /-- Output arity of the generator. -/
  cod : ℕ
  /-- The generator symbol itself. -/
  gen : S.Gen dom cod

/-- A finite `Σ`-hypergraph over a monochrome PROP signature `S`. -/
structure FinHypergraph (S : PROPSignature.{0}) where
  /-- Number of vertices (`Fin V`). -/
  V : ℕ
  /-- Number of hyperedges (`Fin E`). -/
  E : ℕ
  /-- Generator label of each hyperedge. -/
  lbl : Fin E → SigLabel S
  /-- Ordered input wires of each hyperedge. -/
  src : (e : Fin E) → Fin (lbl e).dom → Fin V
  /-- Ordered output wires of each hyperedge. -/
  tgt : (e : Fin E) → Fin (lbl e).cod → Fin V

/-- A homomorphism of finite `Σ`-hypergraphs. -/
structure HypergraphHom {S : PROPSignature.{0}} (G H : FinHypergraph S) where
  /-- Map on vertices. -/
  vMap : Fin G.V → Fin H.V
  /-- Map on hyperedges. -/
  eMap : Fin G.E → Fin H.E
  /-- Labels are preserved on the nose. -/
  lbl_eq : ∀ e : Fin G.E, H.lbl (eMap e) = G.lbl e
  /-- Input wires are preserved up to `Fin.cast` along `lbl_eq`. -/
  src_eq : ∀ (e : Fin G.E) (i : Fin (G.lbl e).dom),
    H.src (eMap e) (Fin.cast (congrArg SigLabel.dom (lbl_eq e)).symm i) = vMap (G.src e i)
  /-- Output wires are preserved up to `Fin.cast` along `lbl_eq`. -/
  tgt_eq : ∀ (e : Fin G.E) (j : Fin (G.lbl e).cod),
    H.tgt (eMap e) (Fin.cast (congrArg SigLabel.cod (lbl_eq e)).symm j) = vMap (G.tgt e j)

namespace HypergraphHom

variable {S : PROPSignature.{0}}

@[ext]
theorem ext {G H : FinHypergraph S} {f g : HypergraphHom G H}
    (hv : f.vMap = g.vMap) (he : f.eMap = g.eMap) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact ⟨hv, he⟩

/-- Identity hypergraph homomorphism. -/
def id (G : FinHypergraph S) : HypergraphHom G G where
  vMap := _root_.id
  eMap := _root_.id
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Composition of hypergraph homomorphisms in diagrammatic order. -/
def comp {G H K : FinHypergraph S} (f : HypergraphHom G H) (g : HypergraphHom H K) :
    HypergraphHom G K where
  vMap := g.vMap ∘ f.vMap
  eMap := g.eMap ∘ f.eMap
  lbl_eq e := (g.lbl_eq (f.eMap e)).trans (f.lbl_eq e)
  src_eq e i := by
    have h := g.src_eq (f.eMap e) (Fin.cast (congrArg SigLabel.dom (f.lbl_eq e)).symm i)
    simpa only [Fin.cast_cast, Function.comp_apply, f.src_eq e i] using h
  tgt_eq e j := by
    have h := g.tgt_eq (f.eMap e) (Fin.cast (congrArg SigLabel.cod (f.lbl_eq e)).symm j)
    simpa only [Fin.cast_cast, Function.comp_apply, f.tgt_eq e j] using h

@[simp]
theorem id_comp {G H : FinHypergraph S} (f : HypergraphHom G H) :
    (HypergraphHom.id G).comp f = f := by
  apply HypergraphHom.ext <;> rfl

@[simp]
theorem comp_id {G H : FinHypergraph S} (f : HypergraphHom G H) :
    f.comp (HypergraphHom.id H) = f := by
  apply HypergraphHom.ext <;> rfl

theorem assoc {G H K L : FinHypergraph S}
    (f : HypergraphHom G H) (g : HypergraphHom H K) (h : HypergraphHom K L) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply HypergraphHom.ext <;> rfl

end HypergraphHom

/-- An isomorphism of finite `Σ`-hypergraphs. -/
structure HypergraphIso {S : PROPSignature.{0}} (G H : FinHypergraph S) where
  /-- Bijection on vertices. -/
  vEquiv : Fin G.V ≃ Fin H.V
  /-- Bijection on hyperedges. -/
  eEquiv : Fin G.E ≃ Fin H.E
  /-- Labels are preserved. -/
  lbl_eq : ∀ e : Fin G.E, H.lbl (eEquiv e) = G.lbl e
  /-- Input wires are preserved. -/
  src_eq : ∀ (e : Fin G.E) (i : Fin (G.lbl e).dom),
    H.src (eEquiv e) (Fin.cast (congrArg SigLabel.dom (lbl_eq e)).symm i) = vEquiv (G.src e i)
  /-- Output wires are preserved. -/
  tgt_eq : ∀ (e : Fin G.E) (j : Fin (G.lbl e).cod),
    H.tgt (eEquiv e) (Fin.cast (congrArg SigLabel.cod (lbl_eq e)).symm j) = vEquiv (G.tgt e j)

namespace HypergraphIso

variable {S : PROPSignature.{0}}

/-- Reflexive isomorphism. -/
def refl (G : FinHypergraph S) : HypergraphIso G G where
  vEquiv := Equiv.refl _
  eEquiv := Equiv.refl _
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Inverse of a hypergraph isomorphism. -/
def symm {G H : FinHypergraph S} (φ : HypergraphIso G H) : HypergraphIso H G where
  vEquiv := φ.vEquiv.symm
  eEquiv := φ.eEquiv.symm
  lbl_eq e := by
    have h := φ.lbl_eq (φ.eEquiv.symm e)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  src_eq e i := by
    apply φ.vEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h := φ.src_eq (φ.eEquiv.symm e)
      (Fin.cast (by
        have he := φ.lbl_eq (φ.eEquiv.symm e)
        rw [Equiv.apply_symm_apply] at he
        exact congrArg SigLabel.dom he) i)
    rw [← h]
    generalize_proofs h1 h2
    have heq : φ.eEquiv (φ.eEquiv.symm e) = e := Equiv.apply_symm_apply _ _
    revert h1 h2
    generalize φ.eEquiv (φ.eEquiv.symm e) = e' at heq
    subst heq
    intro _ _
    simp
  tgt_eq e j := by
    apply φ.vEquiv.injective
    rw [Equiv.apply_symm_apply]
    have h := φ.tgt_eq (φ.eEquiv.symm e)
      (Fin.cast (by
        have he := φ.lbl_eq (φ.eEquiv.symm e)
        rw [Equiv.apply_symm_apply] at he
        exact congrArg SigLabel.cod he) j)
    rw [← h]
    generalize_proofs h1 h2
    have heq : φ.eEquiv (φ.eEquiv.symm e) = e := Equiv.apply_symm_apply _ _
    revert h1 h2
    generalize φ.eEquiv (φ.eEquiv.symm e) = e' at heq
    subst heq
    intro _ _
    simp

/-- Composition of hypergraph isomorphisms. -/
def trans {G H K : FinHypergraph S} (φ : HypergraphIso G H) (ψ : HypergraphIso H K) :
    HypergraphIso G K where
  vEquiv := φ.vEquiv.trans ψ.vEquiv
  eEquiv := φ.eEquiv.trans ψ.eEquiv
  lbl_eq e := (ψ.lbl_eq (φ.eEquiv e)).trans (φ.lbl_eq e)
  src_eq e i := by
    have h := ψ.src_eq (φ.eEquiv e) (Fin.cast (congrArg SigLabel.dom (φ.lbl_eq e)).symm i)
    simpa only [Equiv.trans_apply, Fin.cast_cast, φ.src_eq e i] using h
  tgt_eq e j := by
    have h := ψ.tgt_eq (φ.eEquiv e) (Fin.cast (congrArg SigLabel.cod (φ.lbl_eq e)).symm j)
    simpa only [Equiv.trans_apply, Fin.cast_cast, φ.tgt_eq e j] using h

/-- Underlying forward `HypergraphHom`. -/
def toHom {G H : FinHypergraph S} (φ : HypergraphIso G H) : HypergraphHom G H where
  vMap := φ.vEquiv
  eMap := φ.eEquiv
  lbl_eq := φ.lbl_eq
  src_eq := φ.src_eq
  tgt_eq := φ.tgt_eq

/-- Underlying inverse `HypergraphHom`. -/
def invHom {G H : FinHypergraph S} (φ : HypergraphIso G H) : HypergraphHom H G :=
  φ.symm.toHom

theorem toHom_comp_invHom {G H : FinHypergraph S} (φ : HypergraphIso G H) :
    φ.toHom.comp φ.invHom = HypergraphHom.id G := by
  apply HypergraphHom.ext <;> funext x
  · exact φ.vEquiv.symm_apply_apply x
  · exact φ.eEquiv.symm_apply_apply x

theorem invHom_comp_toHom {G H : FinHypergraph S} (φ : HypergraphIso G H) :
    φ.invHom.comp φ.toHom = HypergraphHom.id H := by
  apply HypergraphHom.ext <;> funext x
  · exact φ.vEquiv.apply_symm_apply x
  · exact φ.eEquiv.apply_symm_apply x

/-- Construct a `HypergraphIso` from a pair of mutually inverse `HypergraphHom`s. -/
def ofHomInv {G H : FinHypergraph S} (f : HypergraphHom G H) (g : HypergraphHom H G)
    (hfg : f.comp g = HypergraphHom.id G) (hgf : g.comp f = HypergraphHom.id H) :
    HypergraphIso G H where
  vEquiv :=
    { toFun := f.vMap
      invFun := g.vMap
      left_inv := fun v => congrFun (congrArg HypergraphHom.vMap hfg) v
      right_inv := fun v => congrFun (congrArg HypergraphHom.vMap hgf) v }
  eEquiv :=
    { toFun := f.eMap
      invFun := g.eMap
      left_inv := fun e => congrFun (congrArg HypergraphHom.eMap hfg) e
      right_inv := fun e => congrFun (congrArg HypergraphHom.eMap hgf) e }
  lbl_eq := f.lbl_eq
  src_eq := f.src_eq
  tgt_eq := f.tgt_eq

end HypergraphIso

/-- Helper: `G.src` applied to equal edges with matching casts is equal. -/
theorem FinHypergraph.src_congr {S : PROPSignature.{0}} {G : FinHypergraph S}
    {e₁ e₂ : Fin G.E} (he : e₁ = e₂) {k : ℕ}
    (h1 : k = (G.lbl e₁).dom) (h2 : k = (G.lbl e₂).dom) (i : Fin k) :
    G.src e₁ (Fin.cast h1 i) = G.src e₂ (Fin.cast h2 i) := by
  subst he; rfl

/-- Helper: `G.tgt` applied to equal edges with matching casts is equal. -/
theorem FinHypergraph.tgt_congr {S : PROPSignature.{0}} {G : FinHypergraph S}
    {e₁ e₂ : Fin G.E} (he : e₁ = e₂) {k : ℕ}
    (h1 : k = (G.lbl e₁).cod) (h2 : k = (G.lbl e₂).cod) (j : Fin k) :
    G.tgt e₁ (Fin.cast h1 j) = G.tgt e₂ (Fin.cast h2 j) := by
  subst he; rfl

end CoherenceTheorems
