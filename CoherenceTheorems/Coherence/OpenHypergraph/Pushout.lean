/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Basic
public import CoherenceTheorems.Coherence.CospanFinSet

/-!
# Discrete Hypergraphs, Disjoint Union, Vertex Mapping, and Pushouts

Defines discrete hypergraphs `FinHypergraph.discrete`, disjoint unions `FinHypergraph.disjUnion`,
vertex mapping `FinHypergraph.mapVertices`, categorical pushout squares `IsPushoutSquare`, and
finite pushouts along discrete interfaces `FinHypergraph.pushoutDiscrete`.
-/

@[expose] public section

namespace CoherenceTheorems

/-! ### Discrete Hypergraphs, Disjoint Union, Vertex Mapping, and Pushouts -/

namespace FinHypergraph

variable {S : PROPSignature.{0}}

/-- Discrete hypergraph on `n` vertices with `0` hyperedges. -/
@[reducible]
def discrete (S : PROPSignature.{0}) (n : ℕ) : FinHypergraph S where
  V := n
  E := 0
  lbl := fun e => e.elim0
  src := fun e => e.elim0
  tgt := fun e => e.elim0

/-- A map from a discrete hypergraph `discrete S n` into `G` is just a vertex map. -/
def discreteHom {G : FinHypergraph S} {n : ℕ} (f : Fin n → Fin G.V) :
    HypergraphHom (discrete S n) G where
  vMap := f
  eMap := fun e => e.elim0
  lbl_eq := fun e => e.elim0
  src_eq := fun e => e.elim0
  tgt_eq := fun e => e.elim0

theorem discreteHom_comp {G H : FinHypergraph S} {n : ℕ}
    (f : Fin n → Fin G.V) (u : HypergraphHom G H) :
    (discreteHom f).comp u = discreteHom (u.vMap ∘ f) := by
  apply HypergraphHom.ext <;> funext v
  · rfl
  · exact v.elim0

theorem discreteHom_eq_iff {G : FinHypergraph S} {n : ℕ} (f g : Fin n → Fin G.V) :
    discreteHom (G := G) f = discreteHom (G := G) g ↔ ∀ x : Fin n, f x = g x := by
  constructor
  · intro h x; exact congrFun (congrArg HypergraphHom.vMap h) x
  · intro h
    apply HypergraphHom.ext <;> funext x
    · exact h x
    · exact x.elim0

theorem discreteHom_id (n : ℕ) :
    discreteHom (G := discrete S n) id = HypergraphHom.id (discrete S n) := by
  apply HypergraphHom.ext <;> funext x
  · rfl
  · exact x.elim0

/-- Reindex/quotient the vertices of `G` along a function `q : Fin G.V → Fin W`. -/
@[reducible]
def mapVertices (G : FinHypergraph S) {W : ℕ} (q : Fin G.V → Fin W) : FinHypergraph S where
  V := W
  E := G.E
  lbl := G.lbl
  src e i := q (G.src e i)
  tgt e j := q (G.tgt e j)

/-- Canonical hypergraph homomorphism `G → G.mapVertices q`. -/
def mapVerticesHom (G : FinHypergraph S) {W : ℕ} (q : Fin G.V → Fin W) :
    HypergraphHom G (G.mapVertices q) where
  vMap := q
  eMap := id
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Edge label function for disjoint union of two hypergraphs. -/
def disjUnionLbl (G₁ G₂ : FinHypergraph S) (e : Fin (G₁.E + G₂.E)) : SigLabel S :=
  if h : e.val < G₁.E then G₁.lbl ⟨e.val, h⟩
  else G₂.lbl ⟨e.val - G₁.E, by omega⟩

/-- Source wire function for disjoint union of two hypergraphs. -/
def disjUnionSrc (G₁ G₂ : FinHypergraph S) (e : Fin (G₁.E + G₂.E)) :
    Fin (disjUnionLbl G₁ G₂ e).dom → Fin (G₁.V + G₂.V) :=
  if h : e.val < G₁.E then
    fun i => Fin.castAdd G₂.V (G₁.src ⟨e.val, h⟩ (Fin.cast (by simp [disjUnionLbl, h]) i))
  else
    fun i => Fin.natAdd G₁.V
      (G₂.src ⟨e.val - G₁.E, by omega⟩ (Fin.cast (by simp [disjUnionLbl, h]) i))

/-- Target wire function for disjoint union of two hypergraphs. -/
def disjUnionTgt (G₁ G₂ : FinHypergraph S) (e : Fin (G₁.E + G₂.E)) :
    Fin (disjUnionLbl G₁ G₂ e).cod → Fin (G₁.V + G₂.V) :=
  if h : e.val < G₁.E then
    fun j => Fin.castAdd G₂.V (G₁.tgt ⟨e.val, h⟩ (Fin.cast (by simp [disjUnionLbl, h]) j))
  else
    fun j => Fin.natAdd G₁.V
      (G₂.tgt ⟨e.val - G₁.E, by omega⟩ (Fin.cast (by simp [disjUnionLbl, h]) j))

/-- Disjoint union `G₁ ⊔ G₂` of two finite `Σ`-hypergraphs. -/
@[reducible]
def disjUnion (G₁ G₂ : FinHypergraph S) : FinHypergraph S where
  V := G₁.V + G₂.V
  E := G₁.E + G₂.E
  lbl := disjUnionLbl G₁ G₂
  src := disjUnionSrc G₁ G₂
  tgt := disjUnionTgt G₁ G₂

theorem disjUnion_lbl_castAdd (G₁ G₂ : FinHypergraph S) (e₁ : Fin G₁.E) :
    disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁) = G₁.lbl e₁ := by
  simp [disjUnionLbl, e₁.isLt]

theorem disjUnion_lbl_natAdd (G₁ G₂ : FinHypergraph S) (e₂ : Fin G₂.E) :
    disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂) = G₂.lbl e₂ := by
  simp [disjUnionLbl]

theorem disjUnionSrc_castAdd (G₁ G₂ : FinHypergraph S) (e₁ : Fin G₁.E)
    (i : Fin (disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁)).dom) :
    disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) i =
      Fin.castAdd G₂.V (G₁.src e₁ (Fin.cast (congrArg SigLabel.dom
        (disjUnion_lbl_castAdd G₁ G₂ e₁)) i)) := by
  simp only [disjUnionSrc, Fin.val_castAdd, e₁.isLt, ↓reduceDIte]

theorem disjUnionSrc_natAdd (G₁ G₂ : FinHypergraph S) (e₂ : Fin G₂.E)
    (i : Fin (disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂)).dom) :
    disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) i =
      Fin.natAdd G₁.V (G₂.src e₂ (Fin.cast (congrArg SigLabel.dom
        (disjUnion_lbl_natAdd G₁ G₂ e₂)) i)) := by
  have hnot : ¬ (G₁.E + e₂.val < G₁.E) := by omega
  simp only [disjUnionSrc, Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  exact src_congr (Fin.ext (by simp)) _ _ i

theorem disjUnionTgt_castAdd (G₁ G₂ : FinHypergraph S) (e₁ : Fin G₁.E)
    (j : Fin (disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁)).cod) :
    disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) j =
      Fin.castAdd G₂.V (G₁.tgt e₁ (Fin.cast (congrArg SigLabel.cod
        (disjUnion_lbl_castAdd G₁ G₂ e₁)) j)) := by
  simp only [disjUnionTgt, Fin.val_castAdd, e₁.isLt, ↓reduceDIte]

theorem disjUnionTgt_natAdd (G₁ G₂ : FinHypergraph S) (e₂ : Fin G₂.E)
    (j : Fin (disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂)).cod) :
    disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) j =
      Fin.natAdd G₁.V (G₂.tgt e₂ (Fin.cast (congrArg SigLabel.cod
        (disjUnion_lbl_natAdd G₁ G₂ e₂)) j)) := by
  have hnot : ¬ (G₁.E + e₂.val < G₁.E) := by omega
  simp only [disjUnionTgt, Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  exact tgt_congr (Fin.ext (by simp)) _ _ j

/-- Left inclusion `G₁ → disjUnion G₁ G₂`. -/
def disjInl (G₁ G₂ : FinHypergraph S) : HypergraphHom G₁ (disjUnion G₁ G₂) where
  vMap := Fin.castAdd G₂.V
  eMap := Fin.castAdd G₂.E
  lbl_eq e₁ := disjUnion_lbl_castAdd G₁ G₂ e₁
  src_eq e₁ i := by
    change disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) _ = _
    rw [disjUnionSrc_castAdd, Fin.cast_cast, Fin.cast_eq_self]
  tgt_eq e₁ j := by
    change disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) _ = _
    rw [disjUnionTgt_castAdd, Fin.cast_cast, Fin.cast_eq_self]

/-- Right inclusion `G₂ → disjUnion G₁ G₂`. -/
def disjInr (G₁ G₂ : FinHypergraph S) : HypergraphHom G₂ (disjUnion G₁ G₂) where
  vMap := Fin.natAdd G₁.V
  eMap := Fin.natAdd G₁.E
  lbl_eq e₂ := disjUnion_lbl_natAdd G₁ G₂ e₂
  src_eq e₂ i := by
    change disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) _ = _
    rw [disjUnionSrc_natAdd, Fin.cast_cast, Fin.cast_eq_self]
  tgt_eq e₂ j := by
    change disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) _ = _
    rw [disjUnionTgt_natAdd, Fin.cast_cast, Fin.cast_eq_self]

/-- Coproduct universal map `disjUnion G₁ G₂ → H`. -/
def disjElim {G₁ G₂ H : FinHypergraph S}
    (u : HypergraphHom G₁ H) (v : HypergraphHom G₂ H) :
    HypergraphHom (disjUnion G₁ G₂) H where
  vMap := Fin.addCases u.vMap v.vMap
  eMap := Fin.addCases u.eMap v.eMap
  lbl_eq e := by
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · simp only [Fin.addCases_left, disjUnion_lbl_castAdd, u.lbl_eq]
    · simp only [Fin.addCases_right, disjUnion_lbl_natAdd, v.lbl_eq]
  src_eq e i := by
    revert i
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · intro i
      change H.src (Fin.addCases u.eMap v.eMap (Fin.castAdd G₂.E e₁)) _ =
        Fin.addCases u.vMap v.vMap (disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) i)
      rw [disjUnionSrc_castAdd, Fin.addCases_left (m := G₁.V) (n := G₂.V), ← u.src_eq,
        Fin.cast_cast]
      exact src_congr (Fin.addCases_left e₁) _ _ i
    · intro i
      change H.src (Fin.addCases u.eMap v.eMap (Fin.natAdd G₁.E e₂)) _ =
        Fin.addCases u.vMap v.vMap (disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) i)
      rw [disjUnionSrc_natAdd, Fin.addCases_right (m := G₁.V) (n := G₂.V), ← v.src_eq,
        Fin.cast_cast]
      exact src_congr (Fin.addCases_right e₂) _ _ i
  tgt_eq e j := by
    revert j
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · intro j
      change H.tgt (Fin.addCases u.eMap v.eMap (Fin.castAdd G₂.E e₁)) _ =
        Fin.addCases u.vMap v.vMap (disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) j)
      rw [disjUnionTgt_castAdd, Fin.addCases_left (m := G₁.V) (n := G₂.V), ← u.tgt_eq,
        Fin.cast_cast]
      exact tgt_congr (Fin.addCases_left e₁) _ _ j
    · intro j
      change H.tgt (Fin.addCases u.eMap v.eMap (Fin.natAdd G₁.E e₂)) _ =
        Fin.addCases u.vMap v.vMap (disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) j)
      rw [disjUnionTgt_natAdd, Fin.addCases_right (m := G₁.V) (n := G₂.V), ← v.tgt_eq,
        Fin.cast_cast]
      exact tgt_congr (Fin.addCases_right e₂) _ _ j

/-- Categorical pushout square in `FinHypergraph S`. -/
structure IsPushoutSquare {I G₁ G₂ P : FinHypergraph S}
    (i₁ : HypergraphHom I G₁) (i₂ : HypergraphHom I G₂)
    (p₁ : HypergraphHom G₁ P) (p₂ : HypergraphHom G₂ P) : Prop where
  /-- The square commutes: `i₁ ≫ p₁ = i₂ ≫ p₂`. -/
  comm : i₁.comp p₁ = i₂.comp p₂
  /-- Universal property for cocones out of `(i₁, i₂)`. -/
  universal : ∀ (H : FinHypergraph S) (u : HypergraphHom G₁ H) (v : HypergraphHom G₂ H),
    i₁.comp u = i₂.comp v →
    ∃! h : HypergraphHom P H, p₁.comp h = u ∧ p₂.comp h = v

/-- Finite pushout of `G₁` and `G₂` along discrete interfaces `f₁ : Fin k → Fin G₁.V` and
`f₂ : Fin k → Fin G₂.V`. -/
@[reducible]
noncomputable def pushoutDiscrete {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) : FinHypergraph S :=
  let e := Fintype.equivFin (Pushout f₁ f₂)
  (disjUnion G₁ G₂).mapVertices
    (Fin.addCases (fun v₁ => e (pushoutInl f₁ f₂ v₁)) (fun v₂ => e (pushoutInr f₁ f₂ v₂)))

/-- Left coprojection into `pushoutDiscrete G₁ G₂ f₁ f₂`. -/
noncomputable def pushoutInlHom {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) :
    HypergraphHom G₁ (pushoutDiscrete G₁ G₂ f₁ f₂) :=
  (disjInl G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom _)

/-- Right coprojection into `pushoutDiscrete G₁ G₂ f₁ f₂`. -/
noncomputable def pushoutInrHom {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) :
    HypergraphHom G₂ (pushoutDiscrete G₁ G₂ f₁ f₂) :=
  (disjInr G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom _)

@[simp]
theorem pushoutInlHom_vMap {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) (v₁ : Fin G₁.V) :
    (pushoutInlHom G₁ G₂ f₁ f₂).vMap v₁ =
      Fintype.equivFin (Pushout f₁ f₂) (pushoutInl f₁ f₂ v₁) := by
  dsimp only [pushoutInlHom, HypergraphHom.comp, disjInl, mapVerticesHom, Function.comp_apply]
  exact Fin.addCases_left (m := G₁.V) (n := G₂.V) v₁

@[simp]
theorem pushoutInrHom_vMap {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) (v₂ : Fin G₂.V) :
    (pushoutInrHom G₁ G₂ f₁ f₂).vMap v₂ =
      Fintype.equivFin (Pushout f₁ f₂) (pushoutInr f₁ f₂ v₂) := by
  dsimp only [pushoutInrHom, HypergraphHom.comp, disjInr, mapVerticesHom, Function.comp_apply]
  exact Fin.addCases_right (m := G₁.V) (n := G₂.V) v₂

theorem pushout_comm {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) (x : Fin k) :
    (pushoutInlHom G₁ G₂ f₁ f₂).vMap (f₁ x) = (pushoutInrHom G₁ G₂ f₁ f₂).vMap (f₂ x) := by
  simp only [pushoutInlHom_vMap, pushoutInrHom_vMap]
  exact congrArg (Fintype.equivFin (Pushout f₁ f₂)) (CoherenceTheorems.pushout_comm f₁ f₂ x)

/-- Universal map out of `pushoutDiscrete G₁ G₂ f₁ f₂`. -/
noncomputable def pushout_lift {k : ℕ} {G₁ G₂ H : FinHypergraph S}
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (u : HypergraphHom G₁ H) (v : HypergraphHom G₂ H)
    (hcomm : ∀ x : Fin k, u.vMap (f₁ x) = v.vMap (f₂ x)) :
    HypergraphHom (pushoutDiscrete G₁ G₂ f₁ f₂) H where
  vMap := pushoutLift f₁ f₂ u.vMap v.vMap hcomm ∘ (Fintype.equivFin (Pushout f₁ f₂)).symm
  eMap := (disjElim u v).eMap
  lbl_eq e := (disjElim u v).lbl_eq e
  src_eq e i := by
    have hs := (disjElim u v).src_eq e i
    dsimp only [pushoutDiscrete, mapVertices]
    rw [hs]
    dsimp only [disjElim, Function.comp_apply]
    generalize disjUnionSrc G₁ G₂ e i = w
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) w
    · simp only [Fin.addCases_left (m := G₁.V) (n := G₂.V), Equiv.symm_apply_apply,
        pushoutLift_inl]
    · simp only [Fin.addCases_right (m := G₁.V) (n := G₂.V), Equiv.symm_apply_apply,
        pushoutLift_inr]
  tgt_eq e j := by
    have ht := (disjElim u v).tgt_eq e j
    dsimp only [pushoutDiscrete, mapVertices]
    rw [ht]
    dsimp only [disjElim, Function.comp_apply]
    generalize disjUnionTgt G₁ G₂ e j = w
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) w
    · simp only [Fin.addCases_left (m := G₁.V) (n := G₂.V), Equiv.symm_apply_apply,
        pushoutLift_inl]
    · simp only [Fin.addCases_right (m := G₁.V) (n := G₂.V), Equiv.symm_apply_apply,
        pushoutLift_inr]

theorem pushout_lift_inl {k : ℕ} {G₁ G₂ H : FinHypergraph S}
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (u : HypergraphHom G₁ H) (v : HypergraphHom G₂ H)
    (hcomm : ∀ x : Fin k, u.vMap (f₁ x) = v.vMap (f₂ x)) :
    (pushoutInlHom G₁ G₂ f₁ f₂).comp (pushout_lift f₁ f₂ u v hcomm) = u := by
  apply HypergraphHom.ext <;> funext x
  · simp [HypergraphHom.comp, pushout_lift]
  · simp [HypergraphHom.comp, pushoutInlHom, disjInl, mapVerticesHom, pushout_lift, disjElim]

theorem pushout_lift_inr {k : ℕ} {G₁ G₂ H : FinHypergraph S}
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (u : HypergraphHom G₁ H) (v : HypergraphHom G₂ H)
    (hcomm : ∀ x : Fin k, u.vMap (f₁ x) = v.vMap (f₂ x)) :
    (pushoutInrHom G₁ G₂ f₁ f₂).comp (pushout_lift f₁ f₂ u v hcomm) = v := by
  apply HypergraphHom.ext <;> funext x
  · simp [HypergraphHom.comp, pushout_lift]
  · simp [HypergraphHom.comp, pushoutInrHom, disjInr, mapVerticesHom, pushout_lift, disjElim]

theorem pushout_unique {k : ℕ} {G₁ G₂ H : FinHypergraph S}
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (h₁ h₂ : HypergraphHom (pushoutDiscrete G₁ G₂ f₁ f₂) H)
    (hl : (pushoutInlHom G₁ G₂ f₁ f₂).comp h₁ = (pushoutInlHom G₁ G₂ f₁ f₂).comp h₂)
    (hr : (pushoutInrHom G₁ G₂ f₁ f₂).comp h₁ = (pushoutInrHom G₁ G₂ f₁ f₂).comp h₂) :
    h₁ = h₂ := by
  apply HypergraphHom.ext <;> funext x
  · let e := Fintype.equivFin (Pushout f₁ f₂)
    have hfun : h₁.vMap ∘ e = h₂.vMap ∘ e := by
      apply pushoutLift_unique f₁ f₂
      · intro i
        have := congrFun (congrArg HypergraphHom.vMap hl) i
        simpa [HypergraphHom.comp, e] using this
      · intro j
        have := congrFun (congrArg HypergraphHom.vMap hr) j
        simpa [HypergraphHom.comp, e] using this
    have := congrFun hfun (e.symm x)
    simpa [e] using this
  · refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) x
    · have := congrFun (congrArg HypergraphHom.eMap hl) e₁
      simpa [HypergraphHom.comp, pushoutInlHom, disjInl, mapVerticesHom] using this
    · have := congrFun (congrArg HypergraphHom.eMap hr) e₂
      simpa [HypergraphHom.comp, pushoutInrHom, disjInr, mapVerticesHom] using this

/-- `pushoutDiscrete` satisfies the categorical pushout universal property `IsPushoutSquare`. -/
theorem isPushoutSquare_pushoutDiscrete {k : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V) :
    IsPushoutSquare (discreteHom f₁) (discreteHom f₂)
      (pushoutInlHom G₁ G₂ f₁ f₂) (pushoutInrHom G₁ G₂ f₁ f₂) where
  comm := by
    rw [discreteHom_comp, discreteHom_comp, discreteHom_eq_iff]
    exact pushout_comm G₁ G₂ f₁ f₂
  universal H u v huv := by
    have hcomm : ∀ x : Fin k, u.vMap (f₁ x) = v.vMap (f₂ x) := by
      rw [discreteHom_comp, discreteHom_comp, discreteHom_eq_iff] at huv
      exact huv
    refine ⟨pushout_lift f₁ f₂ u v hcomm,
      ⟨pushout_lift_inl f₁ f₂ u v hcomm, pushout_lift_inr f₁ f₂ u v hcomm⟩, ?_⟩
    intro h ⟨hl, hr⟩
    exact pushout_unique f₁ f₂ h (pushout_lift f₁ f₂ u v hcomm)
      (hl.trans (pushout_lift_inl f₁ f₂ u v hcomm).symm)
      (hr.trans (pushout_lift_inr f₁ f₂ u v hcomm).symm)

/-- Any two pushout cocones of the same span are canonically isomorphic. -/
noncomputable def IsPushoutSquare.iso {I G₁ G₂ P₁ P₂ : FinHypergraph S}
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P₁} {q₁ : HypergraphHom G₂ P₁}
    {p₂ : HypergraphHom G₁ P₂} {q₂ : HypergraphHom G₂ P₂}
    (h₁ : IsPushoutSquare i₁ i₂ p₁ q₁) (h₂ : IsPushoutSquare i₁ i₂ p₂ q₂) :
    { e : HypergraphIso P₁ P₂ // p₁.comp e.toHom = p₂ ∧ q₁.comp e.toHom = q₂ } := by
  have ex₁ := h₁.universal P₂ p₂ q₂ h₂.comm
  have ex₂ := h₂.universal P₁ p₁ q₁ h₁.comm
  let φ := Classical.choose ex₁
  have hφ := Classical.choose_spec ex₁
  let ψ := Classical.choose ex₂
  have hψ := Classical.choose_spec ex₂
  have hφψ_id : φ.comp ψ = HypergraphHom.id P₁ := by
    have ex_id := h₁.universal P₁ p₁ q₁ h₁.comm
    have huniq := (Classical.choose_spec ex_id).2
    have h1 : (φ.comp ψ) = Classical.choose ex_id := huniq (φ.comp ψ)
      ⟨by rw [← HypergraphHom.assoc, hφ.1.1, hψ.1.1],
       by rw [← HypergraphHom.assoc, hφ.1.2, hψ.1.2]⟩
    have h2 : HypergraphHom.id P₁ = Classical.choose ex_id := huniq (HypergraphHom.id P₁)
      ⟨HypergraphHom.comp_id _, HypergraphHom.comp_id _⟩
    exact h1.trans h2.symm
  have hψφ_id : ψ.comp φ = HypergraphHom.id P₂ := by
    have ex_id := h₂.universal P₂ p₂ q₂ h₂.comm
    have huniq := (Classical.choose_spec ex_id).2
    have h1 : (ψ.comp φ) = Classical.choose ex_id := huniq (ψ.comp φ)
      ⟨by rw [← HypergraphHom.assoc, hψ.1.1, hφ.1.1],
       by rw [← HypergraphHom.assoc, hψ.1.2, hφ.1.2]⟩
    have h2 : HypergraphHom.id P₂ = Classical.choose ex_id := huniq (HypergraphHom.id P₂)
      ⟨HypergraphHom.comp_id _, HypergraphHom.comp_id _⟩
    exact h1.trans h2.symm
  exact ⟨HypergraphIso.ofHomInv φ ψ hφψ_id hψφ_id, hφ.1⟩

/-- Symmetry of pushout squares. -/
theorem IsPushoutSquare.symm {I G₁ G₂ P : FinHypergraph S}
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P} {p₂ : HypergraphHom G₂ P}
    (h : IsPushoutSquare i₁ i₂ p₁ p₂) :
    IsPushoutSquare i₂ i₁ p₂ p₁ where
  comm := h.comm.symm
  universal H u v huv := by
    obtain ⟨φ, ⟨hφ₁, hφ₂⟩, huniq⟩ := h.universal H v u huv.symm
    exact ⟨φ, ⟨hφ₂, hφ₁⟩, fun ψ ⟨hψ₂, hψ₁⟩ => huniq ψ ⟨hψ₁, hψ₂⟩⟩

/-- Transport a pushout square along an isomorphism of the apex. -/
theorem IsPushoutSquare.postIso {I G₁ G₂ P₁ P₂ : FinHypergraph S}
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P₁} {p₂ : HypergraphHom G₂ P₁}
    (h : IsPushoutSquare i₁ i₂ p₁ p₂) (φ : HypergraphIso P₁ P₂) :
    IsPushoutSquare i₁ i₂ (p₁.comp φ.toHom) (p₂.comp φ.toHom) where
  comm := by rw [← HypergraphHom.assoc, ← HypergraphHom.assoc, h.comm]
  universal H u v huv := by
    obtain ⟨k, ⟨hk₁, hk₂⟩, huniq⟩ := h.universal H u v huv
    refine ⟨φ.invHom.comp k,
      ⟨by rw [← HypergraphHom.assoc, HypergraphHom.assoc p₁, φ.toHom_comp_invHom,
          HypergraphHom.comp_id, hk₁],
       by rw [← HypergraphHom.assoc, HypergraphHom.assoc p₂, φ.toHom_comp_invHom,
          HypergraphHom.comp_id, hk₂]⟩,
      ?_⟩
    intro g ⟨hg₁, hg₂⟩
    have hcomp : φ.toHom.comp g = k := huniq (φ.toHom.comp g)
      ⟨by rw [← HypergraphHom.assoc, hg₁], by rw [← HypergraphHom.assoc, hg₂]⟩
    rw [← hcomp, ← HypergraphHom.assoc, φ.invHom_comp_toHom, HypergraphHom.id_comp]

/-- Direct concrete pushout construction for `G₁` and `G₂` along discrete maps `(f₁, f₂)` when
a vertex pushout `(v₁, v₂)` is given. -/
theorem isPushoutSquare_of_vertex_pushout {k W : ℕ} (G₁ G₂ : FinHypergraph S)
    (f₁ : Fin k → Fin G₁.V) (f₂ : Fin k → Fin G₂.V)
    (v₁ : Fin G₁.V → Fin W) (v₂ : Fin G₂.V → Fin W)
    (hpo : IsPushout f₁ f₂ v₁ v₂) :
    IsPushoutSquare (discreteHom f₁) (discreteHom f₂)
      ((disjInl G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom (Fin.addCases v₁ v₂)))
      ((disjInr G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom (Fin.addCases v₁ v₂))) := by
  let P := (disjUnion G₁ G₂).mapVertices (Fin.addCases v₁ v₂)
  have hcan := isPushout_canonical f₁ f₂
  obtain ⟨φ, ⟨hφl, hφr⟩, _⟩ := hcan.universal v₁ v₂ hpo.comm
  obtain ⟨ψ, ⟨hψl, hψr⟩, _⟩ := hpo.universal
    (fun i => Fintype.equivFin (Pushout f₁ f₂) (pushoutInl f₁ f₂ i))
    (fun j => Fintype.equivFin (Pushout f₁ f₂) (pushoutInr f₁ f₂ j))
    hcan.comm
  obtain ⟨_, _, huniq₁⟩ := hcan.universal
    (fun i => Fintype.equivFin (Pushout f₁ f₂) (pushoutInl f₁ f₂ i))
    (fun j => Fintype.equivFin (Pushout f₁ f₂) (pushoutInr f₁ f₂ j))
    hcan.comm
  obtain ⟨_, _, huniq₂⟩ := hpo.universal v₁ v₂ hpo.comm
  have hψφ : ψ ∘ φ = id :=
    (huniq₁ (ψ ∘ φ) ⟨fun i => by simp [hφl, hψl], fun j => by simp [hφr, hψr]⟩).trans
      (huniq₁ id ⟨fun _ => rfl, fun _ => rfl⟩).symm
  have hφψ : φ ∘ ψ = id :=
    (huniq₂ (φ ∘ ψ) ⟨fun i => by simp [hψl, hφl], fun j => by simp [hψr, hφr]⟩).trans
      (huniq₂ id ⟨fun _ => rfl, fun _ => rfl⟩).symm
  let vEquiv : Fin (pushoutDiscrete G₁ G₂ f₁ f₂).V ≃ Fin W :=
    { toFun := φ, invFun := ψ
      left_inv := fun x => congrFun hψφ x
      right_inv := fun x => congrFun hφψ x }
  let iso : HypergraphIso (pushoutDiscrete G₁ G₂ f₁ f₂) P :=
    { vEquiv := vEquiv
      eEquiv := Equiv.refl _
      lbl_eq := fun _ => rfl
      src_eq := fun e i => by
        dsimp only [pushoutDiscrete, P, mapVertices, vEquiv, Equiv.coe_fn_mk, Equiv.refl_apply,
          Fin.cast_eq_self]
        generalize disjUnionSrc G₁ G₂ e i = w
        refine Fin.addCases (fun a => ?_) (fun b => ?_) w
        · rw [Fin.addCases_left (m := G₁.V) (n := G₂.V), Fin.addCases_left (m := G₁.V) (n := G₂.V)]
          exact (hφl a).symm
        · rw [Fin.addCases_right (m := G₁.V) (n := G₂.V),
            Fin.addCases_right (m := G₁.V) (n := G₂.V)]
          exact (hφr b).symm
      tgt_eq := fun e j => by
        dsimp only [pushoutDiscrete, P, mapVertices, vEquiv, Equiv.coe_fn_mk, Equiv.refl_apply,
          Fin.cast_eq_self]
        generalize disjUnionTgt G₁ G₂ e j = w
        refine Fin.addCases (fun a => ?_) (fun b => ?_) w
        · rw [Fin.addCases_left (m := G₁.V) (n := G₂.V), Fin.addCases_left (m := G₁.V) (n := G₂.V)]
          exact (hφl a).symm
        · rw [Fin.addCases_right (m := G₁.V) (n := G₂.V),
            Fin.addCases_right (m := G₁.V) (n := G₂.V)]
          exact (hφr b).symm }
  have hsq := (isPushoutSquare_pushoutDiscrete G₁ G₂ f₁ f₂).postIso iso
  have hl : (pushoutInlHom G₁ G₂ f₁ f₂).comp iso.toHom =
      (disjInl G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom (Fin.addCases v₁ v₂)) := by
    apply HypergraphHom.ext <;> funext x
    · simp [HypergraphHom.comp, iso, HypergraphIso.toHom, vEquiv, hφl, disjInl, mapVerticesHom]
    · rfl
  have hr : (pushoutInrHom G₁ G₂ f₁ f₂).comp iso.toHom =
      (disjInr G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom (Fin.addCases v₁ v₂)) := by
    apply HypergraphHom.ext <;> funext x
    · simp [HypergraphHom.comp, iso, HypergraphIso.toHom, vEquiv, hφr, disjInr, mapVerticesHom]
    · rfl
  rwa [hl, hr] at hsq

end FinHypergraph

end CoherenceTheorems
