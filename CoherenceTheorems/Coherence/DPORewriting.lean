/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraphs
public import CoherenceTheorems.Basic.PresentedPROP

/-!
# DPOI Rewriting and Monogamous Acyclic Hypergraphs (BGKSZ Parts I & II)

This file formalizes Double Pushout Rewriting with Interfaces (DPOI) on open hypergraphs and the
structural theory of monogamous acyclic open hypergraphs with convex matching, following
Bonchi, Gadducci, Kissinger, Sobociński, and Zanasi (*String Diagram Rewrite Theory I & II*):

## Part I: DPOI Rewriting with Frobenius
- `DPORule S`: a rewrite rule `(lhs, rhs)` of open hypergraphs with common boundary `(m, n)`.
- `DPOIStep r G H`: an interface-preserving double pushout diagram with discrete interface
  `I = m + n` and context hypergraph `C` carrying the outer interface `(p, q)`.
- `dpoi_sound`: if a Frobenius PROP interpretation `(P, F, interp)` validates a rule
  `elim L = elim R`, then every DPOI step `G ⇒ H` preserves semantics `elim G = elim H`.
- `dpoi_of_context`: every contextual rewrite `c₁ ≫ (L ⊗ id k) ≫ c₂ ⇒ c₁ ≫ (R ⊗ id k) ≫ c₂`
  in `OpenHypergraphPROP S` is realized by an explicit `DPOIStep`.
- `DPOIStar` and `dpoiStar_sound`: multi-step rewriting and its soundness.

## Part II: Monogamous Acyclic Hypergraphs & Convex Matching
- `inDegree`, `outDegree`, `IsMonogamous`: every vertex has unique producer and unique consumer.
- `EdgeStep`, `EdgeReachable`, `IsAcyclic`: absence of directed hyperedge cycles.
- `IsConvexMatch`: injective hypergraph match closed under directed paths in the host graph.
- `MonogamousAcyclicPROP S`: sub-PROP of `OpenHypergraphPROP S` closed under generators,
  identities, braidings, tensor, and composition, with canonical functor from `FreePROP S`.
- `dpoi_convex_preserves_monogamous_acyclic`: a DPOI step with a monogamous boundary complement
  and a convex match preserves both monogamy and acyclicity.
-/

@[expose] public section

namespace CoherenceTheorems

open OpenHypergraphs

namespace DPORewriting

variable {S : PROPSignature.{0}}

/-! ### Section 1: Pushout Square & Injective-Right Pushout Helpers -/

/-- Any pushout square along a discrete span `(f₁, f₂)` is canonically isomorphic to
`FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂` compatibly with both legs. -/
noncomputable def isoPushoutDiscrete {k : ℕ} {G₁ G₂ P : FinHypergraph S}
    {f₁ : Fin k → Fin G₁.V} {f₂ : Fin k → Fin G₂.V}
    {g₁ : HypergraphHom G₁ P} {g₂ : HypergraphHom G₂ P}
    (hsq : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom f₁) (FinHypergraph.discreteHom f₂) g₁ g₂) :
    { φ : HypergraphIso (FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂) P //
      (FinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂).comp φ.toHom = g₁ ∧
      (FinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂).comp φ.toHom = g₂ } := by
  let Q := FinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂
  let q₁ := FinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂
  let q₂ := FinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂
  have hcan := FinHypergraph.isPushoutSquare_pushoutDiscrete G₁ G₂ f₁ f₂
  have hφEx := hcan.universal P g₁ g₂ hsq.comm
  have hψEx := hsq.universal Q q₁ q₂ hcan.comm
  let φ : HypergraphHom Q P := Classical.choose hφEx
  have hφSpec := Classical.choose_spec hφEx
  let ψ : HypergraphHom P Q := Classical.choose hψEx
  have hψSpec := Classical.choose_spec hψEx
  have hψφ : φ.comp ψ = HypergraphHom.id Q := by
    have h2 : q₁.comp (φ.comp ψ) = q₁ ∧ q₂.comp (φ.comp ψ) = q₂ := by
      constructor
      · rw [← HypergraphHom.assoc, hφSpec.1.1, hψSpec.1.1]
      · rw [← HypergraphHom.assoc, hφSpec.1.2, hψSpec.1.2]
    have hcanSelf := hcan.universal Q q₁ q₂ hcan.comm
    exact (hcanSelf.choose_spec.2 (φ.comp ψ) h2).trans
      (hcanSelf.choose_spec.2 (HypergraphHom.id Q)
        ⟨HypergraphHom.comp_id q₁, HypergraphHom.comp_id q₂⟩).symm
  have hφψ : ψ.comp φ = HypergraphHom.id P := by
    have h1 : g₁.comp (ψ.comp φ) = g₁ ∧ g₂.comp (ψ.comp φ) = g₂ := by
      constructor
      · rw [← HypergraphHom.assoc, hψSpec.1.1, hφSpec.1.1]
      · rw [← HypergraphHom.assoc, hψSpec.1.2, hφSpec.1.2]
    have hsqSelf := hsq.universal P g₁ g₂ hsq.comm
    exact (hsqSelf.choose_spec.2 (ψ.comp φ) h1).trans
      (hsqSelf.choose_spec.2 (HypergraphHom.id P)
        ⟨HypergraphHom.comp_id g₁, HypergraphHom.comp_id g₂⟩).symm
  exact ⟨HypergraphIso.ofHomInv φ ψ hψφ hφψ, hφSpec.1.1, hφSpec.1.2⟩

/-- In any pushout square along a discrete interface, the edge maps `g₁.eMap` and `g₂.eMap`
are injective and have disjoint ranges (together partitioning `Fin P.E`). -/
theorem pushout_edges_disjoint {k : ℕ} {G₁ G₂ P : FinHypergraph S}
    {f₁ : Fin k → Fin G₁.V} {f₂ : Fin k → Fin G₂.V}
    {g₁ : HypergraphHom G₁ P} {g₂ : HypergraphHom G₂ P}
    (hsq : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom f₁) (FinHypergraph.discreteHom f₂) g₁ g₂) :
    Function.Injective g₁.eMap ∧ Function.Injective g₂.eMap ∧
      (∀ e₁ e₂, g₁.eMap e₁ ≠ g₂.eMap e₂) ∧
      (∀ e : Fin P.E, (∃ e₁, g₁.eMap e₁ = e) ∨ (∃ e₂, g₂.eMap e₂ = e)) := by
  obtain ⟨φ, hφ₁, hφ₂⟩ := isoPushoutDiscrete hsq
  have hg₁ : ∀ e₁, g₁.eMap e₁ = φ.eEquiv (Fin.castAdd G₂.E e₁) := fun e₁ => by
    have := congrArg (fun h => h.eMap e₁) hφ₁.symm
    exact this
  have hg₂ : ∀ e₂, g₂.eMap e₂ = φ.eEquiv (Fin.natAdd G₁.E e₂) := fun e₂ => by
    have := congrArg (fun h => h.eMap e₂) hφ₂.symm
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [hg₁, hg₁] at hab
    have h' := φ.eEquiv.injective hab
    exact Fin.ext (by simpa using congrArg Fin.val h')
  · intro a b hab
    rw [hg₂, hg₂] at hab
    have h' := φ.eEquiv.injective hab
    have hv := congrArg Fin.val h'
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  · intro e₁ e₂ h
    rw [hg₁, hg₂] at h
    have h' := φ.eEquiv.injective h
    have hv := congrArg Fin.val h'
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := e₁.isLt
    omega
  · intro e
    obtain ⟨pre, hpre⟩ := φ.eEquiv.surjective e
    subst hpre
    exact Fin.addCases (fun e₁ => Or.inl ⟨e₁, hg₁ e₁⟩) (fun e₂ => Or.inr ⟨e₂, hg₂ e₂⟩) pre

/-- Concrete pushout of `(f₁, f₂)` in `FinSet` whenever `f₂` is injective.
The pushout vertex set is `Fin V₁ ⊕ { w : Fin V₂ // w ∉ Set.range f₂ }`, where `v₁` is
`Sum.inl` and `v₂` maps `f₂ x` to `Sum.inl (f₁ x)` and non-interface vertices to `Sum.inr`. -/
theorem pushoutRightInjData {k V₁ V₂ : ℕ}
    (f₁ : Fin k → Fin V₁) (f₂ : Fin k → Fin V₂) (hf₂ : Function.Injective f₂) :
    let W := Fin V₁ ⊕ { w : Fin V₂ // w ∉ Set.range f₂ }
    let eW := Fintype.equivFin W
    let v₁ : Fin V₁ → Fin (Fintype.card W) := fun a => eW (Sum.inl a)
    let v₂ : Fin V₂ → Fin (Fintype.card W) := fun w =>
      eW (if h : w ∈ Set.range f₂ then Sum.inl (f₁ (Classical.choose h)) else Sum.inr ⟨w, h⟩)
    IsPushout f₁ f₂ v₁ v₂ := by
  classical
  intro W eW v₁ v₂
  have hcomm : ∀ x : Fin k, v₁ (f₁ x) = v₂ (f₂ x) := by
    intro x
    dsimp only [v₁, v₂]
    have hx : f₂ x ∈ Set.range f₂ := ⟨x, rfl⟩
    simp only [hx, ↓reduceDIte]
    have hch : Classical.choose hx = x := hf₂ (Classical.choose_spec hx)
    rw [hch]
  refine ⟨hcomm, fun {s} u v huv => ?_⟩
  let h : Fin (Fintype.card W) → Fin s := fun z =>
    Sum.elim u (fun p => v p.1) (eW.symm z)
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · intro a
    dsimp only [h, v₁]
    rw [Equiv.symm_apply_apply]
    rfl
  · intro w
    dsimp only [h, v₂]
    rw [Equiv.symm_apply_apply]
    split_ifs with hw
    · dsimp only [Sum.elim_inl]
      rw [huv (Classical.choose hw), Classical.choose_spec hw]
    · rfl
  · intro h' ⟨hl, hr⟩
    funext z
    obtain ⟨y, rfl⟩ := eW.surjective z
    cases y with
    | inl a =>
      dsimp only [h]
      rw [Equiv.symm_apply_apply]
      exact hl a
    | inr p =>
      dsimp only [h]
      rw [Equiv.symm_apply_apply]
      have h2 := hr p.1
      dsimp only [v₂] at h2
      simp only [p.2, ↓reduceDIte] at h2
      exact h2

/-- Key characterization of vertex identifications in a pushout square where `f₂` is injective:
`g₁.vMap` is injective, `g₁.vMap a = g₂.vMap w ↔ ∃ x, f₂ x = w ∧ f₁ x = a`, and
`g₂.vMap w₁ = g₂.vMap w₂ ↔ w₁ = w₂ ∨ ∃ x₁ x₂, f₂ x₁ = w₁ ∧ f₂ x₂ = w₂ ∧ f₁ x₁ = f₁ x₂`. -/
theorem pushout_vMap_of_injective_right {k : ℕ} {G₁ G₂ P : FinHypergraph S}
    {f₁ : Fin k → Fin G₁.V} {f₂ : Fin k → Fin G₂.V}
    {g₁ : HypergraphHom G₁ P} {g₂ : HypergraphHom G₂ P}
    (hsq : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom f₁) (FinHypergraph.discreteHom f₂) g₁ g₂)
    (hf₂ : Function.Injective f₂) :
    Function.Injective g₁.vMap ∧
    (∀ a w, g₁.vMap a = g₂.vMap w ↔ ∃ x : Fin k, f₂ x = w ∧ f₁ x = a) ∧
    (∀ w₁ w₂, g₂.vMap w₁ = g₂.vMap w₂ ↔
      w₁ = w₂ ∨ ∃ x₁ x₂ : Fin k, f₂ x₁ = w₁ ∧ f₂ x₂ = w₂ ∧ f₁ x₁ = f₁ x₂) ∧
    (∀ z : Fin P.V, (∃ a, g₁.vMap a = z) ∨ (∃ w, w ∉ Set.range f₂ ∧ g₂.vMap w = z)) := by
  classical
  let W := Fin G₁.V ⊕ { w : Fin G₂.V // w ∉ Set.range f₂ }
  let eW := Fintype.equivFin W
  let v₁ : Fin G₁.V → Fin (Fintype.card W) := fun a => eW (Sum.inl a)
  let v₂ : Fin G₂.V → Fin (Fintype.card W) := fun w =>
    eW (if h : w ∈ Set.range f₂ then Sum.inl (f₁ (Classical.choose h)) else Sum.inr ⟨w, h⟩)
  have hpoV : IsPushout f₁ f₂ v₁ v₂ := pushoutRightInjData f₁ f₂ hf₂
  have hsqW := FinHypergraph.isPushoutSquare_of_vertex_pushout G₁ G₂ f₁ f₂ v₁ v₂ hpoV
  obtain ⟨φ₁, hφ₁l, hφ₁r⟩ := isoPushoutDiscrete hsq
  obtain ⟨φ₂, hφ₂l, hφ₂r⟩ := isoPushoutDiscrete hsqW
  let ψ : HypergraphIso ((G₁.disjUnion G₂).mapVertices (Fin.addCases v₁ v₂)) P :=
    φ₂.symm.trans φ₁
  have hv₁ : ∀ a, g₁.vMap a = ψ.vEquiv (v₁ a) := fun a => by
    have h1 := congrArg (fun h => h.vMap a) hφ₁l
    have h2 := congrArg (fun h => h.vMap a) hφ₂l
    dsimp only [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
      Function.comp_apply, HypergraphIso.toHom] at h1 h2
    rw [Fin.addCases_left] at h2
    dsimp only [ψ, HypergraphIso.trans, HypergraphIso.symm, Equiv.trans_apply]
    rw [← h2, Equiv.symm_apply_apply, h1]
  have hv₂ : ∀ w, g₂.vMap w = ψ.vEquiv (v₂ w) := fun w => by
    have h1 := congrArg (fun h => h.vMap w) hφ₁r
    have h2 := congrArg (fun h => h.vMap w) hφ₂r
    dsimp only [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
      Function.comp_apply, HypergraphIso.toHom] at h1 h2
    rw [Fin.addCases_right] at h2
    dsimp only [ψ, HypergraphIso.trans, HypergraphIso.symm, Equiv.trans_apply]
    rw [← h2, Equiv.symm_apply_apply, h1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [hv₁, hv₁] at hab
    have h' := eW.injective (ψ.vEquiv.injective hab)
    exact Sum.inl.inj h'
  · intro a w
    constructor
    · intro h
      rw [hv₁, hv₂] at h
      have h' := eW.injective (ψ.vEquiv.injective h)
      by_cases hw : w ∈ Set.range f₂
      · simp only [hw, ↓reduceDIte] at h'
        exact ⟨Classical.choose hw, Classical.choose_spec hw, (Sum.inl.inj h').symm⟩
      · simp only [hw, ↓reduceDIte] at h'
        cases h'
    · rintro ⟨x, rfl, rfl⟩
      have := congrArg (fun h => h.vMap x) hsq.comm
      exact this
  · intro w₁ w₂
    constructor
    · intro h
      rw [hv₂, hv₂] at h
      have h' := eW.injective (ψ.vEquiv.injective h)
      by_cases hw₁ : w₁ ∈ Set.range f₂ <;> by_cases hw₂ : w₂ ∈ Set.range f₂
      · simp only [hw₁, hw₂, ↓reduceDIte] at h'
        exact Or.inr ⟨Classical.choose hw₁, Classical.choose hw₂,
          Classical.choose_spec hw₁, Classical.choose_spec hw₂, Sum.inl.inj h'⟩
      · simp only [hw₁, hw₂, ↓reduceDIte] at h'; cases h'
      · simp only [hw₁, hw₂, ↓reduceDIte] at h'; cases h'
      · simp only [hw₁, hw₂, ↓reduceDIte] at h'
        exact Or.inl (congrArg Subtype.val (Sum.inr.inj h'))
    · rintro (rfl | ⟨x₁, x₂, rfl, rfl, hf⟩)
      · rfl
      · have h1 := congrArg (fun h => h.vMap x₁) hsq.comm
        have h2 := congrArg (fun h => h.vMap x₂) hsq.comm
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at h1 h2
        rw [← h1, ← h2, hf]
  · intro z
    obtain ⟨y, hy⟩ := eW.surjective (ψ.vEquiv.symm z)
    cases y with
    | inl a =>
      refine Or.inl ⟨a, ?_⟩
      rw [hv₁]
      change ψ.vEquiv (eW (Sum.inl a)) = z
      rw [hy, Equiv.apply_symm_apply]
    | inr p =>
      refine Or.inr ⟨p.1, p.2, ?_⟩
      rw [hv₂]
      dsimp only [v₂]
      simp only [p.2, ↓reduceDIte]
      rw [hy, Equiv.apply_symm_apply]

/-! ### Section 2: Part I — DPOI Rewriting with Frobenius -/

/-- A DPO rewrite rule `(lhs, rhs)` of open hypergraphs with common boundary arity `(m, n)`. -/
structure DPORule (S : PROPSignature.{0}) where
  /-- Number of input boundary ports. -/
  m : ℕ
  /-- Number of output boundary ports. -/
  n : ℕ
  /-- Left-hand side open hypergraph. -/
  lhs : RawOpenHypergraph S m n
  /-- Right-hand side open hypergraph. -/
  rhs : RawOpenHypergraph S m n

/-- An interface-preserving double pushout (DPOI) rewrite step applying rule `r` to rewrite
open hypergraph `G` into `H` through context hypergraph `C`. -/
structure DPOIStep (r : DPORule S) {p q : ℕ} (G H : RawOpenHypergraph S p q) where
  /-- Context (pushout complement) hypergraph. -/
  C : FinHypergraph S
  /-- Inner interface embedding `m + n → C.V`. -/
  iC : Fin (r.m + r.n) → Fin C.V
  /-- Outer input interface `p → C.V`. -/
  jC_left : Fin p → Fin C.V
  /-- Outer output interface `q → C.V`. -/
  jC_right : Fin q → Fin C.V
  /-- Match morphism `L → G`. -/
  mL : HypergraphHom r.lhs.G G.G
  /-- Left context morphism `C → G`. -/
  cL : HypergraphHom C G.G
  /-- Co-match morphism `R → H`. -/
  mR : HypergraphHom r.rhs.G H.G
  /-- Right context morphism `C → H`. -/
  cR : HypergraphHom C H.G
  /-- Left pushout square `I → L, C ⇒ G`. -/
  leftPushout : FinHypergraph.IsPushoutSquare
    (FinHypergraph.discreteHom (Fin.addCases r.lhs.left r.lhs.right))
    (FinHypergraph.discreteHom iC) mL cL
  /-- Right pushout square `I → R, C ⇒ H`. -/
  rightPushout : FinHypergraph.IsPushoutSquare
    (FinHypergraph.discreteHom (Fin.addCases r.rhs.left r.rhs.right))
    (FinHypergraph.discreteHom iC) mR cR
  /-- Left outer input boundary compatibility. -/
  left_outer_L : ∀ x : Fin p, cL.vMap (jC_left x) = G.left x
  /-- Left outer output boundary compatibility. -/
  right_outer_L : ∀ y : Fin q, cL.vMap (jC_right y) = G.right y
  /-- Right outer input boundary compatibility. -/
  left_outer_R : ∀ x : Fin p, cR.vMap (jC_left x) = H.left x
  /-- Right outer output boundary compatibility. -/
  right_outer_R : ∀ y : Fin q, cR.vMap (jC_right y) = H.right y

/-- The raw state hypergraph obtained by bending all inputs of `X : RawOpenHypergraph S m n`
to the right boundary. -/
def stateRaw {m n : ℕ} (X : RawOpenHypergraph S m n) : RawOpenHypergraph S 0 (m + n) where
  G := X.G
  left := Fin.elim0
  right := Fin.addCases X.left X.right

/-- Context morphism `C : m + n → p + q` in `OpenHypergraphPROP S` with inner interface `iC`
and outer boundary `(jL, jR)`. -/
def frobCtx {m n p q : ℕ} (C : FinHypergraph S) (iC : Fin (m + n) → Fin C.V)
    (jL : Fin p → Fin C.V) (jR : Fin q → Fin C.V) :
    (OpenHypergraphPROP S).Hom (m + n) (p + q) :=
  OpenHypergraph.mk { G := C, left := iC, right := Fin.addCases jL jR }

/-- Frobenius context plugging in `OpenHypergraphPROP S`: plugs `X : OpenHypergraph S m n` into
context `C` with inner interface `iC : Fin (m + n) → Fin C.V` and outer boundary `(jL, jR)`. -/
noncomputable def frobPlug {m n p q : ℕ} (C : FinHypergraph S) (iC : Fin (m + n) → Fin C.V)
    (jL : Fin p → Fin C.V) (jR : Fin q → Fin C.V) (X : (OpenHypergraphPROP S).Hom m n) :
    (OpenHypergraphPROP S).Hom p q :=
  let cupM : (OpenHypergraphPROP S).Hom 0 (m + m) :=
    (OpenHypergraphPROP.ofCospanFunctor S).map (cospanCup m)
  let capP : (OpenHypergraphPROP S).Hom (p + p) 0 :=
    (OpenHypergraphPROP.ofCospanFunctor S).map (cospanCap p)
  let stateX : (OpenHypergraphPROP S).Hom 0 (m + n) :=
    (OpenHypergraphPROP S).comp cupM
      ((OpenHypergraphPROP S).tensor ((OpenHypergraphPROP S).id m) X)
  let pluggedState : (OpenHypergraphPROP S).Hom 0 (p + q) :=
    (OpenHypergraphPROP S).comp stateX (frobCtx C iC jL jR)
  (OpenHypergraphPROP S).comp
    (homCast (Nat.add_zero p) rfl
      ((OpenHypergraphPROP S).tensor ((OpenHypergraphPROP S).id p) pluggedState))
    (homCast (Nat.add_assoc p p q) (Nat.zero_add q)
      ((OpenHypergraphPROP S).tensor capP ((OpenHypergraphPROP S).id q)))

/-- Bending the inputs of `X` via `cospanCup m` yields `stateRaw X` in `OpenHypergraphPROP S`. -/
theorem state_eq_mk_stateRaw {m n : ℕ} (X : RawOpenHypergraph S m n) :
    (OpenHypergraphPROP S).comp
      ((OpenHypergraphPROP.ofCospanFunctor S).map (cospanCup m))
      ((OpenHypergraphPROP S).tensor ((OpenHypergraphPROP S).id m) (OpenHypergraph.mk X)) =
    OpenHypergraph.mk (stateRaw X) := by
  dsimp only [cospanCup]
  rw [OpenHypergraphPROP.ofCospanFunctor_ofCospan]
  change (OpenHypergraphPROP S).comp
      (OpenHypergraph.mk (RawOpenHypergraph.ofCospan Fin.elim0 (Fin.addCases id id)))
      ((OpenHypergraphPROP S).tensor
        (OpenHypergraph.mk (RawOpenHypergraph.id m)) (OpenHypergraph.mk X)) = _
  rw [OpenHypergraphPROP.tensor_mk, OpenHypergraphPROP.comp_mk]
  have hpoV : IsPushout (Fin.addCases (id : Fin m → Fin m) id)
      (finFunTensor (id : Fin m → Fin m) X.left)
      X.left (Fin.addCases X.left id) := by
    refine ⟨fun x => ?_, fun {s} u v huv => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · rw [Fin.addCases_left, finFunTensor_apply_castAdd, Fin.addCases_left]
      · rw [Fin.addCases_right, finFunTensor_apply_natAdd, Fin.addCases_right]; rfl
    · refine ⟨fun w => v (Fin.natAdd m w), ⟨?_, ?_⟩, ?_⟩
      · intro a
        have h := huv (Fin.natAdd m a)
        rw [Fin.addCases_right, finFunTensor_apply_natAdd] at h
        exact h.symm
      · intro y
        refine Fin.addCases (fun a => ?_) (fun w => ?_) y
        · rw [Fin.addCases_left]
          have h1 := huv (Fin.castAdd m a)
          have h2 := huv (Fin.natAdd m a)
          rw [Fin.addCases_left, finFunTensor_apply_castAdd] at h1
          rw [Fin.addCases_right, finFunTensor_apply_natAdd] at h2
          exact h2.symm.trans h1
        · rw [Fin.addCases_right]; rfl
      · intro h ⟨_, hr⟩
        funext w
        simpa using hr (Fin.natAdd m w)
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout
    (FinHypergraph.discrete S m) ((RawOpenHypergraph.id m).tensor X).G
    (Fin.addCases id id) (finFunTensor id X.left) X.left (Fin.addCases X.left id) hpoV
  have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    (RawOpenHypergraph.ofCospan Fin.elim0 (Fin.addCases id id))
    ((RawOpenHypergraph.id m).tensor X) _ _ _ hsq
  refine OpenHypergraph.sound (hEq.symm.trans ?_)
  let iso : HypergraphIso
      (((FinHypergraph.discrete S m).disjUnion ((RawOpenHypergraph.id m).tensor X).G).mapVertices
        (Fin.addCases X.left (Fin.addCases X.left id)))
      X.G :=
    { vEquiv := Equiv.refl (Fin X.G.V)
      eEquiv := (finCongr (Nat.zero_add (0 + X.G.E))).trans (finCongr (Nat.zero_add X.G.E))
      lbl_eq := fun e => by
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionLbl, FinHypergraph.discrete, RawOpenHypergraph.tensor,
          RawOpenHypergraph.id, RawOpenHypergraph.ofCospan, Equiv.trans_apply, finCongr_apply]
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
        rfl
      src_eq := fun e i => by
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionSrc, FinHypergraph.discrete, RawOpenHypergraph.tensor,
          RawOpenHypergraph.id, RawOpenHypergraph.ofCospan, Equiv.refl_apply,
          Equiv.trans_apply, finCongr_apply]
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.addCases_right, id_eq]
        have he : Fin.cast (Nat.zero_add X.G.E) (Fin.cast (Nat.zero_add (0 + X.G.E)) e) =
            ⟨e.val, by have := e.isLt; dsimp only [FinHypergraph.mapVertices,
              FinHypergraph.disjUnion, FinHypergraph.discrete, RawOpenHypergraph.tensor,
              RawOpenHypergraph.id, RawOpenHypergraph.ofCospan] at this; omega⟩ :=
          Fin.ext (by simp)
        have hsrc : ∀ {e₁ e₂ : Fin X.G.E} (h : e₁ = e₂)
            (a : Fin (X.G.lbl e₁).dom) (b : Fin (X.G.lbl e₂).dom),
            a.val = b.val → X.G.src e₁ a = X.G.src e₂ b := by
          rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
        exact hsrc he _ _ rfl
      tgt_eq := fun e j => by
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionTgt, FinHypergraph.discrete, RawOpenHypergraph.tensor,
          RawOpenHypergraph.id, RawOpenHypergraph.ofCospan, Equiv.refl_apply,
          Equiv.trans_apply, finCongr_apply]
        simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.addCases_right, id_eq]
        have he : Fin.cast (Nat.zero_add X.G.E) (Fin.cast (Nat.zero_add (0 + X.G.E)) e) =
            ⟨e.val, by have := e.isLt; dsimp only [FinHypergraph.mapVertices,
              FinHypergraph.disjUnion, FinHypergraph.discrete, RawOpenHypergraph.tensor,
              RawOpenHypergraph.id, RawOpenHypergraph.ofCospan] at this; omega⟩ :=
          Fin.ext (by simp)
        have htgt : ∀ {e₁ e₂ : Fin X.G.E} (h : e₁ = e₂)
            (a : Fin (X.G.lbl e₁).cod) (b : Fin (X.G.lbl e₂).cod),
            a.val = b.val → X.G.tgt e₁ a = X.G.tgt e₂ b := by
          rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
        exact htgt he _ _ rfl }
  refine ⟨iso, fun x => x.elim0, fun y => ?_⟩
  dsimp only [iso, stateRaw, HypergraphHom.comp, FinHypergraph.disjInr,
    FinHypergraph.mapVerticesHom, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
    RawOpenHypergraph.ofCospan, Function.comp_apply, Equiv.refl_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) y
  · rw [finFunTensor_apply_castAdd, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]; rfl
  · rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]; rfl

/-- Unbending the inputs of `stateRaw G` via `cospanCap p` recovers `G` in
`OpenHypergraphPROP S`. -/
theorem unstate_stateRaw {p q : ℕ} (G : RawOpenHypergraph S p q) :
    (OpenHypergraphPROP S).comp
      (homCast (Nat.add_zero p) rfl
        ((OpenHypergraphPROP S).tensor
          ((OpenHypergraphPROP S).id p) (OpenHypergraph.mk (stateRaw G))))
      (homCast (Nat.add_assoc p p q) (Nat.zero_add q)
        ((OpenHypergraphPROP S).tensor
          ((OpenHypergraphPROP.ofCospanFunctor S).map (cospanCap p))
          ((OpenHypergraphPROP S).id q))) =
    OpenHypergraph.mk G := by
  dsimp only [cospanCap]
  rw [OpenHypergraphPROP.ofCospanFunctor_ofCospan]
  change (OpenHypergraphPROP S).comp
      (homCast (Hom := OpenHypergraph S) (Nat.add_zero p) rfl
        ((OpenHypergraphPROP S).tensor
          (OpenHypergraph.mk (RawOpenHypergraph.id p)) (OpenHypergraph.mk (stateRaw G))))
      (homCast (Hom := OpenHypergraph S) (Nat.add_assoc p p q) (Nat.zero_add q)
        ((OpenHypergraphPROP S).tensor
          (OpenHypergraph.mk (RawOpenHypergraph.ofCospan (Fin.addCases id id) Fin.elim0))
          (OpenHypergraph.mk (RawOpenHypergraph.id q)))) = _
  rw [OpenHypergraphPROP.tensor_mk, OpenHypergraphPROP.tensor_mk,
    OpenHypergraph.homCast_mk, OpenHypergraph.homCast_mk, OpenHypergraphPROP.comp_mk,
    RawOpenHypergraph.homCast_raw, RawOpenHypergraph.homCast_raw]
  let A : RawOpenHypergraph S p (p + (p + q)) :=
    { G := ((RawOpenHypergraph.id p).tensor (stateRaw G)).G
      left := ((RawOpenHypergraph.id p).tensor (stateRaw G)).left ∘ Fin.cast (Nat.add_zero p).symm
      right := ((RawOpenHypergraph.id p).tensor (stateRaw G)).right ∘ Fin.cast rfl }
  let B : RawOpenHypergraph S (p + (p + q)) q :=
    { G := ((RawOpenHypergraph.ofCospan (Fin.addCases id id) Fin.elim0).tensor
        (RawOpenHypergraph.id q)).G
      left := ((RawOpenHypergraph.ofCospan (Fin.addCases id id) Fin.elim0).tensor
        (RawOpenHypergraph.id q)).left ∘ Fin.cast (Nat.add_assoc p p q).symm
      right := ((RawOpenHypergraph.ofCospan (Fin.addCases id id) Fin.elim0).tensor
        (RawOpenHypergraph.id q)).right ∘ Fin.cast (Nat.zero_add q).symm }
  change OpenHypergraph.mk (A.comp B) = OpenHypergraph.mk G
  have hA_left : ∀ x : Fin p, A.left x = Fin.castAdd G.G.V x := fun x => by
    dsimp only [A, RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
      stateRaw, Function.comp_apply]
    have hcast : Fin.cast (Nat.add_zero p).symm x = Fin.castAdd 0 x := Fin.ext (by simp)
    rw [hcast, finFunTensor_apply_castAdd]; rfl
  have hA_right : A.right =
      Fin.addCases (Fin.castAdd G.G.V) (Fin.natAdd p ∘ Fin.addCases G.left G.right) := by
    funext y
    dsimp only [A, RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
      stateRaw, Function.comp_apply, Fin.cast_eq_self]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · rw [finFunTensor_apply_castAdd, Fin.addCases_left]; rfl
    · rw [finFunTensor_apply_natAdd, Fin.addCases_right]; rfl
  have hB_left : B.left =
      Fin.addCases (Fin.castAdd q) (Fin.addCases (Fin.castAdd q) (Fin.natAdd p)) := by
    funext y
    dsimp only [B, RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
      Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · apply Fin.ext
      simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_castAdd, Fin.addCases_left]
      have h1 : a.val < p + p := by omega
      simp only [h1, ↓reduceDIte]
      have heq : (⟨a.val, h1⟩ : Fin (p + p)) = Fin.castAdd p a := Fin.ext rfl
      rw [heq, Fin.addCases_left]; rfl
    · refine Fin.addCases (fun a => ?_) (fun c => ?_) b
      · apply Fin.ext
        simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_natAdd, Fin.val_castAdd,
          Fin.addCases_right, Fin.addCases_left]
        have h1 : p + a.val < p + p := by omega
        simp only [h1, ↓reduceDIte]
        have heq : (⟨p + a.val, h1⟩ : Fin (p + p)) = Fin.natAdd p a := Fin.ext rfl
        rw [heq, Fin.addCases_right]; rfl
      · apply Fin.ext
        simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_natAdd, Fin.addCases_right]
        have h1 : ¬ (p + (p + c.val) < p + p) := by omega
        simp only [h1, ↓reduceDIte, id_eq]
        omega
  have hB_right : ∀ y : Fin q, B.right y = Fin.natAdd p y := fun y => by
    dsimp only [B, RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
      Function.comp_apply]
    have hcast : Fin.cast (Nat.zero_add q).symm y = Fin.natAdd 0 y := Fin.ext (by simp)
    rw [hcast, finFunTensor_apply_natAdd]; rfl
  let fA : Fin (p + (p + q)) → Fin (p + G.G.V) :=
    Fin.addCases (Fin.castAdd G.G.V) (Fin.natAdd p ∘ Fin.addCases G.left G.right)
  let fB : Fin (p + (p + q)) → Fin (p + q) :=
    Fin.addCases (Fin.castAdd q) (Fin.addCases (Fin.castAdd q) (Fin.natAdd p))
  let v₁ : Fin (p + G.G.V) → Fin G.G.V := Fin.addCases G.left id
  let v₂ : Fin (p + q) → Fin G.G.V := Fin.addCases G.left G.right
  have hpoV' : IsPushout fA fB v₁ v₂ := by
    refine ⟨fun y => ?_, fun {s} u v huv => ?_⟩
    · dsimp only [fA, fB, v₁, v₂]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) y
      · rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      · refine Fin.addCases (fun a => ?_) (fun c => ?_) b
        · rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
            Fin.addCases_left, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left]; rfl
        · rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
            Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]; rfl
    · refine ⟨fun w => u (Fin.natAdd p w), ⟨?_, ?_⟩, ?_⟩
      · intro x
        dsimp only [v₁]
        refine Fin.addCases (fun a => ?_) (fun w => ?_) x
        · rw [Fin.addCases_left]
          have h1 := huv (Fin.castAdd (p + q) a)
          have h2 := huv (Fin.natAdd p (Fin.castAdd q a))
          dsimp only [fA, fB] at h1 h2
          rw [Fin.addCases_left, Fin.addCases_left] at h1
          rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
            Fin.addCases_left, Fin.addCases_left] at h2
          exact h2.trans h1.symm
        · rw [Fin.addCases_right]; rfl
      · intro y
        dsimp only [v₂]
        refine Fin.addCases (fun a => ?_) (fun c => ?_) y
        · rw [Fin.addCases_left]
          have h2 := huv (Fin.natAdd p (Fin.castAdd q a))
          dsimp only [fA, fB] at h2
          rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
            Fin.addCases_left, Fin.addCases_left] at h2
          exact h2
        · rw [Fin.addCases_right]
          have h3 := huv (Fin.natAdd p (Fin.natAdd p c))
          dsimp only [fA, fB] at h3
          rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
            Fin.addCases_right, Fin.addCases_right] at h3
          exact h3
      · intro h ⟨hl, _⟩
        funext w
        have := hl (Fin.natAdd p w)
        dsimp only [v₁] at this
        rw [Fin.addCases_right] at this
        exact this
  let v₁' : Fin A.G.V → Fin G.G.V := v₁
  let v₂' : Fin B.G.V → Fin G.G.V := v₂
  have hpoV : IsPushout A.right B.left v₁' v₂' := by
    change IsPushout A.right B.left v₁ v₂
    rw [hA_right, hB_left]
    exact hpoV'
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout A.G B.G A.right B.left v₁' v₂' hpoV
  have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare A B _ _ _ hsq
  refine OpenHypergraph.sound (hEq.symm.trans ?_)
  have hAE : A.G.E = 0 + G.G.E := rfl
  have hBE : B.G.E = 0 + 0 := rfl
  have hEeq : A.G.E + B.G.E = G.G.E := by rw [hAE, hBE]; omega
  have hAlbl : ∀ e : Fin A.G.E,
      A.G.lbl e = G.G.lbl (Fin.cast (Nat.zero_add G.G.E) (Fin.cast hAE e)) :=
    fun e => by
      dsimp only [A, RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
        stateRaw, FinHypergraph.disjUnion, FinHypergraph.disjUnionLbl, FinHypergraph.discrete]
      simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
      rfl
  let iso : HypergraphIso ((A.G.disjUnion B.G).mapVertices (Fin.addCases v₁' v₂')) G.G :=
    { vEquiv := Equiv.refl (Fin G.G.V)
      eEquiv := finCongr hEeq
      lbl_eq := fun e => by
        have hlt : e.val < A.G.E := by
          have := e.isLt
          dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion] at this
          omega
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionLbl, finCongr_apply]
        simp only [hlt, ↓reduceDIte]
        rw [hAlbl]
        congr 1
      src_eq := fun e i => by
        have hlt : e.val < A.G.E := by
          have := e.isLt
          dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion] at this
          omega
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionSrc, Equiv.refl_apply]
        simp only [hlt, ↓reduceDIte]
        rw [Fin.addCases_left]
        dsimp only [v₁', v₁]
        have hcast : ∀ (iA : Fin (A.G.lbl ⟨e.val, hlt⟩).dom)
            (iG : Fin (G.G.lbl (Fin.cast hEeq e)).dom), iA.val = iG.val →
            A.G.src ⟨e.val, hlt⟩ iA = Fin.natAdd p (G.G.src (Fin.cast hEeq e) iG) := by
          intro iA iG hi
          apply Fin.ext
          dsimp only [A, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
            RawOpenHypergraph.ofCospan, stateRaw, FinHypergraph.disjUnion,
            FinHypergraph.disjUnionSrc, FinHypergraph.discrete]
          simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.val_natAdd]
          have hsrc : ∀ {e₁ e₂ : Fin G.G.E} (h : e₁ = e₂)
              (a : Fin (G.G.lbl e₁).dom) (b : Fin (G.G.lbl e₂).dom),
              a.val = b.val → G.G.src e₁ a = G.G.src e₂ b := by
            rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
          exact congrArg (p + ·) (congrArg Fin.val (hsrc (Fin.ext rfl) _ _ hi))
        rw [hcast _ _ rfl, Fin.addCases_right]
        rfl
      tgt_eq := fun e j => by
        have hlt : e.val < A.G.E := by
          have := e.isLt
          dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion] at this
          omega
        dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
          FinHypergraph.disjUnionTgt, Equiv.refl_apply]
        simp only [hlt, ↓reduceDIte]
        rw [Fin.addCases_left]
        dsimp only [v₁', v₁]
        have hcast : ∀ (jA : Fin (A.G.lbl ⟨e.val, hlt⟩).cod)
            (jG : Fin (G.G.lbl (Fin.cast hEeq e)).cod), jA.val = jG.val →
            A.G.tgt ⟨e.val, hlt⟩ jA = Fin.natAdd p (G.G.tgt (Fin.cast hEeq e) jG) := by
          intro jA jG hj
          apply Fin.ext
          dsimp only [A, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
            RawOpenHypergraph.ofCospan, stateRaw, FinHypergraph.disjUnion,
            FinHypergraph.disjUnionTgt, FinHypergraph.discrete]
          simp only [Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Fin.val_natAdd]
          have htgt : ∀ {e₁ e₂ : Fin G.G.E} (h : e₁ = e₂)
              (a : Fin (G.G.lbl e₁).cod) (b : Fin (G.G.lbl e₂).cod),
              a.val = b.val → G.G.tgt e₁ a = G.G.tgt e₂ b := by
            rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
          exact congrArg (p + ·) (congrArg Fin.val (htgt (Fin.ext rfl) _ _ hj))
        rw [hcast _ _ rfl, Fin.addCases_right]
        rfl }
  refine ⟨iso, fun x => ?_, fun y => ?_⟩
  · dsimp only [iso, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
      Function.comp_apply, Equiv.refl_apply]
    rw [Fin.addCases_left]
    dsimp only [v₁', v₁]
    rw [hA_left, Fin.addCases_left]
  · dsimp only [iso, HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
      Function.comp_apply, Equiv.refl_apply]
    rw [Fin.addCases_right]
    dsimp only [v₂', v₂]
    rw [hB_right, Fin.addCases_right]

/-- Frobenius factoring of a pushout square: any open hypergraph `G` formed by pushing out
`X` and `C` along their shared discrete interface `m + n` (with outer boundary factoring
through `C`) equals `frobPlug C iC jL jR (OpenHypergraph.mk X)` in `OpenHypergraphPROP S`. -/
theorem dpoi_frob_factor {m n p q : ℕ} (X : RawOpenHypergraph S m n)
    (C : FinHypergraph S) (iC : Fin (m + n) → Fin C.V)
    (jL : Fin p → Fin C.V) (jR : Fin q → Fin C.V)
    (G : RawOpenHypergraph S p q)
    (mX : HypergraphHom X.G G.G) (cX : HypergraphHom C G.G)
    (hpo : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (Fin.addCases X.left X.right))
      (FinHypergraph.discreteHom iC) mX cX)
    (hL : ∀ x : Fin p, cX.vMap (jL x) = G.left x)
    (hR : ∀ y : Fin q, cX.vMap (jR y) = G.right y) :
    frobPlug C iC jL jR (OpenHypergraph.mk X) = OpenHypergraph.mk G := by
  dsimp only [frobPlug]
  rw [state_eq_mk_stateRaw X]
  have hcomp : (OpenHypergraphPROP S).comp (OpenHypergraph.mk (stateRaw X))
      (frobCtx C iC jL jR) =
      OpenHypergraph.mk (stateRaw G) := by
    dsimp only [frobCtx]
    rw [OpenHypergraphPROP.comp_mk]
    have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
      (stateRaw X) { G := C, left := iC, right := Fin.addCases jL jR } G.G mX cX hpo
    refine OpenHypergraph.sound (hEq.symm.trans ?_)
    refine ⟨HypergraphIso.refl G.G, fun x => x.elim0, fun y => ?_⟩
    dsimp only [HypergraphIso.refl, stateRaw, Function.comp_apply, Equiv.refl_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · rw [Fin.addCases_left, Fin.addCases_left]; exact hL a
    · rw [Fin.addCases_right, Fin.addCases_right]; exact hR b
  rw [hcomp, unstate_stateRaw G]

theorem frobPlug_congr_map.{u} {P : PROP.{u}} (E : PROPFunctor (OpenHypergraphPROP S) P)
    {m n p q : ℕ} (C : FinHypergraph S) (iC : Fin (m + n) → Fin C.V)
    (jL : Fin p → Fin C.V) (jR : Fin q → Fin C.V)
    {X Y : (OpenHypergraphPROP S).Hom m n} (hXY : E.map X = E.map Y) :
    E.map (frobPlug C iC jL jR X) = E.map (frobPlug C iC jL jR Y) := by
  dsimp only [frobPlug]
  simp only [E.map_comp, E.map_homCast, E.map_tensor, hXY]

/-- **BGKSZ Part I — DPOI Soundness**: if a DPOI rewrite step `step : DPOIStep r G H` applies
rule `r`, and `(P, F, interp)` is any PROP equipped with a special commutative Frobenius algebra
validating `r` (`elim L = elim R`), then `elim G = elim H` in `P`. -/
theorem dpoi_sound.{u} {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    {r : DPORule S} {p q : ℕ} {G H : RawOpenHypergraph S p q}
    (step : DPOIStep r G H)
    (hrule : (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs)) :
    (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H) := by
  have hG := dpoi_frob_factor r.lhs step.C step.iC step.jC_left step.jC_right G
    step.mL step.cL step.leftPushout step.left_outer_L step.right_outer_L
  have hH := dpoi_frob_factor r.rhs step.C step.iC step.jC_left step.jC_right H
    step.mR step.cR step.rightPushout step.left_outer_R step.right_outer_R
  rw [← hG, ← hH]
  exact frobPlug_congr_map (OpenHypergraphPROP.elim F interp)
    step.C step.iC step.jC_left step.jC_right hrule

/-- Universal pushout square for contextual plugging `c₁ ≫ (X ⊗ id k) ≫ c₂`: for any
`X : RawOpenHypergraph S m n`, `c₁ : RawOpenHypergraph S p (m + k)`, and
`c₂ : RawOpenHypergraph S (n + k) q`, the composite `c₁.comp ((X.tensor (.id k)).comp c₂)` is
a pushout of `X.G` and `C = c₁.G +_k c₂.G` along the discrete interface `m + n`. -/
theorem context_pushout_square {m n p q k : ℕ}
    (c₁ : RawOpenHypergraph S p (m + k)) (c₂ : RawOpenHypergraph S (n + k) q)
    (X : RawOpenHypergraph S m n) :
    let C := FinHypergraph.pushoutDiscrete c₁.G c₂.G
      (c₁.right ∘ Fin.natAdd m) (c₂.left ∘ Fin.natAdd n)
    let pC₁ := FinHypergraph.pushoutInlHom c₁.G c₂.G
      (c₁.right ∘ Fin.natAdd m) (c₂.left ∘ Fin.natAdd n)
    let pC₂ := FinHypergraph.pushoutInrHom c₁.G c₂.G
      (c₁.right ∘ Fin.natAdd m) (c₂.left ∘ Fin.natAdd n)
    let iC : Fin (m + n) → Fin C.V :=
      Fin.addCases (pC₁.vMap ∘ c₁.right ∘ Fin.castAdd k) (pC₂.vMap ∘ c₂.left ∘ Fin.castAdd k)
    let M := (X.tensor (RawOpenHypergraph.id k)).comp c₂
    let G := c₁.comp M
    let qX : HypergraphHom X.G M.G :=
      (FinHypergraph.disjInl X.G (FinHypergraph.discrete S k)).comp
        (FinHypergraph.pushoutInlHom (X.tensor (RawOpenHypergraph.id k)).G c₂.G
          (X.tensor (RawOpenHypergraph.id k)).right c₂.left)
    let q₂ : HypergraphHom c₂.G M.G :=
      FinHypergraph.pushoutInrHom (X.tensor (RawOpenHypergraph.id k)).G c₂.G
        (X.tensor (RawOpenHypergraph.id k)).right c₂.left
    let r₁ : HypergraphHom c₁.G G.G :=
      FinHypergraph.pushoutInlHom c₁.G M.G c₁.right M.left
    let rM : HypergraphHom M.G G.G :=
      FinHypergraph.pushoutInrHom c₁.G M.G c₁.right M.left
    let mX : HypergraphHom X.G G.G := qX.comp rM
    ∃ cX : HypergraphHom C G.G,
      pC₁.comp cX = r₁ ∧ pC₂.comp cX = q₂.comp rM ∧
      FinHypergraph.IsPushoutSquare
        (FinHypergraph.discreteHom (Fin.addCases X.left X.right))
        (FinHypergraph.discreteHom iC) mX cX := by
  intro C pC₁ pC₂ iC M G qX q₂ r₁ rM mX
  let qK : HypergraphHom (FinHypergraph.discrete S k) M.G :=
    (FinHypergraph.disjInr X.G (FinHypergraph.discrete S k)).comp
      (FinHypergraph.pushoutInlHom (X.tensor (RawOpenHypergraph.id k)).G c₂.G
        (X.tensor (RawOpenHypergraph.id k)).right c₂.left)
  have hpoM := FinHypergraph.isPushoutSquare_pushoutDiscrete
    (X.tensor (RawOpenHypergraph.id k)).G c₂.G (X.tensor (RawOpenHypergraph.id k)).right c₂.left
  have hpoG := FinHypergraph.isPushoutSquare_pushoutDiscrete c₁.G M.G c₁.right M.left
  have hpoC := FinHypergraph.isPushoutSquare_pushoutDiscrete c₁.G c₂.G
    (c₁.right ∘ Fin.natAdd m) (c₂.left ∘ Fin.natAdd n)
  -- Commutativity of the k bypass wires inside G.
  have hKcomm : (FinHypergraph.discreteHom (c₁.right ∘ Fin.natAdd m)).comp r₁ =
      (FinHypergraph.discreteHom (c₂.left ∘ Fin.natAdd n)).comp (q₂.comp rM) := by
    apply HypergraphHom.ext
    · funext a
      have h1 := congrArg (fun h => h.vMap (Fin.natAdd m a)) hpoG.comm
      have h2 := congrArg (fun h => h.vMap (Fin.natAdd n a)) hpoM.comm
      dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
        RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
        RawOpenHypergraph.ofCospan, M, r₁, rM, q₂] at h1 h2 ⊢
      rw [finFunTensor_apply_natAdd] at h1 h2
      rw [h1, ← h2]
    · funext e; exact e.elim0
  obtain ⟨cX, ⟨hcX₁, hcX₂⟩, _⟩ := hpoC.universal G.G r₁ (q₂.comp rM) hKcomm
  refine ⟨cX, hcX₁, hcX₂, ?_⟩
  have hcomm : (FinHypergraph.discreteHom (Fin.addCases X.left X.right)).comp mX =
      (FinHypergraph.discreteHom iC).comp cX := by
    apply HypergraphHom.ext
    · funext z
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z
      · have h1 := congrArg (fun h => h.vMap (Fin.castAdd k a)) hpoG.comm
        have h2 := congrArg (fun h => h.vMap (c₁.right (Fin.castAdd k a))) hcX₁
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
          RawOpenHypergraph.ofCospan, FinHypergraph.disjInl, M, G, mX, qX, r₁, rM, iC] at h1 h2 ⊢
        rw [finFunTensor_apply_castAdd] at h1
        rw [Fin.addCases_left, Fin.addCases_left]
        dsimp only [Function.comp_apply]
        rw [h2, h1]
      · have h1 := congrArg (fun h => h.vMap (Fin.castAdd k b)) hpoM.comm
        have h2 := congrArg (fun h => h.vMap (c₂.left (Fin.castAdd k b))) hcX₂
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
          RawOpenHypergraph.ofCospan, FinHypergraph.disjInl, M, G, mX, qX, q₂, rM, iC] at h1 h2 ⊢
        rw [finFunTensor_apply_castAdd] at h1
        rw [Fin.addCases_right, Fin.addCases_right]
        dsimp only [Function.comp_apply]
        rw [h2, ← h1]
    · funext e; exact e.elim0
  refine ⟨hcomm, fun H fX fC hf => ?_⟩
  let f₁ : HypergraphHom c₁.G H := pC₁.comp fC
  let f₂ : HypergraphHom c₂.G H := pC₂.comp fC
  let fK : HypergraphHom (FinHypergraph.discrete S k) H :=
    FinHypergraph.discreteHom (f₁.vMap ∘ c₁.right ∘ Fin.natAdd m)
  have hfK₂ : fK = FinHypergraph.discreteHom (f₂.vMap ∘ c₂.left ∘ Fin.natAdd n) := by
    apply HypergraphHom.ext
    · funext a
      have h := congrArg (fun h => h.vMap a) hpoC.comm
      dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
        fK, f₁, f₂] at h ⊢
      exact congrArg fC.vMap h
    · funext e; exact e.elim0
  let fXK : HypergraphHom (X.tensor (RawOpenHypergraph.id k)).G H :=
    FinHypergraph.disjElim fX fK
  have hMcomm : (FinHypergraph.discreteHom (X.tensor (RawOpenHypergraph.id k)).right).comp fXK =
      (FinHypergraph.discreteHom c₂.left).comp f₂ := by
    apply HypergraphHom.ext
    · funext z
      refine Fin.addCases (fun b => ?_) (fun a => ?_) z
      · have h := congrArg (fun h => h.vMap (Fin.natAdd m b)) hf
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
          FinHypergraph.disjElim, fXK, f₂, iC] at h ⊢
        rw [Fin.addCases_right, Fin.addCases_right] at h
        rw [finFunTensor_apply_castAdd, Fin.addCases_left]
        exact h
      · have h := congrArg (fun h => h.vMap a) hfK₂
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
          FinHypergraph.disjElim, fXK, fK, f₁, f₂] at h ⊢
        rw [finFunTensor_apply_natAdd, Fin.addCases_right]
        exact h
    · funext e; exact e.elim0
  obtain ⟨fM, ⟨hfM₁, hfM₂⟩, hfMuniq⟩ := hpoM.universal H fXK f₂ hMcomm
  have hGcomm : (FinHypergraph.discreteHom c₁.right).comp f₁ =
      (FinHypergraph.discreteHom M.left).comp fM := by
    apply HypergraphHom.ext
    · funext z
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z
      · have h := congrArg (fun h => h.vMap (Fin.castAdd n a)) hf
        have h1 := congrArg (fun h => h.vMap (Fin.castAdd k (X.left a))) hfM₁
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
          RawOpenHypergraph.ofCospan, FinHypergraph.disjElim, M, fXK, f₁, iC] at h h1 ⊢
        rw [Fin.addCases_left, Fin.addCases_left] at h
        dsimp only [Function.comp_apply] at h
        rw [finFunTensor_apply_castAdd]
        rw [Fin.addCases_left] at h1
        rw [h1, ← h]
      · have h1 := congrArg (fun h => h.vMap (Fin.natAdd X.G.V b)) hfM₁
        dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply,
          RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
          RawOpenHypergraph.ofCospan, FinHypergraph.disjElim, M, fXK, fK, f₁] at h1 ⊢
        rw [finFunTensor_apply_natAdd]
        rw [Fin.addCases_right] at h1
        exact h1.symm
    · funext e; exact e.elim0
  obtain ⟨h, ⟨hh₁, hh₂⟩, hhuniq⟩ := hpoG.universal H f₁ fM hGcomm
  refine ⟨h, ⟨?_, ?_⟩, ?_⟩
  · dsimp only [mX, qX]
    rw [HypergraphHom.assoc, hh₂, HypergraphHom.assoc, hfM₁]
    apply HypergraphHom.ext <;> funext z
    · dsimp only [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.disjElim,
        fXK, Function.comp_apply]
      rw [Fin.addCases_left]
    · dsimp only [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.disjElim,
        fXK, Function.comp_apply]
      rw [Fin.addCases_left]
  · have hCeq := hpoC.universal H f₁ f₂ (by
      rw [← HypergraphHom.assoc, ← HypergraphHom.assoc, hpoC.comm])
    have hc1 : pC₁.comp (cX.comp h) = f₁ := by
      rw [← HypergraphHom.assoc, hcX₁, hh₁]
    have hc2 : pC₂.comp (cX.comp h) = f₂ := by
      rw [← HypergraphHom.assoc, hcX₂, HypergraphHom.assoc, hh₂, hfM₂]
    exact (hCeq.choose_spec.2 (cX.comp h) ⟨hc1, hc2⟩).trans
      (hCeq.choose_spec.2 fC ⟨rfl, rfl⟩).symm
  · intro h' ⟨hh'X, hh'C⟩
    have hh'₁ : r₁.comp h' = f₁ := by
      rw [← hcX₁, HypergraphHom.assoc, hh'C]
    have hh'M : rM.comp h' = fM := by
      apply hfMuniq
      refine ⟨?_, ?_⟩
      · apply HypergraphHom.ext
        · funext z
          refine Fin.addCases (fun a => ?_) (fun b => ?_) z
          · have hx := congrArg (fun g => g.vMap a) hh'X
            dsimp only [HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
              mX, qX, fXK, Function.comp_apply] at hx ⊢
            rw [Fin.addCases_left]; exact hx
          · have h1 := congrArg (fun g => g.vMap (Fin.natAdd m b)) hpoG.comm
            have h2 := congrArg (fun g => g.vMap (c₁.right (Fin.natAdd m b))) hh'₁
            dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, FinHypergraph.disjElim,
              RawOpenHypergraph.comp, RawOpenHypergraph.tensor, RawOpenHypergraph.id,
              RawOpenHypergraph.ofCospan, M, r₁, rM, fXK, fK, f₁, Function.comp_apply] at h1 h2 ⊢
            rw [finFunTensor_apply_natAdd] at h1
            rw [Fin.addCases_right]
            dsimp only [Function.comp_apply]
            rw [← h2, h1]; rfl
        · funext e
          have hlt : e.val < X.G.E := by
            have := e.isLt
            dsimp only [RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
              FinHypergraph.disjUnion, FinHypergraph.discrete] at this
            omega
          have hx := congrArg (fun g => g.eMap ⟨e.val, hlt⟩) hh'X
          dsimp only [HypergraphHom.comp, FinHypergraph.disjElim, FinHypergraph.disjInl,
            mX, qX, fXK, Function.comp_apply] at hx ⊢
          have he : e = Fin.castAdd (FinHypergraph.discrete S k).E ⟨e.val, hlt⟩ :=
            Fin.ext rfl
          rw [he, Fin.addCases_left]
          exact hx
      · rw [← HypergraphHom.assoc, ← hcX₂, HypergraphHom.assoc, hh'C]
    exact (hhuniq h' ⟨hh'₁, hh'M⟩).trans (hhuniq h ⟨hh₁, hh₂⟩).symm

/-- **BGKSZ Part I — DPOI Contextual Completeness**: any contextual rewrite
`c₁ ≫ (L ⊗ id k) ≫ c₂ ⇒ c₁ ≫ (R ⊗ id k) ≫ c₂` is realized by an explicit `DPOIStep`. -/
noncomputable def dpoi_of_context (r : DPORule S) {p q : ℕ} (k : ℕ)
    (c₁ : RawOpenHypergraph S p (r.m + k)) (c₂ : RawOpenHypergraph S (r.n + k) q) :
    DPOIStep r
      (c₁.comp ((r.lhs.tensor (RawOpenHypergraph.id k)).comp c₂))
      (c₁.comp ((r.rhs.tensor (RawOpenHypergraph.id k)).comp c₂)) := by
  let C := FinHypergraph.pushoutDiscrete c₁.G c₂.G
    (c₁.right ∘ Fin.natAdd r.m) (c₂.left ∘ Fin.natAdd r.n)
  let pC₁ := FinHypergraph.pushoutInlHom c₁.G c₂.G
    (c₁.right ∘ Fin.natAdd r.m) (c₂.left ∘ Fin.natAdd r.n)
  let pC₂ := FinHypergraph.pushoutInrHom c₁.G c₂.G
    (c₁.right ∘ Fin.natAdd r.m) (c₂.left ∘ Fin.natAdd r.n)
  let iC : Fin (r.m + r.n) → Fin C.V :=
    Fin.addCases (pC₁.vMap ∘ c₁.right ∘ Fin.castAdd k) (pC₂.vMap ∘ c₂.left ∘ Fin.castAdd k)
  have hL := context_pushout_square c₁ c₂ r.lhs
  have hR := context_pushout_square c₁ c₂ r.rhs
  let cL := Classical.choose hL
  have hcL := Classical.choose_spec hL
  let cR := Classical.choose hR
  have hcR := Classical.choose_spec hR
  exact
    { C := C
      iC := iC
      jC_left := pC₁.vMap ∘ c₁.left
      jC_right := pC₂.vMap ∘ c₂.right
      mL := ((FinHypergraph.disjInl r.lhs.G (FinHypergraph.discrete S k)).comp
        (FinHypergraph.pushoutInlHom (r.lhs.tensor (RawOpenHypergraph.id k)).G c₂.G
          (r.lhs.tensor (RawOpenHypergraph.id k)).right c₂.left)).comp
        (FinHypergraph.pushoutInrHom c₁.G ((r.lhs.tensor (RawOpenHypergraph.id k)).comp c₂).G
          c₁.right ((r.lhs.tensor (RawOpenHypergraph.id k)).comp c₂).left)
      cL := cL
      mR := ((FinHypergraph.disjInl r.rhs.G (FinHypergraph.discrete S k)).comp
        (FinHypergraph.pushoutInlHom (r.rhs.tensor (RawOpenHypergraph.id k)).G c₂.G
          (r.rhs.tensor (RawOpenHypergraph.id k)).right c₂.left)).comp
        (FinHypergraph.pushoutInrHom c₁.G ((r.rhs.tensor (RawOpenHypergraph.id k)).comp c₂).G
          c₁.right ((r.rhs.tensor (RawOpenHypergraph.id k)).comp c₂).left)
      cR := cR
      leftPushout := hcL.2.2
      rightPushout := hcR.2.2
      left_outer_L := fun x => congrArg (fun h => h.vMap (c₁.left x)) hcL.1
      right_outer_L := fun y => congrArg (fun h => h.vMap (c₂.right y)) hcL.2.1
      left_outer_R := fun x => congrArg (fun h => h.vMap (c₁.left x)) hcR.1
      right_outer_R := fun y => congrArg (fun h => h.vMap (c₂.right y)) hcR.2.1 }

/-- Single-step DPOI rewriting relation over a set of rules `rules`. -/
def DPOIStepOnSet (rules : Set (DPORule S)) {p q : ℕ}
    (G H : RawOpenHypergraph S p q) : Prop :=
  ∃ r ∈ rules, Nonempty (DPOIStep r G H)

/-- Multi-step DPOI rewriting (`DPOIStar`) as the reflexive-transitive closure of
single-step DPOI rewriting over `rules`. -/
def DPOIStar (rules : Set (DPORule S)) {p q : ℕ} :
    RawOpenHypergraph S p q → RawOpenHypergraph S p q → Prop :=
  Relation.ReflTransGen (DPOIStepOnSet rules)

/-- **Multi-step DPOI Soundness**: if `(P, F, interp)` validates every rule in `rules`, then
multi-step DPOI rewriting `DPOIStar rules G H` preserves semantics `elim G = elim H`. -/
theorem dpoiStar_sound.{u} {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ} {G H : RawOpenHypergraph S p q}
    (hstar : DPOIStar rules G H) :
    (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H) := by
  induction hstar with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, ⟨step⟩⟩
    exact ih.trans (dpoi_sound F interp step (hrules r hr))

/-! ### Section 3: Part II — Monogamous Acyclic Open Hypergraphs -/

/-- Number of incoming incidences (boundary inputs + hyperedge target ports) at vertex `v`. -/
def inDegree {m n : ℕ} (A : RawOpenHypergraph S m n) (v : Fin A.G.V) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => A.left i = v)).card +
    (Finset.univ.filter (fun p : (e : Fin A.G.E) × Fin (A.G.lbl e).cod =>
      A.G.tgt p.1 p.2 = v)).card

/-- Number of outgoing incidences (boundary outputs + hyperedge source ports) at vertex `v`. -/
def outDegree {m n : ℕ} (A : RawOpenHypergraph S m n) (v : Fin A.G.V) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => A.right j = v)).card +
    (Finset.univ.filter (fun p : (e : Fin A.G.E) × Fin (A.G.lbl e).dom =>
      A.G.src p.1 p.2 = v)).card

/-- An open hypergraph is *monogamous* if every vertex has in-degree 1 and out-degree 1
(equivalently, a unique producer and a unique consumer). -/
def IsMonogamous {m n : ℕ} (A : RawOpenHypergraph S m n) : Prop :=
  ∀ v : Fin A.G.V, inDegree A v = 1 ∧ outDegree A v = 1

/-- Producer (incoming) port type of an open hypergraph: boundary inputs plus hyperedge targets. -/
abbrev InPort {m n : ℕ} (A : RawOpenHypergraph S m n) : Type :=
  Fin m ⊕ ((e : Fin A.G.E) × Fin (A.G.lbl e).cod)

/-- Consumer (outgoing) port type of an open hypergraph: boundary outputs plus hyperedge sources. -/
abbrev OutPort {m n : ℕ} (A : RawOpenHypergraph S m n) : Type :=
  Fin n ⊕ ((e : Fin A.G.E) × Fin (A.G.lbl e).dom)

/-- Vertex incident to an incoming port. -/
def inPortVertex {m n : ℕ} (A : RawOpenHypergraph S m n) : InPort A → Fin A.G.V :=
  Sum.elim A.left (fun p => A.G.tgt p.1 p.2)

/-- Vertex incident to an outgoing port. -/
def outPortVertex {m n : ℕ} (A : RawOpenHypergraph S m n) : OutPort A → Fin A.G.V :=
  Sum.elim A.right (fun p => A.G.src p.1 p.2)

private theorem card_filter_sum_eq_one_iff {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : β → γ) (v : γ) :
    (Finset.univ.filter (fun a => f a = v)).card +
      (Finset.univ.filter (fun b => g b = v)).card = 1 ↔
    ∃! x : α ⊕ β, Sum.elim f g x = v := by
  classical
  have hcard :
      (Finset.univ.filter (fun x : α ⊕ β => Sum.elim f g x = v)).card =
      (Finset.univ.filter (fun a => f a = v)).card +
        (Finset.univ.filter (fun b => g b = v)).card := by
    have hdisj : Disjoint
        ((Finset.univ.filter (fun a => f a = v)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun b => g b = v)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁ with ⟨a, _, rfl⟩
      rcases hx₂ with ⟨b, _, h⟩
      cases h
    have hunion : Finset.univ.filter (fun x : α ⊕ β => Sum.elim f g x = v) =
        ((Finset.univ.filter (fun a => f a = v)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter (fun b => g b = v)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext x
      cases x <;> simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [← hcard, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, fun y hy => ?_⟩
    · have : x ∈ Finset.univ.filter (fun z : α ⊕ β => Sum.elim f g z = v) := by
        rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    · have : y ∈ ({x} : Finset (α ⊕ β)) := by
        rw [← hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩

/-- Monogamy is equivalent to bijectivity of both `inPortVertex` and `outPortVertex`. -/
theorem isMonogamous_iff_bijective {m n : ℕ} (A : RawOpenHypergraph S m n) :
    IsMonogamous A ↔
      Function.Bijective (inPortVertex A) ∧ Function.Bijective (outPortVertex A) := by
  have h1 : (∀ v, inDegree A v = 1) ↔ Function.Bijective (inPortVertex A) := by
    simp only [inDegree, card_filter_sum_eq_one_iff]
    exact Function.bijective_iff_existsUnique (inPortVertex A) |>.symm
  have h2 : (∀ v, outDegree A v = 1) ↔ Function.Bijective (outPortVertex A) := by
    simp only [outDegree, card_filter_sum_eq_one_iff]
    exact Function.bijective_iff_existsUnique (outPortVertex A) |>.symm
  rw [IsMonogamous, forall_and, h1, h2]

theorem IsMonogamous.left_injective {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) : Function.Injective A.left := by
  have hinj := ((isMonogamous_iff_bijective A).mp h).1.1
  intro a b hab
  exact Sum.inl.inj (hinj (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)

theorem IsMonogamous.right_injective {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) : Function.Injective A.right := by
  have hinj := ((isMonogamous_iff_bijective A).mp h).2.1
  intro a b hab
  exact Sum.inl.inj (hinj (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)

theorem IsMonogamous.left_ne_tgt {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) (i : Fin m) (e : Fin A.G.E) (j : Fin (A.G.lbl e).cod) :
    A.left i ≠ A.G.tgt e j := by
  intro heq
  have hinj := ((isMonogamous_iff_bijective A).mp h).1.1
  have := hinj (a₁ := Sum.inl i) (a₂ := Sum.inr ⟨e, j⟩) heq
  cases this

theorem IsMonogamous.right_ne_src {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) (j : Fin n) (e : Fin A.G.E) (i : Fin (A.G.lbl e).dom) :
    A.right j ≠ A.G.src e i := by
  intro heq
  have hinj := ((isMonogamous_iff_bijective A).mp h).2.1
  have := hinj (a₁ := Sum.inl j) (a₂ := Sum.inr ⟨e, i⟩) heq
  cases this

/-- One-step directed adjacency between hyperedges: `e₁` has an output port feeding an input port
of `e₂`. -/
def EdgeStep (G : FinHypergraph S) (e₁ e₂ : Fin G.E) : Prop :=
  ∃ (i : Fin (G.lbl e₁).cod) (j : Fin (G.lbl e₂).dom), G.tgt e₁ i = G.src e₂ j

/-- Directed reachability (non-empty directed path) between hyperedges. -/
def EdgeReachable (G : FinHypergraph S) : Fin G.E → Fin G.E → Prop :=
  Relation.TransGen (EdgeStep G)

/-- A hypergraph is *acyclic* if no hyperedge can reach itself via a non-empty directed path. -/
def IsAcyclic (G : FinHypergraph S) : Prop :=
  ∀ e : Fin G.E, ¬ EdgeReachable G e e

/-- A hypergraph morphism `m : L → G` is a *convex match* (BGKSZ Part II) if it is injective on
vertices and edges and every directed path in `G` whose start and end vertices lie in the image of
`m` consists solely of hyperedges in the image of `m`. -/
def IsConvexMatch (L G : FinHypergraph S) (m : HypergraphHom L G) : Prop :=
  Function.Injective m.vMap ∧ Function.Injective m.eMap ∧
    ∀ e₁ e e₂ : Fin G.E,
      Relation.ReflTransGen (EdgeStep G) e₁ e →
      Relation.ReflTransGen (EdgeStep G) e e₂ →
      (∃ i v, G.src e₁ i = m.vMap v) →
      (∃ j w, G.tgt e₂ j = m.vMap w) →
      ∃ eL : Fin L.E, m.eMap eL = e

/-- Hypergraph morphisms preserve `EdgeStep`. -/
theorem map_edgeStep {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : EdgeStep G e₁ e₂) :
    EdgeStep H (f.eMap e₁) (f.eMap e₂) := by
  rcases h with ⟨i, j, hij⟩
  refine ⟨Fin.cast (congrArg SigLabel.cod (f.lbl_eq e₁).symm) i,
    Fin.cast (congrArg SigLabel.dom (f.lbl_eq e₂).symm) j, ?_⟩
  rw [f.tgt_eq e₁ i, f.src_eq e₂ j, hij]

/-- Hypergraph morphisms preserve `EdgeReachable`. -/
theorem map_edgeReachable {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : EdgeReachable G e₁ e₂) :
    EdgeReachable H (f.eMap e₁) (f.eMap e₂) := by
  induction h with
  | single hstep => exact Relation.TransGen.single (map_edgeStep f hstep)
  | tail _ hstep ih => exact Relation.TransGen.tail ih (map_edgeStep f hstep)

/-- Hypergraph morphisms preserve `ReflTransGen (EdgeStep _)`. -/
theorem map_edgeReflTrans {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : Relation.ReflTransGen (EdgeStep G) e₁ e₂) :
    Relation.ReflTransGen (EdgeStep H) (f.eMap e₁) (f.eMap e₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (map_edgeStep f hstep)

/-- Acyclicity pulls back along any hypergraph morphism. -/
theorem isAcyclic_of_hom {G H : FinHypergraph S} (f : HypergraphHom G H)
    (hH : IsAcyclic H) : IsAcyclic G := fun e he =>
  hH (f.eMap e) (map_edgeReachable f he)

/-- Monogamy is invariant under open hypergraph isomorphism. -/
theorem isMonogamous_of_equiv {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (hEq : RawOpenHypergraph.Equiv A B) (hA : IsMonogamous A) : IsMonogamous B := by
  rcases hEq with ⟨φ, hL, hR⟩
  rw [isMonogamous_iff_bijective] at hA ⊢
  let eIn : InPort A ≃ InPort B :=
    Equiv.sumCongr (Equiv.refl (Fin m))
      (Equiv.sigmaCongr φ.eEquiv (fun e => finCongr (congrArg SigLabel.cod (φ.lbl_eq e).symm)))
  let eOut : OutPort A ≃ OutPort B :=
    Equiv.sumCongr (Equiv.refl (Fin n))
      (Equiv.sigmaCongr φ.eEquiv (fun e => finCongr (congrArg SigLabel.dom (φ.lbl_eq e).symm)))
  have hInComm : inPortVertex B ∘ eIn = φ.vEquiv ∘ inPortVertex A := by
    funext x
    cases x with
    | inl i => exact (hL i).symm
    | inr p =>
      dsimp only [inPortVertex, eIn, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.elim_inr]
      exact φ.tgt_eq p.1 p.2
  have hOutComm : outPortVertex B ∘ eOut = φ.vEquiv ∘ outPortVertex A := by
    funext x
    cases x with
    | inl j => exact (hR j).symm
    | inr p =>
      dsimp only [outPortVertex, eOut, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.elim_inr]
      exact φ.src_eq p.1 p.2
  refine ⟨?_, ?_⟩
  · have hb : Function.Bijective (inPortVertex B ∘ eIn) := by
      rw [hInComm]; exact φ.vEquiv.bijective.comp hA.1
    exact (Function.Bijective.of_comp_iff (inPortVertex B) eIn.bijective).mp hb
  · have hb : Function.Bijective (outPortVertex B ∘ eOut) := by
      rw [hOutComm]; exact φ.vEquiv.bijective.comp hA.2
    exact (Function.Bijective.of_comp_iff (outPortVertex B) eOut.bijective).mp hb

/-- Acyclicity is invariant under open hypergraph isomorphism. -/
theorem isAcyclic_of_equiv {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (hEq : RawOpenHypergraph.Equiv A B) (hA : IsAcyclic A.G) : IsAcyclic B.G := by
  rcases hEq with ⟨φ, _, _⟩
  exact isAcyclic_of_hom φ.invHom hA

/-- Every single generator `RawOpenHypergraph.ofGen g` is monogamous. -/
theorem isMonogamous_ofGen {m n : ℕ} (g : S.Gen m n) :
    IsMonogamous (RawOpenHypergraph.ofGen g) := by
  rw [isMonogamous_iff_bijective]
  constructor
  · refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with i | ⟨e₁, j₁⟩ <;> rcases y with k | ⟨e₂, j₂⟩
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl] at hxy
        exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hxy))
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i.isLt; omega
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := k.isLt; omega
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inr] at hxy
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_natAdd] at hv
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv))))
    · refine Fin.addCases (fun i => ⟨Sum.inl i, rfl⟩)
        (fun j => ⟨Sum.inr ⟨0, j⟩, rfl⟩) v
  · refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with j | ⟨e₁, i₁⟩ <;> rcases y with k | ⟨e₂, i₂⟩
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_natAdd] at hv
        exact congrArg Sum.inl (Fin.ext (by omega))
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i₂.isLt; omega
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i₁.isLt; omega
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inr] at hxy
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd] at hv
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
    · refine Fin.addCases (fun i => ⟨Sum.inr ⟨0, i⟩, rfl⟩)
        (fun j => ⟨Sum.inl j, rfl⟩) v

/-- Every single generator `RawOpenHypergraph.ofGen g` is acyclic. -/
theorem isAcyclic_ofGen {m n : ℕ} (g : S.Gen m n) :
    IsAcyclic (RawOpenHypergraph.ofGen g).G := by
  have hstep : ∀ a b, EdgeStep (RawOpenHypergraph.ofGen g).G a b → False := by
    rintro a b ⟨i, j, hij⟩
    dsimp only [RawOpenHypergraph.ofGen] at hij
    have hv := congrArg Fin.val hij
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have := j.isLt; omega
  have haux : ∀ a b, EdgeReachable (RawOpenHypergraph.ofGen g).G a b → False := by
    intro a b hr
    induction hr with
    | single hs => exact hstep _ _ hs
    | tail _ hs _ => exact hstep _ _ hs
  exact fun e hr => haux e e hr

/-- Any permutation cospan `ofCospan id e` is monogamous. -/
theorem isMonogamous_ofPerm {m n : ℕ} (e : Fin m ≃ Fin n) :
    IsMonogamous (RawOpenHypergraph.ofCospan (S := S)
      (id : Fin m → Fin m) (e.symm : Fin n → Fin m)) := by
  rw [isMonogamous_iff_bijective]
  constructor
  · refine ⟨fun x y hxy => ?_, fun v => ⟨Sum.inl v, rfl⟩⟩
    rcases x with i | ⟨e₁, _⟩ <;> rcases y with k | ⟨e₂, _⟩
    · exact congrArg Sum.inl hxy
    · exact e₂.elim0
    · exact e₁.elim0
    · exact e₁.elim0
  · refine ⟨fun x y hxy => ?_, fun v => ⟨Sum.inl (e v), by
      dsimp only [outPortVertex, RawOpenHypergraph.ofCospan, Sum.elim_inl]
      exact e.symm_apply_apply v⟩⟩
    rcases x with j | ⟨e₁, _⟩ <;> rcases y with k | ⟨e₂, _⟩
    · exact congrArg Sum.inl (e.symm.injective hxy)
    · exact e₂.elim0
    · exact e₁.elim0
    · exact e₁.elim0

/-- Any discrete hypergraph is trivially acyclic. -/
theorem isAcyclic_discrete (n : ℕ) : IsAcyclic (FinHypergraph.discrete S n) :=
  fun e => e.elim0

/-- Every identity open hypergraph `RawOpenHypergraph.id n` is monogamous and acyclic. -/
theorem isMonogamous_id (n : ℕ) : IsMonogamous (RawOpenHypergraph.id (S := S) n) :=
  isMonogamous_ofPerm (Equiv.refl (Fin n))

theorem isAcyclic_id (n : ℕ) : IsAcyclic (RawOpenHypergraph.id (S := S) n).G :=
  isAcyclic_discrete n

/-- Every braiding open hypergraph `RawOpenHypergraph.braid m n` is monogamous and acyclic. -/
theorem isMonogamous_braid (m n : ℕ) : IsMonogamous (RawOpenHypergraph.braid (S := S) m n) := by
  have hEq : RawOpenHypergraph.braid (S := S) m n =
      RawOpenHypergraph.ofCospan id (finEquivBraid m n).symm := rfl
  rw [hEq]
  exact isMonogamous_ofPerm (finEquivBraid m n)

theorem isAcyclic_braid (m n : ℕ) : IsAcyclic (RawOpenHypergraph.braid (S := S) m n).G :=
  isAcyclic_discrete (m + n)

/-- Tensor product preserves monogamy. -/
theorem isMonogamous_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {A : RawOpenHypergraph S m₁ n₁} {B : RawOpenHypergraph S m₂ n₂}
    (hA : IsMonogamous A) (hB : IsMonogamous B) :
    IsMonogamous (A.tensor B) := by
  have hne : ∀ (x : Fin A.G.V) (y : Fin B.G.V),
      Fin.castAdd B.G.V x ≠ Fin.natAdd A.G.V y := fun x y h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := x.isLt; omega
  rw [isMonogamous_iff_bijective] at hA hB ⊢
  constructor
  · rw [Function.bijective_iff_existsUnique]
    intro v
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) v
    · obtain ⟨x₁, hx₁, huniq₁⟩ := (Function.bijective_iff_existsUnique _).mp hA.1 v₁
      cases x₁ with
      | inl i =>
        refine ⟨Sum.inl (Fin.castAdd m₂ i), ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_castAdd]; exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.left a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have hi := Sum.inl.inj (huniq₁ (Sum.inl a₁) hv)
              rw [hi]
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.tgt eA jA) = Fin.castAdd B.G.V v₁ :=
                ht.symm.trans hy
              have hv : A.G.tgt eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have := huniq₁ (Sum.inr ⟨eA, jA⟩) hv; cases this
            · have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              exact (hne _ _ (ht.symm.trans hy).symm).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Sum.elim_inr]
          rw [FinHypergraph.disjUnionTgt_castAdd]
          exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.left a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have := huniq₁ (Sum.inl a₁) hv; cases this
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.tgt eA jA) = Fin.castAdd B.G.V v₁ :=
                ht.symm.trans hy
              have hv : A.G.tgt eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have hp := Sum.inr.inj (huniq₁ (Sum.inr ⟨eA, jA⟩) hv)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              exact (hne _ _ (ht.symm.trans hy).symm).elim
    · obtain ⟨x₂, hx₂, huniq₂⟩ := (Function.bijective_iff_existsUnique _).mp hB.1 v₂
      cases x₂ with
      | inl i =>
        refine ⟨Sum.inl (Fin.natAdd m₁ i), ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_natAdd]; exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.left a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have hi := Sum.inl.inj (huniq₂ (Sum.inl a₂) hv)
              rw [hi]
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              exact (hne _ _ (ht.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.tgt eB jB) = Fin.natAdd A.G.V v₂ :=
                ht.symm.trans hy
              have hv : B.G.tgt eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inr ⟨eB, jB⟩) hv; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Sum.elim_inr]
          rw [FinHypergraph.disjUnionTgt_natAdd]
          exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.left a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inl a₂) hv; cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              exact (hne _ _ (ht.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.tgt eB jB) = Fin.natAdd A.G.V v₂ :=
                ht.symm.trans hy
              have hv : B.G.tgt eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have hp := Sum.inr.inj (huniq₂ (Sum.inr ⟨eB, jB⟩) hv)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2
  · rw [Function.bijective_iff_existsUnique]
    intro v
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) v
    · obtain ⟨x₁, hx₁, huniq₁⟩ := (Function.bijective_iff_existsUnique _).mp hA.2 v₁
      cases x₁ with
      | inl i =>
        refine ⟨Sum.inl (Fin.castAdd n₂ i), ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_castAdd]; exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.right a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have hi := Sum.inl.inj (huniq₁ (Sum.inl a₁) hv)
              rw [hi]
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.src eA jA) = Fin.castAdd B.G.V v₁ :=
                hs.symm.trans hy
              have hv : A.G.src eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have := huniq₁ (Sum.inr ⟨eA, jA⟩) hv; cases this
            · have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              exact (hne _ _ (hs.symm.trans hy).symm).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
            Sum.elim_inr]
          rw [FinHypergraph.disjUnionSrc_castAdd]
          exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.right a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have := huniq₁ (Sum.inl a₁) hv; cases this
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.src eA jA) = Fin.castAdd B.G.V v₁ :=
                hs.symm.trans hy
              have hv : A.G.src eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have hp := Sum.inr.inj (huniq₁ (Sum.inr ⟨eA, jA⟩) hv)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              exact (hne _ _ (hs.symm.trans hy).symm).elim
    · obtain ⟨x₂, hx₂, huniq₂⟩ := (Function.bijective_iff_existsUnique _).mp hB.2 v₂
      cases x₂ with
      | inl i =>
        refine ⟨Sum.inl (Fin.natAdd n₁ i), ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_natAdd]; exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.right a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have hi := Sum.inl.inj (huniq₂ (Sum.inl a₂) hv)
              rw [hi]
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              exact (hne _ _ (hs.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.src eB jB) = Fin.natAdd A.G.V v₂ :=
                hs.symm.trans hy
              have hv : B.G.src eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inr ⟨eB, jB⟩) hv; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
            Sum.elim_inr]
          rw [FinHypergraph.disjUnionSrc_natAdd]
          exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.right a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inl a₂) hv; cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              exact (hne _ _ (hs.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.src eB jB) = Fin.natAdd A.G.V v₂ :=
                hs.symm.trans hy
              have hv : B.G.src eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have hp := Sum.inr.inj (huniq₂ (Sum.inr ⟨eB, jB⟩) hv)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2

/-- Tensor product preserves acyclicity. -/
theorem isAcyclic_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {A : RawOpenHypergraph S m₁ n₁} {B : RawOpenHypergraph S m₂ n₂}
    (hA : IsAcyclic A.G) (hB : IsAcyclic B.G) :
    IsAcyclic (A.tensor B).G := by
  have hne : ∀ (x : Fin A.G.V) (y : Fin B.G.V),
      Fin.castAdd B.G.V x ≠ Fin.natAdd A.G.V y := fun x y h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := x.isLt; omega
  have hstep : ∀ e₁ e₂ : Fin (A.G.E + B.G.E), EdgeStep (A.G.disjUnion B.G) e₁ e₂ →
      (∃ a₁ a₂, e₁ = Fin.castAdd B.G.E a₁ ∧ e₂ = Fin.castAdd B.G.E a₂ ∧ EdgeStep A.G a₁ a₂) ∨
      (∃ b₁ b₂, e₁ = Fin.natAdd A.G.E b₁ ∧ e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeStep B.G b₁ b₂) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    dsimp only [FinHypergraph.disjUnion, FinHypergraph.disjUnionTgt,
      FinHypergraph.disjUnionSrc] at hij
    by_cases h1 : e₁.val < A.G.E <;> by_cases h2 : e₂.val < A.G.E
    · simp only [h1, h2, ↓reduceDIte] at hij
      refine Or.inl ⟨⟨e₁.val, h1⟩, ⟨e₂.val, h2⟩, Fin.ext rfl, Fin.ext rfl,
        Fin.cast _ i, Fin.cast _ j, Fin.ext (by simpa using congrArg Fin.val hij)⟩
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact (hne _ _ hij).elim
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact (hne _ _ hij.symm).elim
    · simp only [h1, h2, ↓reduceDIte] at hij
      have he1 : e₁ = Fin.natAdd A.G.E ⟨e₁.val - A.G.E, by have := e₁.isLt; omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have he2 : e₂ = Fin.natAdd A.G.E ⟨e₂.val - A.G.E, by have := e₂.isLt; omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have hv := congrArg Fin.val hij
      simp only [Fin.val_natAdd] at hv
      exact Or.inr ⟨⟨e₁.val - A.G.E, by have := e₁.isLt; omega⟩,
        ⟨e₂.val - A.G.E, by have := e₂.isLt; omega⟩, he1, he2,
        Fin.cast _ i, Fin.cast _ j, Fin.ext (by omega)⟩
  have hreach : ∀ e₁ e₂, EdgeReachable (A.G.disjUnion B.G) e₁ e₂ →
      (∀ a₁, e₁ = Fin.castAdd B.G.E a₁ →
        ∃ a₂, e₂ = Fin.castAdd B.G.E a₂ ∧ EdgeReachable A.G a₁ a₂) ∧
      (∀ b₁, e₁ = Fin.natAdd A.G.E b₁ →
        ∃ b₂, e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeReachable B.G b₁ b₂) := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      rcases hstep _ _ hs with ⟨a₁, a₂, ha₁, ha₂, hAstep⟩ | ⟨b₁, b₂, hb₁, hb₂, hBstep⟩
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · have : a = a₁ := Fin.ext (by simpa [ha₁] using congrArg Fin.val ha.symm)
          subst this
          exact ⟨a₂, ha₂, Relation.TransGen.single hAstep⟩
        · exfalso
          have hv := congrArg Fin.val (hb.symm.trans ha₁)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := a₁.isLt; omega
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · exfalso
          have hv := congrArg Fin.val (ha.symm.trans hb₁)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := a.isLt; omega
        · have : b = b₁ := Fin.ext (by
            have hv := congrArg Fin.val (hb.symm.trans hb₁)
            simp only [Fin.val_natAdd] at hv; omega)
          subst this
          exact ⟨b₂, hb₂, Relation.TransGen.single hBstep⟩
    | tail _ hs ih =>
      rcases hstep _ _ hs with ⟨a₁, a₂, ha₁, ha₂, hAstep⟩ | ⟨b₁, b₂, hb₁, hb₂, hBstep⟩
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨am, ham, hram⟩ := ih.1 a ha
          have : am = a₁ := Fin.ext (by simpa [ha₁] using congrArg Fin.val ham.symm)
          subst this
          exact ⟨a₂, ha₂, Relation.TransGen.tail hram hAstep⟩
        · obtain ⟨bm, hbm, _⟩ := ih.2 b hb
          exfalso
          have hv := congrArg Fin.val (hbm.symm.trans ha₁)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := a₁.isLt; omega
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨am, ham, _⟩ := ih.1 a ha
          exfalso
          have hv := congrArg Fin.val (ham.symm.trans hb₁)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := am.isLt; omega
        · obtain ⟨bm, hbm, hrbm⟩ := ih.2 b hb
          have : bm = b₁ := Fin.ext (by
            have hv := congrArg Fin.val (hbm.symm.trans hb₁)
            simp only [Fin.val_natAdd] at hv; omega)
          subst this
          exact ⟨b₂, hb₂, Relation.TransGen.tail hrbm hBstep⟩
  intro e hr
  revert hr
  refine Fin.addCases (fun a hr => ?_) (fun b hr => ?_) e
  · obtain ⟨a₂, ha₂, hra⟩ := (hreach _ _ hr).1 a rfl
    have heq : a₂ = a := Fin.ext (by simpa using congrArg Fin.val ha₂.symm)
    rw [heq] at hra
    exact hA a hra
  · obtain ⟨b₂, hb₂, hrb⟩ := (hreach _ _ hr).2 b rfl
    have heq : b₂ = b := Fin.ext (by
      have hv := congrArg Fin.val hb₂.symm; simp only [Fin.val_natAdd] at hv; omega)
    rw [heq] at hrb
    exact hB b hrb

/-- Sequential composition (`RawOpenHypergraph.comp`) preserves monogamy. -/
theorem isMonogamous_comp {m n k : ℕ}
    {A : RawOpenHypergraph S m n} {B : RawOpenHypergraph S n k}
    (hA : IsMonogamous A) (hB : IsMonogamous B) :
    IsMonogamous (A.comp B) := by
  let g₁ := FinHypergraph.pushoutInlHom A.G B.G A.right B.left
  let g₂ := FinHypergraph.pushoutInrHom A.G B.G A.right B.left
  have hsq := FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
  obtain ⟨hg₁Inj, hcross, hg₂Eq, hsurj⟩ := pushout_vMap_of_injective_right hsq hB.left_injective
  have hA_bij := (isMonogamous_iff_bijective A).mp hA
  have hB_bij := (isMonogamous_iff_bijective B).mp hB
  rw [isMonogamous_iff_bijective]
  constructor
  · rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · -- Vertex `g₁.vMap a`: producer comes uniquely from `A`.
      obtain ⟨xA, hxA, huniqA⟩ := (Function.bijective_iff_existsUnique _).mp hA_bij.1 a
      have hNoB : ∀ (eB : Fin B.G.E) (jB : Fin (B.G.lbl eB).cod),
          g₂.vMap (B.G.tgt eB jB) ≠ g₁.vMap a := by
        intro eB jB h
        obtain ⟨x, hxB, _⟩ := (hcross a (B.G.tgt eB jB)).mp h.symm
        exact hB.left_ne_tgt x eB jB hxB
      cases xA with
      | inl i =>
        refine ⟨Sum.inl i, ?_, fun y hy => ?_⟩
        · exact congrArg g₁.vMap hxA
        · rcases y with i' | ⟨e, j⟩
          · exact congrArg Sum.inl (Sum.inl.inj (huniqA (Sum.inl i') (hg₁Inj hy)))
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have h1 : g₁.vMap (A.G.tgt eA jA) = g₁.vMap a := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact ht.symm.trans hy
              have := huniqA (Sum.inr ⟨eA, jA⟩) (hg₁Inj h1); cases this
            · exfalso
              let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoB eB jB (ht.symm.trans hy)
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₁.tgt_eq p.1 p.2).trans (congrArg g₁.vMap hxA)
        · rcases y with i' | ⟨e, j⟩
          · have := huniqA (Sum.inl i') (hg₁Inj hy); cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have h1 : A.G.tgt eA jA = a := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact hg₁Inj (ht.symm.trans hy)
              have hp := Sum.inr.inj (huniqA (Sum.inr ⟨eA, jA⟩) h1)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · exfalso
              let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoB eB jB (ht.symm.trans hy)
    · -- Interior `B`-vertex `g₂.vMap w` with `w ∉ range B.left`: producer comes uniquely from `B`.
      obtain ⟨xB, hxB, huniqB⟩ := (Function.bijective_iff_existsUnique _).mp hB_bij.1 w
      have hNoA : ∀ a : Fin A.G.V, g₁.vMap a ≠ g₂.vMap w := by
        intro a h
        obtain ⟨x, hx, _⟩ := (hcross a w).mp h
        exact hwNot ⟨x, hx⟩
      cases xB with
      | inl i => exact (hwNot ⟨i, hxB⟩).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₂.tgt_eq p.1 p.2).trans (congrArg g₂.vMap hxB)
        · rcases y with i' | ⟨e, j⟩
          · exact (hNoA (A.left i') hy).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · exfalso
              let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoA (A.G.tgt eA jA) (ht.symm.trans hy)
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have h1 : g₂.vMap (B.G.tgt eB jB) = g₂.vMap w := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact ht.symm.trans hy
              have hw1 : B.G.tgt eB jB = w := by
                rcases (hg₂Eq _ _).mp h1 with h | ⟨_, x₂, _, hx₂, _⟩
                · exact h
                · exact (hwNot ⟨x₂, hx₂⟩).elim
              have hp := Sum.inr.inj (huniqB (Sum.inr ⟨eB, jB⟩) hw1)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2
  · -- Outgoing ports: symmetric argument (using `hsq.symm` + `hA.right_injective`!).
    obtain ⟨hg₂Inj, hcross', hg₁Eq, hsurj'⟩ :=
      pushout_vMap_of_injective_right hsq.symm hA.right_injective
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj' z with ⟨w, rfl⟩ | ⟨a, haNot, rfl⟩
    · -- Vertex `g₂.vMap w`: consumer comes uniquely from `B`.
      obtain ⟨xB, hxB, huniqB⟩ := (Function.bijective_iff_existsUnique _).mp hB_bij.2 w
      have hNoA : ∀ (eA : Fin A.G.E) (iA : Fin (A.G.lbl eA).dom),
          g₁.vMap (A.G.src eA iA) ≠ g₂.vMap w := by
        intro eA iA h
        obtain ⟨x, hxA, _⟩ := (hcross' w (A.G.src eA iA)).mp h.symm
        exact hA.right_ne_src x eA iA hxA
      cases xB with
      | inl j =>
        refine ⟨Sum.inl j, ?_, fun y hy => ?_⟩
        · exact congrArg g₂.vMap hxB
        · rcases y with j' | ⟨e, i⟩
          · exact congrArg Sum.inl (Sum.inl.inj (huniqB (Sum.inl j') (hg₂Inj hy)))
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · exfalso
              let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoA eA iA (hs.symm.trans hy)
            · let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have h1 : B.G.src eB iB = w := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hg₂Inj (hs.symm.trans hy)
              have := huniqB (Sum.inr ⟨eB, iB⟩) h1; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₂.src_eq p.1 p.2).trans (congrArg g₂.vMap hxB)
        · rcases y with j' | ⟨e, i⟩
          · have := huniqB (Sum.inl j') (hg₂Inj hy); cases this
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · exfalso
              let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoA eA iA (hs.symm.trans hy)
            · let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have h1 : B.G.src eB iB = w := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hg₂Inj (hs.symm.trans hy)
              have hp := Sum.inr.inj (huniqB (Sum.inr ⟨eB, iB⟩) h1)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iB] using h2
    · -- Interior `A`-vertex `g₁.vMap a` with `a ∉ range A.right`: consumer comes uniquely from `A`.
      obtain ⟨xA, hxA, huniqA⟩ := (Function.bijective_iff_existsUnique _).mp hA_bij.2 a
      have hNoB : ∀ w : Fin B.G.V, g₂.vMap w ≠ g₁.vMap a := by
        intro w h
        obtain ⟨x, hx, _⟩ := (hcross' w a).mp h
        exact haNot ⟨x, hx⟩
      cases xA with
      | inl j => exact (haNot ⟨j, hxA⟩).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₁.src_eq p.1 p.2).trans (congrArg g₁.vMap hxA)
        · rcases y with j' | ⟨e, i⟩
          · exact (hNoB (B.right j') hy).elim
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have h1 : g₁.vMap (A.G.src eA iA) = g₁.vMap a := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hs.symm.trans hy
              have ha1 : A.G.src eA iA = a := by
                rcases (hg₁Eq _ _).mp h1 with h | ⟨_, x₂, _, hx₂, _⟩
                · exact h
                · exact (haNot ⟨x₂, hx₂⟩).elim
              have hp := Sum.inr.inj (huniqA (Sum.inr ⟨eA, iA⟩) ha1)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iA] using h2
            · exfalso
              let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoB (B.G.src eB iB) (hs.symm.trans hy)

/-- Sequential composition of monogamous acyclic open hypergraphs preserves acyclicity:
edges of `B` can never step back into `A`, because `B.left` is disjoint from `B.G.tgt`. -/
theorem isAcyclic_comp {m n k : ℕ}
    {A : RawOpenHypergraph S m n} {B : RawOpenHypergraph S n k}
    (hA_mono : IsMonogamous A) (hB_mono : IsMonogamous B)
    (hA_acyc : IsAcyclic A.G) (hB_acyc : IsAcyclic B.G) :
    IsAcyclic (A.comp B).G := by
  let g₁ := FinHypergraph.pushoutInlHom A.G B.G A.right B.left
  let g₂ := FinHypergraph.pushoutInrHom A.G B.G A.right B.left
  have hsq := FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
  obtain ⟨hg₁Inj, hcross, _, _⟩ := pushout_vMap_of_injective_right hsq hB_mono.left_injective
  obtain ⟨hg₂Inj, _, _, _⟩ := pushout_vMap_of_injective_right hsq.symm hA_mono.right_injective
  -- No edge in `B` can step to an edge in `A`.
  have hNoBA : ∀ (eB : Fin B.G.E) (eA : Fin A.G.E),
      ¬ EdgeStep (A.comp B).G (Fin.natAdd A.G.E eB) (Fin.castAdd B.G.E eA) := by
    rintro eB eA ⟨i, j, hij⟩
    let i' : Fin (B.G.lbl eB).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
    let j' : Fin (A.G.lbl eA).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
    have ht := g₂.tgt_eq eB i'
    have hs := g₁.src_eq eA j'
    have hEqV : g₁.vMap (A.G.src eA j') = g₂.vMap (B.G.tgt eB i') := by
      simpa [g₁, g₂, RawOpenHypergraph.comp, i', j'] using hs.symm.trans (hij.symm.trans ht)
    obtain ⟨x, hxB, _⟩ := (hcross _ _).mp hEqV
    exact hB_mono.left_ne_tgt x eB i' hxB
  -- Steps within `A` reflect to `A.G`.
  have hAA : ∀ (e₁ e₂ : Fin A.G.E),
      EdgeStep (A.comp B).G (Fin.castAdd B.G.E e₁) (Fin.castAdd B.G.E e₂) →
      EdgeStep A.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (A.G.lbl e₁).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G e₁)) i
    let j' : Fin (A.G.lbl e₂).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G e₂)) j
    have ht := g₁.tgt_eq e₁ i'
    have hs := g₁.src_eq e₂ j'
    have hEqV : g₁.vMap (A.G.tgt e₁ i') = g₁.vMap (A.G.src e₂ j') := by
      simpa [g₁, RawOpenHypergraph.comp, i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hg₁Inj hEqV⟩
  -- Steps within `B` reflect to `B.G`.
  have hBB : ∀ (e₁ e₂ : Fin B.G.E),
      EdgeStep (A.comp B).G (Fin.natAdd A.G.E e₁) (Fin.natAdd A.G.E e₂) →
      EdgeStep B.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (B.G.lbl e₁).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G e₁)) i
    let j' : Fin (B.G.lbl e₂).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G e₂)) j
    have ht := g₂.tgt_eq e₁ i'
    have hs := g₂.src_eq e₂ j'
    have hEqV : g₂.vMap (B.G.tgt e₁ i') = g₂.vMap (B.G.src e₂ j') := by
      simpa [g₂, RawOpenHypergraph.comp, i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hg₂Inj hEqV⟩
  -- Any path starting in `B` stays in `B` and lifts to `EdgeReachable B.G`.
  have hStayB : ∀ e₁ e₂, EdgeReachable (A.comp B).G e₁ e₂ →
      ∀ b₁, e₁ = Fin.natAdd A.G.E b₁ →
        ∃ b₂, e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeReachable B.G b₁ b₂ := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      rename_i et
      intro b₁ hb₁; subst hb₁
      revert hs
      refine Fin.addCases (fun a₂ hs => ?_) (fun b₂ hs => ?_) et
      · exact (hNoBA b₁ a₂ hs).elim
      · exact ⟨b₂, rfl, Relation.TransGen.single (hBB b₁ b₂ hs)⟩
    | tail _ hs ih =>
      rename_i _ eMid et _
      intro b₁ hb₁
      obtain ⟨bm, hbm, hrb⟩ := ih b₁ hb₁
      subst hbm
      revert hs
      refine Fin.addCases (fun a₂ hs => ?_) (fun b₂ hs => ?_) et
      · exact (hNoBA bm a₂ hs).elim
      · exact ⟨b₂, rfl, Relation.TransGen.tail hrb (hBB bm b₂ hs)⟩
  -- Any path starting AND ending in `A` stays in `A` and lifts to `EdgeReachable A.G`.
  have hStayA : ∀ e₁ e₂, EdgeReachable (A.comp B).G e₁ e₂ →
      ∀ a₁ a₂, e₁ = Fin.castAdd B.G.E a₁ → e₂ = Fin.castAdd B.G.E a₂ →
        EdgeReachable A.G a₁ a₂ := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      intro a₁ a₂ ha₁ ha₂; subst ha₁; subst ha₂
      exact Relation.TransGen.single (hAA a₁ a₂ hs)
    | tail _ hs ih =>
      rename_i _ eMid et _
      intro a₁ a₂ ha₁ ha₂; subst ha₂
      revert hs ih
      refine Fin.addCases (fun am ih hs => ?_) (fun bm _ hs => ?_) eMid
      · exact Relation.TransGen.tail (ih a₁ am ha₁ rfl) (hAA am a₂ hs)
      · exact (hNoBA bm a₂ hs).elim
  intro e hr
  revert hr
  refine Fin.addCases (fun a hr => ?_) (fun b hr => ?_) e
  · exact hA_acyc a (hStayA _ _ hr a a rfl rfl)
  · obtain ⟨b₂, hb₂, hrb⟩ := hStayB _ _ hr b rfl
    have heq : b₂ = b := Fin.ext (by
      have hv := congrArg Fin.val hb₂.symm; simp only [Fin.val_natAdd] at hv; omega)
    rw [heq] at hrb
    exact hB_acyc b hrb

/-- Well-defined monogamous-and-acyclic predicate on quotient morphisms `OpenHypergraph S m n`. -/
def IsMonogamousAcyclic {m n : ℕ} : OpenHypergraph S m n → Prop :=
  OpenHypergraph.lift (fun A => IsMonogamous A ∧ IsAcyclic A.G) fun _ _ hEq =>
    propext ⟨fun ⟨hm, ha⟩ => ⟨isMonogamous_of_equiv hEq hm, isAcyclic_of_equiv hEq ha⟩,
      fun ⟨hm, ha⟩ => ⟨isMonogamous_of_equiv hEq.symm hm, isAcyclic_of_equiv hEq.symm ha⟩⟩

@[simp]
theorem isMonogamousAcyclic_mk {m n : ℕ} (A : RawOpenHypergraph S m n) :
    IsMonogamousAcyclic (OpenHypergraph.mk A) ↔ IsMonogamous A ∧ IsAcyclic A.G :=
  Iff.rfl

theorem isMonogamousAcyclic_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : OpenHypergraph S m₁ n₁} (hf : IsMonogamousAcyclic f) :
    IsMonogamousAcyclic (homCast (Hom := OpenHypergraph S) hm hn f) := by
  subst hm; subst hn; exact hf

/-- The sub-PROP `MonogamousAcyclicPROP S` of monogamous acyclic open hypergraphs. -/
noncomputable def MonogamousAcyclicPROP (S : PROPSignature.{0}) : PROP.{0} where
  Hom m n := { f : OpenHypergraph S m n // IsMonogamousAcyclic f }
  id n := ⟨(OpenHypergraphPROP S).id n, isMonogamous_id n, isAcyclic_id n⟩
  comp f g := ⟨(OpenHypergraphPROP S).comp f.1 g.1, by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    dsimp only
    revert hf hg
    refine OpenHypergraph.inductionOn
      (motive := fun x => IsMonogamousAcyclic x → IsMonogamousAcyclic g →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).comp x g)) f (fun A => ?_)
    refine OpenHypergraph.inductionOn
      (motive := fun y => IsMonogamousAcyclic (OpenHypergraph.mk A) → IsMonogamousAcyclic y →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).comp (OpenHypergraph.mk A) y)) g
      (fun B hA hB => ?_)
    rw [isMonogamousAcyclic_mk] at hA hB
    rw [OpenHypergraphPROP.comp_mk, isMonogamousAcyclic_mk]
    exact ⟨isMonogamous_comp hA.1 hB.1, isAcyclic_comp hA.1 hB.1 hA.2 hB.2⟩⟩
  tensor f g := ⟨(OpenHypergraphPROP S).tensor f.1 g.1, by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    dsimp only
    revert hf hg
    refine OpenHypergraph.inductionOn
      (motive := fun x => IsMonogamousAcyclic x → IsMonogamousAcyclic g →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).tensor x g)) f (fun A => ?_)
    refine OpenHypergraph.inductionOn
      (motive := fun y => IsMonogamousAcyclic (OpenHypergraph.mk A) → IsMonogamousAcyclic y →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).tensor (OpenHypergraph.mk A) y)) g
      (fun B hA hB => ?_)
    rw [isMonogamousAcyclic_mk] at hA hB
    rw [OpenHypergraphPROP.tensor_mk, isMonogamousAcyclic_mk]
    exact ⟨isMonogamous_tensor hA.1 hB.1, isAcyclic_tensor hA.2 hB.2⟩⟩
  braid m n := ⟨(OpenHypergraphPROP S).braid m n, isMonogamous_braid m n, isAcyclic_braid m n⟩
  id_comp f := Subtype.ext ((OpenHypergraphPROP S).id_comp f.1)
  comp_id f := Subtype.ext ((OpenHypergraphPROP S).comp_id f.1)
  assoc f g h := Subtype.ext ((OpenHypergraphPROP S).assoc f.1 g.1 h.1)
  tensor_id m n := Subtype.ext ((OpenHypergraphPROP S).tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ := Subtype.ext ((OpenHypergraphPROP S).tensor_comp f₁.1 g₁.1 f₂.1 g₂.1)
  tensor_assoc f₁ f₂ f₃ := by
    apply Subtype.ext
    have h := (OpenHypergraphPROP S).tensor_assoc f₁.1 f₂.1 f₃.1
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact h
  tensor_zero_left f := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact (OpenHypergraphPROP S).tensor_zero_left f.1
  tensor_zero_right f := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact (OpenHypergraphPROP S).tensor_zero_right f.1
  braid_natural f g := Subtype.ext ((OpenHypergraphPROP S).braid_natural f.1 g.1)
  braid_symm m n := Subtype.ext ((OpenHypergraphPROP S).braid_symm m n)
  braid_hexagon m n k := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    have hrhs : ∀ (x : { g : OpenHypergraph S (n + (m + k)) (n + (k + m)) //
        IsMonogamousAcyclic g })
        (y : { g : OpenHypergraph S (m + n + k) (n + m + k) // IsMonogamousAcyclic g })
        (hp : IsMonogamousAcyclic ((OpenHypergraphPROP S).comp y.1
          (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
            (Nat.add_assoc n m k).symm rfl x).1)),
        (⟨(OpenHypergraphPROP S).comp y.1
          (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
            (Nat.add_assoc n m k).symm rfl x).1,
          hp⟩ : { g : OpenHypergraph S (m + n + k) (n + (k + m)) // IsMonogamousAcyclic g }).1 =
        (OpenHypergraphPROP S).comp y.1
          (homCast (Hom := OpenHypergraph S) (Nat.add_assoc n m k).symm rfl x.1) := by
      intro x y hp
      dsimp only
      rw [hcast]
    rw [hrhs]
    exact (OpenHypergraphPROP S).braid_hexagon m n k

/-- Faithful inclusion `MonogamousAcyclicPROP S ↪ OpenHypergraphPROP S`. -/
noncomputable def MonogamousAcyclicPROP.incl (S : PROPSignature.{0}) :
    PROPFunctor (MonogamousAcyclicPROP S) (OpenHypergraphPROP S) where
  map {m n} f := (f : { g : OpenHypergraph S m n // IsMonogamousAcyclic g }).1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_braid _ _ := rfl

/-- Canonical `PROPFunctor (FreePROP S) (MonogamousAcyclicPROP S)` sending each generator `g`
to the single-hyperedge monogamous acyclic open hypergraph `ofGen g`. -/
noncomputable def MonogamousAcyclicPROP.ofFree (S : PROPSignature.{0}) :
    PROPFunctor (FreePROP S) (MonogamousAcyclicPROP S) :=
  PresentedPROP.lift
    (fun {m n} g => (⟨OpenHypergraphPROP.ofGen g, isMonogamous_ofGen g, isAcyclic_ofGen g⟩ :
      { f : OpenHypergraph S m n // IsMonogamousAcyclic f }))
    (fun h => h.elim)

/-- Canonical `PROPFunctor (FreePROP S) (OpenHypergraphPROP S)` landing inside monogamous acyclic
open hypergraphs. -/
noncomputable def ofFreeToOpenHypergraph (S : PROPSignature.{0}) :
    PROPFunctor (FreePROP S) (OpenHypergraphPROP S) :=
  (MonogamousAcyclicPROP.ofFree S).comp (MonogamousAcyclicPROP.incl S)

/-- Every morphism in the image of `FreePROP S → OpenHypergraphPROP S` is monogamous and acyclic. -/
theorem ofFree_isMonogamousAcyclic {m n : ℕ} (f : (FreePROP S).Hom m n) :
    IsMonogamousAcyclic ((ofFreeToOpenHypergraph S).map f) :=
  ((MonogamousAcyclicPROP.ofFree S).map f :
    { g : OpenHypergraph S m n // IsMonogamousAcyclic g }).2

/-! ### Section 4: Part II — Convexity Preservation under DPOI Rewriting -/

/-- The context hypergraph `step.C` equipped with its BGKSZ Part II boundary-complement open
hypergraph structure: inputs `jC_left ⊕ iC_right`, outputs `jC_right ⊕ iC_left`. -/
def DPOIStep.boundaryContext {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H) :
    RawOpenHypergraph S (p + r.n) (q + r.m) where
  G := step.C
  left := Fin.addCases step.jC_left (step.iC ∘ Fin.natAdd r.m)
  right := Fin.addCases step.jC_right (step.iC ∘ Fin.castAdd r.n)

/-- BGKSZ Part II boundary-complement condition for a DPOI rewrite step: `step.boundaryContext`
is monogamous and the inner interface `step.iC` is injective (mono `I ↣ C`). -/
def DPOIStep.IsMonogamousBoundaryComplement {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H) : Prop :=
  IsMonogamous step.boundaryContext ∧ Function.Injective step.iC

/-- Under a monogamous boundary complement and a monogamous right-hand side `r.rhs`, the result
`H` of a DPOI rewrite step is monogamous. -/
theorem dpoi_preserves_monogamous {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hR_mono : IsMonogamous r.rhs) (hC : step.IsMonogamousBoundaryComplement) :
    IsMonogamous H := by
  have hiC := hC.2
  have hC_bij := (isMonogamous_iff_bijective step.boundaryContext).mp hC.1
  have hR_bij := (isMonogamous_iff_bijective r.rhs).mp hR_mono
  obtain ⟨hmRInj, hcross, hcREq, hsurj⟩ :=
    pushout_vMap_of_injective_right step.rightPushout hiC
  obtain ⟨hE_mR_inj, hE_cR_inj, hE_disj, hE_surj⟩ := pushout_edges_disjoint step.rightPushout
  -- Helpers from monogamy of `step.boundaryContext`:
  -- `jC_left` and `C`-targets never hit `iC (natAdd r.m b)`.
  have hC_noIn_at_right : ∀ (b : Fin r.n),
      (∀ x : Fin p, step.jC_left x ≠ step.iC (Fin.natAdd r.m b)) ∧
      (∀ (eC : Fin step.C.E) (jC : Fin (step.C.lbl eC).cod),
        step.C.tgt eC jC ≠ step.iC (Fin.natAdd r.m b)) := by
    intro b
    constructor
    · intro x h
      have h1 := hC_bij.1.1 (a₁ := Sum.inl (Fin.castAdd r.n x))
        (a₂ := Sum.inl (Fin.natAdd p b))
        (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl]
            rw [Fin.addCases_left, Fin.addCases_right]; exact h)
      have hv := congrArg Fin.val (Sum.inl.inj h1)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := x.isLt; omega
    · intro eC jC h
      exact (hC.1.left_ne_tgt (Fin.natAdd p b) eC jC)
        (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- `jC_right` and `C`-sources never hit `iC (castAdd r.n a)`.
  have hC_noOut_at_left : ∀ (a : Fin r.m),
      (∀ y : Fin q, step.jC_right y ≠ step.iC (Fin.castAdd r.n a)) ∧
      (∀ (eC : Fin step.C.E) (iC_p : Fin (step.C.lbl eC).dom),
        step.C.src eC iC_p ≠ step.iC (Fin.castAdd r.n a)) := by
    intro a
    constructor
    · intro y h
      have h1 := hC_bij.2.1 (a₁ := Sum.inl (Fin.castAdd r.m y))
        (a₂ := Sum.inl (Fin.natAdd q a))
        (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl]
            rw [Fin.addCases_left, Fin.addCases_right]; exact h)
      have hv := congrArg Fin.val (Sum.inl.inj h1)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := y.isLt; omega
    · intro eC iC_p h
      exact (hC.1.right_ne_src (Fin.natAdd q a) eC iC_p)
        (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- Helper: any `C`-producer hitting `cR.vMap w` where `w` is NOT `iC (natAdd m b)` is unique.
  have hC_in_unique : ∀ (w : Fin step.C.V),
      (∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b)) →
      ∃! x : Fin p ⊕ ((eC : Fin step.C.E) × Fin (step.C.lbl eC).cod),
        Sum.elim step.jC_left (fun t => step.C.tgt t.1 t.2) x = w := by
    intro w hw
    obtain ⟨xC, hxC, huniqC⟩ := (Function.bijective_iff_existsUnique _).mp hC_bij.1 w
    cases xC with
    | inl i =>
      revert hxC huniqC
      refine Fin.addCases (fun x hxC huniqC => ?_) (fun b hxC _ => ?_) i
      · refine ⟨Sum.inl x, by
          dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hxC ⊢
          rw [Fin.addCases_left] at hxC; exact hxC, ?_⟩
        intro y hy
        cases y with
        | inl x' =>
          have h := Sum.inl.inj (huniqC (Sum.inl (Fin.castAdd r.n x'))
            (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hy ⊢
                rw [Fin.addCases_left]; exact hy))
          exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
        | inr t =>
          have := huniqC (Sum.inr t) hy; cases this
      · exfalso
        dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hxC
        rw [Fin.addCases_right] at hxC
        exact hw b hxC.symm
    | inr t =>
      refine ⟨Sum.inr t, hxC, ?_⟩
      intro y hy
      cases y with
      | inl x' =>
        have := huniqC (Sum.inl (Fin.castAdd r.n x'))
          (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hy ⊢
              rw [Fin.addCases_left]; exact hy)
        cases this
      | inr t' => exact congrArg Sum.inr (Sum.inr.inj (huniqC (Sum.inr t') hy))
  -- Dual helper: any `C`-consumer hitting `w` where `w` is NOT `iC (castAdd n a)` is unique.
  have hC_out_unique : ∀ (w : Fin step.C.V),
      (∀ a : Fin r.m, w ≠ step.iC (Fin.castAdd r.n a)) →
      ∃! y : Fin q ⊕ ((eC : Fin step.C.E) × Fin (step.C.lbl eC).dom),
        Sum.elim step.jC_right (fun t => step.C.src t.1 t.2) y = w := by
    intro w hw
    obtain ⟨yC, hyC, huniqC⟩ := (Function.bijective_iff_existsUnique _).mp hC_bij.2 w
    cases yC with
    | inl j =>
      revert hyC huniqC
      refine Fin.addCases (fun y hyC huniqC => ?_) (fun a hyC _ => ?_) j
      · refine ⟨Sum.inl y, by
          dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hyC ⊢
          rw [Fin.addCases_left] at hyC; exact hyC, ?_⟩
        intro z hz
        cases z with
        | inl y' =>
          have h := Sum.inl.inj (huniqC (Sum.inl (Fin.castAdd r.m y'))
            (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hz ⊢
                rw [Fin.addCases_left]; exact hz))
          exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
        | inr t =>
          have := huniqC (Sum.inr t) hz; cases this
      · exfalso
        dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hyC
        rw [Fin.addCases_right] at hyC
        exact hw a hyC.symm
    | inr t =>
      refine ⟨Sum.inr t, hyC, ?_⟩
      intro z hz
      cases z with
      | inl y' =>
        have := huniqC (Sum.inl (Fin.castAdd r.m y'))
          (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hz ⊢
              rw [Fin.addCases_left]; exact hz)
        cases this
      | inr t' => exact congrArg Sum.inr (Sum.inr.inj (huniqC (Sum.inr t') hz))
  rw [isMonogamous_iff_bijective]
  constructor
  · -- Bijectivity of `inPortVertex H`.
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · -- Vertex `step.mR.vMap a`.
      obtain ⟨xR, hxR, huniqR⟩ := (Function.bijective_iff_existsUnique _).mp hR_bij.1 a
      cases xR with
      | inl i =>
        dsimp only [inPortVertex, Sum.elim_inl] at hxR
        -- `a = r.rhs.left i`: producer comes uniquely from `C` at `w₀`.
        let w₀ := step.iC (Fin.castAdd r.n i)
        have hw₀_ne : ∀ b : Fin r.n, w₀ ≠ step.iC (Fin.natAdd r.m b) := by
          intro b h
          have hv := congrArg Fin.val (hiC h)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := i.isLt; omega
        have hw₀_eq : step.cR.vMap w₀ = step.mR.vMap a := by
          have h := congrArg (fun f => f.vMap (Fin.castAdd r.n i)) step.rightPushout.comm
          dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at h
          rw [Fin.addCases_left, hxR] at h
          exact h.symm
        obtain ⟨xC, hxC, huniqC⟩ := hC_in_unique w₀ hw₀_ne
        -- Any `C`-vertex `w` with `cR.vMap w = mR.vMap a` and a `C`-producer must equal `w₀`.
        have hOnlyW₀ : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            (∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b)) → w = w₀ := by
          intro w hw hne
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i' huC huR => ?_) (fun b huC _ => ?_) u
          · rw [Fin.addCases_left] at huR
            have hi' : i' = i := Sum.inl.inj (huniqR (Sum.inl i') huR)
            subst hi'; exact huC.symm
          · exact (hne b huC.symm).elim
        -- No `R`-edge target hits `a` (since `r.rhs.left i = a`).
        have hNoR : ∀ (eR : Fin r.rhs.G.E) (jR : Fin (r.rhs.G.lbl eR).cod),
            step.mR.vMap (r.rhs.G.tgt eR jR) ≠ step.mR.vMap a := by
          intro eR jR h
          have := huniqR (Sum.inr ⟨eR, jR⟩) (hmRInj h); cases this
        cases xC with
        | inl x =>
          dsimp only [Sum.elim_inl] at hxC
          refine ⟨Sum.inl x, by
            dsimp only [inPortVertex, Sum.elim_inl]
            rw [← step.left_outer_R x, hxC, hw₀_eq], fun y hy => ?_⟩
          rcases y with x' | ⟨eH, jH⟩
          · dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            have hw' := hOnlyW₀ (step.jC_left x') hy (fun b => (hC_noIn_at_right b).1 x')
            exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl x') hw'))
          · exfalso
            rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              exact hNoR eR jR (by simpa [inPortVertex, jR] using ht.symm.trans hy)
            · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              have hw' := hOnlyW₀ (step.C.tgt eC jC)
                (by simpa [inPortVertex, jC] using ht.symm.trans hy)
                (fun b => (hC_noIn_at_right b).2 eC jC)
              have := huniqC (Sum.inr ⟨eC, jC⟩) hw'; cases this
        | inr t =>
          dsimp only [Sum.elim_inr] at hxC
          refine ⟨Sum.inr ⟨step.cR.eMap t.1,
              Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun y hy => ?_⟩
          · dsimp only [inPortVertex, Sum.elim_inr]
            rw [step.cR.tgt_eq t.1 t.2, hxC, hw₀_eq]
          · rcases y with x' | ⟨eH, jH⟩
            · exfalso
              dsimp only [inPortVertex, Sum.elim_inl] at hy
              rw [← step.left_outer_R x'] at hy
              have hw' := hOnlyW₀ (step.jC_left x') hy (fun b => (hC_noIn_at_right b).1 x')
              have := huniqC (Sum.inl x') hw'; cases this
            · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
              · exfalso
                let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
                have ht := step.mR.tgt_eq eR jR
                exact hNoR eR jR (by simpa [inPortVertex, jR] using ht.symm.trans hy)
              · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
                have ht := step.cR.tgt_eq eC jC
                have hw' := hOnlyW₀ (step.C.tgt eC jC)
                  (by simpa [inPortVertex, jC] using ht.symm.trans hy)
                  (fun b => (hC_noIn_at_right b).2 eC jC)
                have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, jC⟩) hw')
                have heq : eC = t.1 := congrArg Sigma.fst ht'
                subst heq
                apply congrArg Sum.inr
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                have h2 := congrArg (fun q => q.2.val) ht'
                simpa [jC] using h2
      | inr p =>
        dsimp only [inPortVertex, Sum.elim_inr] at hxR
        -- `a = r.rhs.G.tgt p.1 p.2`: producer comes uniquely from `R`.
        have hNoC : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            ∃ b : Fin r.n, w = step.iC (Fin.natAdd r.m b) := by
          intro w hw
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i _ huR => ?_) (fun b huC _ => ⟨b, huC.symm⟩) u
          rw [Fin.addCases_left] at huR
          have := huniqR (Sum.inl i) huR; cases this
        refine ⟨Sum.inr ⟨step.mR.eMap p.1,
            Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq p.1).symm) p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, Sum.elim_inr]
          rw [step.mR.tgt_eq p.1 p.2, hxR]
        · rcases y with x' | ⟨eH, jH⟩
          · exfalso
            dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            obtain ⟨b, hb⟩ := hNoC (step.jC_left x') hy
            exact (hC_noIn_at_right b).1 x' hb
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              have h1 : r.rhs.G.tgt eR jR = a :=
                hmRInj (by simpa [inPortVertex, jR] using ht.symm.trans hy)
              have hp := Sum.inr.inj (huniqR (Sum.inr ⟨eR, jR⟩) h1)
              have heq : eR = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jR] using h2
            · exfalso
              let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              obtain ⟨b, hb⟩ := hNoC (step.C.tgt eC jC)
                (by simpa [inPortVertex, jC] using ht.symm.trans hy)
              exact (hC_noIn_at_right b).2 eC jC hb
    · -- Interior `C`-vertex `step.cR.vMap w` with `w ∉ range step.iC`.
      have hw_ne : ∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b) :=
        fun b h => hwNot ⟨Fin.natAdd r.m b, h.symm⟩
      obtain ⟨xC, hxC, huniqC⟩ := hC_in_unique w hw_ne
      have hOnlyW : ∀ w' : Fin step.C.V, step.cR.vMap w' = step.cR.vMap w → w' = w := by
        intro w' hw'
        rcases (hcREq w' w).mp hw' with h | ⟨_, u₂, _, hu₂, _⟩
        · exact h
        · exact (hwNot ⟨u₂, hu₂⟩).elim
      have hNoR : ∀ a : Fin r.rhs.G.V, step.mR.vMap a ≠ step.cR.vMap w := by
        intro a h
        obtain ⟨u, huC, _⟩ := (hcross a w).mp h
        exact hwNot ⟨u, huC⟩
      cases xC with
      | inl x =>
        dsimp only [Sum.elim_inl] at hxC
        refine ⟨Sum.inl x, by
          dsimp only [inPortVertex, Sum.elim_inl]
          rw [← step.left_outer_R x, hxC], fun y hy => ?_⟩
        rcases y with x' | ⟨eH, jH⟩
        · dsimp only [inPortVertex, Sum.elim_inl] at hy
          rw [← step.left_outer_R x'] at hy
          exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl x') (hOnlyW _ hy)))
        · exfalso
          rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
          · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
            have ht := step.mR.tgt_eq eR jR
            exact hNoR _ (by simpa [inPortVertex, jR] using ht.symm.trans hy)
          · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
            have ht := step.cR.tgt_eq eC jC
            have hw' := hOnlyW _ (by simpa [inPortVertex, jC] using ht.symm.trans hy)
            have := huniqC (Sum.inr ⟨eC, jC⟩) hw'; cases this
      | inr t =>
        dsimp only [Sum.elim_inr] at hxC
        refine ⟨Sum.inr ⟨step.cR.eMap t.1,
            Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, Sum.elim_inr]
          rw [step.cR.tgt_eq t.1 t.2, hxC]
        · rcases y with x' | ⟨eH, jH⟩
          · exfalso
            dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            have := huniqC (Sum.inl x') (hOnlyW _ hy); cases this
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · exfalso
              let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              exact hNoR _ (by simpa [inPortVertex, jR] using ht.symm.trans hy)
            · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              have hw' := hOnlyW _ (by simpa [inPortVertex, jC] using ht.symm.trans hy)
              have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, jC⟩) hw')
              have heq : eC = t.1 := congrArg Sigma.fst ht'
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) ht'
              simpa [jC] using h2
  · -- Bijectivity of `outPortVertex H` (exact dual of `inPortVertex H`).
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · obtain ⟨yR, hyR, huniqR⟩ := (Function.bijective_iff_existsUnique _).mp hR_bij.2 a
      cases yR with
      | inl j =>
        dsimp only [outPortVertex, Sum.elim_inl] at hyR
        let w₀ := step.iC (Fin.natAdd r.m j)
        have hw₀_ne : ∀ i : Fin r.m, w₀ ≠ step.iC (Fin.castAdd r.n i) := by
          intro i h
          have hv := congrArg Fin.val (hiC h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := i.isLt; omega
        have hw₀_eq : step.cR.vMap w₀ = step.mR.vMap a := by
          have h := congrArg (fun f => f.vMap (Fin.natAdd r.m j)) step.rightPushout.comm
          dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at h
          rw [Fin.addCases_right, hyR] at h
          exact h.symm
        obtain ⟨yC, hyC, huniqC⟩ := hC_out_unique w₀ hw₀_ne
        have hOnlyW₀ : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            (∀ i : Fin r.m, w ≠ step.iC (Fin.castAdd r.n i)) → w = w₀ := by
          intro w hw hne
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i huC _ => ?_) (fun j' huC huR => ?_) u
          · exact (hne i huC.symm).elim
          · rw [Fin.addCases_right] at huR
            have hj' : j' = j := Sum.inl.inj (huniqR (Sum.inl j') huR)
            subst hj'; exact huC.symm
        have hNoR : ∀ (eR : Fin r.rhs.G.E) (iR : Fin (r.rhs.G.lbl eR).dom),
            step.mR.vMap (r.rhs.G.src eR iR) ≠ step.mR.vMap a := by
          intro eR iR h
          have := huniqR (Sum.inr ⟨eR, iR⟩) (hmRInj h); cases this
        cases yC with
        | inl y =>
          dsimp only [Sum.elim_inl] at hyC
          refine ⟨Sum.inl y, by
            dsimp only [outPortVertex, Sum.elim_inl]
            rw [← step.right_outer_R y, hyC, hw₀_eq], fun z hz => ?_⟩
          rcases z with y' | ⟨eH, iH⟩
          · dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            have hw' := hOnlyW₀ (step.jC_right y') hz (fun i => (hC_noOut_at_left i).1 y')
            exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl y') hw'))
          · exfalso
            rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              exact hNoR eR iR (by simpa [outPortVertex, iR] using hs.symm.trans hz)
            · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              have hw' := hOnlyW₀ (step.C.src eC iC)
                (by simpa [outPortVertex, iC] using hs.symm.trans hz)
                (fun i => (hC_noOut_at_left i).2 eC iC)
              have := huniqC (Sum.inr ⟨eC, iC⟩) hw'; cases this
        | inr t =>
          dsimp only [Sum.elim_inr] at hyC
          refine ⟨Sum.inr ⟨step.cR.eMap t.1,
              Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun z hz => ?_⟩
          · dsimp only [outPortVertex, Sum.elim_inr]
            rw [step.cR.src_eq t.1 t.2, hyC, hw₀_eq]
          · rcases z with y' | ⟨eH, iH⟩
            · exfalso
              dsimp only [outPortVertex, Sum.elim_inl] at hz
              rw [← step.right_outer_R y'] at hz
              have hw' := hOnlyW₀ (step.jC_right y') hz (fun i => (hC_noOut_at_left i).1 y')
              have := huniqC (Sum.inl y') hw'; cases this
            · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
              · exfalso
                let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
                have hs := step.mR.src_eq eR iR
                exact hNoR eR iR (by simpa [outPortVertex, iR] using hs.symm.trans hz)
              · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
                have hs := step.cR.src_eq eC iC
                have hw' := hOnlyW₀ (step.C.src eC iC)
                  (by simpa [outPortVertex, iC] using hs.symm.trans hz)
                  (fun i => (hC_noOut_at_left i).2 eC iC)
                have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, iC⟩) hw')
                have heq : eC = t.1 := congrArg Sigma.fst ht'
                subst heq
                apply congrArg Sum.inr
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                have h2 := congrArg (fun q => q.2.val) ht'
                simpa [iC] using h2
      | inr p =>
        dsimp only [outPortVertex, Sum.elim_inr] at hyR
        have hNoC : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            ∃ i : Fin r.m, w = step.iC (Fin.castAdd r.n i) := by
          intro w hw
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i huC _ => ⟨i, huC.symm⟩) (fun j _ huR => ?_) u
          rw [Fin.addCases_right] at huR
          have := huniqR (Sum.inl j) huR; cases this
        refine ⟨Sum.inr ⟨step.mR.eMap p.1,
            Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq p.1).symm) p.2⟩, ?_, fun z hz => ?_⟩
        · dsimp only [outPortVertex, Sum.elim_inr]
          rw [step.mR.src_eq p.1 p.2, hyR]
        · rcases z with y' | ⟨eH, iH⟩
          · exfalso
            dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            obtain ⟨i, hi⟩ := hNoC (step.jC_right y') hz
            exact (hC_noOut_at_left i).1 y' hi
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              have h1 : r.rhs.G.src eR iR = a :=
                hmRInj (by simpa [outPortVertex, iR] using hs.symm.trans hz)
              have hp := Sum.inr.inj (huniqR (Sum.inr ⟨eR, iR⟩) h1)
              have heq : eR = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iR] using h2
            · exfalso
              let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              obtain ⟨i, hi⟩ := hNoC (step.C.src eC iC)
                (by simpa [outPortVertex, iC] using hs.symm.trans hz)
              exact (hC_noOut_at_left i).2 eC iC hi
    · have hw_ne : ∀ i : Fin r.m, w ≠ step.iC (Fin.castAdd r.n i) :=
        fun i h => hwNot ⟨Fin.castAdd r.n i, h.symm⟩
      obtain ⟨yC, hyC, huniqC⟩ := hC_out_unique w hw_ne
      have hOnlyW : ∀ w' : Fin step.C.V, step.cR.vMap w' = step.cR.vMap w → w' = w := by
        intro w' hw'
        rcases (hcREq w' w).mp hw' with h | ⟨_, u₂, _, hu₂, _⟩
        · exact h
        · exact (hwNot ⟨u₂, hu₂⟩).elim
      have hNoR : ∀ a : Fin r.rhs.G.V, step.mR.vMap a ≠ step.cR.vMap w := by
        intro a h
        obtain ⟨u, huC, _⟩ := (hcross a w).mp h
        exact hwNot ⟨u, huC⟩
      cases yC with
      | inl y =>
        dsimp only [Sum.elim_inl] at hyC
        refine ⟨Sum.inl y, by
          dsimp only [outPortVertex, Sum.elim_inl]
          rw [← step.right_outer_R y, hyC], fun z hz => ?_⟩
        rcases z with y' | ⟨eH, iH⟩
        · dsimp only [outPortVertex, Sum.elim_inl] at hz
          rw [← step.right_outer_R y'] at hz
          exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl y') (hOnlyW _ hz)))
        · exfalso
          rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
          · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
            have hs := step.mR.src_eq eR iR
            exact hNoR _ (by simpa [outPortVertex, iR] using hs.symm.trans hz)
          · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
            have hs := step.cR.src_eq eC iC
            have hw' := hOnlyW _ (by simpa [outPortVertex, iC] using hs.symm.trans hz)
            have := huniqC (Sum.inr ⟨eC, iC⟩) hw'; cases this
      | inr t =>
        dsimp only [Sum.elim_inr] at hyC
        refine ⟨Sum.inr ⟨step.cR.eMap t.1,
            Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun z hz => ?_⟩
        · dsimp only [outPortVertex, Sum.elim_inr]
          rw [step.cR.src_eq t.1 t.2, hyC]
        · rcases z with y' | ⟨eH, iH⟩
          · exfalso
            dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            have := huniqC (Sum.inl y') (hOnlyW _ hz); cases this
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · exfalso
              let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              exact hNoR _ (by simpa [outPortVertex, iR] using hs.symm.trans hz)
            · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              have hw' := hOnlyW _ (by simpa [outPortVertex, iC] using hs.symm.trans hz)
              have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, iC⟩) hw')
              have heq : eC = t.1 := congrArg Sigma.fst ht'
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) ht'
              simpa [iC] using h2

/-- **No-Return Lemma (BGKSZ Part II)**: if `step.mL` is a convex match, there is no directed path
in the context `step.C` from an output interface vertex `iC (natAdd r.m b)` back to an input
interface vertex `iC (castAdd r.n a)`. -/
theorem no_C_path_right_to_left {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL)
    {e₁ e₂ : Fin step.C.E} (hpath : Relation.ReflTransGen (EdgeStep step.C) e₁ e₂)
    (hsrc : ∃ i b, step.C.src e₁ i = step.iC (Fin.natAdd r.m b))
    (htgt : ∃ j a, step.C.tgt e₂ j = step.iC (Fin.castAdd r.n a)) : False := by
  obtain ⟨_, _, hL_disj, _⟩ := pushout_edges_disjoint step.leftPushout
  rcases hsrc with ⟨i, b, hi⟩
  rcases htgt with ⟨j, a, hj⟩
  have hGpath := map_edgeReflTrans step.cL hpath
  have hGsrc : ∃ i' v, G.G.src (step.cL.eMap e₁) i' = step.mL.vMap v := by
    refine ⟨Fin.cast (congrArg SigLabel.dom (step.cL.lbl_eq e₁).symm) i, r.lhs.right b, ?_⟩
    rw [step.cL.src_eq e₁ i, hi]
    have hc := congrArg (fun f => f.vMap (Fin.natAdd r.m b)) step.leftPushout.comm
    dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at hc
    rw [Fin.addCases_right] at hc
    exact hc.symm
  have hGtgt : ∃ j' w, G.G.tgt (step.cL.eMap e₂) j' = step.mL.vMap w := by
    refine ⟨Fin.cast (congrArg SigLabel.cod (step.cL.lbl_eq e₂).symm) j, r.lhs.left a, ?_⟩
    rw [step.cL.tgt_eq e₂ j, hj]
    have hc := congrArg (fun f => f.vMap (Fin.castAdd r.n a)) step.leftPushout.comm
    dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at hc
    rw [Fin.addCases_left] at hc
    exact hc.symm
  obtain ⟨eL, heL⟩ := hconv.2.2 (step.cL.eMap e₁) (step.cL.eMap e₁) (step.cL.eMap e₂)
    Relation.ReflTransGen.refl hGpath hGsrc hGtgt
  exact hL_disj eL e₁ heL

/-- **BGKSZ Part II — Acyclicity Preservation under Convex DPOI Rewriting**: if `G` and `r.rhs`
are acyclic, `step` uses a monogamous boundary complement, and `step.mL` is a convex match, then
the rewritten hypergraph `H` is acyclic. -/
theorem dpoi_convex_preserves_acyclic {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hG_acyc : IsAcyclic G.G) (hR_acyc : IsAcyclic r.rhs.G)
    (hC : step.IsMonogamousBoundaryComplement)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL) :
    IsAcyclic H.G := by
  have hC_acyc : IsAcyclic step.C := isAcyclic_of_hom step.cL hG_acyc
  obtain ⟨hmRInj, hcross, hcREq, _⟩ :=
    pushout_vMap_of_injective_right step.rightPushout hC.2
  obtain ⟨hE_mR_inj, hE_cR_inj, hE_disj, hE_surj⟩ := pushout_edges_disjoint step.rightPushout
  -- `C`-targets never hit `iC (natAdd m b)`; `C`-sources never hit `iC (castAdd n a)`.
  have hC_tgt_ne_right : ∀ (eC : Fin step.C.E) (jC : Fin (step.C.lbl eC).cod) (b : Fin r.n),
      step.C.tgt eC jC ≠ step.iC (Fin.natAdd r.m b) := fun eC jC b h =>
    hC.1.left_ne_tgt (Fin.natAdd p b) eC jC
      (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  have hC_src_ne_left : ∀ (eC : Fin step.C.E) (iC_p : Fin (step.C.lbl eC).dom) (a : Fin r.m),
      step.C.src eC iC_p ≠ step.iC (Fin.castAdd r.n a) := fun eC iC_p a h =>
    hC.1.right_ne_src (Fin.natAdd q a) eC iC_p
      (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- Classify all 4 kinds of `EdgeStep H.G`:
  have hStepRR : ∀ e₁ e₂ : Fin r.rhs.G.E,
      EdgeStep H.G (step.mR.eMap e₁) (step.mR.eMap e₂) → EdgeStep r.rhs.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (r.rhs.G.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq e₁)) i
    let j' : Fin (r.rhs.G.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq e₂)) j
    have ht := step.mR.tgt_eq e₁ i'
    have hs := step.mR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.tgt e₁ i') = step.mR.vMap (r.rhs.G.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hmRInj hV⟩
  have hStepRC : ∀ (e₁ : Fin r.rhs.G.E) (e₂ : Fin step.C.E),
      EdgeStep H.G (step.mR.eMap e₁) (step.cR.eMap e₂) →
      ∃ i b, step.C.src e₂ i = step.iC (Fin.natAdd r.m b) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (r.rhs.G.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq e₁)) i
    let j' : Fin (step.C.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq e₂)) j
    have ht := step.mR.tgt_eq e₁ i'
    have hs := step.cR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.tgt e₁ i') = step.cR.vMap (step.C.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    obtain ⟨u, huC, _⟩ := (hcross _ _).mp hV
    revert huC
    refine Fin.addCases (fun a huC => ?_) (fun b huC => ⟨j', b, huC.symm⟩) u
    exact (hC_src_ne_left e₂ j' a huC.symm).elim
  have hStepCR : ∀ (e₁ : Fin step.C.E) (e₂ : Fin r.rhs.G.E),
      EdgeStep H.G (step.cR.eMap e₁) (step.mR.eMap e₂) →
      ∃ j a, step.C.tgt e₁ j = step.iC (Fin.castAdd r.n a) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (step.C.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq e₁)) i
    let j' : Fin (r.rhs.G.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq e₂)) j
    have ht := step.cR.tgt_eq e₁ i'
    have hs := step.mR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.src e₂ j') = step.cR.vMap (step.C.tgt e₁ i') := by
      simpa [i', j'] using hs.symm.trans (hij.symm.trans ht)
    obtain ⟨u, huC, _⟩ := (hcross _ _).mp hV
    revert huC
    refine Fin.addCases (fun a huC => ⟨i', a, huC.symm⟩) (fun b huC => ?_) u
    exact (hC_tgt_ne_right e₁ i' b huC.symm).elim
  have hStepCC : ∀ e₁ e₂ : Fin step.C.E,
      EdgeStep H.G (step.cR.eMap e₁) (step.cR.eMap e₂) →
      EdgeStep step.C e₁ e₂ ∨
      ((∃ j a, step.C.tgt e₁ j = step.iC (Fin.castAdd r.n a)) ∧
       (∃ i b, step.C.src e₂ i = step.iC (Fin.natAdd r.m b))) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (step.C.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq e₁)) i
    let j' : Fin (step.C.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq e₂)) j
    have ht := step.cR.tgt_eq e₁ i'
    have hs := step.cR.src_eq e₂ j'
    have hV : step.cR.vMap (step.C.tgt e₁ i') = step.cR.vMap (step.C.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    rcases (hcREq _ _).mp hV with heq | ⟨u₁, u₂, hu₁, hu₂, _⟩
    · exact Or.inl ⟨i', j', heq⟩
    · refine Or.inr ⟨?_, ?_⟩
      · revert hu₁
        refine Fin.addCases (fun a hu₁ => ⟨i', a, hu₁.symm⟩) (fun b hu₁ => ?_) u₁
        exact (hC_tgt_ne_right e₁ i' b hu₁.symm).elim
      · revert hu₂
        refine Fin.addCases (fun a hu₂ => ?_) (fun b hu₂ => ⟨j', b, hu₂.symm⟩) u₂
        exact (hC_src_ne_left e₂ j' a hu₂.symm).elim
  -- Invariant `AfterR`: `C`-edges reachable in `C` from an output interface `iC (natAdd m b)`.
  let AfterR (eC : Fin step.C.E) : Prop :=
    ∃ (e₀ : Fin step.C.E) (i : Fin (step.C.lbl e₀).dom) (b : Fin r.n),
      step.C.src e₀ i = step.iC (Fin.natAdd r.m b) ∧
      Relation.ReflTransGen (EdgeStep step.C) e₀ eC
  -- Any `H`-step out of an `AfterR` edge MUST be a genuine `C`-step to another `AfterR` edge!
  have hAfterStep : ∀ (e₁ : Fin step.C.E) (eH₂ : Fin H.G.E),
      AfterR e₁ → EdgeStep H.G (step.cR.eMap e₁) eH₂ →
      ∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeStep step.C e₁ e₂ ∧ AfterR e₂ := by
    rintro e₁ eH₂ ⟨e₀, i₀, b₀, hsrc₀, hp₀⟩ hsH
    rcases hE_surj eH₂ with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
    · exact (no_C_path_right_to_left step hconv hp₀ ⟨i₀, b₀, hsrc₀⟩ (hStepCR e₁ eR₂ hsH)).elim
    · rcases hStepCC e₁ eC₂ hsH with hsC | ⟨htgt₁, _⟩
      · exact ⟨eC₂, rfl, hsC, ⟨e₀, i₀, b₀, hsrc₀, Relation.ReflTransGen.tail hp₀ hsC⟩⟩
      · exact (no_C_path_right_to_left step hconv hp₀ ⟨i₀, b₀, hsrc₀⟩ htgt₁).elim
  -- Hence any `H`-path starting from an `AfterR` edge stays in `C` via genuine `C`-steps!
  have hAfterReach : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin step.C.E, eH₁ = step.cR.eMap e₁ → AfterR e₁ →
        ∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeReachable step.C e₁ e₂ ∧ AfterR e₂ := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁ ha₁; subst he₁
      obtain ⟨e₂, he₂, hsC, ha₂⟩ := hAfterStep e₁ b ha₁ hs
      exact ⟨e₂, he₂, Relation.TransGen.single hsC, ha₂⟩
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁ ha₁
      obtain ⟨em, hem, hrm, ham⟩ := ih e₁ he₁ ha₁
      subst hem
      obtain ⟨e₂, he₂, hsC, ha₂⟩ := hAfterStep em b ham hs
      exact ⟨e₂, he₂, Relation.TransGen.tail hrm hsC, ha₂⟩
  -- Therefore no `AfterR` edge can lie on a cycle in `H`!
  have hNoAfterCycle : ∀ eC : Fin step.C.E, AfterR eC → ¬ EdgeReachable H.G (step.cR.eMap eC)
      (step.cR.eMap eC) := by
    intro eC ha hr
    obtain ⟨e₂, he₂, hrc, _⟩ := hAfterReach _ _ hr eC rfl ha
    have heq : e₂ = eC := hE_cR_inj he₂.symm
    rw [heq] at hrc
    exact hC_acyc eC hrc
  -- Every `H`-step out of an `R`-edge either stays in `R` (via `EdgeStep r.rhs.G`) or lands
  -- in an `AfterR` `C`-edge.
  have hFromR : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin r.rhs.G.E, eH₁ = step.mR.eMap e₁ →
        (∃ e₂ : Fin r.rhs.G.E, eH₂ = step.mR.eMap e₂ ∧ EdgeReachable r.rhs.G e₁ e₂) ∨
        (∃ eC : Fin step.C.E, eH₂ = step.cR.eMap eC ∧ AfterR eC) := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁; subst he₁
      rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
      · exact Or.inl ⟨eR₂, rfl, Relation.TransGen.single (hStepRR e₁ eR₂ hs)⟩
      · obtain ⟨i, b', hi⟩ := hStepRC e₁ eC₂ hs
        exact Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁
      rcases ih e₁ he₁ with ⟨emR, hemR, hrmR⟩ | ⟨emC, hemC, hamC⟩
      · subst hemR
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inl ⟨eR₂, rfl, Relation.TransGen.tail hrmR (hStepRR emR eR₂ hs)⟩
        · obtain ⟨i, b', hi⟩ := hStepRC emR eC₂ hs
          exact Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩
      · subst hemC
        obtain ⟨eC₂, he₂, _, ha₂⟩ := hAfterStep emC b hamC hs
        exact Or.inr ⟨eC₂, he₂, ha₂⟩
  -- Every `H`-step out of a `C`-edge either stays in `C` via genuine `C`-steps, or reaches
  -- `R` or an `AfterR` `C`-edge.
  have hFromC : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin step.C.E, eH₁ = step.cR.eMap e₁ →
        (∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeReachable step.C e₁ e₂) ∨
        (∃ eR : Fin r.rhs.G.E, eH₂ = step.mR.eMap eR) ∨
        (∃ eC : Fin step.C.E, eH₂ = step.cR.eMap eC ∧ AfterR eC) := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁; subst he₁
      rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
      · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
      · rcases hStepCC e₁ eC₂ hs with hsC | ⟨_, ⟨i, b', hi⟩⟩
        · exact Or.inl ⟨eC₂, rfl, Relation.TransGen.single hsC⟩
        · exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁
      rcases ih e₁ he₁ with ⟨emC, hemC, hrmC⟩ | ⟨emR, hemR⟩ | ⟨emC, hemC, hamC⟩
      · subst hemC
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
        · rcases hStepCC emC eC₂ hs with hsC | ⟨_, ⟨i, b', hi⟩⟩
          · exact Or.inl ⟨eC₂, rfl, Relation.TransGen.tail hrmC hsC⟩
          · exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
      · subst hemR
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
        · obtain ⟨i, b', hi⟩ := hStepRC emR eC₂ hs
          exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
      · subst hemC
        obtain ⟨eC₂, he₂, _, ha₂⟩ := hAfterStep emC b hamC hs
        exact Or.inr (Or.inr ⟨eC₂, he₂, ha₂⟩)
  -- Close `IsAcyclic H.G`: no edge `eH` can reach itself!
  intro eH hcyc
  rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
  · rcases hFromR _ _ hcyc eR rfl with ⟨eR₂, he₂, hrR⟩ | ⟨eC, heC, _⟩
    · have heq : eR₂ = eR := hE_mR_inj he₂.symm
      rw [heq] at hrR
      exact hR_acyc eR hrR
    · exact hE_disj eR eC heC
  · rcases hFromC _ _ hcyc eC rfl with ⟨eC₂, he₂, hrC⟩ | ⟨eR, heR⟩ | ⟨eC₂, he₂, ha₂⟩
    · have heq : eC₂ = eC := hE_cR_inj he₂.symm
      rw [heq] at hrC
      exact hC_acyc eC hrC
    · exact hE_disj eR eC heR.symm
    · have heq : eC₂ = eC := hE_cR_inj he₂.symm
      rw [heq] at ha₂
      exact hNoAfterCycle eC ha₂ hcyc

/-- **BGKSZ Part II — Convexity Preservation Theorem**: applying a DPOI rewrite step with a
monogamous boundary complement and a convex match on an acyclic host hypergraph `G`, using a
monogamous acyclic right-hand side `r.rhs`, produces a monogamous acyclic hypergraph `H`. -/
theorem dpoi_convex_preserves_monogamous_acyclic {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hG_acyc : IsAcyclic G.G) (hR_mono : IsMonogamous r.rhs) (hR_acyc : IsAcyclic r.rhs.G)
    (hC : step.IsMonogamousBoundaryComplement)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL) :
    IsMonogamous H ∧ IsAcyclic H.G :=
  ⟨dpoi_preserves_monogamous step hR_mono hC,
    dpoi_convex_preserves_acyclic step hG_acyc hR_acyc hC hconv⟩

end DPORewriting

end CoherenceTheorems
