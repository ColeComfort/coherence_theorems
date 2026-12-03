/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Universal

/-!
# DPOI Rewriting with Frobenius (BGKSZ Part I)

Formalizes pushout square helpers and Double Pushout Rewriting with Interfaces (`DPORule`,
`DPOIStep`, `DPOIStar`) on open hypergraphs, including soundness (`dpoi_sound`, `dpoiStar_sound`)
and contextual rewrite realization (`dpoi_of_context`).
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

end DPORewriting

end CoherenceTheorems
