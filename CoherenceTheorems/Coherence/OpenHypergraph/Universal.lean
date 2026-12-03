/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.OpenHypergraph

/-!
# BGKSZ Part I Representation Theorem for `OpenHypergraphPROP`

Proves the spider-wired decomposition and universal property (`OpenHypergraphPROP.elim` and
`OpenHypergraphPROP.elim_unique`) for `OpenHypergraphPROP S`: for any `P : PROP.{u}` equipped
with `F : SpecialCommFrobInPROP P` and any generator interpretation
`interp : ∀ {m n}, S.Gen m n → P.Hom m n`, there is a unique PROP functor
`PROPFunctor (OpenHypergraphPROP S) P` sending `OpenHypergraphPROP.frob` to `F` and `ofGen g`
to `interp g`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### BGKSZ Part I Representation Theorem: Spider-Wired Decomposition & Universal Property -/

namespace OpenHypergraphs

variable {S : PROPSignature.{0}}

/-- Total number of hyperedge input ports of `G`. -/
@[reducible]
def sumDom (G : FinHypergraph S) : ℕ :=
  FinSetPROP.sumFin G.E (fun e => (G.lbl e).dom)

/-- Total number of hyperedge output ports of `G`. -/
@[reducible]
def sumCod (G : FinHypergraph S) : ℕ :=
  FinSetPROP.sumFin G.E (fun e => (G.lbl e).cod)

/-- Concatenated input-wire map `Fin (sumDom G) → Fin G.V`. -/
def allSrc (G : FinHypergraph S) : Fin (sumDom G) → Fin G.V :=
  fun x =>
    let p := (FinSetPROP.finSigmaEquiv G.E (fun e => (G.lbl e).dom)).symm x
    G.src p.1 p.2

/-- Concatenated output-wire map `Fin (sumCod G) → Fin G.V`. -/
def allTgt (G : FinHypergraph S) : Fin (sumCod G) → Fin G.V :=
  fun x =>
    let p := (FinSetPROP.finSigmaEquiv G.E (fun e => (G.lbl e).cod)).symm x
    G.tgt p.1 p.2

/-- Input wiring cospan `m ⟶ G.V + sumDom G` with apex `G.V`. -/
def inCospan {m n : ℕ} (A : RawOpenHypergraph S m n) :
    CospanFinSetPROP.Hom m (A.G.V + sumDom A.G) :=
  CospanFinSetPROP.ofCospan A.left (Fin.addCases id (allSrc A.G))

/-- Output wiring cospan `G.V + sumCod G ⟶ n` with apex `G.V`. -/
def outCospan {m n : ℕ} (A : RawOpenHypergraph S m n) :
    CospanFinSetPROP.Hom (A.G.V + sumCod A.G) n :=
  CospanFinSetPROP.ofCospan (Fin.addCases id (allTgt A.G)) A.right

/-- Parallel tensor of `E` generators labeled by `lbl : Fin E → SigLabel S` in an arbitrary
PROP `P`. -/
def tensorGensAux {P : PROP.{u}} (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    (E : ℕ) → (lbl : Fin E → SigLabel S) →
    P.Hom (FinSetPROP.sumFin E (fun e => (lbl e).dom))
          (FinSetPROP.sumFin E (fun e => (lbl e).cod))
  | 0, _ => P.id 0
  | E + 1, lbl =>
      P.tensor (tensorGensAux interp E (fun i => lbl i.castSucc))
        (interp (lbl (Fin.last E)).gen)

/-- Parallel tensor of all hyperedge generator labels of `G` in `P`. -/
def tensorGens {P : PROP.{u}} (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    (G : FinHypergraph S) : P.Hom (sumDom G) (sumCod G) :=
  tensorGensAux interp G.E G.lbl

/-- Compact-closed cup `0 ⟶ k + k` in `CospanFinSetPROP`. -/
def cospanCup (k : ℕ) : CospanFinSetPROP.Hom 0 (k + k) :=
  CospanFinSetPROP.ofCospan Fin.elim0 (Fin.addCases id id)

/-- Compact-closed cap `k + k ⟶ 0` in `CospanFinSetPROP`. -/
def cospanCap (k : ℕ) : CospanFinSetPROP.Hom (k + k) 0 :=
  CospanFinSetPROP.ofCospan (Fin.addCases id id) Fin.elim0

/-- Helper: computing composition of two `CospanFinSetPROP.ofCospan` morphisms from an explicit
vertex pushout `IsPushout`. -/
theorem cospan_comp_of_isPushout {m k₁ n k₂ r p : ℕ}
    (f₁ : Fin m → Fin k₁) (g₁ : Fin n → Fin k₁)
    (f₂ : Fin n → Fin k₂) (g₂ : Fin r → Fin k₂)
    (u₁ : Fin k₁ → Fin p) (u₂ : Fin k₂ → Fin p)
    (hpo : IsPushout g₁ f₂ u₁ u₂) :
    CospanFinSetPROP.comp (CospanFinSetPROP.ofCospan f₁ g₁) (CospanFinSetPROP.ofCospan f₂ g₂) =
      CospanFinSetPROP.ofCospan (u₁ ∘ f₁) (u₂ ∘ g₂) := by
  let f₁' : FinSetPROP.Hom m k₁ := f₁
  let g₁' : FinSetOpPROP.Hom k₁ n := g₁
  let f₂' : FinSetPROP.Hom n k₂ := f₂
  let g₂' : FinSetOpPROP.Hom k₂ r := g₂
  let u₁' : FinSetPROP.Hom k₁ p := u₁
  let u₂' : FinSetOpPROP.Hom p k₂ := u₂
  change cospanDistLaw.compHom (ComposeHom.mk f₁' g₁') (ComposeHom.mk f₂' g₂') =
    ComposeHom.mk (FinSetPROP.comp f₁' u₁') (FinSetOpPROP.comp u₂' g₂')
  rw [DistributiveLaw.compHom_mk]
  dsimp only [cospanDistLaw]
  rw [← mk_eq_cospanSwap_of_isPushout g₁' f₂' u₁' u₂' hpo]
  rfl

/-- Helper: `CospanFinSetPROP.ofCospan` of a bijection `e : Fin m ≃ Fin n` equals
`PermPROP.elimMap CospanFinSetPROP.toPROP e`. -/
theorem cospan_ofPerm {m n : ℕ} (e : Fin m ≃ Fin n) :
    PermPROP.elimMap CospanFinSetPROP.toPROP e =
      CospanFinSetPROP.ofCospan (e : Fin m → Fin n) id := by
  let F : PROPFunctor PermPROP CospanFinSetPROP.toPROP :=
    (PermPROP.elim FinSetPROP).comp CospanFinSetPROP.inl
  have hF : F = PermPROP.elim CospanFinSetPROP.toPROP :=
    PermPROP.elim_unique CospanFinSetPROP.toPROP F
  have h := congrArg (fun G : PROPFunctor PermPROP CospanFinSetPROP.toPROP => G.map e) hF
  change ComposeHom.inl (PermPROP.elimMap FinSetPROP e) =
    PermPROP.elimMap CospanFinSetPROP.toPROP e at h
  rw [permPROP_elim_finSetPROP_map] at h
  exact h.symm

/-- Helper: `homCast` on `CospanFinSetPROP.ofCospan`. -/
theorem cospan_homCast {m₁ m₂ n₁ n₂ k : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : Fin m₁ → Fin k) (g : Fin n₁ → Fin k) :
    homCast (Hom := CospanFinSetPROP.Hom) hm hn (CospanFinSetPROP.ofCospan f g) =
      CospanFinSetPROP.ofCospan (f ∘ Fin.cast hm.symm) (g ∘ Fin.cast hn.symm) := by
  subst hm; subst hn; rfl

/-- Helper: `tensor` of two `CospanFinSetPROP.ofCospan` morphisms. -/
theorem cospan_tensor_ofCospan {m₁ k₁ n₁ m₂ k₂ n₂ : ℕ}
    (f₁ : Fin m₁ → Fin k₁) (g₁ : Fin n₁ → Fin k₁)
    (f₂ : Fin m₂ → Fin k₂) (g₂ : Fin n₂ → Fin k₂) :
    CospanFinSetPROP.tensor (CospanFinSetPROP.ofCospan f₁ g₁) (CospanFinSetPROP.ofCospan f₂ g₂) =
      CospanFinSetPROP.ofCospan (finFunTensor f₁ f₂) (finFunTensor g₁ g₂) := rfl

/-- Helper: `CospanFinSetPROP.id n` as `ofCospan`. -/
theorem cospan_id_eq (n : ℕ) :
    CospanFinSetPROP.id n = CospanFinSetPROP.ofCospan id id := rfl

/-- Helper: `CospanFinSetPROP.braid m n` as `ofCospan`. -/
theorem cospan_braid_eq (m n : ℕ) :
    CospanFinSetPROP.braid m n =
      CospanFinSetPROP.ofCospan (finEquivBraid m n : Fin (m + n) → Fin (n + m)) id := rfl

/-- Snake identity in `CospanFinSetPROP`: `(id k ⊗ cup k) ≫ (cap k ⊗ id k) = id k`. -/
theorem cospan_snake (k : ℕ) :
    CospanFinSetPROP.comp
      (homCast (Nat.add_zero k) rfl
        (CospanFinSetPROP.tensor (CospanFinSetPROP.id k) (cospanCup k)))
      (homCast (Nat.add_assoc k k k) (Nat.zero_add k)
        (CospanFinSetPROP.tensor (cospanCap k) (CospanFinSetPROP.id k))) =
      CospanFinSetPROP.id k := by
  have h1 : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_zero k) rfl
      (CospanFinSetPROP.tensor (CospanFinSetPROP.id k) (cospanCup k)) =
      CospanFinSetPROP.ofCospan (Fin.castAdd k)
        (Fin.addCases (Fin.castAdd k) (Fin.addCases (Fin.natAdd k) (Fin.natAdd k))) := by
    rw [cospan_id_eq, cospanCup, cospan_tensor_ofCospan, cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (k + k))) ?_ ?_
    · intro i
      apply Fin.ext
      simp [finFunTensor_apply_val, i.isLt]
    · intro j
      dsimp only [Equiv.refl_apply, Function.comp_apply, Fin.cast_eq_self]
      refine Fin.addCases (fun a => ?_) (fun bc => ?_) j
      · rw [finFunTensor_apply_castAdd, Fin.addCases_left]; rfl
      · refine Fin.addCases (fun b => ?_) (fun c => ?_) bc
        · rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]
          rfl
        · rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
          rfl
  have h2 : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_assoc k k k) (Nat.zero_add k)
      (CospanFinSetPROP.tensor (cospanCap k) (CospanFinSetPROP.id k)) =
      CospanFinSetPROP.ofCospan
        (Fin.addCases (Fin.castAdd k) (Fin.addCases (Fin.castAdd k) (Fin.natAdd k)))
        (Fin.natAdd k) := by
    rw [cospan_id_eq, cospanCap, cospan_tensor_ofCospan, cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (k + k))) ?_ ?_
    · intro i
      dsimp only [Equiv.refl_apply, Function.comp_apply]
      refine Fin.addCases (fun a => ?_) (fun bc => ?_) i
      · apply Fin.ext
        simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.addCases_left]
        have hlt : a.val < k + k := by omega
        simp only [hlt, ↓reduceDIte]
        have : (⟨a.val, hlt⟩ : Fin (k + k)) = Fin.castAdd k a := by apply Fin.ext; rfl
        rw [this]; simp
      · refine Fin.addCases (fun b => ?_) (fun c => ?_) bc
        · apply Fin.ext
          simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
            Fin.addCases_right, Fin.addCases_left]
          have hlt : k + b.val < k + k := by omega
          simp only [hlt, ↓reduceDIte]
          have : (⟨k + b.val, hlt⟩ : Fin (k + k)) = Fin.natAdd k b := by apply Fin.ext; rfl
          rw [this, Fin.addCases_right]; rfl
        · apply Fin.ext
          simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_natAdd,
            Fin.addCases_right, id_eq]
          have hnot : ¬ (k + (k + c.val) < k + k) := by omega
          simp only [hnot, ↓reduceDIte]
          omega
    · intro j
      apply Fin.ext
      simp [finFunTensor_apply_val, Nat.add_comm]
  rw [h1, h2]
  have hpo : IsPushout
      (Fin.addCases (Fin.castAdd k) (Fin.addCases (Fin.natAdd k) (Fin.natAdd k)))
      (Fin.addCases (Fin.castAdd k) (Fin.addCases (Fin.castAdd k) (Fin.natAdd k)))
      (Fin.addCases id id) (Fin.addCases id id) := by
    refine ⟨fun x => ?_, ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun bc => ?_) x
      · simp only [Fin.addCases_left, id_eq]
      · refine Fin.addCases (fun b => ?_) (fun c => ?_) bc
        · simp only [Fin.addCases_right, Fin.addCases_left, id_eq]
        · simp only [Fin.addCases_right, id_eq]
    · intro s u v huv
      have h0 : ∀ a : Fin k, u (Fin.castAdd k a) = v (Fin.castAdd k a) := fun a => by
        simpa only [Fin.addCases_left, id_eq] using huv (Fin.castAdd (k + k) a)
      have h1' : ∀ b : Fin k, u (Fin.natAdd k b) = v (Fin.castAdd k b) := fun b => by
        simpa only [Fin.addCases_right, Fin.addCases_left, id_eq] using
          huv (Fin.natAdd k (Fin.castAdd k b))
      have h2' : ∀ c : Fin k, u (Fin.natAdd k c) = v (Fin.natAdd k c) := fun c => by
        simpa only [Fin.addCases_right, id_eq] using huv (Fin.natAdd k (Fin.natAdd k c))
      refine ⟨fun x => u (Fin.castAdd k x), ⟨?_, ?_⟩, ?_⟩
      · intro i; refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp only [Fin.addCases_left, id_eq]
        · simp only [Fin.addCases_right, id_eq]
          exact ((h1' b).trans (h0 b).symm).symm
      · intro j; refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · simp only [Fin.addCases_left, id_eq]
          exact h0 a
        · simp only [Fin.addCases_right, id_eq]
          exact (h0 b).trans ((h1' b).symm.trans (h2' b))
      · intro h ⟨hl, _⟩
        funext x
        simpa only [Fin.addCases_left, id_eq] using hl (Fin.castAdd k x)
  rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
  refine cospan_sound (Equiv.refl (Fin k))
    (fun i => by dsimp only [Equiv.refl_apply, Function.comp_apply]; rw [Fin.addCases_left]; rfl)
    (fun j => by dsimp only [Equiv.refl_apply, Function.comp_apply]; rw [Fin.addCases_right]; rfl)

/-! #### Auxiliary Lemmas for `tensorGens` -/

private theorem tensorGensAux_congr {P : PROP.{u}}
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    {E : ℕ} {lbl₁ lbl₂ : Fin E → SigLabel S} (h : lbl₁ = lbl₂) :
    tensorGensAux interp E lbl₁ =
      homCast (congrArg (fun l => FinSetPROP.sumFin E (fun e => (l e).dom)) h.symm)
        (congrArg (fun l => FinSetPROP.sumFin E (fun e => (l e).cod)) h.symm)
        (tensorGensAux interp E lbl₂) := by
  subst h; rfl

theorem tensorGensAux_add {P : PROP.{u}} (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    (a b : ℕ) (lbl : Fin (a + b) → SigLabel S) :
    tensorGensAux interp (a + b) lbl =
      homCast (FinSetPROP.sumFin_add a b (fun e => (lbl e).dom)).symm
        (FinSetPROP.sumFin_add a b (fun e => (lbl e).cod)).symm
        (P.tensor (tensorGensAux interp a (fun i => lbl (Fin.castAdd b i)))
          (tensorGensAux interp b (fun j => lbl (Fin.natAdd a j)))) := by
  induction b with
  | zero =>
    have hz := P.tensor_zero_right (tensorGensAux interp a (fun i => lbl (Fin.castAdd 0 i)))
    rw [homCast_eq_iff] at hz
    change tensorGensAux interp a lbl =
      homCast (Nat.add_zero _) (Nat.add_zero _)
        (P.tensor (tensorGensAux interp a (fun i => lbl (Fin.castAdd 0 i))) (P.id 0))
    rw [hz, homCast_trans, homCast_rfl]
    rfl
  | succ b ih =>
    have hL : (fun i : Fin a => lbl (Fin.castAdd b i).castSucc) =
        (fun i : Fin a => lbl (Fin.castAdd (b + 1) i)) := by funext i; rfl
    have hR : (fun j : Fin b => lbl (Fin.natAdd a j).castSucc) =
        (fun j : Fin b => lbl (Fin.natAdd a j.castSucc)) := by funext j; rfl
    have hlast : lbl (Fin.last (a + b)) = lbl (Fin.natAdd a (Fin.last b)) := by congr 1
    have hgen : interp (lbl (Fin.last (a + b))).gen =
        homCast (congrArg SigLabel.dom hlast.symm) (congrArg SigLabel.cod hlast.symm)
          (interp (lbl (Fin.natAdd a (Fin.last b))).gen) := by
      cases hlast; rfl
    have h1 : tensorGensAux interp (a + b) (fun k => lbl k.castSucc) =
        homCast
          (by rw [FinSetPROP.sumFin_add]; rfl)
          (by rw [FinSetPROP.sumFin_add]; rfl)
          (P.tensor (tensorGensAux interp a (fun i => lbl (Fin.castAdd (b + 1) i)))
            (tensorGensAux interp b (fun j => lbl (Fin.natAdd a j.castSucc)))) := by
      rw [ih (fun k => lbl k.castSucc), tensorGensAux_congr interp hL,
        tensorGensAux_congr interp hR, PermPROP.homCast_tensor, homCast_trans]
    change P.tensor (tensorGensAux interp (a + b) (fun k => lbl k.castSucc))
        (interp (lbl (Fin.last (a + b))).gen) =
      homCast (FinSetPROP.sumFin_add a (b + 1) (fun e => (lbl e).dom)).symm
        (FinSetPROP.sumFin_add a (b + 1) (fun e => (lbl e).cod)).symm
        (P.tensor (tensorGensAux interp a (fun i => lbl (Fin.castAdd (b + 1) i)))
          (P.tensor (tensorGensAux interp b (fun j => lbl (Fin.natAdd a j.castSucc)))
            (interp (lbl (Fin.natAdd a (Fin.last b))).gen)))
    rw [h1, hgen, PermPROP.homCast_tensor, PermPROP.tensor_assoc_symm, homCast_trans]
    rfl

/-- `tensorGens` on `disjUnion G₁ G₂` is `tensorGens G₁ ⊗ tensorGens G₂` up to `homCast`. -/
theorem tensorGens_disjUnion {P : PROP.{u}} (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    (G₁ G₂ : FinHypergraph S) :
    tensorGens interp (FinHypergraph.disjUnion G₁ G₂) =
      homCast
        (by
          unfold sumDom
          rw [FinSetPROP.sumFin_add G₁.E G₂.E]
          congr 1 <;> (congr 1; funext e; simp [FinHypergraph.disjUnion_lbl_castAdd,
            FinHypergraph.disjUnion_lbl_natAdd]))
        (by
          unfold sumCod
          rw [FinSetPROP.sumFin_add G₁.E G₂.E]
          congr 1 <;> (congr 1; funext e; simp [FinHypergraph.disjUnion_lbl_castAdd,
            FinHypergraph.disjUnion_lbl_natAdd]))
        (P.tensor (tensorGens interp G₁) (tensorGens interp G₂)) := by
  unfold tensorGens
  rw [tensorGensAux_add interp G₁.E G₂.E (FinHypergraph.disjUnion G₁ G₂).lbl]
  have h1 : (fun i : Fin G₁.E => (FinHypergraph.disjUnion G₁ G₂).lbl (Fin.castAdd G₂.E i)) =
      G₁.lbl := funext (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂)
  have h2 : (fun j : Fin G₂.E => (FinHypergraph.disjUnion G₁ G₂).lbl (Fin.natAdd G₁.E j)) =
      G₂.lbl := funext (FinHypergraph.disjUnion_lbl_natAdd G₁ G₂)
  rw [tensorGensAux_congr interp h1, tensorGensAux_congr interp h2, PermPROP.homCast_tensor,
    homCast_trans]

/-- Port bijection induced by permuting blocks by `e : Fin E₁ ≃ Fin E₂`. -/
def portPermEquiv {E₁ E₂ : ℕ} (e : Fin E₁ ≃ Fin E₂)
    (d₁ : Fin E₁ → ℕ) (d₂ : Fin E₂ → ℕ) (hd : ∀ x : Fin E₁, d₂ (e x) = d₁ x) :
    Fin (FinSetPROP.sumFin E₁ d₁) ≃ Fin (FinSetPROP.sumFin E₂ d₂) :=
  ((FinSetPROP.finSigmaEquiv E₁ d₁).symm.trans
    (Equiv.sigmaCongr e (fun x => finCongr (hd x).symm))).trans
      (FinSetPROP.finSigmaEquiv E₂ d₂)

theorem portPermEquiv_apply_sigma {E₁ E₂ : ℕ} (e : Fin E₁ ≃ Fin E₂)
    (d₁ : Fin E₁ → ℕ) (d₂ : Fin E₂ → ℕ) (hd : ∀ x : Fin E₁, d₂ (e x) = d₁ x)
    (x : Fin E₁) (t : Fin (d₁ x)) :
    portPermEquiv e d₁ d₂ hd (FinSetPROP.finSigmaEquiv E₁ d₁ ⟨x, t⟩) =
      FinSetPROP.finSigmaEquiv E₂ d₂ ⟨e x, Fin.cast (hd x).symm t⟩ := by
  dsimp only [portPermEquiv, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  rfl

private theorem sumFin_two (g : Fin (1 + 1) → ℕ) :
    FinSetPROP.sumFin (1 + 1) g = g (Fin.castAdd 1 0) + g (Fin.natAdd 1 0) := by
  change (0 + g 0) + g (Fin.last 1) = g (Fin.castAdd 1 0) + g (Fin.natAdd 1 0)
  rw [Nat.zero_add]
  rfl

private theorem adjSwap_arith (sL a₀ a₁ L R t : ℕ)
    (h : (L = sL + a₁ ∧ R = sL ∧ t < a₀) ∨
         (L = sL ∧ R = sL + a₀ ∧ t < a₁) ∨
         (L = R ∧ R + t < sL) ∨
         (L = R ∧ sL + (a₀ + a₁) ≤ R)) :
    L + t =
      if R + t < sL + (a₀ + a₁) then
        if R + t < sL then R + t
        else sL + (if R + t - sL < a₀ then a₁ + (R + t - sL) else (R + t - sL) - a₀)
      else (sL + (a₁ + a₀)) + ((R + t) - (sL + (a₀ + a₁))) := by
  rcases h with ⟨rfl, rfl, ht⟩ | ⟨rfl, rfl, ht⟩ | ⟨rfl, hlt⟩ | ⟨rfl, hge⟩ <;>
    split_ifs <;> omega

/-- Adjacent swap naturality for `tensorGensAux`. -/
private theorem tensorGensAux_adjSwap {P : PROP.{u}}
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    {E : ℕ} (lbl : Fin E → SigLabel S) (i : ℕ) (hi : i + 1 < E) :
    let sw := PermPROP.adjSwapPerm E i hi
    let lbl' := lbl ∘ sw.symm
    let pDom := portPermEquiv sw (fun e => (lbl e).dom) (fun e => (lbl' e).dom)
      (fun x => by simp [lbl'])
    let pCod := portPermEquiv sw (fun e => (lbl e).cod) (fun e => (lbl' e).cod)
      (fun x => by simp [lbl'])
    P.comp (tensorGensAux interp E lbl) (PermPROP.elimMap P pCod) =
      P.comp (PermPROP.elimMap P pDom) (tensorGensAux interp E lbl') := by
  intro sw lbl' pDom pCod
  generalize hb : E - (i + 2) = b
  have hE : (i + (1 + 1)) + b = E := by omega
  subst hE
  let lblL : Fin i → SigLabel S := fun k => lbl (Fin.castAdd b (Fin.castAdd (1 + 1) k))
  let g₀ : SigLabel S := lbl (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)))
  let g₁ : SigLabel S := lbl (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)))
  let lblR : Fin b → SigLabel S := fun k => lbl (Fin.natAdd (i + (1 + 1)) k)
  have hsplit : ∀ (f : Fin ((i + (1 + 1)) + b) → SigLabel S),
      tensorGensAux interp ((i + (1 + 1)) + b) f =
        homCast
          (by rw [FinSetPROP.sumFin_add (i + (1 + 1)) b, FinSetPROP.sumFin_add i (1 + 1),
            sumFin_two])
          (by rw [FinSetPROP.sumFin_add (i + (1 + 1)) b, FinSetPROP.sumFin_add i (1 + 1),
            sumFin_two])
          (P.tensor
            (P.tensor
              (tensorGensAux interp i (fun k => f (Fin.castAdd b (Fin.castAdd (1 + 1) k))))
              (P.tensor (interp (f (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)))).gen)
                (interp (f (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)))).gen)))
            (tensorGensAux interp b (fun k => f (Fin.natAdd (i + (1 + 1)) k)))) := by
    intro f
    rw [tensorGensAux_add interp (i + (1 + 1)) b f,
      tensorGensAux_add interp i (1 + 1) (fun k => f (Fin.castAdd b k))]
    have h2 : tensorGensAux interp (1 + 1)
        (fun k => f (Fin.castAdd b (Fin.natAdd i k))) =
        homCast (sumFin_two (fun k => (f (Fin.castAdd b (Fin.natAdd i k))).dom)).symm
          (sumFin_two (fun k => (f (Fin.castAdd b (Fin.natAdd i k))).cod)).symm
          (P.tensor (interp (f (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)))).gen)
            (interp (f (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)))).gen)) := by
      change P.tensor (P.tensor (P.id 0) (interp (f (Fin.castAdd b (Fin.natAdd i 0))).gen))
        (interp (f (Fin.castAdd b (Fin.natAdd i (Fin.last 1)))).gen) = _
      have hz := P.tensor_zero_left (interp (f (Fin.castAdd b (Fin.natAdd i 0))).gen)
      rw [homCast_eq_iff] at hz
      rw [hz, PermPROP.homCast_tensor_left]
      rfl
    rw [h2, PermPROP.homCast_tensor_right, homCast_trans, PermPROP.homCast_tensor_left,
      homCast_trans]
  have hsw_L : ∀ k : Fin i, sw.symm (Fin.castAdd b (Fin.castAdd (1 + 1) k)) =
      Fin.castAdd b (Fin.castAdd (1 + 1) k) := fun k => by
    apply sw.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    rw [PermPROP.adjSwapPerm_apply_val]; simp only [Fin.val_castAdd]; split_ifs <;> omega
  have hsw_R : ∀ k : Fin b, sw.symm (Fin.natAdd (i + (1 + 1)) k) =
      Fin.natAdd (i + (1 + 1)) k := fun k => by
    apply sw.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    rw [PermPROP.adjSwapPerm_apply_val]; simp only [Fin.val_natAdd]; split_ifs <;> omega
  have hsw_0 : sw.symm (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0))) =
      Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)) := by
    apply sw.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    rw [PermPROP.adjSwapPerm_apply_val]; simp
  have hsw_1 : sw.symm (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0))) =
      Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)) := by
    apply sw.injective; rw [Equiv.apply_symm_apply]; apply Fin.ext
    rw [PermPROP.adjSwapPerm_apply_val]; simp
  have hL' : (fun k : Fin i => lbl' (Fin.castAdd b (Fin.castAdd (1 + 1) k))) = lblL := by
    funext k; dsimp only [lbl', lblL, Function.comp_apply]; rw [hsw_L]
  have hR' : (fun k : Fin b => lbl' (Fin.natAdd (i + (1 + 1)) k)) = lblR := by
    funext k; dsimp only [lbl', lblR, Function.comp_apply]; rw [hsw_R]
  have hg0' : lbl' (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0))) = g₁ := by
    dsimp only [lbl', g₁, Function.comp_apply]; rw [hsw_0]
  have hg1' : lbl' (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0))) = g₀ := by
    dsimp only [lbl', g₀, Function.comp_apply]; rw [hsw_1]
  have hport : ∀ (ar : SigLabel S → ℕ),
      let d := fun e => ar (lbl e)
      let d' := fun e => ar (lbl' e)
      let sL := FinSetPROP.sumFin i (fun k => ar (lblL k))
      let sR := FinSetPROP.sumFin b (fun k => ar (lblR k))
      let hd : sL + (ar g₀ + ar g₁) + sR = FinSetPROP.sumFin ((i + (1 + 1)) + b) d := by
        rw [FinSetPROP.sumFin_add (i + (1 + 1)) b, FinSetPROP.sumFin_add i (1 + 1), sumFin_two]
      let hd' : sL + (ar g₁ + ar g₀) + sR = FinSetPROP.sumFin ((i + (1 + 1)) + b) d' := by
        rw [FinSetPROP.sumFin_add (i + (1 + 1)) b, FinSetPROP.sumFin_add i (1 + 1), sumFin_two]
        have h1 : (fun k : Fin i => ar (lbl' (Fin.castAdd b (Fin.castAdd (1 + 1) k)))) =
            fun k => ar (lblL k) := funext fun k => congrArg ar (congrFun hL' k)
        have h2 : (fun k : Fin b => ar (lbl' (Fin.natAdd (i + (1 + 1)) k))) =
            fun k => ar (lblR k) := funext fun k => congrArg ar (congrFun hR' k)
        change sL + (ar g₁ + ar g₀) + sR =
          (FinSetPROP.sumFin i (fun k => ar (lbl' (Fin.castAdd b (Fin.castAdd (1 + 1) k)))) +
            (ar (lbl' (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)))) +
             ar (lbl' (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)))))) +
          FinSetPROP.sumFin b (fun k => ar (lbl' (Fin.natAdd (i + (1 + 1)) k)))
        rw [h1, h2, hg0', hg1']
      PermPROP.elimMap P (portPermEquiv sw d d' (fun x => by simp [d, d', lbl'])) =
        homCast hd hd'
          (P.tensor (P.tensor (P.id sL) (P.braid (ar g₀) (ar g₁))) (P.id sR)) := by
    intro ar d d' sL sR hd hd'
    rw [← permElimMap_refl P sL, ← permElimMap_braid P (ar g₀) (ar g₁),
      ← permElimMap_refl P sR, ← permElimMap_tensor, ← permElimMap_tensor]
    let σ : PermPROP.Hom (sL + (ar g₀ + ar g₁) + sR) (sL + (ar g₁ + ar g₀) + sR) :=
      finEquivTensor (finEquivTensor (Equiv.refl (Fin sL)) (finEquivBraid (ar g₀) (ar g₁)))
        (Equiv.refl (Fin sR))
    change (PermPROP.elim P).map _ = homCast hd hd' ((PermPROP.elim P).map σ)
    rw [← (PermPROP.elim P).map_homCast]
    congr 1
    apply Equiv.ext
    intro x
    obtain ⟨⟨e, t⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv ((i + (1 + 1)) + b) d).surjective x
    have hcast_eq : ∀ {a₁ a₂ b₁ b₂} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (f : Fin a₁ ≃ Fin b₁) (z : Fin a₂),
        Equiv.toFun (homCast (Hom := PermPROP.Hom) ha hb f) z =
          Fin.cast hb (f (Fin.cast ha.symm z)) := by
      rintro _ _ _ _ rfl rfl f z; rfl
    change (portPermEquiv sw d d' _) _ = Equiv.toFun (homCast (Hom := PermPROP.Hom) hd hd' σ) _
    rw [portPermEquiv_apply_sigma, hcast_eq]
    have hval_sigma : ∀ (n : ℕ) (f : Fin n → ℕ) (k : Fin n) (u : Fin (f k)),
        (FinSetPROP.finSigmaEquiv n f ⟨k, u⟩).val =
          FinSetPROP.sumFin k.val (fun j => f ⟨j.val, by omega⟩) + u.val := by
      intro n f k u
      induction n with
      | zero => exact k.elim0
      | succ n ihn =>
        revert u
        refine Fin.lastCases (fun u => ?_) (fun k' u => ?_) k
        · rw [FinSetPROP.finSigmaEquiv_succ_natAdd, Fin.val_natAdd]
          rfl
        · rw [FinSetPROP.finSigmaEquiv_succ_castAdd, Fin.val_castAdd]
          exact ihn (fun j => f j.castSucc) k' u
    apply Fin.ext
    simp only [Fin.val_cast, hval_sigma, finEquivTensor_apply_val, finEquivBraid_apply_val,
      Equiv.refl_apply]
    have hsw_val := PermPROP.adjSwapPerm_apply_val hi e
    have hsum_eq_lt : ∀ (m : ℕ) (hm : m ≤ i),
        FinSetPROP.sumFin m (fun j => d' ⟨j.val, by omega⟩) =
        FinSetPROP.sumFin m (fun j => d ⟨j.val, by omega⟩) := by
      intro m hm
      congr 1; funext j
      dsimp only [d, d', lbl', Function.comp_apply]
      have hje := hsw_L ⟨j.val, by omega⟩
      have hcast : (⟨j.val, by omega⟩ : Fin ((i + (1 + 1)) + b)) =
          Fin.castAdd b (Fin.castAdd (1 + 1) ⟨j.val, by omega⟩) := by apply Fin.ext; rfl
      rw [hcast, hje]
    have hsum_i : FinSetPROP.sumFin i (fun j => d ⟨j.val, by omega⟩) = sL := rfl
    have hsum_i' : FinSetPROP.sumFin i (fun j => d' ⟨j.val, by omega⟩) = sL :=
      (hsum_eq_lt i le_rfl).trans hsum_i
    have hsum_i1 : FinSetPROP.sumFin (i + 1) (fun j => d ⟨j.val, by omega⟩) = sL + ar g₀ := by
      change FinSetPROP.sumFin i (fun j => d ⟨j.val, by omega⟩) + d ⟨i, by omega⟩ = sL + ar g₀
      rw [hsum_i]; rfl
    have hsum_i1' : FinSetPROP.sumFin (i + 1) (fun j => d' ⟨j.val, by omega⟩) = sL + ar g₁ := by
      change FinSetPROP.sumFin i (fun j => d' ⟨j.val, by omega⟩) + d' ⟨i, by omega⟩ = sL + ar g₁
      rw [hsum_i']
      congr 1
      exact congrArg ar hg0'
    have hsum_i2 : FinSetPROP.sumFin (i + 2) (fun j => d ⟨j.val, by omega⟩) =
        sL + ar g₀ + ar g₁ := by
      change FinSetPROP.sumFin (i + 1) (fun j => d ⟨j.val, by omega⟩) + d ⟨i + 1, by omega⟩ = _
      rw [hsum_i1]; rfl
    have hsum_i2' : FinSetPROP.sumFin (i + 2) (fun j => d' ⟨j.val, by omega⟩) =
        sL + ar g₁ + ar g₀ := by
      change FinSetPROP.sumFin (i + 1) (fun j => d' ⟨j.val, by omega⟩) + d' ⟨i + 1, by omega⟩ = _
      rw [hsum_i1']
      congr 1
      exact congrArg ar hg1'
    have hsum_congr : ∀ {f : Fin ((i + (1 + 1)) + b) → ℕ} {a₁ a₂ : ℕ}
        (h : a₁ = a₂) (ha₁ : a₁ ≤ (i + (1 + 1)) + b) (ha₂ : a₂ ≤ (i + (1 + 1)) + b),
        FinSetPROP.sumFin a₁ (fun j => f ⟨j.val, by omega⟩) =
        FinSetPROP.sumFin a₂ (fun j => f ⟨j.val, by omega⟩) := by
      rintro f a₁ _ rfl _ _; rfl
    have hsum_gt : ∀ (m : ℕ) (hm1 : i + 2 ≤ m) (hm2 : m ≤ (i + (1 + 1)) + b),
        FinSetPROP.sumFin m (fun j => d' ⟨j.val, by omega⟩) =
        FinSetPROP.sumFin m (fun j => d ⟨j.val, by omega⟩) := by
      intro m hm1 hm2
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm1
      induction r with
      | zero =>
        change FinSetPROP.sumFin (i + 2) _ = FinSetPROP.sumFin (i + 2) _
        rw [hsum_i2', hsum_i2]; omega
      | succ r ihr =>
        change FinSetPROP.sumFin (i + 2 + r) (fun j => d' ⟨j.val, by omega⟩) +
            d' ⟨i + 2 + r, by omega⟩ =
          FinSetPROP.sumFin (i + 2 + r) (fun j => d ⟨j.val, by omega⟩) +
            d ⟨i + 2 + r, by omega⟩
        rw [ihr (by omega) (by omega)]
        congr 1
        dsimp only [d, d', lbl', Function.comp_apply]
        have hre := hsw_R ⟨r, by omega⟩
        have hcast : (⟨i + 2 + r, by omega⟩ : Fin ((i + (1 + 1)) + b)) =
            Fin.natAdd (i + (1 + 1)) ⟨r, by omega⟩ := by apply Fin.ext; simp
        rw [hcast, hre]
    have hsum_lt_sL : ∀ (e0 : Fin ((i + (1 + 1)) + b)) (he : e0.val < i) (u : Fin (d e0)),
        FinSetPROP.sumFin e0.val (fun j => d ⟨j.val, by omega⟩) + u.val < sL := by
      intro e0 he u
      have hmono : ∀ (a c : ℕ) (hac : a + 1 ≤ c) (hc : c ≤ i),
          FinSetPROP.sumFin a (fun j => d ⟨j.val, by omega⟩) + d ⟨a, by omega⟩ ≤
          FinSetPROP.sumFin c (fun j => d ⟨j.val, by omega⟩) := by
        intro a c hac hc
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hac
        induction r with
        | zero => exact le_rfl
        | succ r ihr => exact le_trans (ihr (by omega) (by omega)) (Nat.le_add_right _ _)
      have hle := hmono e0.val i (by omega) le_rfl
      rw [hsum_i] at hle
      have hu : u.val < d ⟨e0.val, by omega⟩ := u.isLt
      omega
    have hsum_ge_i2 : ∀ (e0 : Fin ((i + (1 + 1)) + b)) (he : i + 2 ≤ e0.val),
        sL + (ar g₀ + ar g₁) ≤ FinSetPROP.sumFin e0.val (fun j => d ⟨j.val, by omega⟩) := by
      have hmono : ∀ (m : ℕ) (hm1 : i + 2 ≤ m) (hm2 : m ≤ (i + (1 + 1)) + b),
          sL + (ar g₀ + ar g₁) ≤ FinSetPROP.sumFin m (fun j => d ⟨j.val, by omega⟩) := by
        intro m hm1 hm2
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm1
        induction r with
        | zero =>
          change _ ≤ FinSetPROP.sumFin (i + 2) _
          rw [hsum_i2]; omega
        | succ r ihr => exact le_trans (ihr (by omega) (by omega)) (Nat.le_add_right _ _)
      intro e0 he
      exact hmono e0.val he (by omega)
    suffices hgoal : ∀ (L R : ℕ),
        L = FinSetPROP.sumFin (sw e).val (fun j => d' ⟨j.val, by omega⟩) →
        R = FinSetPROP.sumFin e.val (fun j => d ⟨j.val, by omega⟩) →
        L + t.val =
          if R + t.val < sL + (ar g₀ + ar g₁) then
            if R + t.val < sL then R + t.val
            else sL + (if R + t.val - sL < ar g₀ then ar g₁ + (R + t.val - sL)
              else (R + t.val - sL) - ar g₀)
          else (sL + (ar g₁ + ar g₀)) + ((R + t.val) - (sL + (ar g₀ + ar g₁))) from
      hgoal _ _ rfl rfl
    intro L R hL hR
    apply adjSwap_arith sL (ar g₀) (ar g₁) L R t.val
    by_cases he1 : e.val = i
    · have hsw_e : (sw e).val = i + 1 := by dsimp only [sw]; simp [hsw_val, he1]
      have hdt : t.val < ar g₀ := by
        have ht := t.isLt
        have hde : d e = ar g₀ := by
          have heq : e = Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)) := by
            apply Fin.ext; simp [he1]
          rw [heq]
        omega
      exact Or.inl ⟨hL.trans ((hsum_congr (f := d') hsw_e (by omega) (by omega)).trans hsum_i1'),
        hR.trans ((hsum_congr (f := d) he1 (by omega) (by omega)).trans hsum_i), hdt⟩
    · by_cases he2 : e.val = i + 1
      · have hsw_e : (sw e).val = i := by dsimp only [sw]; simp [hsw_val, he2]
        have hdt : t.val < ar g₁ := by
          have ht := t.isLt
          have hde : d e = ar g₁ := by
            have heq : e = Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)) := by
              apply Fin.ext; simp [he2]
            rw [heq]
          omega
        exact Or.inr (Or.inl
          ⟨hL.trans ((hsum_congr (f := d') hsw_e (by omega) (by omega)).trans hsum_i'),
          hR.trans ((hsum_congr (f := d) he2 (by omega) (by omega)).trans hsum_i1), hdt⟩)
      · have hsw_e : (sw e).val = e.val := by dsimp only [sw]; simp [hsw_val, he1, he2]
        have h1 : L = FinSetPROP.sumFin e.val (fun j => d' ⟨j.val, by omega⟩) :=
          hL.trans (hsum_congr (f := d') hsw_e (by omega) (by omega))
        by_cases hlt : e.val < i
        · exact Or.inr (Or.inr (Or.inl ⟨h1.trans ((hsum_eq_lt e.val (by omega)).trans hR.symm),
            by rw [hR]; exact hsum_lt_sL e hlt t⟩))
        · have hge : i + 2 ≤ e.val := by omega
          exact Or.inr (Or.inr (Or.inr ⟨h1.trans ((hsum_gt e.val hge (by omega)).trans hR.symm),
            by rw [hR]; exact hsum_ge_i2 e hge⟩))
  rw [hsplit lbl, hsplit lbl', hport SigLabel.dom, hport SigLabel.cod]
  have hgenEq : ∀ (x y : SigLabel S) (h : x = y),
      interp x.gen =
        homCast (congrArg SigLabel.dom h.symm) (congrArg SigLabel.cod h.symm) (interp y.gen) := by
    rintro x _ rfl; rfl
  have hmid' : P.tensor (interp (lbl' (Fin.castAdd b (Fin.natAdd i (Fin.castAdd 1 0)))).gen)
      (interp (lbl' (Fin.castAdd b (Fin.natAdd i (Fin.natAdd 1 0)))).gen) =
      homCast
        (congrArg₂ (· + ·) (congrArg SigLabel.dom hg0'.symm) (congrArg SigLabel.dom hg1'.symm))
        (congrArg₂ (· + ·) (congrArg SigLabel.cod hg0'.symm) (congrArg SigLabel.cod hg1'.symm))
        (P.tensor (interp g₁.gen) (interp g₀.gen)) := by
    rw [hgenEq _ _ hg0', hgenEq _ _ hg1', PermPROP.homCast_tensor]
  rw [tensorGensAux_congr interp hL', tensorGensAux_congr interp hR', hmid',
    PermPROP.homCast_tensor, PermPROP.homCast_tensor, homCast_trans]
  rw [PermPROP.homCast_comp, PermPROP.homCast_comp]
  congr 1
  rw [P.tensor_comp, P.tensor_comp, P.tensor_comp, P.tensor_comp,
    P.comp_id, P.id_comp, P.comp_id, P.id_comp, P.braid_natural]

private theorem tensorGensAux_perm {P : PROP.{u}}
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    {E : ℕ} (lbl₁ lbl₂ : Fin E → SigLabel S) (e : Equiv.Perm (Fin E))
    (hlbl : ∀ x : Fin E, lbl₂ (e x) = lbl₁ x) :
    let pDom := portPermEquiv e (fun x => (lbl₁ x).dom) (fun y => (lbl₂ y).dom)
      (fun x => congrArg SigLabel.dom (hlbl x))
    let pCod := portPermEquiv e (fun x => (lbl₁ x).cod) (fun y => (lbl₂ y).cod)
      (fun x => congrArg SigLabel.cod (hlbl x))
    P.comp (tensorGensAux interp E lbl₁) (PermPROP.elimMap P pCod) =
      P.comp (PermPROP.elimMap P pDom) (tensorGensAux interp E lbl₂) := by
  have hlbl₂ : lbl₂ = lbl₁ ∘ e.symm := by
    funext y
    have h := hlbl (e.symm y)
    simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h
  subst hlbl₂
  refine PermPROP.perm_induction_adjSwap
    (fun (σ : Equiv.Perm (Fin E)) =>
      P.comp (tensorGensAux interp E lbl₁)
        (PermPROP.elimMap P (portPermEquiv σ (fun x => (lbl₁ x).cod)
          (fun y => ((lbl₁ ∘ σ.symm) y).cod) (fun x => by simp))) =
      P.comp (PermPROP.elimMap P (portPermEquiv σ (fun x => (lbl₁ x).dom)
          (fun y => ((lbl₁ ∘ σ.symm) y).dom) (fun x => by simp)))
        (tensorGensAux interp E (lbl₁ ∘ σ.symm)))
    ?_ ?_ e
  · have h1 : portPermEquiv (Equiv.refl (Fin E)) (fun x => (lbl₁ x).cod)
        (fun y => ((lbl₁ ∘ (Equiv.refl (Fin E)).symm) y).cod) (fun x => by simp) =
        Equiv.refl _ := by
      apply Equiv.ext; intro x
      obtain ⟨⟨a, t⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv E _).surjective x
      dsimp only [portPermEquiv, Equiv.trans_apply, Equiv.refl_apply]
      rw [Equiv.symm_apply_apply]; rfl
    have h2 : portPermEquiv (Equiv.refl (Fin E)) (fun x => (lbl₁ x).dom)
        (fun y => ((lbl₁ ∘ (Equiv.refl (Fin E)).symm) y).dom) (fun x => by simp) =
        Equiv.refl _ := by
      apply Equiv.ext; intro x
      obtain ⟨⟨a, t⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv E _).surjective x
      dsimp only [portPermEquiv, Equiv.trans_apply, Equiv.refl_apply]
      rw [Equiv.symm_apply_apply]; rfl
    rw [h1, h2]
    change P.comp (tensorGensAux interp E lbl₁)
        (PermPROP.elimMap P (Equiv.refl (Fin (FinSetPROP.sumFin E (fun x => (lbl₁ x).cod))))) =
      P.comp (PermPROP.elimMap P (Equiv.refl (Fin (FinSetPROP.sumFin E (fun x => (lbl₁ x).dom)))))
        (tensorGensAux interp E lbl₁)
    rw [permElimMap_refl, permElimMap_refl, P.comp_id, P.id_comp]
  · intro τ i hi ih
    let sw := PermPROP.adjSwapPerm E i hi
    have hcomp_p : ∀ (ar : SigLabel S → ℕ),
        portPermEquiv (τ.trans sw) (fun x => ar (lbl₁ x))
          (fun y => ar (((lbl₁ ∘ τ.symm) ∘ sw.symm) y)) (fun x => by simp) =
        (portPermEquiv τ (fun x => ar (lbl₁ x))
          (fun y => ar ((lbl₁ ∘ τ.symm) y)) (fun x => by simp)).trans
        (portPermEquiv sw (fun x => ar ((lbl₁ ∘ τ.symm) x))
          (fun y => ar (((lbl₁ ∘ τ.symm) ∘ sw.symm) y)) (fun x => by simp)) := by
      intro ar
      apply Equiv.ext; intro x
      obtain ⟨⟨a, t⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv E _).surjective x
      rw [Equiv.trans_apply, portPermEquiv_apply_sigma, portPermEquiv_apply_sigma,
        portPermEquiv_apply_sigma]
      exact congrArg (FinSetPROP.finSigmaEquiv E (fun y => ar (((lbl₁ ∘ τ.symm) ∘ sw.symm) y)))
        (Sigma.ext rfl (by simp))
    change P.comp (tensorGensAux interp E lbl₁)
        (PermPROP.elimMap P (portPermEquiv (τ.trans sw) (fun x => (lbl₁ x).cod)
          (fun y => (((lbl₁ ∘ τ.symm) ∘ sw.symm) y).cod) (fun x => by simp))) =
      P.comp (PermPROP.elimMap P (portPermEquiv (τ.trans sw) (fun x => (lbl₁ x).dom)
          (fun y => (((lbl₁ ∘ τ.symm) ∘ sw.symm) y).dom) (fun x => by simp)))
        (tensorGensAux interp E ((lbl₁ ∘ τ.symm) ∘ sw.symm))
    rw [hcomp_p SigLabel.cod, hcomp_p SigLabel.dom, permElimMap_trans, permElimMap_trans,
      ← P.assoc, ih, P.assoc, tensorGensAux_adjSwap interp (lbl₁ ∘ τ.symm) i hi, ← P.assoc]

/-- General permutation naturality for `tensorGens` under any hyperedge bijection preserving
labels. -/
theorem tensorGens_perm {P : PROP.{u}} (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    {G H : FinHypergraph S} (e : Fin G.E ≃ Fin H.E) (hlbl : ∀ x : Fin G.E, H.lbl (e x) = G.lbl x) :
    let pDom := portPermEquiv e (fun x => (G.lbl x).dom) (fun y => (H.lbl y).dom)
      (fun x => congrArg SigLabel.dom (hlbl x))
    let pCod := portPermEquiv e (fun x => (G.lbl x).cod) (fun y => (H.lbl y).cod)
      (fun x => congrArg SigLabel.cod (hlbl x))
    P.comp (tensorGens interp G) (PermPROP.elimMap P pCod) =
      P.comp (PermPROP.elimMap P pDom) (tensorGens interp H) := by
  have hE : G.E = H.E := by simpa using Fintype.card_congr e
  cases G with | mk VG EG lblG srcG tgtG =>
  cases H with | mk VH EH lblH srcH tgtH =>
  dsimp only at hE
  subst hE
  exact tensorGensAux_perm interp lblG lblH e hlbl

/-! #### Raw Evaluation Formula & Functoriality -/

/-- Canonical evaluation of a `RawOpenHypergraph` in any PROP `P` equipped with a special
commutative Frobenius algebra `F` and generator interpretation `interp`. -/
noncomputable def evalRaw {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n : ℕ}
    (A : RawOpenHypergraph S m n) : P.Hom m n :=
  P.comp ((CospanFinSetPROP.elim F).map (inCospan A))
    (P.comp (P.tensor (P.id A.G.V) (tensorGens interp A.G))
      ((CospanFinSetPROP.elim F).map (outCospan A)))

/-- Helper: `finSigmaEquiv` on `Fin.castAdd` in a sum `a + b`. -/
private theorem finSigmaEquiv_add_castAdd_val (a b : ℕ) (f : Fin (a + b) → ℕ)
    (k : Fin a) (u : Fin (f (Fin.castAdd b k))) :
    (FinSetPROP.finSigmaEquiv (a + b) f ⟨Fin.castAdd b k, u⟩).val =
      (FinSetPROP.finSigmaEquiv a (fun z => f (Fin.castAdd b z)) ⟨k, u⟩).val := by
  induction b with
  | zero => rfl
  | succ b ihb =>
    have h1 : Fin.castAdd (b + 1) k = (Fin.castAdd b k).castSucc := by apply Fin.ext; rfl
    have h2 := FinSetPROP.finSigmaEquiv_succ_castAdd (n := a + b) f (Fin.castAdd b k)
      (Fin.cast (by rw [h1]) u)
    have h3 := ihb (fun z => f z.castSucc) (Fin.cast (by rw [h1]) u)
    have h4 : (FinSetPROP.finSigmaEquiv (a + (b + 1)) f ⟨Fin.castAdd (b + 1) k, u⟩).val =
        (FinSetPROP.finSigmaEquiv ((a + b) + 1) f
          ⟨(Fin.castAdd b k).castSucc, Fin.cast (by rw [h1]) u⟩).val := by
      congr 1
    rw [h4, h2, Fin.val_castAdd, h3]
    rfl

/-- Helper: `finSigmaEquiv` on `Fin.natAdd` in a sum `a + b`. -/
private theorem finSigmaEquiv_add_natAdd_val (a b : ℕ) (f : Fin (a + b) → ℕ)
    (k : Fin b) (u : Fin (f (Fin.natAdd a k))) :
    (FinSetPROP.finSigmaEquiv (a + b) f ⟨Fin.natAdd a k, u⟩).val =
      FinSetPROP.sumFin a (fun z => f (Fin.castAdd b z)) +
        (FinSetPROP.finSigmaEquiv b (fun z => f (Fin.natAdd a z)) ⟨k, u⟩).val := by
  induction b with
  | zero => exact k.elim0
  | succ b ihb =>
    revert u
    refine Fin.lastCases (fun u => ?_) (fun k' u => ?_) k
    · have h1 : Fin.natAdd a (Fin.last b) = Fin.last (a + b) := by apply Fin.ext; simp
      have h2 := FinSetPROP.finSigmaEquiv_succ_natAdd (n := a + b) f (Fin.cast (by rw [h1]) u)
      have h3 := FinSetPROP.finSigmaEquiv_succ_natAdd (n := b) (fun z => f (Fin.natAdd a z)) u
      have h4 : (FinSetPROP.finSigmaEquiv (a + (b + 1)) f ⟨Fin.natAdd a (Fin.last b), u⟩).val =
          (FinSetPROP.finSigmaEquiv ((a + b) + 1) f
            ⟨Fin.last (a + b), Fin.cast (by rw [h1]) u⟩).val := by
        congr 1
      rw [h4, h2, h3, Fin.val_natAdd, Fin.val_natAdd, Fin.val_cast,
        FinSetPROP.sumFin_add a b (fun z => f z.castSucc), Nat.add_assoc]
      rfl
    · have h1 : Fin.natAdd a k'.castSucc = (Fin.natAdd a k').castSucc := by apply Fin.ext; rfl
      have h2 := FinSetPROP.finSigmaEquiv_succ_castAdd (n := a + b) f (Fin.natAdd a k')
        (Fin.cast (by rw [h1]) u)
      have h3 := FinSetPROP.finSigmaEquiv_succ_castAdd (n := b)
        (fun z => f (Fin.natAdd a z)) k' u
      have h4 : (FinSetPROP.finSigmaEquiv (a + (b + 1)) f ⟨Fin.natAdd a k'.castSucc, u⟩).val =
          (FinSetPROP.finSigmaEquiv ((a + b) + 1) f
            ⟨(Fin.natAdd a k').castSucc, Fin.cast (by rw [h1]) u⟩).val := by
        congr 1
      rw [h4, h2, h3, Fin.val_castAdd, Fin.val_castAdd, ihb (fun z => f z.castSucc) k']
      rfl

/-- `sumDom` of `disjUnion G₁ G₂`. -/
private theorem sumDom_disjUnion (G₁ G₂ : FinHypergraph S) :
    sumDom G₁ + sumDom G₂ = sumDom (FinHypergraph.disjUnion G₁ G₂) := by
  unfold sumDom
  rw [FinSetPROP.sumFin_add G₁.E G₂.E]
  congr 1 <;> (congr 1; funext e; simp [FinHypergraph.disjUnion_lbl_castAdd,
    FinHypergraph.disjUnion_lbl_natAdd])

/-- `sumCod` of `disjUnion G₁ G₂`. -/
private theorem sumCod_disjUnion (G₁ G₂ : FinHypergraph S) :
    sumCod G₁ + sumCod G₂ = sumCod (FinHypergraph.disjUnion G₁ G₂) := by
  unfold sumCod
  rw [FinSetPROP.sumFin_add G₁.E G₂.E]
  congr 1 <;> (congr 1; funext e; simp [FinHypergraph.disjUnion_lbl_castAdd,
    FinHypergraph.disjUnion_lbl_natAdd])

/-- Helper: `finSigmaEquiv` value is invariant under pointwise equal index functions. -/
private theorem finSigmaEquiv_congr_val {n : ℕ} {f g : Fin n → ℕ} (h : ∀ k, f k = g k)
    (k : Fin n) (u : Fin (f k)) :
    (FinSetPROP.finSigmaEquiv n f ⟨k, u⟩).val =
      (FinSetPROP.finSigmaEquiv n g ⟨k, Fin.cast (h k) u⟩).val := by
  have hfg : f = g := funext h
  subst hfg
  rfl

/-- `allSrc` on `disjUnion G₁ G₂`. -/
private theorem allSrc_disjUnion (G₁ G₂ : FinHypergraph S) (x : Fin (sumDom G₁ + sumDom G₂)) :
    allSrc (FinHypergraph.disjUnion G₁ G₂) (Fin.cast (sumDom_disjUnion G₁ G₂) x) =
      Fin.addCases (Fin.castAdd G₂.V ∘ allSrc G₁) (Fin.natAdd G₁.V ∘ allSrc G₂) x := by
  refine Fin.addCases (fun d₁ => ?_) (fun d₂ => ?_) x
  · obtain ⟨⟨e₁, i₁⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv G₁.E _).surjective d₁
    have hcast_eq : Fin.cast (sumDom_disjUnion G₁ G₂)
        (Fin.castAdd (sumDom G₂) (FinSetPROP.finSigmaEquiv G₁.E _ ⟨e₁, i₁⟩)) =
        FinSetPROP.finSigmaEquiv (G₁.E + G₂.E) _
          ⟨Fin.castAdd G₂.E e₁,
           Fin.cast (congrArg SigLabel.dom
             (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ e₁)).symm i₁⟩ := by
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_castAdd, finSigmaEquiv_add_castAdd_val]
      exact finSigmaEquiv_congr_val
        (fun z => (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ z)).symm)
        e₁ i₁
    rw [Fin.addCases_left, hcast_eq]
    dsimp only [allSrc, Function.comp_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (FinHypergraph.disjInl G₁ G₂).src_eq e₁ i₁
  · obtain ⟨⟨e₂, i₂⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv G₂.E _).surjective d₂
    have hcast_eq : Fin.cast (sumDom_disjUnion G₁ G₂)
        (Fin.natAdd (sumDom G₁) (FinSetPROP.finSigmaEquiv G₂.E _ ⟨e₂, i₂⟩)) =
        FinSetPROP.finSigmaEquiv (G₁.E + G₂.E) _
          ⟨Fin.natAdd G₁.E e₂,
           Fin.cast (congrArg SigLabel.dom
             (FinHypergraph.disjUnion_lbl_natAdd G₁ G₂ e₂)).symm i₂⟩ := by
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_natAdd, finSigmaEquiv_add_natAdd_val]
      congr 1
      · unfold sumDom; congr 1; funext z
        dsimp only [FinHypergraph.disjUnion]
        rw [FinHypergraph.disjUnion_lbl_castAdd]
      · exact finSigmaEquiv_congr_val
          (fun z => (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd G₁ G₂ z)).symm)
          e₂ i₂
    rw [Fin.addCases_right, hcast_eq]
    dsimp only [allSrc, Function.comp_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (FinHypergraph.disjInr G₁ G₂).src_eq e₂ i₂

/-- `allTgt` on `disjUnion G₁ G₂`. -/
private theorem allTgt_disjUnion (G₁ G₂ : FinHypergraph S) (x : Fin (sumCod G₁ + sumCod G₂)) :
    allTgt (FinHypergraph.disjUnion G₁ G₂) (Fin.cast (sumCod_disjUnion G₁ G₂) x) =
      Fin.addCases (Fin.castAdd G₂.V ∘ allTgt G₁) (Fin.natAdd G₁.V ∘ allTgt G₂) x := by
  refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) x
  · obtain ⟨⟨e₁, j₁⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv G₁.E _).surjective c₁
    have hcast_eq : Fin.cast (sumCod_disjUnion G₁ G₂)
        (Fin.castAdd (sumCod G₂) (FinSetPROP.finSigmaEquiv G₁.E _ ⟨e₁, j₁⟩)) =
        FinSetPROP.finSigmaEquiv (G₁.E + G₂.E) _
          ⟨Fin.castAdd G₂.E e₁,
           Fin.cast (congrArg SigLabel.cod
             (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ e₁)).symm j₁⟩ := by
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_castAdd, finSigmaEquiv_add_castAdd_val]
      exact finSigmaEquiv_congr_val
        (fun z => (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd G₁ G₂ z)).symm)
        e₁ j₁
    rw [Fin.addCases_left, hcast_eq]
    dsimp only [allTgt, Function.comp_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (FinHypergraph.disjInl G₁ G₂).tgt_eq e₁ j₁
  · obtain ⟨⟨e₂, j₂⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv G₂.E _).surjective c₂
    have hcast_eq : Fin.cast (sumCod_disjUnion G₁ G₂)
        (Fin.natAdd (sumCod G₁) (FinSetPROP.finSigmaEquiv G₂.E _ ⟨e₂, j₂⟩)) =
        FinSetPROP.finSigmaEquiv (G₁.E + G₂.E) _
          ⟨Fin.natAdd G₁.E e₂,
           Fin.cast (congrArg SigLabel.cod
             (FinHypergraph.disjUnion_lbl_natAdd G₁ G₂ e₂)).symm j₂⟩ := by
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_natAdd, finSigmaEquiv_add_natAdd_val]
      congr 1
      · unfold sumCod; congr 1; funext z
        dsimp only [FinHypergraph.disjUnion]
        rw [FinHypergraph.disjUnion_lbl_castAdd]
      · exact finSigmaEquiv_congr_val
          (fun z => (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd G₁ G₂ z)).symm)
          e₂ j₂
    rw [Fin.addCases_right, hcast_eq]
    dsimp only [allTgt, Function.comp_apply]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact (FinHypergraph.disjInr G₁ G₂).tgt_eq e₂ j₂

/-- `evalRaw` is invariant under boundary-preserving hypergraph isomorphism. -/
theorem evalRaw_respects_equiv {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n : ℕ}
    {A B : RawOpenHypergraph S m n} (h : RawOpenHypergraph.Equiv A B) :
    evalRaw F interp A = evalRaw F interp B := by
  obtain ⟨φ, hl, hr⟩ := h
  set CF := CospanFinSetPROP.elim F
  let pDom := portPermEquiv φ.eEquiv (fun x => (A.G.lbl x).dom) (fun y => (B.G.lbl y).dom)
    (fun x => congrArg SigLabel.dom (φ.lbl_eq x))
  let pCod := portPermEquiv φ.eEquiv (fun x => (A.G.lbl x).cod) (fun y => (B.G.lbl y).cod)
    (fun x => congrArg SigLabel.cod (φ.lbl_eq x))
  let σDom := finEquivTensor φ.vEquiv pDom
  let σCod := finEquivTensor φ.vEquiv pCod
  have hperm_map : ∀ {a b : ℕ} (e : Fin a ≃ Fin b),
      CF.map (PermPROP.elimMap CospanFinSetPROP.toPROP e) = PermPROP.elimMap P e := by
    intro a b e
    have hU := PermPROP.elim_unique P ((PermPROP.elim CospanFinSetPROP.toPROP).comp CF)
    exact congrArg (fun G : PROPFunctor PermPROP P => G.map e) hU
  have hin : CospanFinSetPROP.comp (inCospan A) (PermPROP.elimMap CospanFinSetPROP.toPROP σDom) =
      inCospan B := by
    rw [cospan_ofPerm]
    unfold inCospan
    have hpo : IsPushout (Fin.addCases id (allSrc A.G)) (σDom : Fin _ → Fin _)
        φ.vEquiv (Fin.addCases id (allSrc B.G)) := by
      refine ⟨fun x => ?_, ?_⟩
      · refine Fin.addCases (fun v => ?_) (fun d => ?_) x
        · simp [σDom, finEquivTensor_apply_castAdd]
        · obtain ⟨⟨e, i⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv A.G.E _).surjective d
          rw [Fin.addCases_right, finEquivTensor_apply_natAdd (e₁ := φ.vEquiv) (e₂ := pDom),
            Fin.addCases_right, portPermEquiv_apply_sigma]
          dsimp only [allSrc]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (φ.src_eq e i).symm
      · intro s u v huv
        refine ⟨u ∘ φ.vEquiv.symm, ⟨fun i => by simp, fun j => ?_⟩,
          fun h ⟨hl', _⟩ => funext fun x => by
            have := hl' (φ.vEquiv.symm x); simpa using this⟩
        have hj := huv (σDom.symm j)
        rw [Equiv.apply_symm_apply] at hj
        change u (φ.vEquiv.symm (Fin.addCases id (allSrc B.G) j)) = v j
        have hcomm : φ.vEquiv (Fin.addCases id (allSrc A.G) (σDom.symm j)) =
            Fin.addCases id (allSrc B.G) j := by
          have : σDom (σDom.symm j) = j := Equiv.apply_symm_apply _ _
          revert this; generalize σDom.symm j = x; rintro rfl
          refine Fin.addCases (fun w => ?_) (fun d => ?_) x
          · simp [σDom, finEquivTensor_apply_castAdd]
          · obtain ⟨⟨e, i⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv A.G.E _).surjective d
            rw [Fin.addCases_right, finEquivTensor_apply_natAdd (e₁ := φ.vEquiv) (e₂ := pDom),
              Fin.addCases_right, portPermEquiv_apply_sigma]
            dsimp only [allSrc]
            rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            exact (φ.src_eq e i).symm
        rw [← hcomm, Equiv.symm_apply_apply]
        exact hj
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    have hL : φ.vEquiv ∘ A.left = B.left := funext hl
    rw [hL]
    rfl
  have hout : CospanFinSetPROP.comp (PermPROP.elimMap CospanFinSetPROP.toPROP σCod) (outCospan B) =
      outCospan A := by
    rw [cospan_ofPerm]
    unfold outCospan
    have hpo : IsPushout (id : Fin _ → Fin _) (Fin.addCases id (allTgt B.G))
        (Fin.addCases id (allTgt B.G)) id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    refine cospan_sound φ.vEquiv.symm ?_ ?_
    · intro x
      refine Fin.addCases (fun v => ?_) (fun c => ?_) x
      · simp [σCod, finEquivTensor_apply_castAdd]
      · obtain ⟨⟨e, j⟩, rfl⟩ := (FinSetPROP.finSigmaEquiv A.G.E _).surjective c
        dsimp only [Function.comp_apply]
        rw [finEquivTensor_apply_natAdd (e₁ := φ.vEquiv) (e₂ := pCod),
          portPermEquiv_apply_sigma, Fin.addCases_right, Fin.addCases_right]
        dsimp only [allTgt]
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, φ.tgt_eq e j, Equiv.symm_apply_apply]
    · intro j
      change φ.vEquiv.symm (B.right j) = A.right j
      rw [← hr j, Equiv.symm_apply_apply]
  change P.comp (CF.map (inCospan A))
      (P.comp (P.tensor (P.id A.G.V) (tensorGens interp A.G)) (CF.map (outCospan A))) =
    P.comp (CF.map (inCospan B))
      (P.comp (P.tensor (P.id B.G.V) (tensorGens interp B.G)) (CF.map (outCospan B)))
  rw [← hout, CF.map_comp, hperm_map σCod, ← P.assoc (P.tensor _ _)]
  have hmid : P.comp (P.tensor (P.id A.G.V) (tensorGens interp A.G))
      (PermPROP.elimMap P σCod) =
      P.comp (PermPROP.elimMap P σDom) (P.tensor (P.id B.G.V) (tensorGens interp B.G)) := by
    dsimp only [σDom, σCod]
    rw [permElimMap_tensor, permElimMap_tensor, P.tensor_comp, P.tensor_comp,
      P.id_comp, P.comp_id, tensorGens_perm interp φ.eEquiv φ.lbl_eq]
  rw [hmid, P.assoc (PermPROP.elimMap P σDom), ← P.assoc (CF.map (inCospan A)),
    ← hperm_map σDom, ← CF.map_comp, hin]

/-- `evalRaw` on a discrete cospan equals `CospanFinSetPROP.elim F`. -/
theorem evalRaw_ofCospan {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m k n : ℕ}
    (f : Fin m → Fin k) (g : Fin n → Fin k) :
    evalRaw F interp (RawOpenHypergraph.ofCospan f g) =
      (CospanFinSetPROP.elim F).map (CospanFinSetPROP.ofCospan f g) := by
  set CF := CospanFinSetPROP.elim F
  have hin : inCospan (RawOpenHypergraph.ofCospan (S := S) f g) =
      CospanFinSetPROP.ofCospan f (Fin.cast (Nat.add_zero k)) := by
    unfold inCospan
    refine cospan_sound (Equiv.refl (Fin k)) (fun _ => rfl) fun x => ?_
    refine Fin.addCases (fun a => ?_) (fun b => (b : Fin 0).elim0) x
    apply Fin.ext
    dsimp only [Equiv.refl_apply]
    rw [Fin.addCases_left, id_eq]; rfl
  have hout : outCospan (RawOpenHypergraph.ofCospan (S := S) f g) =
      CospanFinSetPROP.ofCospan (Fin.cast (Nat.add_zero k)) g := by
    unfold outCospan
    refine cospan_sound (Equiv.refl (Fin k)) (fun x => ?_) (fun _ => rfl)
    refine Fin.addCases (fun a => ?_) (fun b => (b : Fin 0).elim0) x
    apply Fin.ext
    dsimp only [Equiv.refl_apply]
    rw [Fin.addCases_left, id_eq]; rfl
  have htg : tensorGens interp (RawOpenHypergraph.ofCospan (S := S) f g).G = P.id 0 := rfl
  change P.comp (CF.map (inCospan (RawOpenHypergraph.ofCospan f g)))
      (P.comp (P.tensor (P.id k) (tensorGens interp (RawOpenHypergraph.ofCospan (S := S) f g).G))
        (CF.map (outCospan (RawOpenHypergraph.ofCospan f g)))) = _
  rw [hin, hout, htg]
  change P.comp (CF.map (CospanFinSetPROP.ofCospan f (Fin.cast (Nat.add_zero k))))
      (P.comp (P.tensor (P.id k) (P.id 0))
        (CF.map (CospanFinSetPROP.ofCospan (Fin.cast (Nat.add_zero k)) g))) = _
  rw [P.tensor_id, P.id_comp, ← CF.map_comp]
  congr 1
  have hpo : IsPushout (Fin.cast (Nat.add_zero k)) (Fin.cast (Nat.add_zero k)) id id :=
    ⟨fun _ => rfl, fun u v huv => ⟨u, ⟨fun _ => rfl, fun j => by
      have h := huv (Fin.cast (Nat.add_zero k).symm j)
      simpa using h⟩, fun h ⟨hl, _⟩ => funext hl⟩⟩
  rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
  rfl

/-- `evalRaw` preserves `id n`. -/
theorem evalRaw_id {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) (n : ℕ) :
    evalRaw F interp (RawOpenHypergraph.id n) = P.id n := by
  rw [RawOpenHypergraph.id, evalRaw_ofCospan]
  exact (CospanFinSetPROP.elim F).map_id n

/-- `evalRaw` preserves `braid m n`. -/
theorem evalRaw_braid {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) (m n : ℕ) :
    evalRaw F interp (RawOpenHypergraph.braid m n) = P.braid m n := by
  rw [RawOpenHypergraph.braid, evalRaw_ofCospan]
  have hbr : CospanFinSetPROP.ofCospan (id : Fin (m + n) → Fin (m + n)) (finEquivBraid n m) =
      CospanFinSetPROP.braid m n := by
    let l : FinSetPROP.Hom (m + n) (m + n) := id
    let r : FinSetOpPROP.Hom (m + n) (n + m) := (finEquivBraid n m : Fin (n + m) → Fin (m + n))
    let l' : FinSetPROP.Hom (m + n) (n + m) := (finEquivBraid m n : Fin (m + n) → Fin (n + m))
    let r' : FinSetOpPROP.Hom (n + m) (n + m) := id
    change ComposeHom.mk l r = ComposeHom.mk l' r'
    refine cospan_sound (finEquivBraid m n) (fun _ => rfl) fun j => ?_
    apply Fin.ext
    simp only [r, r', finEquivBraid_apply_val, id_eq]
    split_ifs <;> omega
  rw [hbr]
  exact (CospanFinSetPROP.elim F).map_braid m n

/-- `evalRaw` preserves `ofGen g`. -/
theorem evalRaw_ofGen {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n : ℕ} (g : S.Gen m n) :
    evalRaw F interp (RawOpenHypergraph.ofGen g) = interp g := by
  set CF := CospanFinSetPROP.elim F
  let A := RawOpenHypergraph.ofGen g
  have hdom : m = sumDom A.G := (Nat.zero_add m).symm
  have hcod : n = sumCod A.G := (Nat.zero_add n).symm
  have htg : tensorGens interp A.G = homCast hdom hcod (interp g) := by
    change P.tensor (P.id 0) (interp g) =
      homCast (Nat.zero_add m).symm (Nat.zero_add n).symm (interp g)
    rw [← homCast_eq_iff]
    exact P.tensor_zero_left (interp g)
  change P.comp (CF.map (inCospan A))
      (P.comp (P.tensor (P.id (m + n)) (tensorGens interp A.G)) (CF.map (outCospan A))) = interp g
  rw [htg, PermPROP.homCast_tensor_right]
  let copyM : CospanFinSetPROP.Hom m (m + m) :=
    CospanFinSetPROP.ofCospan id (Fin.addCases id id)
  let unitN : CospanFinSetPROP.Hom 0 n :=
    CospanFinSetPROP.ofCospan Fin.elim0 id
  let counitM : CospanFinSetPROP.Hom m 0 :=
    CospanFinSetPROP.ofCospan id Fin.elim0
  let mergeN : CospanFinSetPROP.Hom (n + n) n :=
    CospanFinSetPROP.ofCospan (Fin.addCases id id) id
  have hin_eq : inCospan A =
      homCast rfl (congrArg ((m + n) + ·) hdom)
        (CospanFinSetPROP.comp
          (homCast (Nat.add_zero m) (Nat.add_assoc m m n)
            (CospanFinSetPROP.tensor copyM unitN))
          (homCast rfl (Nat.add_assoc m n m).symm
            (CospanFinSetPROP.tensor (CospanFinSetPROP.id m) (CospanFinSetPROP.braid m n)))) := by
    have h1 : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_zero m) (Nat.add_assoc m m n)
        (CospanFinSetPROP.tensor copyM unitN) =
        CospanFinSetPROP.ofCospan (Fin.castAdd n)
          (Fin.addCases (Fin.castAdd n) (Fin.addCases (Fin.castAdd n) (Fin.natAdd m))) := by
      dsimp only [copyM, unitN]
      rw [cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (Equiv.refl (Fin (m + n))) ?_ ?_
      · intro i
        apply Fin.ext
        simp only [Equiv.refl_apply, Function.comp_apply, finFunTensor_apply_val, Fin.val_cast,
          Fin.val_castAdd, i.isLt, ↓reduceDIte, id_eq]
      · intro x
        dsimp only [Equiv.refl_apply, Function.comp_apply]
        refine Fin.addCases (fun a => ?_) (fun bc => ?_) x
        · apply Fin.ext
          simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.addCases_left]
          have hlt : a.val < m + m := by omega
          simp only [hlt, ↓reduceDIte]
          have : (⟨a.val, hlt⟩ : Fin (m + m)) = Fin.castAdd m a := by apply Fin.ext; rfl
          rw [this]; simp
        · refine Fin.addCases (fun b => ?_) (fun c => ?_) bc
          · apply Fin.ext
            simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
              Fin.addCases_right, Fin.addCases_left]
            have hlt : m + b.val < m + m := by omega
            simp only [hlt, ↓reduceDIte]
            have : (⟨m + b.val, hlt⟩ : Fin (m + m)) = Fin.natAdd m b := by apply Fin.ext; rfl
            rw [this, Fin.addCases_right]; rfl
          · apply Fin.ext
            simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_natAdd,
              Fin.addCases_right, id_eq]
            have hnot : ¬ (m + (m + c.val) < m + m) := by omega
            simp only [hnot, ↓reduceDIte]; omega
    let e : Fin (m + (m + n)) ≃ Fin ((m + n) + m) :=
      (finEquivTensor (Equiv.refl (Fin m)) (finEquivBraid m n)).trans
        (finCongr (Nat.add_assoc m n m).symm)
    have h2 : homCast (Hom := CospanFinSetPROP.Hom) rfl (Nat.add_assoc m n m).symm
        (CospanFinSetPROP.tensor (CospanFinSetPROP.id m) (CospanFinSetPROP.braid m n)) =
        CospanFinSetPROP.ofCospan (e : Fin _ → Fin _) id := by
      rw [cospan_id_eq, cospan_braid_eq, cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (finCongr (Nat.add_assoc m n m).symm) ?_ ?_
      · intro x
        apply Fin.ext
        dsimp only [e, Function.comp_apply]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finFunTensor_apply_val,
          finEquivTensor_apply_val, Equiv.refl_apply, id_eq]
      · intro y
        apply Fin.ext
        dsimp only [Function.comp_apply]
        simp only [finCongr_apply, Fin.val_cast, finFunTensor_apply_val, id_eq]
        split_ifs <;> omega
    rw [h1, h2]
    let f₁ : Fin (m + (m + n)) → Fin (m + n) :=
      Fin.addCases (Fin.castAdd n) (Fin.addCases (Fin.castAdd n) (Fin.natAdd m))
    let q₂ : Fin ((m + n) + m) → Fin (m + n) :=
      Fin.addCases id (Fin.castAdd n)
    have hpo : IsPushout f₁ (e : Fin _ → Fin _) id q₂ := by
      have hc : ∀ x, f₁ x = q₂ (e x) := by
        intro x
        refine Fin.addCases (fun a => ?_) (fun bc => ?_) x
        · have he : e (Fin.castAdd (m + n) a) = Fin.castAdd m (Fin.castAdd n a) := by
            apply Fin.ext; dsimp only [e]
            simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
              Fin.val_castAdd, Equiv.refl_apply, a.isLt, ↓reduceDIte]
          rw [he]; simp [f₁, q₂]
        · refine Fin.addCases (fun b => ?_) (fun c => ?_) bc
          · have he : e (Fin.natAdd m (Fin.castAdd n b)) = Fin.natAdd (m + n) b := by
              apply Fin.ext; dsimp only [e]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [he]; simp [f₁, q₂]
          · have he : e (Fin.natAdd m (Fin.natAdd m c)) = Fin.castAdd m (Fin.natAdd m c) := by
              apply Fin.ext; dsimp only [e]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [he]; simp [f₁, q₂]
      refine ⟨hc, fun u v huv => ⟨u, ⟨fun _ => rfl, fun j => ?_⟩,
        fun h ⟨hl, _⟩ => funext hl⟩⟩
      have h := huv (e.symm j)
      rw [Equiv.apply_symm_apply] at h
      have hc' := hc (e.symm j)
      rw [Equiv.apply_symm_apply] at hc'
      rw [← hc']; exact h
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo, cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (m + n))) (fun _ => rfl) fun x => ?_
    dsimp only [Equiv.refl_apply, Function.comp_apply, q₂]
    refine Fin.addCases (fun v => ?_) (fun d => ?_) x
    · have hc : Fin.cast (congrArg ((m + n) + ·) hdom).symm (Fin.castAdd (sumDom A.G) v) =
          Fin.castAdd m v := by apply Fin.ext; simp
      rw [hc, id_eq, Fin.addCases_left, Fin.addCases_left]
    · have hc : Fin.cast (congrArg ((m + n) + ·) hdom).symm (Fin.natAdd (m + n) d) =
          Fin.natAdd (m + n) (Fin.cast hdom.symm d) := by apply Fin.ext; simp
      rw [hc, id_eq, Fin.addCases_right, Fin.addCases_right]
      apply Fin.ext
      dsimp only [allSrc, A, RawOpenHypergraph.ofGen]
      simp only [Fin.val_castAdd, Fin.val_cast]
      have hval : ((FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => m)).symm d).2.val = d.val := by
        have h := (FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => m)).apply_symm_apply d
        generalize (FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => m)).symm d = p at h
        obtain ⟨k, t⟩ := p
        have hk : k = Fin.last 0 := Fin.eq_zero k; subst hk
        rw [FinSetPROP.finSigmaEquiv_succ_natAdd] at h
        have h' := congrArg Fin.val h
        simp only [Fin.val_natAdd, FinSetPROP.sumFin, Nat.zero_add] at h'
        exact h'
      exact hval
  have hout_eq : outCospan A =
      homCast (congrArg ((m + n) + ·) hcod) rfl
        (homCast (Nat.add_assoc m n n).symm (Nat.zero_add n)
          (CospanFinSetPROP.tensor counitM mergeN)) := by
    rw [homCast_trans]
    dsimp only [counitM, mergeN]
    rw [cospan_tensor_ofCospan, cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (m + n))) (fun x => ?_) (fun j => ?_)
    · dsimp only [Equiv.refl_apply, Function.comp_apply]
      refine Fin.addCases (fun v => ?_) (fun c => ?_) x
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) v
        · apply Fin.ext; simp [finFunTensor_apply_val, a.isLt]
        · apply Fin.ext
          simp only [Fin.addCases_left, Fin.val_cast, Fin.val_natAdd, Fin.val_castAdd,
            finFunTensor_apply_val, id_eq]
          have hnot : ¬ (m + b.val < m) := by omega
          simp only [hnot, ↓reduceDIte]
          have heq : (⟨m + b.val - m, by omega⟩ : Fin (n + n)) = Fin.castAdd n b := by
            apply Fin.ext; simp
          rw [heq]; simp
      · apply Fin.ext
        simp only [Fin.addCases_right, Fin.val_cast, Fin.val_natAdd, finFunTensor_apply_val]
        split_ifs with hlt
        · dsimp only [A, RawOpenHypergraph.ofGen] at hlt; omega
        · have heq : (⟨(m + n) + c.val - m, by omega⟩ : Fin (n + n)) =
              Fin.natAdd n (Fin.cast hcod.symm c) := by
            apply Fin.ext; simp only [Fin.val_natAdd, Fin.val_cast]; omega
          rw [heq, Fin.addCases_right]
          dsimp only [id_eq, allTgt, A, RawOpenHypergraph.ofGen]
          simp only [Fin.val_natAdd, Fin.val_cast]
          congr 1
          have hval : ((FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => n)).symm c).2.val = c.val := by
            have h := (FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => n)).apply_symm_apply c
            generalize (FinSetPROP.finSigmaEquiv 1 (fun _ : Fin 1 => n)).symm c = p at h
            obtain ⟨k, t⟩ := p
            have hk : k = Fin.last 0 := Fin.eq_zero k; subst hk
            rw [FinSetPROP.finSigmaEquiv_succ_natAdd] at h
            have h' := congrArg Fin.val h
            simp only [Fin.val_natAdd, FinSetPROP.sumFin, Nat.zero_add] at h'
            exact h'
          exact hval
    · apply Fin.ext
      dsimp only [Equiv.refl_apply, Function.comp_apply, A, RawOpenHypergraph.ofGen]
      simp [finFunTensor_apply_val]
  have hcopy_counit : CospanFinSetPROP.comp copyM
      (homCast rfl (Nat.zero_add m) (CospanFinSetPROP.tensor counitM (CospanFinSetPROP.id m))) =
      CospanFinSetPROP.id m := by
    have h2 : homCast (Hom := CospanFinSetPROP.Hom) rfl (Nat.zero_add m)
        (CospanFinSetPROP.tensor counitM (CospanFinSetPROP.id m)) =
        CospanFinSetPROP.ofCospan id (Fin.natAdd m) := by
      dsimp only [counitM]
      rw [cospan_id_eq, cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (Equiv.refl (Fin (m + m))) ?_ ?_
      · intro x; exact congrFun (FinSetPROP.tensor_id m m) x
      · intro y
        apply Fin.ext
        dsimp only [Equiv.refl_apply, Function.comp_apply]
        simp [finFunTensor_apply_val, Nat.add_comm]
    rw [h2]
    have hpo : IsPushout (Fin.addCases (id : Fin m → Fin m) id) (id : Fin (m + m) → Fin (m + m))
        id (Fin.addCases id id) :=
      ⟨fun _ => rfl, fun u v huv => ⟨u, ⟨fun _ => rfl, fun j => huv j⟩,
        fun h ⟨hl, _⟩ => funext hl⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo, cospan_id_eq]
    refine cospan_sound (Equiv.refl (Fin m)) (fun _ => rfl) fun y => by
      dsimp only [Equiv.refl_apply, Function.comp_apply, id_eq]
      rw [Fin.addCases_right]; rfl
  have hunit_merge : CospanFinSetPROP.comp
      (homCast (Nat.add_zero n) rfl (CospanFinSetPROP.tensor (CospanFinSetPROP.id n) unitN))
      mergeN = CospanFinSetPROP.id n := by
    have h1 : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_zero n) rfl
        (CospanFinSetPROP.tensor (CospanFinSetPROP.id n) unitN) =
        CospanFinSetPROP.ofCospan (Fin.castAdd n) id := by
      dsimp only [unitN]
      rw [cospan_id_eq, cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (Equiv.refl (Fin (n + n))) ?_ ?_
      · intro i
        apply Fin.ext
        dsimp only [Equiv.refl_apply, Function.comp_apply]
        simp [finFunTensor_apply_val, i.isLt]
      · intro y; exact congrFun (FinSetPROP.tensor_id n n) y
    rw [h1]
    have hpo : IsPushout (id : Fin (n + n) → Fin (n + n)) (Fin.addCases (id : Fin n → Fin n) id)
        (Fin.addCases id id) id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo, cospan_id_eq]
    refine cospan_sound (Equiv.refl (Fin n)) (fun x => by
      dsimp only [Equiv.refl_apply, Function.comp_apply, id_eq]
      rw [Fin.addCases_left]; rfl) (fun _ => rfl)
  have hbr_merge : CospanFinSetPROP.comp (CospanFinSetPROP.braid n n) mergeN = mergeN := by
    have hpo : IsPushout (id : Fin (n + n) → Fin (n + n)) (Fin.addCases (id : Fin n → Fin n) id)
        (Fin.addCases id id) id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_braid_eq]
    dsimp only [mergeN]
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    refine cospan_sound (Equiv.refl (Fin n)) (fun x => ?_) (fun _ => rfl)
    dsimp only [Equiv.refl_apply, Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · rw [Fin.addCases_left, finEquivBraid_apply_castAdd, Fin.addCases_right]
    · rw [Fin.addCases_right, finEquivBraid_apply_natAdd, Fin.addCases_left]
  -- Now collapse the entire expression algebraically in `P`!
  rw [hin_eq, hout_eq, CF.map_homCast, CF.map_homCast]
  rw [PermPROP.homCast_comp (congrArg ((m + n) + ·) hdom)
      (congrArg ((m + n) + ·) hcod) rfl,
    PermPROP.homCast_comp rfl (congrArg ((m + n) + ·) hdom) rfl,
    homCast_rfl]
  rw [CF.map_comp, CF.map_homCast, CF.map_homCast, CF.map_homCast,
    CF.map_tensor, CF.map_tensor, CF.map_tensor, CF.map_id, CF.map_braid]
  have hmid : P.tensor (P.id (m + n)) (interp g) =
      homCast (Nat.add_assoc m n m).symm (Nat.add_assoc m n n).symm
        (P.tensor (P.id m) (P.tensor (P.id n) (interp g))) := by
    rw [← P.tensor_id m n, PermPROP.tensor_assoc_symm]
  rw [hmid, PermPROP.homCast_comp (Nat.add_assoc m n m).symm (Nat.add_assoc m n n).symm
      (Nat.zero_add n),
    P.assoc (homCast (Nat.add_zero m) (Nat.add_assoc m m n) _),
    PermPROP.homCast_comp rfl (Nat.add_assoc m n m).symm (Nat.zero_add n),
    P.tensor_comp, P.id_comp, P.tensor_comp, P.id_comp]
  have hbr_nat : P.comp (P.braid m n) (P.comp (P.tensor (P.id n) (interp g)) (CF.map mergeN)) =
      P.comp (P.tensor (interp g) (P.id n)) (CF.map mergeN) := by
    rw [← P.assoc, ← P.braid_natural (interp g) (P.id n), P.assoc]
    have h := congrArg CF.map hbr_merge
    rw [CF.map_comp, CF.map_braid] at h
    rw [h]
  rw [hbr_nat]
  have hstep1 : P.tensor (CF.map counitM) (P.comp (P.tensor (interp g) (P.id n)) (CF.map mergeN)) =
      P.comp (homCast (Nat.add_assoc m m n) (Nat.add_assoc 0 n n)
          (P.tensor (P.tensor (CF.map counitM) (interp g)) (P.id n)))
        (P.tensor (P.id 0) (CF.map mergeN)) := by
    rw [P.tensor_assoc, P.tensor_comp, P.comp_id]
  rw [hstep1, ← PermPROP.homCast_comp rfl (Nat.zero_add (n + n)) (Nat.zero_add n),
    homCast_trans, P.tensor_zero_left (CF.map mergeN)]
  rw [← P.assoc, PermPROP.homCast_comp (Nat.add_zero m) (Nat.add_assoc m m n)
      ((Nat.add_assoc 0 n n).trans (Nat.zero_add (n + n)))]
  have hstep2 : P.comp (P.tensor (CF.map copyM) (CF.map unitN))
      (P.tensor (P.tensor (CF.map counitM) (interp g)) (P.id n)) =
      P.tensor (P.comp (CF.map copyM) (P.tensor (CF.map counitM) (interp g))) (CF.map unitN) := by
    rw [P.tensor_comp, P.comp_id]
  rw [hstep2]
  have hleft : P.comp (CF.map copyM) (P.tensor (CF.map counitM) (interp g)) =
      homCast rfl (Nat.zero_add n).symm (interp g) := by
    have hsplit : P.tensor (CF.map counitM) (interp g) =
        P.comp (P.tensor (CF.map counitM) (P.id m)) (P.tensor (P.id 0) (interp g)) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [hsplit, ← P.assoc]
    have hc := congrArg CF.map hcopy_counit
    rw [CF.map_comp, CF.map_homCast, CF.map_tensor, CF.map_id] at hc
    have h1 : P.tensor (CF.map counitM) (P.id m) =
        homCast rfl (Nat.zero_add m).symm
          (homCast rfl (Nat.zero_add m) (P.tensor (CF.map counitM) (P.id m))) := by
      rw [homCast_trans, homCast_rfl]
    have h2 : P.tensor (P.id 0) (interp g) =
        homCast (Nat.zero_add m).symm (Nat.zero_add n).symm (interp g) := by
      rw [← homCast_eq_iff]; exact P.tensor_zero_left (interp g)
    have hcm : CF.map copyM = homCast rfl rfl (CF.map copyM) := rfl
    rw [h1, h2, hcm,
      PermPROP.homCast_comp rfl rfl (Nat.zero_add m).symm, hc,
      PermPROP.homCast_comp rfl (Nat.zero_add m).symm (Nat.zero_add n).symm, P.id_comp]
  rw [hleft, PermPROP.homCast_tensor_left, homCast_trans]
  have hright' : homCast (Nat.add_zero m) rfl (P.tensor (interp g) (CF.map unitN)) =
      P.comp (interp g)
        (homCast (Nat.add_zero n) rfl (P.tensor (P.id n) (CF.map unitN))) := by
    have h : P.tensor (interp g) (CF.map unitN) =
        P.comp (P.tensor (interp g) (P.id 0)) (P.tensor (P.id n) (CF.map unitN)) := by
      rw [P.tensor_comp, P.comp_id, P.id_comp]
    rw [h, ← PermPROP.homCast_comp (Nat.add_zero m) (Nat.add_zero n) rfl, P.tensor_zero_right]
  have hmerge := congrArg CF.map hunit_merge
  rw [CF.map_comp, CF.map_homCast, CF.map_tensor, CF.map_id] at hmerge
  rw [hright', P.assoc, hmerge, P.comp_id]

/-- `evalRaw` preserves sequential composition `A.comp B`. -/
theorem evalRaw_comp {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n k : ℕ}
    (A : RawOpenHypergraph S m n) (B : RawOpenHypergraph S n k) :
    evalRaw F interp (A.comp B) = P.comp (evalRaw F interp A) (evalRaw F interp B) := by
  set CF := CospanFinSetPROP.elim F
  let V₁ := A.G.V
  let V₂ := B.G.V
  let D₁ := sumDom A.G
  let C₁ := sumCod A.G
  let D₂ := sumDom B.G
  let C₂ := sumCod B.G
  let T₁ : P.Hom D₁ C₁ := tensorGens interp A.G
  let T₂ : P.Hom D₂ C₂ := tensorGens interp B.G
  let Vp := (A.comp B).G.V
  let p₁ : Fin V₁ → Fin Vp := (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).vMap
  let p₂ : Fin V₂ → Fin Vp := (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).vMap
  have hpoV : IsPushout A.right B.left p₁ p₂ := by
    have hp1 : p₁ = fun i =>
        Fintype.equivFin (Pushout A.right B.left) (pushoutInl A.right B.left i) :=
      funext (FinHypergraph.pushoutInlHom_vMap A.G B.G A.right B.left)
    have hp2 : p₂ = fun j =>
        Fintype.equivFin (Pushout A.right B.left) (pushoutInr A.right B.left j) :=
      funext (FinHypergraph.pushoutInrHom_vMap A.G B.G A.right B.left)
    rw [hp1, hp2]
    exact isPushout_canonical A.right B.left
  -- Step 1: Pull `T₂` to the left using `cospanCup D₂` and `cospanCap D₂` + `cospan_snake`.
  let S₂ : P.Hom 0 (D₂ + C₂) := P.comp (CF.map (cospanCup D₂)) (P.tensor (P.id D₂) T₂)
  let X : P.Hom m (V₂ + D₂) :=
    P.comp (CF.map (inCospan A))
      (P.comp (P.tensor (P.id V₁) T₁)
        (CF.map (CospanFinSetPROP.comp (outCospan A) (inCospan B))))
  have hX : P.comp (evalRaw F interp A) (evalRaw F interp B) =
      P.comp X (P.comp (P.tensor (P.id V₂) T₂) (CF.map (outCospan B))) := by
    dsimp only [evalRaw, X]
    rw [CF.map_comp]
    simp only [P.assoc, CF, V₁, V₂, C₁, D₂, C₂, T₁, T₂]
  have hsnake : P.comp X (P.tensor (P.id V₂) T₂) =
      P.comp (homCast (Nat.add_zero m) rfl (P.tensor X S₂))
        (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
            (P.id C₂))) := by
    have hXS₂ : P.tensor X S₂ =
        P.comp (P.tensor X (P.id 0))
          (P.comp (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂)))
            (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂))) := by
      dsimp only [S₂]
      rw [P.tensor_comp, P.id_comp, P.tensor_comp, P.comp_id, P.id_comp]
    have hcapT₂ : P.comp (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂))
        (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
            (P.id C₂))) =
        P.comp
          (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
            (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
              (P.id D₂)))
          (P.tensor (P.id V₂) T₂) := by
      let capV : P.Hom ((V₂ + D₂) + D₂) V₂ :=
        homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
          (P.tensor (P.id V₂) (CF.map (cospanCap D₂)))
      change P.comp (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂))
          (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl (P.tensor capV (P.id C₂))) =
        P.comp (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl (P.tensor capV (P.id D₂)))
          (P.tensor (P.id V₂) T₂)
      have h1 : P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂) =
          homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) (Nat.add_assoc (V₂ + D₂) D₂ C₂)
            (P.tensor (P.id ((V₂ + D₂) + D₂)) T₂) := by
        rw [← P.tensor_assoc, P.tensor_id]
      calc
        P.comp (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂))
            (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl (P.tensor capV (P.id C₂)))
          = homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
              (P.comp (P.tensor (P.id ((V₂ + D₂) + D₂)) T₂) (P.tensor capV (P.id C₂))) := by
              rw [h1, PermPROP.homCast_comp]
        _ = homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl (P.tensor capV T₂) := by
              rw [P.tensor_comp, P.id_comp, P.comp_id]
        _ = homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
              (P.comp (P.tensor capV (P.id D₂)) (P.tensor (P.id V₂) T₂)) := by
              rw [P.tensor_comp, P.comp_id, P.id_comp]
        _ = P.comp (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl (P.tensor capV (P.id D₂)))
              (P.tensor (P.id V₂) T₂) := by
              rw [← PermPROP.homCast_comp (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl rfl, homCast_rfl]
    have hX0 : homCast (Nat.add_zero m) (Nat.add_zero (V₂ + D₂)) (P.tensor X (P.id 0)) = X :=
      P.tensor_zero_right X
    have hmid_snake : P.comp
        (homCast (Nat.add_zero (V₂ + D₂)) rfl
          (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))))
        (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
          (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
            (P.id D₂))) = P.id (V₂ + D₂) := by
      have hL : homCast (Nat.add_zero (V₂ + D₂)) rfl
          (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))) =
          homCast rfl (Nat.add_assoc V₂ D₂ (D₂ + D₂)).symm
            (P.tensor (P.id V₂)
              (homCast (Nat.add_zero D₂) rfl (P.tensor (P.id D₂) (CF.map (cospanCup D₂))))) := by
        rw [PermPROP.homCast_tensor_right, ← P.tensor_assoc, P.tensor_id, homCast_trans,
          homCast_trans]
      have hR : homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
          (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
            (P.id D₂)) =
          homCast (Nat.add_assoc V₂ D₂ (D₂ + D₂)).symm rfl
            (P.tensor (P.id V₂)
              (homCast (Nat.add_assoc D₂ D₂ D₂) (Nat.zero_add D₂)
                (P.tensor (CF.map (cospanCap D₂)) (P.id D₂)))) := by
        rw [PermPROP.homCast_tensor_left, PermPROP.homCast_tensor_right,
          ← P.tensor_assoc (P.id V₂) (CF.map (cospanCap D₂)) (P.id D₂),
          homCast_trans, homCast_trans, homCast_trans]
      rw [hL, hR, PermPROP.homCast_comp, P.tensor_comp, P.id_comp]
      have hs := congrArg CF.map (cospan_snake D₂)
      rw [CF.map_comp, CF.map_homCast, CF.map_homCast, CF.map_tensor, CF.map_tensor,
        CF.map_id] at hs
      rw [hs, P.tensor_id, homCast_rfl]
    calc
      P.comp X (P.tensor (P.id V₂) T₂)
        = P.comp (P.comp X (P.id (V₂ + D₂))) (P.tensor (P.id V₂) T₂) := by rw [P.comp_id]
      _ = P.comp (P.comp (homCast (Nat.add_zero m) (Nat.add_zero (V₂ + D₂))
            (P.tensor X (P.id 0)))
          (P.comp (homCast (Nat.add_zero (V₂ + D₂)) rfl
            (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))))
            (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
              (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                  (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
                (P.id D₂)))))
          (P.tensor (P.id V₂) T₂) := by rw [hX0, hmid_snake]
      _ = P.comp (homCast (Nat.add_zero m) (Nat.add_zero (V₂ + D₂)) (P.tensor X (P.id 0)))
            (P.comp (homCast (Nat.add_zero (V₂ + D₂)) rfl
              (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))))
              (P.comp
                (homCast (Nat.add_assoc (V₂ + D₂) D₂ D₂) rfl
                  (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                      (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
                    (P.id D₂)))
                (P.tensor (P.id V₂) T₂))) := by simp only [P.assoc]
      _ = P.comp (homCast (Nat.add_zero m) (Nat.add_zero (V₂ + D₂)) (P.tensor X (P.id 0)))
            (P.comp (homCast (Nat.add_zero (V₂ + D₂)) rfl
              (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))))
              (P.comp (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂))
                (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
                  (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                      (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
                    (P.id C₂))))) := by rw [← hcapT₂]
      _ = P.comp
            (P.comp (homCast (Nat.add_zero m) (Nat.add_zero (V₂ + D₂)) (P.tensor X (P.id 0)))
              (P.comp (homCast (Nat.add_zero (V₂ + D₂)) rfl
                (P.tensor (P.id (V₂ + D₂)) (CF.map (cospanCup D₂))))
                (homCast rfl rfl (P.tensor (P.id (V₂ + D₂)) (P.tensor (P.id D₂) T₂)))))
            (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
              (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                  (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
                (P.id C₂))) := by simp only [homCast_rfl, P.assoc]
      _ = P.comp (homCast (Nat.add_zero m) rfl (P.tensor X S₂))
            (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
              (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                  (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
                (P.id C₂))) := by
          rw [PermPROP.homCast_comp (Nat.add_zero (V₂ + D₂)) rfl rfl,
            PermPROP.homCast_comp (Nat.add_zero m) (Nat.add_zero (V₂ + D₂)) rfl, ← hXS₂]
  -- Step 2: Move `id D₂` past `T₁` via `braid D₁ D₂` / `braid D₂ C₁`.
  let swDom : CospanFinSetPROP.Hom ((V₁ + D₁) + (D₂ + D₂)) ((V₁ + D₂) + (D₁ + D₂)) :=
    homCast (Nat.add_assoc V₁ D₁ (D₂ + D₂)).symm (Nat.add_assoc V₁ D₂ (D₁ + D₂)).symm
      (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₁)
        (homCast (Nat.add_assoc D₁ D₂ D₂) (Nat.add_assoc D₂ D₁ D₂)
          (CospanFinSetPROP.tensor (CospanFinSetPROP.braid D₁ D₂) (CospanFinSetPROP.id D₂))))
  let swCodInv : CospanFinSetPROP.Hom ((V₁ + D₂) + (C₁ + C₂)) ((V₁ + C₁) + (D₂ + C₂)) :=
    homCast (Nat.add_assoc V₁ D₂ (C₁ + C₂)).symm (Nat.add_assoc V₁ C₁ (D₂ + C₂)).symm
      (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₁)
        (homCast (Nat.add_assoc D₂ C₁ C₂) (Nat.add_assoc C₁ D₂ C₂)
          (CospanFinSetPROP.tensor (CospanFinSetPROP.braid D₂ C₁) (CospanFinSetPROP.id C₂))))
  have hmid_sw : P.tensor (P.tensor (P.id V₁) T₁) (P.tensor (P.id D₂) T₂) =
      P.comp (CF.map swDom)
        (P.comp (P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)) (CF.map swCodInv)) := by
    dsimp only [swDom, swCodInv]
    rw [CF.map_homCast, CF.map_homCast, CF.map_tensor, CF.map_tensor, CF.map_id,
      CF.map_homCast, CF.map_homCast, CF.map_tensor, CF.map_tensor, CF.map_braid, CF.map_braid,
      CF.map_id, CF.map_id]
    have hT : P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂) =
        homCast (Nat.add_assoc V₁ D₂ (D₁ + D₂)).symm (Nat.add_assoc V₁ D₂ (C₁ + C₂)).symm
          (P.tensor (P.id V₁)
            (homCast (Nat.add_assoc D₂ D₁ D₂) (Nat.add_assoc D₂ C₁ C₂)
              (P.tensor (P.tensor (P.id D₂) T₁) T₂))) := by
      calc
        P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)
          = P.tensor (P.tensor (P.id V₁) (P.id D₂)) (P.tensor T₁ T₂) := by rw [P.tensor_id]
        _ = homCast (Nat.add_assoc V₁ D₂ (D₁ + D₂)).symm (Nat.add_assoc V₁ D₂ (C₁ + C₂)).symm
              (P.tensor (P.id V₁) (P.tensor (P.id D₂) (P.tensor T₁ T₂))) :=
            PermPROP.tensor_assoc_symm P (P.id V₁) (P.id D₂) (P.tensor T₁ T₂)
        _ = _ := by rw [← P.tensor_assoc (P.id D₂) T₁ T₂]
    rw [hT, PermPROP.homCast_comp, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp,
      P.id_comp, P.id_comp, PermPROP.homCast_comp, PermPROP.homCast_comp,
      P.tensor_comp, P.tensor_comp, P.id_comp, P.comp_id,
      ← P.assoc (P.braid D₁ D₂), ← P.braid_natural T₁ (P.id D₂),
      P.assoc (P.tensor T₁ (P.id D₂)), P.braid_symm, P.comp_id]
    rw [P.tensor_assoc T₁ (P.id D₂) T₂]
    exact PermPROP.tensor_assoc_symm P (P.id V₁) T₁ (P.tensor (P.id D₂) T₂)
  let inLeft : CospanFinSetPROP.Hom m ((V₁ + D₂) + (D₁ + D₂)) :=
    CospanFinSetPROP.comp
      (homCast (Nat.add_zero m) rfl (CospanFinSetPROP.tensor (inCospan A) (cospanCup D₂)))
      swDom
  let outRight : CospanFinSetPROP.Hom ((V₁ + D₂) + (C₁ + C₂)) k :=
    CospanFinSetPROP.comp swCodInv
      (CospanFinSetPROP.comp
        (CospanFinSetPROP.tensor
          (CospanFinSetPROP.comp (outCospan A) (inCospan B))
          (CospanFinSetPROP.id (D₂ + C₂)))
        (CospanFinSetPROP.comp
          (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
            (CospanFinSetPROP.tensor
              (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
              (CospanFinSetPROP.id C₂)))
          (outCospan B)))
  let bridge : CospanFinSetPROP.Hom (V₁ + D₂) Vp :=
    CospanFinSetPROP.ofCospan (Fin.addCases p₁ (p₂ ∘ allSrc B.G)) id
  have hLHS : P.comp (evalRaw F interp A) (evalRaw F interp B) =
      P.comp (CF.map inLeft)
        (P.comp (P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)) (CF.map outRight)) := by
    have hXS₂_expand : P.tensor X S₂ =
        P.comp (CF.map (CospanFinSetPROP.tensor (inCospan A) (cospanCup D₂)))
          (P.comp (P.tensor (P.tensor (P.id V₁) T₁) (P.tensor (P.id D₂) T₂))
            (CF.map (CospanFinSetPROP.tensor
              (CospanFinSetPROP.comp (outCospan A) (inCospan B))
              (CospanFinSetPROP.id (D₂ + C₂))))) := by
      dsimp only [X, S₂]
      rw [CF.map_tensor, CF.map_tensor, CF.map_id, P.tensor_comp, P.tensor_comp, P.comp_id]
    have hCap : CF.map (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (CospanFinSetPROP.tensor
            (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
            (CospanFinSetPROP.id C₂))) =
        homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (P.tensor (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (P.tensor (P.id V₂) (CF.map (cospanCap D₂))))
            (P.id C₂)) := by
      rw [CF.map_homCast, CF.map_tensor, CF.map_homCast, CF.map_tensor, CF.map_id, CF.map_id]
    calc
      P.comp (evalRaw F interp A) (evalRaw F interp B)
        = P.comp (P.comp X (P.tensor (P.id V₂) T₂)) (CF.map (outCospan B)) := by
            rw [hX, ← P.assoc]
      _ = P.comp (P.comp (homCast (Nat.add_zero m) rfl (P.tensor X S₂))
            (CF.map (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
              (CospanFinSetPROP.tensor
                (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                  (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
                (CospanFinSetPROP.id C₂)))))
            (CF.map (outCospan B)) := by rw [hsnake, hCap]
      _ = P.comp (P.comp
            (P.comp (CF.map (homCast (Nat.add_zero m) rfl
              (CospanFinSetPROP.tensor (inCospan A) (cospanCup D₂))))
              (P.comp (P.comp (CF.map swDom)
                (P.comp (P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)) (CF.map swCodInv)))
                (CF.map (CospanFinSetPROP.tensor
                  (CospanFinSetPROP.comp (outCospan A) (inCospan B))
                  (CospanFinSetPROP.id (D₂ + C₂))))))
            (CF.map (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
              (CospanFinSetPROP.tensor
                (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                  (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
                (CospanFinSetPROP.id C₂)))))
            (CF.map (outCospan B)) := by
          rw [hXS₂_expand, hmid_sw, CF.map_homCast, homCast_rfl, homCast_rfl]
      _ = P.comp (CF.map inLeft)
            (P.comp (P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)) (CF.map outRight)) := by
          dsimp only [inLeft, outRight]
          simp only [CF.map_comp, P.assoc]
  -- Step 3: Two pure `CospanFinSetPROP` equations for `bridge`!
  have hsumDom : D₁ + D₂ = sumDom (A.comp B).G := sumDom_disjUnion A.G B.G
  have hsumCod : C₁ + C₂ = sumCod (A.comp B).G := sumCod_disjUnion A.G B.G
  have hallSrcAB : ∀ x : Fin (D₁ + D₂),
      allSrc (A.comp B).G (Fin.cast hsumDom x) =
        Fin.addCases (p₁ ∘ allSrc A.G) (p₂ ∘ allSrc B.G) x := by
    intro x
    have h := allSrc_disjUnion A.G B.G x
    change (Fin.addCases
        (fun i => Fintype.equivFin (Pushout A.right B.left) (pushoutInl A.right B.left i))
        (fun j => Fintype.equivFin (Pushout A.right B.left) (pushoutInr A.right B.left j)) :
        Fin (A.G.V + B.G.V) → Fin Vp)
      (allSrc (FinHypergraph.disjUnion A.G B.G) (Fin.cast hsumDom x)) = _
    rw [h]
    refine Fin.addCases (fun d₁ => ?_) (fun d₂ => ?_) x
    · rw [Fin.addCases_left, Fin.addCases_left]
      dsimp only [Function.comp_apply]
      rw [Fin.addCases_left]
      exact (FinHypergraph.pushoutInlHom_vMap A.G B.G A.right B.left _).symm
    · rw [Fin.addCases_right, Fin.addCases_right]
      dsimp only [Function.comp_apply]
      rw [Fin.addCases_right]
      exact (FinHypergraph.pushoutInrHom_vMap A.G B.G A.right B.left _).symm
  have hallTgtAB : ∀ x : Fin (C₁ + C₂),
      allTgt (A.comp B).G (Fin.cast hsumCod x) =
        Fin.addCases (p₁ ∘ allTgt A.G) (p₂ ∘ allTgt B.G) x := by
    intro x
    have h := allTgt_disjUnion A.G B.G x
    change (Fin.addCases
        (fun i => Fintype.equivFin (Pushout A.right B.left) (pushoutInl A.right B.left i))
        (fun j => Fintype.equivFin (Pushout A.right B.left) (pushoutInr A.right B.left j)) :
        Fin (A.G.V + B.G.V) → Fin Vp)
      (allTgt (FinHypergraph.disjUnion A.G B.G) (Fin.cast hsumCod x)) = _
    rw [h]
    refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) x
    · rw [Fin.addCases_left, Fin.addCases_left]
      dsimp only [Function.comp_apply]
      rw [Fin.addCases_left]
      exact (FinHypergraph.pushoutInlHom_vMap A.G B.G A.right B.left _).symm
    · rw [Fin.addCases_right, Fin.addCases_right]
      dsimp only [Function.comp_apply]
      rw [Fin.addCases_right]
      exact (FinHypergraph.pushoutInrHom_vMap A.G B.G A.right B.left _).symm
  -- Explicit cospan formula for `inLeft`.
  have hinLeft_eq : inLeft = CospanFinSetPROP.ofCospan
      (Fin.castAdd D₂ ∘ A.left)
      (Fin.addCases id (Fin.addCases (Fin.castAdd D₂ ∘ allSrc A.G) (Fin.natAdd V₁))) := by
    let swFun : Fin ((V₁ + D₁) + (D₂ + D₂)) ≃ Fin ((V₁ + D₂) + (D₁ + D₂)) :=
      (finCongr ((Nat.add_assoc V₁ D₁ (D₂ + D₂)))).trans
        ((finEquivTensor (Equiv.refl (Fin V₁))
          ((finCongr ((Nat.add_assoc D₁ D₂ D₂).symm)).trans
            ((finEquivTensor (finEquivBraid D₁ D₂) (Equiv.refl (Fin D₂))).trans
              (finCongr ((Nat.add_assoc D₂ D₁ D₂)))))).trans
          (finCongr ((Nat.add_assoc V₁ D₂ (D₁ + D₂)).symm)))
    have hsw : swDom = CospanFinSetPROP.ofCospan (swFun : Fin _ → Fin _) id := by
      dsimp only [swDom]
      rw [cospan_id_eq, cospan_id_eq, cospan_braid_eq, cospan_tensor_ofCospan, cospan_homCast,
        cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (finCongr (by omega)) ?_ ?_
      · intro x
        apply Fin.ext
        dsimp only [swFun, Function.comp_apply]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Function.comp_apply,
          finFunTensor_apply_val, finEquivTensor_apply_val, Equiv.refl_apply, id_eq]
      · intro y
        apply Fin.ext
        dsimp only [Function.comp_apply]
        simp only [finCongr_apply, Fin.val_cast, Function.comp_apply, finFunTensor_apply_val, id_eq]
        split_ifs <;> omega
    have h1 : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_zero m) rfl
        (CospanFinSetPROP.tensor (inCospan A) (cospanCup D₂)) =
        CospanFinSetPROP.ofCospan (Fin.castAdd D₂ ∘ A.left)
          (Fin.addCases (Fin.addCases (Fin.castAdd D₂) (Fin.castAdd D₂ ∘ allSrc A.G))
            (Fin.addCases (Fin.natAdd V₁) (Fin.natAdd V₁))) := by
      dsimp only [inCospan, cospanCup]
      rw [cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (Equiv.refl _) ?_ ?_
      · intro i
        apply Fin.ext
        dsimp only [Equiv.refl_apply, Function.comp_apply]
        simp only [finFunTensor_apply_val, Fin.val_cast, Fin.val_castAdd, i.isLt, ↓reduceDIte]
      · intro x
        dsimp only [Equiv.refl_apply, Function.comp_apply]
        rw [Fin.cast_eq_self]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · refine Fin.addCases (fun _ => by
            rw [finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
            rfl)
            (fun _ => by
            rw [finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_right,
              Fin.addCases_right]
            rfl) a
        · refine Fin.addCases (fun _ => by
            rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]
            rfl)
            (fun _ => by
            rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right,
              Fin.addCases_right]
            rfl) b
    dsimp only [inLeft]
    rw [h1, hsw]
    let fL : Fin ((V₁ + D₁) + (D₂ + D₂)) → Fin (V₁ + D₂) :=
      Fin.addCases (Fin.addCases (Fin.castAdd D₂) (Fin.castAdd D₂ ∘ allSrc A.G))
        (Fin.addCases (Fin.natAdd V₁) (Fin.natAdd V₁))
    let qR : Fin ((V₁ + D₂) + (D₁ + D₂)) → Fin (V₁ + D₂) :=
      Fin.addCases id (Fin.addCases (Fin.castAdd D₂ ∘ allSrc A.G) (Fin.natAdd V₁))
    have hpo : IsPushout fL (swFun : Fin _ → Fin _) id qR := by
      have hcomm : ∀ x, fL x = qR (swFun x) := by
        intro x
        refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · refine Fin.addCases (fun v₁ => ?_) (fun d₁ => ?_) a
          · have h : swFun (Fin.castAdd (D₂ + D₂) (Fin.castAdd D₁ v₁)) =
                Fin.castAdd (D₁ + D₂) (Fin.castAdd D₂ v₁) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
                Fin.val_castAdd, Equiv.refl_apply, v₁.isLt, ↓reduceDIte]
            rw [h]; dsimp only [fL, qR]
            rw [Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]; rfl
          · have h : swFun (Fin.castAdd (D₂ + D₂) (Fin.natAdd V₁ d₁)) =
                Fin.natAdd (V₁ + D₂) (Fin.castAdd D₂ d₁) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [h]; dsimp only [fL, qR]
            rw [Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
        · refine Fin.addCases (fun d₂ => ?_) (fun d₂' => ?_) b
          · have h : swFun (Fin.natAdd (V₁ + D₁) (Fin.castAdd D₂ d₂)) =
                Fin.castAdd (D₁ + D₂) (Fin.natAdd V₁ d₂) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [h]; dsimp only [fL, qR]
            rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_left]; rfl
          · have h : swFun (Fin.natAdd (V₁ + D₁) (Fin.natAdd D₂ d₂')) =
                Fin.natAdd (V₁ + D₂) (Fin.natAdd D₁ d₂') := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Equiv.refl_apply]
              split_ifs <;> omega
            rw [h]; dsimp only [fL, qR]
            rw [Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
      refine ⟨hcomm, fun u v huv => ⟨u, ⟨fun _ => rfl, fun j => ?_⟩,
        fun h ⟨hl, _⟩ => funext hl⟩⟩
      have h := huv (swFun.symm j)
      rw [Equiv.apply_symm_apply] at h
      have hc := hcomm (swFun.symm j)
      rw [Equiv.apply_symm_apply] at hc
      rw [← hc]; exact h
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    rfl
  -- Equation (I): `inLeft ≫ (bridge ⊗ id_{D₁ + D₂}) = homCast rfl _ (inCospan (A.comp B))`.
  have hEq1 : CospanFinSetPROP.comp inLeft
      (CospanFinSetPROP.tensor bridge (CospanFinSetPROP.id (D₁ + D₂))) =
      homCast rfl (congrArg (Vp + ·) hsumDom.symm) (inCospan (A.comp B)) := by
    rw [hinLeft_eq]
    have hbrT : CospanFinSetPROP.tensor bridge (CospanFinSetPROP.id (D₁ + D₂)) =
        CospanFinSetPROP.ofCospan
          (finFunTensor (Fin.addCases p₁ (p₂ ∘ allSrc B.G)) id)
          (finFunTensor id id) := rfl
    rw [hbrT]
    have hpo : IsPushout
        (Fin.addCases id (Fin.addCases (Fin.castAdd D₂ ∘ allSrc A.G) (Fin.natAdd V₁)))
        (finFunTensor (Fin.addCases p₁ (p₂ ∘ allSrc B.G)) id)
        (Fin.addCases p₁ (p₂ ∘ allSrc B.G))
        (Fin.addCases id (Fin.addCases (p₁ ∘ allSrc A.G) (p₂ ∘ allSrc B.G))) := by
      refine ⟨fun x => ?_, ?_⟩
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · simp [V₁, D₂, finFunTensor_apply_castAdd]
        · refine Fin.addCases (fun _ => by simp [V₁, D₂, finFunTensor_apply_natAdd])
            (fun _ => by simp [V₁, D₂, finFunTensor_apply_natAdd]) b
      · intro s u v huv
        have hL : ∀ w : Fin (V₁ + D₂), u w = v (Fin.castAdd (D₁ + D₂)
            (Fin.addCases p₁ (p₂ ∘ allSrc B.G) w)) := fun w => by
          simpa [V₁, D₁, D₂, finFunTensor_apply_castAdd] using huv (Fin.castAdd (D₁ + D₂) w)
        have hR : ∀ d : Fin (D₁ + D₂),
            u (Fin.addCases (Fin.castAdd D₂ ∘ allSrc A.G) (Fin.natAdd V₁) d) =
              v (Fin.natAdd Vp d) := fun d => by
          simpa [V₁, D₁, D₂, finFunTensor_apply_natAdd] using huv (Fin.natAdd (V₁ + D₂) d)
        refine ⟨fun z => v (Fin.castAdd (D₁ + D₂) z), ⟨?_, ?_⟩, ?_⟩
        · intro w; exact (hL w).symm
        · intro y
          refine Fin.addCases (fun z => by simp [Vp, D₁, D₂]) (fun d => ?_) y
          refine Fin.addCases (fun d₁ => ?_) (fun d₂ => ?_) d
          · simp only [Fin.addCases_right, Fin.addCases_left, Function.comp_apply]
            have h1 := hL (Fin.castAdd D₂ (allSrc A.G d₁))
            have h2 := hR (Fin.castAdd D₂ d₁)
            simp only [Fin.addCases_left, Function.comp_apply] at h1 h2
            exact h1.symm.trans h2
          · simp only [Fin.addCases_right, Function.comp_apply]
            have h1 := hL (Fin.natAdd V₁ d₂)
            have h2 := hR (Fin.natAdd D₁ d₂)
            simp only [Fin.addCases_right, Function.comp_apply] at h1 h2
            exact h1.symm.trans h2
        · intro h ⟨_, hr⟩
          funext z
          simpa [Vp, D₁, D₂] using hr (Fin.castAdd (D₁ + D₂) z)
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    dsimp only [inCospan]
    rw [cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin Vp)) ?_ ?_
    · intro i; simp [V₁, D₂, p₁]
    · intro x
      dsimp only [Equiv.refl_apply, Function.comp_apply]
      refine Fin.addCases (fun v => ?_) (fun d => ?_) x
      · have hcast : Fin.cast (congrArg (Vp + ·) hsumDom) (Fin.castAdd (D₁ + D₂) v) =
            Fin.castAdd (sumDom (A.comp B).G) v := by apply Fin.ext; simp
        rw [hcast, finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_left]; rfl
      · have hcast : Fin.cast (congrArg (Vp + ·) hsumDom) (Fin.natAdd Vp d) =
            Fin.natAdd Vp (Fin.cast hsumDom d) := by apply Fin.ext; simp
        rw [hcast, finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right, id_eq]
        exact (hallSrcAB d).symm
  -- Explicit cospan formula for `outRight`: apex `Vp`!
  have houtRight_eq : outRight = CospanFinSetPROP.ofCospan
      (Fin.addCases (Fin.addCases p₁ (p₂ ∘ allSrc B.G))
        (Fin.addCases (p₁ ∘ allTgt A.G) (p₂ ∘ allTgt B.G)))
      (p₂ ∘ B.right) := by
    have houtA_inB : CospanFinSetPROP.comp (outCospan A) (inCospan B) =
        CospanFinSetPROP.ofCospan (Fin.addCases p₁ (p₁ ∘ allTgt A.G))
          (Fin.addCases p₂ (p₂ ∘ allSrc B.G)) := by
      dsimp only [outCospan, inCospan]
      rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpoV]
      refine cospan_sound (Equiv.refl (Fin Vp)) ?_ ?_
      · intro x; refine Fin.addCases (fun _ => by simp [V₁]) (fun _ => by simp [V₁]) x
      · intro y; refine Fin.addCases (fun _ => by simp [V₂]) (fun _ => by simp [V₂]) y
    have hcap_outB : CospanFinSetPROP.comp
        (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (CospanFinSetPROP.tensor
            (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
            (CospanFinSetPROP.id C₂)))
        (outCospan B) =
        CospanFinSetPROP.ofCospan
          (Fin.addCases id (Fin.addCases (Fin.natAdd V₂) (Fin.castAdd D₂ ∘ allTgt B.G)))
          (Fin.castAdd D₂ ∘ B.right) := by
      have hcap_mk : homCast (Hom := CospanFinSetPROP.Hom) (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
          (CospanFinSetPROP.tensor
            (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
              (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
            (CospanFinSetPROP.id C₂)) =
          CospanFinSetPROP.ofCospan
            (Fin.addCases (Fin.addCases (Fin.castAdd C₂ ∘ Fin.castAdd D₂)
                (Fin.castAdd C₂ ∘ Fin.natAdd V₂))
              (Fin.addCases (Fin.castAdd C₂ ∘ Fin.natAdd V₂) (Fin.natAdd (V₂ + D₂))))
            (Fin.addCases (Fin.castAdd C₂ ∘ Fin.castAdd D₂) (Fin.natAdd (V₂ + D₂))) := by
        rw [cospan_id_eq, cospan_id_eq, cospanCap, cospan_tensor_ofCospan, cospan_homCast,
          cospan_tensor_ofCospan, cospan_homCast]
        refine cospan_sound (Equiv.refl (Fin ((V₂ + D₂) + C₂))) ?_ ?_
        · intro x
          dsimp only [Equiv.refl_apply, Function.comp_apply]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · refine Fin.addCases (fun v₂ => ?_) (fun d₂ => ?_) a
            · apply Fin.ext
              simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_castAdd, Fin.addCases_left,
                Function.comp_apply, id_eq]
              have h1 : v₂.val < V₂ + D₂ + D₂ := by omega
              have h2 : v₂.val < V₂ := v₂.isLt
              simp [h1, h2]
            · apply Fin.ext
              simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_castAdd, Fin.val_natAdd,
                Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
              have h1 : V₂ + d₂.val < V₂ + D₂ + D₂ := by omega
              have h2 : ¬ (V₂ + d₂.val < V₂) := by omega
              simp only [h1, ↓reduceDIte, h2]
              have heq : (⟨V₂ + d₂.val - V₂, by omega⟩ : Fin (D₂ + D₂)) = Fin.castAdd D₂ d₂ := by
                apply Fin.ext; simp
              rw [heq]; simp
          · refine Fin.addCases (fun d₂ => ?_) (fun c₂ => ?_) b
            · apply Fin.ext
              simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_castAdd, Fin.val_natAdd,
                Fin.addCases_left, Fin.addCases_right, Function.comp_apply]
              have h1 : V₂ + D₂ + d₂.val < V₂ + D₂ + D₂ := by omega
              have h2 : ¬ (V₂ + D₂ + d₂.val < V₂) := by omega
              simp only [h1, ↓reduceDIte, h2]
              have heq : (⟨V₂ + D₂ + d₂.val - V₂, by omega⟩ : Fin (D₂ + D₂)) =
                  Fin.natAdd D₂ d₂ := by apply Fin.ext; simp only [Fin.val_natAdd]; omega
              rw [heq, Fin.addCases_right]; rfl
            · apply Fin.ext
              simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_natAdd, Fin.addCases_right,
                id_eq]
              have h1 : ¬ (V₂ + D₂ + (D₂ + c₂.val) < V₂ + D₂ + D₂) := by omega
              simp only [h1, ↓reduceDIte]
              omega
        · intro y
          dsimp only [Equiv.refl_apply, Function.comp_apply]
          rw [Fin.cast_eq_self]
          refine Fin.addCases (fun v₂ => ?_) (fun c₂ => ?_) y
          · apply Fin.ext
            simp only [Fin.val_cast, finFunTensor_apply_val, Fin.val_castAdd, Fin.addCases_left,
              Function.comp_apply, id_eq, v₂.isLt, ↓reduceDIte]
          · apply Fin.ext
            simp only [finFunTensor_apply_val, Fin.val_natAdd, Fin.addCases_right, id_eq]
            have h1 : ¬ (V₂ + c₂.val < V₂) := by omega
            simp only [h1, ↓reduceDIte]
            omega
      rw [hcap_mk]
      dsimp only [outCospan]
      have hpo_cap : IsPushout
          (Fin.addCases (Fin.castAdd C₂ ∘ Fin.castAdd D₂) (Fin.natAdd (V₂ + D₂)))
          (Fin.addCases id (allTgt B.G))
          (Fin.addCases id (Fin.castAdd D₂ ∘ allTgt B.G))
          (Fin.castAdd D₂) := by
        refine ⟨fun x => ?_, ?_⟩
        · refine Fin.addCases (fun _ => by simp [V₂, C₂]) (fun _ => by simp [V₂, C₂]) x
        · intro s u v huv
          have hv : ∀ w : Fin V₂, u (Fin.castAdd C₂ (Fin.castAdd D₂ w)) = v w := fun w => by
            simpa [V₂, C₂] using huv (Fin.castAdd C₂ w)
          have hc : ∀ c : Fin C₂, u (Fin.natAdd (V₂ + D₂) c) = v (allTgt B.G c) := fun c => by
            simpa [V₂, C₂] using huv (Fin.natAdd V₂ c)
          refine ⟨fun z => u (Fin.castAdd C₂ z), ⟨?_, ?_⟩, ?_⟩
          · intro x
            refine Fin.addCases (fun _ => by simp [V₂, D₂, C₂]) (fun c => ?_) x
            simp [V₂, D₂, C₂, hv, hc]
          · intro w; simp [V₂, D₂, C₂, hv]
          · intro h ⟨hl, _⟩
            funext z
            simpa [V₂, D₂, C₂] using hl (Fin.castAdd C₂ z)
      rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo_cap]
      refine cospan_sound (Equiv.refl (Fin (V₂ + D₂))) ?_ (fun _ => rfl)
      intro x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · refine Fin.addCases (fun _ => by simp [V₂, D₂, C₂]) (fun _ => by simp [V₂, D₂, C₂]) a
      · refine Fin.addCases (fun _ => by simp [V₂, D₂, C₂]) (fun _ => by simp [V₂, D₂, C₂]) b
    have hmid_out : CospanFinSetPROP.comp
        (CospanFinSetPROP.tensor
          (CospanFinSetPROP.comp (outCospan A) (inCospan B))
          (CospanFinSetPROP.id (D₂ + C₂)))
        (CospanFinSetPROP.comp
          (homCast (Nat.add_assoc (V₂ + D₂) D₂ C₂) rfl
            (CospanFinSetPROP.tensor
              (homCast (Nat.add_assoc V₂ D₂ D₂).symm (Nat.add_zero V₂)
                (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₂) (cospanCap D₂)))
              (CospanFinSetPROP.id C₂)))
          (outCospan B)) =
        CospanFinSetPROP.ofCospan
          (Fin.addCases (Fin.addCases p₁ (p₁ ∘ allTgt A.G))
            (Fin.addCases (p₂ ∘ allSrc B.G) (p₂ ∘ allTgt B.G)))
          (p₂ ∘ B.right) := by
      rw [houtA_inB, hcap_outB]
      have ht : CospanFinSetPROP.tensor
          (CospanFinSetPROP.ofCospan (Fin.addCases p₁ (p₁ ∘ allTgt A.G))
            (Fin.addCases p₂ (p₂ ∘ allSrc B.G)))
          (CospanFinSetPROP.id (D₂ + C₂)) =
          CospanFinSetPROP.ofCospan
            (finFunTensor (Fin.addCases p₁ (p₁ ∘ allTgt A.G)) id)
            (finFunTensor (Fin.addCases p₂ (p₂ ∘ allSrc B.G)) id) := rfl
      rw [ht]
      have hpo_m : IsPushout
          (finFunTensor (Fin.addCases p₂ (p₂ ∘ allSrc B.G)) id)
          (Fin.addCases id (Fin.addCases (Fin.natAdd V₂) (Fin.castAdd D₂ ∘ allTgt B.G)))
          (Fin.addCases id (Fin.addCases (p₂ ∘ allSrc B.G) (p₂ ∘ allTgt B.G)))
          (Fin.addCases p₂ (p₂ ∘ allSrc B.G)) := by
        refine ⟨fun x => ?_, ?_⟩
        · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · refine Fin.addCases (fun _ => by simp [V₂, D₂, finFunTensor_apply_castAdd])
              (fun _ => by simp [V₂, D₂, finFunTensor_apply_castAdd]) a
          · refine Fin.addCases (fun _ => by simp [V₂, D₂, finFunTensor_apply_natAdd])
              (fun _ => by simp [V₂, D₂, finFunTensor_apply_natAdd]) b
        · intro s u v huv
          have hv2 : ∀ w : Fin V₂, u (Fin.castAdd (D₂ + C₂) (p₂ w)) = v (Fin.castAdd D₂ w) :=
            fun w => by
              simpa [V₂, D₂, C₂, finFunTensor_apply_castAdd] using
                huv (Fin.castAdd (D₂ + C₂) (Fin.castAdd D₂ w))
          have hd2a : ∀ d : Fin D₂, u (Fin.castAdd (D₂ + C₂) (p₂ (allSrc B.G d))) =
              v (Fin.natAdd V₂ d) := fun d => by
            simpa [V₂, D₂, C₂, finFunTensor_apply_castAdd] using
              huv (Fin.castAdd (D₂ + C₂) (Fin.natAdd V₂ d))
          have hd2b : ∀ d : Fin D₂, u (Fin.natAdd Vp (Fin.castAdd C₂ d)) =
              v (Fin.natAdd V₂ d) := fun d => by
            simpa [V₂, D₂, C₂, finFunTensor_apply_natAdd] using
              huv (Fin.natAdd (V₂ + D₂) (Fin.castAdd C₂ d))
          have hc2 : ∀ c : Fin C₂, u (Fin.natAdd Vp (Fin.natAdd D₂ c)) =
              v (Fin.castAdd D₂ (allTgt B.G c)) := fun c => by
            simpa [V₂, D₂, C₂, finFunTensor_apply_natAdd] using
              huv (Fin.natAdd (V₂ + D₂) (Fin.natAdd D₂ c))
          refine ⟨fun z => u (Fin.castAdd (D₂ + C₂) z), ⟨?_, ?_⟩, ?_⟩
          · intro x
            refine Fin.addCases (fun _ => by simp [Vp, D₂, C₂]) (fun dc => ?_) x
            refine Fin.addCases (fun d => ?_) (fun c => ?_) dc
            · simp [Vp, D₂, C₂, hd2a, hd2b]
            · simp [Vp, D₂, C₂, hv2, hc2]
          · intro y
            refine Fin.addCases (fun w => by simp [V₂, D₂, hv2])
              (fun d => by simp [V₂, D₂, hd2a]) y
          · intro h ⟨hl, _⟩
            funext z
            simpa [Vp, D₂, C₂] using hl (Fin.castAdd (D₂ + C₂) z)
      rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo_m]
      refine cospan_sound (Equiv.refl (Fin Vp)) ?_ (fun _ => by simp [V₂, D₂])
      intro x
      refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · refine Fin.addCases (fun _ => by simp [V₁, D₂, C₂, finFunTensor_apply_castAdd])
          (fun _ => by simp [V₁, D₂, C₂, finFunTensor_apply_castAdd]) a
      · refine Fin.addCases (fun _ => by simp [V₁, D₂, C₂, finFunTensor_apply_natAdd])
          (fun _ => by simp [V₁, D₂, C₂, finFunTensor_apply_natAdd]) b
    let swFunC : Fin ((V₁ + D₂) + (C₁ + C₂)) ≃ Fin ((V₁ + C₁) + (D₂ + C₂)) :=
      (finCongr ((Nat.add_assoc V₁ D₂ (C₁ + C₂)))).trans
        ((finEquivTensor (Equiv.refl (Fin V₁))
          ((finCongr ((Nat.add_assoc D₂ C₁ C₂).symm)).trans
            ((finEquivTensor (finEquivBraid D₂ C₁) (Equiv.refl (Fin C₂))).trans
              (finCongr ((Nat.add_assoc C₁ D₂ C₂)))))).trans
          (finCongr ((Nat.add_assoc V₁ C₁ (D₂ + C₂)).symm)))
    have hswC : swCodInv = CospanFinSetPROP.ofCospan (swFunC : Fin _ → Fin _) id := by
      dsimp only [swCodInv]
      rw [cospan_id_eq, cospan_id_eq, cospan_braid_eq, cospan_tensor_ofCospan, cospan_homCast,
        cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (finCongr (by omega)) ?_ ?_
      · intro x
        apply Fin.ext
        dsimp only [swFunC, Function.comp_apply]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Function.comp_apply,
          finFunTensor_apply_val, finEquivTensor_apply_val, Equiv.refl_apply, id_eq]
      · intro y
        apply Fin.ext
        dsimp only [Function.comp_apply]
        simp only [finCongr_apply, Fin.val_cast, Function.comp_apply, finFunTensor_apply_val, id_eq]
        split_ifs <;> omega
    dsimp only [outRight]
    rw [hmid_out, hswC]
    have hpo_sw : IsPushout (id : Fin _ → Fin _)
        (Fin.addCases (Fin.addCases p₁ (p₁ ∘ allTgt A.G))
          (Fin.addCases (p₂ ∘ allSrc B.G) (p₂ ∘ allTgt B.G)))
        (Fin.addCases (Fin.addCases p₁ (p₁ ∘ allTgt A.G))
          (Fin.addCases (p₂ ∘ allSrc B.G) (p₂ ∘ allTgt B.G)))
        id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo_sw]
    refine cospan_sound (Equiv.refl (Fin Vp)) ?_ (fun _ => rfl)
    intro x
    dsimp only [Equiv.refl_apply, Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · refine Fin.addCases (fun v₁ => ?_) (fun d₂ => ?_) a
      · have h : swFunC (Fin.castAdd (C₁ + C₂) (Fin.castAdd D₂ v₁)) =
            Fin.castAdd (D₂ + C₂) (Fin.castAdd C₁ v₁) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
            Fin.val_castAdd, Equiv.refl_apply, v₁.isLt, ↓reduceDIte]
        rw [h, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left, Fin.addCases_left]
      · have h : swFunC (Fin.castAdd (C₁ + C₂) (Fin.natAdd V₁ d₂)) =
            Fin.natAdd (V₁ + C₁) (Fin.castAdd C₂ d₂) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, Fin.addCases_right, Fin.addCases_left, Fin.addCases_left, Fin.addCases_right]
    · refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) b
      · have h : swFunC (Fin.natAdd (V₁ + D₂) (Fin.castAdd C₂ c₁)) =
            Fin.castAdd (D₂ + C₂) (Fin.natAdd V₁ c₁) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, Fin.addCases_left, Fin.addCases_right, Fin.addCases_right, Fin.addCases_left]
      · have h : swFunC (Fin.natAdd (V₁ + D₂) (Fin.natAdd C₁ c₂)) =
            Fin.natAdd (V₁ + C₁) (Fin.natAdd D₂ c₂) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right, Fin.addCases_right]
  -- Equation (II): `(bridge ⊗ id_{C₁ + C₂}) ≫ homCast _ rfl (outCospan (A.comp B)) = outRight`.
  have hEq2 : CospanFinSetPROP.comp
      (CospanFinSetPROP.tensor bridge (CospanFinSetPROP.id (C₁ + C₂)))
      (homCast (congrArg (Vp + ·) hsumCod.symm) rfl (outCospan (A.comp B))) =
      outRight := by
    rw [houtRight_eq]
    have hbrT : CospanFinSetPROP.tensor bridge (CospanFinSetPROP.id (C₁ + C₂)) =
        CospanFinSetPROP.ofCospan
          (finFunTensor (Fin.addCases p₁ (p₂ ∘ allSrc B.G)) id)
          (finFunTensor id id) := rfl
    have houtAB : homCast (Hom := CospanFinSetPROP.Hom)
        (congrArg (Vp + ·) hsumCod.symm) rfl (outCospan (A.comp B)) =
        CospanFinSetPROP.ofCospan
          (Fin.addCases id (Fin.addCases (p₁ ∘ allTgt A.G) (p₂ ∘ allTgt B.G)))
          (p₂ ∘ B.right) := by
      dsimp only [outCospan]
      rw [cospan_homCast]
      refine cospan_sound (Equiv.refl (Fin Vp)) ?_ (fun _ => rfl)
      intro x
      dsimp only [Equiv.refl_apply, Function.comp_apply]
      refine Fin.addCases (fun v => ?_) (fun c => ?_) x
      · have hc : Fin.cast (congrArg (Vp + ·) hsumCod) (Fin.castAdd (C₁ + C₂) v) =
            Fin.castAdd (sumCod (A.comp B).G) v := by apply Fin.ext; simp
        rw [hc, Fin.addCases_left, Fin.addCases_left]
      · have hc : Fin.cast (congrArg (Vp + ·) hsumCod) (Fin.natAdd Vp c) =
            Fin.natAdd Vp (Fin.cast hsumCod c) := by apply Fin.ext; simp
        rw [hc, Fin.addCases_right, Fin.addCases_right]
        exact hallTgtAB c
    rw [hbrT, houtAB]
    have hpo : IsPushout (finFunTensor id id)
        (Fin.addCases id (Fin.addCases (p₁ ∘ allTgt A.G) (p₂ ∘ allTgt B.G)))
        (Fin.addCases id (Fin.addCases (p₁ ∘ allTgt A.G) (p₂ ∘ allTgt B.G)))
        id := by
      have hid : (finFunTensor (id : Fin Vp → Fin Vp) (id : Fin (C₁ + C₂) → Fin (C₁ + C₂))) = id :=
        FinSetPROP.tensor_id Vp (C₁ + C₂)
      rw [hid]
      exact ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    refine cospan_sound (Equiv.refl (Fin Vp)) ?_ (fun _ => rfl)
    intro x
    dsimp only [Equiv.refl_apply, Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · rw [finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_left]; rfl
    · rw [finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right]; rfl
  -- Step 4: Slide `bridge` past `T₁ ⊗ T₂` and finish!
  rw [hLHS, ← hEq2, CF.map_comp (f := CospanFinSetPROP.tensor bridge _), CF.map_tensor, CF.map_id,
    ← P.assoc (P.tensor (P.id (V₁ + D₂)) (P.tensor T₁ T₂)),
    P.tensor_comp, P.id_comp, P.comp_id]
  have hslide : P.tensor (CF.map bridge) (P.tensor T₁ T₂) =
      P.comp (P.tensor (CF.map bridge) (P.id (D₁ + D₂)))
        (P.tensor (P.id Vp) (P.tensor T₁ T₂)) := by
    rw [P.tensor_comp, P.comp_id, P.id_comp]
  rw [hslide, P.assoc (P.tensor (CF.map bridge) (P.id (D₁ + D₂))),
    ← P.assoc (CF.map inLeft), ← CF.map_id (D₁ + D₂), ← CF.map_tensor, ← CF.map_comp, hEq1]
  change P.comp (CF.map (inCospan (A.comp B)))
      (P.comp (P.tensor (P.id Vp) (tensorGens interp (A.comp B).G))
        (CF.map (outCospan (A.comp B)))) = _
  have htgAB : tensorGens interp (A.comp B).G = homCast hsumDom hsumCod (P.tensor T₁ T₂) :=
    tensorGens_disjUnion interp A.G B.G
  rw [htgAB, PermPROP.homCast_tensor_right, CF.map_homCast, CF.map_homCast]
  have hmid_cast : ∀ {a b b' c c' d : ℕ} (hb : b = b') (hc : c = c')
      (f : P.Hom a b') (m : P.Hom b c) (g : P.Hom c' d),
      P.comp f (P.comp (homCast hb hc m) g) =
        P.comp (homCast rfl hb.symm f) (P.comp m (homCast hc.symm rfl g)) := by
    rintro _ _ _ _ _ _ rfl rfl _ _ _; rfl
  exact hmid_cast (congrArg (Vp + ·) hsumDom) (congrArg (Vp + ·) hsumCod) _ _ _

/-- `evalRaw` preserves parallel tensor `A.tensor B`. -/
theorem evalRaw_tensor {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m₁ n₁ m₂ n₂ : ℕ}
    (A : RawOpenHypergraph S m₁ n₁) (B : RawOpenHypergraph S m₂ n₂) :
    evalRaw F interp (A.tensor B) = P.tensor (evalRaw F interp A) (evalRaw F interp B) := by
  set CF := CospanFinSetPROP.elim F
  let V₁ := A.G.V; let V₂ := B.G.V
  let D₁ := sumDom A.G; let C₁ := sumCod A.G
  let D₂ := sumDom B.G; let C₂ := sumCod B.G
  let T₁ := tensorGens interp A.G; let T₂ := tensorGens interp B.G
  let swDom : CospanFinSetPROP.Hom ((V₁ + D₁) + (V₂ + D₂)) ((V₁ + V₂) + (D₁ + D₂)) :=
    homCast (Nat.add_assoc V₁ D₁ (V₂ + D₂)).symm (Nat.add_assoc V₁ V₂ (D₁ + D₂)).symm
      (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₁)
        (homCast (Nat.add_assoc D₁ V₂ D₂) (Nat.add_assoc V₂ D₁ D₂)
          (CospanFinSetPROP.tensor (CospanFinSetPROP.braid D₁ V₂) (CospanFinSetPROP.id D₂))))
  let swCodInv : CospanFinSetPROP.Hom ((V₁ + V₂) + (C₁ + C₂)) ((V₁ + C₁) + (V₂ + C₂)) :=
    homCast (Nat.add_assoc V₁ V₂ (C₁ + C₂)).symm (Nat.add_assoc V₁ C₁ (V₂ + C₂)).symm
      (CospanFinSetPROP.tensor (CospanFinSetPROP.id V₁)
        (homCast (Nat.add_assoc V₂ C₁ C₂) (Nat.add_assoc C₁ V₂ C₂)
          (CospanFinSetPROP.tensor (CospanFinSetPROP.braid V₂ C₁) (CospanFinSetPROP.id C₂))))
  have hmid : P.tensor (P.tensor (P.id V₁) T₁) (P.tensor (P.id V₂) T₂) =
      P.comp (CF.map swDom)
        (P.comp (P.tensor (P.id (V₁ + V₂)) (P.tensor T₁ T₂)) (CF.map swCodInv)) := by
    dsimp only [swDom, swCodInv]
    rw [CF.map_homCast, CF.map_homCast, CF.map_tensor, CF.map_tensor, CF.map_id,
      CF.map_homCast, CF.map_homCast, CF.map_tensor, CF.map_tensor, CF.map_braid, CF.map_braid,
      CF.map_id, CF.map_id]
    have hT : P.tensor (P.id (V₁ + V₂)) (P.tensor T₁ T₂) =
        homCast (Nat.add_assoc V₁ V₂ (D₁ + D₂)).symm (Nat.add_assoc V₁ V₂ (C₁ + C₂)).symm
          (P.tensor (P.id V₁)
            (homCast (Nat.add_assoc V₂ D₁ D₂) (Nat.add_assoc V₂ C₁ C₂)
              (P.tensor (P.tensor (P.id V₂) T₁) T₂))) := by
      calc
        P.tensor (P.id (V₁ + V₂)) (P.tensor T₁ T₂)
          = P.tensor (P.tensor (P.id V₁) (P.id V₂)) (P.tensor T₁ T₂) := by rw [P.tensor_id]
        _ = homCast (Nat.add_assoc V₁ V₂ (D₁ + D₂)).symm (Nat.add_assoc V₁ V₂ (C₁ + C₂)).symm
              (P.tensor (P.id V₁) (P.tensor (P.id V₂) (P.tensor T₁ T₂))) :=
            PermPROP.tensor_assoc_symm P (P.id V₁) (P.id V₂) (P.tensor T₁ T₂)
        _ = _ := by rw [← P.tensor_assoc (P.id V₂) T₁ T₂]
    rw [hT, PermPROP.homCast_comp, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp,
      P.id_comp, P.id_comp, PermPROP.homCast_comp, PermPROP.homCast_comp,
      P.tensor_comp, P.tensor_comp, P.id_comp, P.comp_id,
      ← P.assoc (P.braid D₁ V₂), ← P.braid_natural T₁ (P.id V₂),
      P.assoc (P.tensor T₁ (P.id V₂)), P.braid_symm, P.comp_id]
    rw [P.tensor_assoc T₁ (P.id V₂) T₂]
    exact PermPROP.tensor_assoc_symm P (P.id V₁) T₁ (P.tensor (P.id V₂) T₂)
  have hsumDom : D₁ + D₂ = sumDom (A.tensor B).G := sumDom_disjUnion A.G B.G
  have hsumCod : C₁ + C₂ = sumCod (A.tensor B).G := sumCod_disjUnion A.G B.G
  have hin : CospanFinSetPROP.comp (CospanFinSetPROP.tensor (inCospan A) (inCospan B)) swDom =
      homCast rfl (congrArg ((V₁ + V₂) + ·) hsumDom.symm) (inCospan (A.tensor B)) := by
    let swFun : Fin ((V₁ + D₁) + (V₂ + D₂)) ≃ Fin ((V₁ + V₂) + (D₁ + D₂)) :=
      (finCongr ((Nat.add_assoc V₁ D₁ (V₂ + D₂)))).trans
        ((finEquivTensor (Equiv.refl (Fin V₁))
          ((finCongr ((Nat.add_assoc D₁ V₂ D₂).symm)).trans
            ((finEquivTensor (finEquivBraid D₁ V₂) (Equiv.refl (Fin D₂))).trans
              (finCongr ((Nat.add_assoc V₂ D₁ D₂)))))).trans
          (finCongr ((Nat.add_assoc V₁ V₂ (D₁ + D₂)).symm)))
    have hsw : swDom = CospanFinSetPROP.ofCospan (swFun : Fin _ → Fin _) id := by
      dsimp only [swDom]
      rw [cospan_id_eq, cospan_id_eq, cospan_braid_eq, cospan_tensor_ofCospan, cospan_homCast,
        cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (finCongr (by omega)) ?_ ?_
      · intro x
        apply Fin.ext
        dsimp only [swFun, Function.comp_apply]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Function.comp_apply,
          finFunTensor_apply_val, finEquivTensor_apply_val, Equiv.refl_apply, id_eq]
      · intro y
        apply Fin.ext
        dsimp only [Function.comp_apply]
        simp only [finCongr_apply, Fin.val_cast, Function.comp_apply, finFunTensor_apply_val, id_eq]
        split_ifs <;> omega
    have ht : CospanFinSetPROP.tensor (inCospan A) (inCospan B) =
        CospanFinSetPROP.ofCospan (finFunTensor A.left B.left)
          (finFunTensor (Fin.addCases id (allSrc A.G)) (Fin.addCases id (allSrc B.G))) := rfl
    rw [ht, hsw]
    have hpo : IsPushout
        (finFunTensor (Fin.addCases id (allSrc A.G)) (Fin.addCases id (allSrc B.G)))
        (swFun : Fin _ → Fin _)
        id
        (Fin.addCases id
          (Fin.addCases (Fin.castAdd V₂ ∘ allSrc A.G) (Fin.natAdd V₁ ∘ allSrc B.G))) := by
      have hc : ∀ x, finFunTensor (Fin.addCases id (allSrc A.G)) (Fin.addCases id (allSrc B.G)) x =
          Fin.addCases id (Fin.addCases (Fin.castAdd V₂ ∘ allSrc A.G)
            (Fin.natAdd V₁ ∘ allSrc B.G)) (swFun x) := by
        intro x
        refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · refine Fin.addCases (fun v₁ => ?_) (fun d₁ => ?_) a
          · have h : swFun (Fin.castAdd (V₂ + D₂) (Fin.castAdd D₁ v₁)) =
                Fin.castAdd (D₁ + D₂) (Fin.castAdd V₂ v₁) := by
              apply Fin.ext; dsimp only [swFun]
              have hlt : v₁.val < V₁ := v₁.isLt
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
                Fin.val_castAdd, Equiv.refl_apply, hlt, ↓reduceDIte]
            rw [h, finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_left]; rfl
          · have h : swFun (Fin.castAdd (V₂ + D₂) (Fin.natAdd V₁ d₁)) =
                Fin.natAdd (V₁ + V₂) (Fin.castAdd D₂ d₁) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [h, finFunTensor_apply_castAdd, Fin.addCases_right, Fin.addCases_right,
              Fin.addCases_left]; rfl
        · refine Fin.addCases (fun v₂ => ?_) (fun d₂ => ?_) b
          · have h : swFun (Fin.natAdd (V₁ + D₁) (Fin.castAdd D₂ v₂)) =
                Fin.castAdd (D₁ + D₂) (Fin.natAdd V₁ v₂) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
                Equiv.refl_apply]
              split_ifs <;> omega
            rw [h, finFunTensor_apply_natAdd, Fin.addCases_left, Fin.addCases_left]; rfl
          · have h : swFun (Fin.natAdd (V₁ + D₁) (Fin.natAdd V₂ d₂)) =
                Fin.natAdd (V₁ + V₂) (Fin.natAdd D₁ d₂) := by
              apply Fin.ext; dsimp only [swFun]
              simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
                finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Equiv.refl_apply]
              split_ifs <;> omega
            rw [h, finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right,
              Fin.addCases_right]; rfl
      refine ⟨hc, fun u v huv => ⟨u, ⟨fun _ => rfl, fun j => ?_⟩,
        fun h ⟨hl, _⟩ => funext hl⟩⟩
      have h := huv (swFun.symm j)
      rw [Equiv.apply_symm_apply] at h
      have hc' := hc (swFun.symm j)
      rw [Equiv.apply_symm_apply] at hc'
      rw [← hc']; exact h
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    dsimp only [inCospan]
    rw [cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (V₁ + V₂))) (fun _ => rfl) fun x => ?_
    dsimp only [Equiv.refl_apply, Function.comp_apply]
    refine Fin.addCases (fun v => ?_) (fun d => ?_) x
    · have hcast : Fin.cast (congrArg ((V₁ + V₂) + ·) hsumDom) (Fin.castAdd (D₁ + D₂) v) =
          Fin.castAdd (sumDom (A.tensor B).G) v := by apply Fin.ext; simp
      rw [hcast, id_eq, Fin.addCases_left, Fin.addCases_left]
    · have hcast : Fin.cast (congrArg ((V₁ + V₂) + ·) hsumDom) (Fin.natAdd (V₁ + V₂) d) =
          Fin.natAdd (V₁ + V₂) (Fin.cast hsumDom d) := by apply Fin.ext; simp
      rw [hcast, id_eq, Fin.addCases_right, Fin.addCases_right]
      exact (allSrc_disjUnion A.G B.G d).symm
  have hout : CospanFinSetPROP.comp swCodInv (CospanFinSetPROP.tensor (outCospan A) (outCospan B)) =
      homCast (congrArg ((V₁ + V₂) + ·) hsumCod.symm) rfl (outCospan (A.tensor B)) := by
    let swFunC : Fin ((V₁ + V₂) + (C₁ + C₂)) ≃ Fin ((V₁ + C₁) + (V₂ + C₂)) :=
      (finCongr ((Nat.add_assoc V₁ V₂ (C₁ + C₂)))).trans
        ((finEquivTensor (Equiv.refl (Fin V₁))
          ((finCongr ((Nat.add_assoc V₂ C₁ C₂).symm)).trans
            ((finEquivTensor (finEquivBraid V₂ C₁) (Equiv.refl (Fin C₂))).trans
              (finCongr ((Nat.add_assoc C₁ V₂ C₂)))))).trans
          (finCongr ((Nat.add_assoc V₁ C₁ (V₂ + C₂)).symm)))
    have hsw : swCodInv = CospanFinSetPROP.ofCospan (swFunC : Fin _ → Fin _) id := by
      dsimp only [swCodInv]
      rw [cospan_id_eq, cospan_id_eq, cospan_braid_eq, cospan_tensor_ofCospan, cospan_homCast,
        cospan_tensor_ofCospan, cospan_homCast]
      refine cospan_sound (finCongr (by omega)) ?_ ?_
      · intro x
        apply Fin.ext
        dsimp only [swFunC, Function.comp_apply]
        simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, Function.comp_apply,
          finFunTensor_apply_val, finEquivTensor_apply_val, Equiv.refl_apply, id_eq]
      · intro y
        apply Fin.ext
        dsimp only [Function.comp_apply]
        simp only [finCongr_apply, Fin.val_cast, Function.comp_apply, finFunTensor_apply_val, id_eq]
        split_ifs <;> omega
    have ht : CospanFinSetPROP.tensor (outCospan A) (outCospan B) =
        CospanFinSetPROP.ofCospan
          (finFunTensor (Fin.addCases id (allTgt A.G)) (Fin.addCases id (allTgt B.G)))
          (finFunTensor A.right B.right) := rfl
    rw [ht, hsw]
    have hpo : IsPushout (id : Fin _ → Fin _)
        (finFunTensor (Fin.addCases id (allTgt A.G)) (Fin.addCases id (allTgt B.G)))
        (finFunTensor (Fin.addCases id (allTgt A.G)) (Fin.addCases id (allTgt B.G)))
        id :=
      ⟨fun _ => rfl, fun u v huv => ⟨v, ⟨fun i => (huv i).symm, fun _ => rfl⟩,
        fun h ⟨_, hr⟩ => funext hr⟩⟩
    rw [cospan_comp_of_isPushout _ _ _ _ _ _ hpo]
    dsimp only [outCospan]
    rw [cospan_homCast]
    refine cospan_sound (Equiv.refl (Fin (V₁ + V₂))) (fun x => ?_) (fun _ => rfl)
    dsimp only [Equiv.refl_apply, Function.comp_apply]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · have hcast : Fin.cast (congrArg ((V₁ + V₂) + ·) hsumCod) (Fin.castAdd (C₁ + C₂) a) =
          Fin.castAdd (sumCod (A.tensor B).G) a := by apply Fin.ext; simp
      rw [hcast, Fin.addCases_left]
      refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) a
      · have h : swFunC (Fin.castAdd (C₁ + C₂) (Fin.castAdd V₂ v₁)) =
            Fin.castAdd (V₂ + C₂) (Fin.castAdd C₁ v₁) := by
          apply Fin.ext; dsimp only [swFunC]
          have hlt : v₁.val < V₁ := v₁.isLt
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
            Fin.val_castAdd, Equiv.refl_apply, hlt, ↓reduceDIte]
        rw [h, finFunTensor_apply_castAdd, Fin.addCases_left]; rfl
      · have h : swFunC (Fin.castAdd (C₁ + C₂) (Fin.natAdd V₁ v₂)) =
            Fin.natAdd (V₁ + C₁) (Fin.castAdd C₂ v₂) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, finFunTensor_apply_natAdd, Fin.addCases_left]; rfl
    · have hcast : Fin.cast (congrArg ((V₁ + V₂) + ·) hsumCod) (Fin.natAdd (V₁ + V₂) b) =
          Fin.natAdd (V₁ + V₂) (Fin.cast hsumCod b) := by apply Fin.ext; simp
      rw [hcast, Fin.addCases_right, allTgt_disjUnion]
      refine Fin.addCases (fun c₁ => ?_) (fun c₂ => ?_) b
      · have h : swFunC (Fin.natAdd (V₁ + V₂) (Fin.castAdd C₂ c₁)) =
            Fin.castAdd (V₂ + C₂) (Fin.natAdd V₁ c₁) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd,
            Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, finFunTensor_apply_castAdd, Fin.addCases_right, Fin.addCases_left]; rfl
      · have h : swFunC (Fin.natAdd (V₁ + V₂) (Fin.natAdd C₁ c₂)) =
            Fin.natAdd (V₁ + C₁) (Fin.natAdd V₂ c₂) := by
          apply Fin.ext; dsimp only [swFunC]
          simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
            finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Equiv.refl_apply]
          split_ifs <;> omega
        rw [h, finFunTensor_apply_natAdd, Fin.addCases_right, Fin.addCases_right]; rfl
  symm
  calc
    P.tensor (evalRaw F interp A) (evalRaw F interp B)
      = P.comp (CF.map (CospanFinSetPROP.tensor (inCospan A) (inCospan B)))
          (P.comp (P.tensor (P.tensor (P.id V₁) T₁) (P.tensor (P.id V₂) T₂))
            (CF.map (CospanFinSetPROP.tensor (outCospan A) (outCospan B)))) := by
        unfold evalRaw
        rw [CF.map_tensor, CF.map_tensor, P.tensor_comp, P.tensor_comp]
    _ = P.comp (CF.map (CospanFinSetPROP.comp
            (CospanFinSetPROP.tensor (inCospan A) (inCospan B)) swDom))
          (P.comp (P.tensor (P.id (V₁ + V₂)) (P.tensor T₁ T₂))
            (CF.map (CospanFinSetPROP.comp swCodInv
              (CospanFinSetPROP.tensor (outCospan A) (outCospan B))))) := by
        rw [hmid, CF.map_comp, CF.map_comp]
        simp only [P.assoc]
    _ = evalRaw F interp (A.tensor B) := by
        rw [hin, hout]
        change _ = P.comp (CF.map (inCospan (A.tensor B)))
          (P.comp (P.tensor (P.id (V₁ + V₂)) (tensorGens interp (A.tensor B).G))
            (CF.map (outCospan (A.tensor B))))
        have htgAB : tensorGens interp (A.tensor B).G =
            homCast hsumDom hsumCod (P.tensor T₁ T₂) := tensorGens_disjUnion interp A.G B.G
        rw [htgAB, PermPROP.homCast_tensor_right, CF.map_homCast, CF.map_homCast]
        have hmid_cast : ∀ {a b b' c c' d : ℕ} (hb : b = b') (hc : c = c')
            (f : P.Hom a b') (m : P.Hom b c) (g : P.Hom c' d),
            P.comp (homCast rfl hb.symm f) (P.comp m (homCast hc.symm rfl g)) =
              P.comp f (P.comp (homCast hb hc m) g) := by
          rintro _ _ _ _ _ _ rfl rfl _ _ _; rfl
        exact hmid_cast (congrArg ((V₁ + V₂) + ·) hsumDom) (congrArg ((V₁ + V₂) + ·) hsumCod) _ _ _

/-! #### Canonical Spider-Wired Decomposition Inside `OpenHypergraphPROP S` -/

/-- Explicit raw open hypergraph representing `tensorGensAux ofGen E lbl`. -/
@[reducible]
def rawTensorGensAux (E : ℕ) (lbl : Fin E → SigLabel S) :
    RawOpenHypergraph S
      (FinSetPROP.sumFin E (fun e => (lbl e).dom))
      (FinSetPROP.sumFin E (fun e => (lbl e).cod)) where
  G :=
    { V := FinSetPROP.sumFin E (fun e => (lbl e).dom) + FinSetPROP.sumFin E (fun e => (lbl e).cod)
      E := E
      lbl := lbl
      src := fun e i => Fin.castAdd _ (FinSetPROP.finSigmaEquiv E (fun x => (lbl x).dom) ⟨e, i⟩)
      tgt := fun e j => Fin.natAdd _ (FinSetPROP.finSigmaEquiv E (fun x => (lbl x).cod) ⟨e, j⟩) }
  left := Fin.castAdd _
  right := Fin.natAdd _

theorem tensorGensAux_ofGen_eq (E : ℕ) (lbl : Fin E → SigLabel S) :
    tensorGensAux (P := OpenHypergraphPROP S) OpenHypergraphPROP.ofGen E lbl =
      OpenHypergraph.mk (rawTensorGensAux E lbl) := by
  induction E with
  | zero =>
    change OpenHypergraph.mk (RawOpenHypergraph.id 0) =
      OpenHypergraph.mk (rawTensorGensAux 0 lbl)
    refine OpenHypergraph.sound ⟨{
      vEquiv := Equiv.refl (Fin 0)
      eEquiv := Equiv.refl (Fin 0)
      lbl_eq := fun e => e.elim0
      src_eq := fun e => e.elim0
      tgt_eq := fun e => e.elim0 }, fun i => i.elim0, fun j => j.elim0⟩
  | succ E ih =>
    change (OpenHypergraphPROP S).tensor
      (tensorGensAux (P := OpenHypergraphPROP S) OpenHypergraphPROP.ofGen E
        (fun i => lbl i.castSucc))
      (OpenHypergraph.mk (RawOpenHypergraph.ofGen (lbl (Fin.last E)).gen)) =
      OpenHypergraph.mk (rawTensorGensAux (E + 1) lbl)
    rw [ih (fun i => lbl i.castSucc), OpenHypergraphPROP.tensor_mk]
    let G₁ := (rawTensorGensAux E (fun k => lbl k.castSucc)).G
    let G₂ := (RawOpenHypergraph.ofGen (lbl (Fin.last E)).gen).G
    let d₁ := FinSetPROP.sumFin E (fun i => (lbl i.castSucc).dom)
    let c₁ := FinSetPROP.sumFin E (fun i => (lbl i.castSucc).cod)
    let d₂ := (lbl (Fin.last E)).dom
    let c₂ := (lbl (Fin.last E)).cod
    let vSw : Fin ((d₁ + c₁) + (d₂ + c₂)) ≃ Fin ((d₁ + d₂) + (c₁ + c₂)) :=
      (finCongr ((Nat.add_assoc d₁ c₁ (d₂ + c₂)))).trans
        ((finEquivTensor (Equiv.refl (Fin d₁))
          ((finCongr ((Nat.add_assoc c₁ d₂ c₂).symm)).trans
            ((finEquivTensor (finEquivBraid c₁ d₂) (Equiv.refl (Fin c₂))).trans
              (finCongr ((Nat.add_assoc d₂ c₁ c₂)))))).trans
          (finCongr ((Nat.add_assoc d₁ d₂ (c₁ + c₂)).symm)))
    have hvSw : ∀ z : Fin (G₁.V + G₂.V),
        (vSw z).val =
          if z.val < d₁ then z.val
          else if z.val - d₁ < c₁ then d₁ + d₂ + (z.val - d₁)
          else if z.val - (d₁ + c₁) < d₂ then d₁ + (z.val - (d₁ + c₁))
          else d₁ + d₂ + c₁ + (z.val - (d₁ + c₁) - d₂) := by
      intro z
      dsimp only [vSw]
      simp only [Equiv.trans_apply, finCongr_apply, Fin.val_cast, finEquivTensor_apply_val,
        finEquivBraid_apply_val, Equiv.refl_apply]
      split_ifs <;> omega
    refine OpenHypergraph.sound ⟨{
      vEquiv := vSw
      eEquiv := Equiv.refl (Fin (E + 1))
      lbl_eq := fun e => by
        refine Fin.lastCases ?_ (fun i => ?_) e
        · have hlast : Fin.last E = Fin.natAdd E (0 : Fin 1) := by apply Fin.ext; simp
          change lbl (Fin.last E) = FinHypergraph.disjUnionLbl G₁ G₂ (Fin.last E)
          rw [hlast, FinHypergraph.disjUnion_lbl_natAdd]; rfl
        · have hcast : i.castSucc = Fin.castAdd 1 i := by apply Fin.ext; rfl
          change lbl i.castSucc = FinHypergraph.disjUnionLbl G₁ G₂ i.castSucc
          rw [hcast, FinHypergraph.disjUnion_lbl_castAdd]; rfl
      src_eq := fun e i => by
        revert i
        refine Fin.lastCases (fun i => ?_) (fun e₁ i => ?_) e
        · apply Fin.ext
          have h2 := hvSw (FinHypergraph.disjUnionSrc G₁ G₂ (Fin.last E) i)
          dsimp only [rawTensorGensAux, Equiv.refl_apply]
          rw [Fin.val_castAdd, FinSetPROP.finSigmaEquiv_succ_natAdd]
          refine Eq.trans ?_ h2.symm
          dsimp only [FinHypergraph.disjUnionSrc, G₁, G₂, rawTensorGensAux, RawOpenHypergraph.ofGen,
            d₁, c₁, d₂]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_natAdd, Fin.val_castAdd,
            Fin.val_cast]
          have hi : i.val < (lbl (Fin.last E)).dom := by
            have := i.isLt
            dsimp only [RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
              FinHypergraph.disjUnionLbl, rawTensorGensAux, RawOpenHypergraph.ofGen] at this
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte] at this
            exact this
          change (FinSetPROP.sumFin E fun k => (lbl k.castSucc).dom) + i.val = _
          split_ifs <;> omega
        · apply Fin.ext
          have h2 := hvSw (FinHypergraph.disjUnionSrc G₁ G₂ e₁.castSucc i)
          dsimp only [rawTensorGensAux, Equiv.refl_apply]
          rw [Fin.val_castAdd, FinSetPROP.finSigmaEquiv_succ_castAdd]
          refine Eq.trans ?_ h2.symm
          dsimp only [FinHypergraph.disjUnionSrc, G₁, G₂, rawTensorGensAux]
          have hlt1 : e₁.castSucc.val < E := e₁.isLt
          simp only [hlt1, ↓reduceDIte, Fin.val_castAdd]
          rw [ite_eq_left (Fin.isLt _)]
          congr 2
      tgt_eq := fun e j => by
        revert j
        refine Fin.lastCases (fun j => ?_) (fun e₁ j => ?_) e
        · apply Fin.ext
          have h2 := hvSw (FinHypergraph.disjUnionTgt G₁ G₂ (Fin.last E) j)
          dsimp only [rawTensorGensAux, Equiv.refl_apply]
          rw [Fin.val_natAdd, FinSetPROP.finSigmaEquiv_succ_natAdd]
          refine Eq.trans ?_ h2.symm
          dsimp only [FinHypergraph.disjUnionTgt, G₁, G₂, rawTensorGensAux, RawOpenHypergraph.ofGen]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, Fin.val_natAdd, Fin.val_cast]
          change (d₁ + d₂) + (c₁ + j.val) = _
          split_ifs <;> omega
        · apply Fin.ext
          have h2 := hvSw (FinHypergraph.disjUnionTgt G₁ G₂ e₁.castSucc j)
          dsimp only [rawTensorGensAux, Equiv.refl_apply]
          rw [Fin.val_natAdd, FinSetPROP.finSigmaEquiv_succ_castAdd]
          refine Eq.trans ?_ h2.symm
          dsimp only [FinHypergraph.disjUnionTgt, G₁, G₂, rawTensorGensAux]
          have hlt1 : e₁.castSucc.val < E := e₁.isLt
          simp only [hlt1, ↓reduceDIte, Fin.val_castAdd, Fin.val_natAdd]
          change (d₁ + d₂) + _ = _
          rw [ite_eq_right (by dsimp only [d₁]; omega),
            ite_eq_left (by dsimp only [d₁, c₁]; rw [Nat.add_sub_cancel_left]; exact Fin.isLt _),
            Nat.add_sub_cancel_left]
          congr 3 }, fun x => ?_, fun y => ?_⟩
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
      · apply Fin.ext
        change (vSw (finFunTensor (Fin.castAdd c₁) (Fin.castAdd c₂) (Fin.castAdd d₂ a))).val =
          (Fin.castAdd (c₁ + c₂) (Fin.castAdd d₂ a)).val
        rw [finFunTensor_apply_castAdd]
        dsimp only [vSw]
        have hlt : a.val < d₁ := a.isLt
        simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val, Fin.val_cast,
          Fin.val_castAdd, Equiv.refl_apply, hlt, ↓reduceDIte]
      · apply Fin.ext
        change (vSw (finFunTensor (Fin.castAdd c₁) (Fin.castAdd c₂) (Fin.natAdd d₁ b))).val =
          (Fin.castAdd (c₁ + c₂) (Fin.natAdd d₁ b)).val
        rw [finFunTensor_apply_natAdd]
        dsimp only [vSw]
        simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Equiv.refl_apply]
        split_ifs <;> omega
    · refine Fin.addCases (fun a => ?_) (fun b => ?_) y
      · apply Fin.ext
        change (vSw (finFunTensor (Fin.natAdd d₁) (Fin.natAdd d₂) (Fin.castAdd c₂ a))).val =
          (Fin.natAdd (d₁ + d₂) (Fin.castAdd c₂ a)).val
        rw [finFunTensor_apply_castAdd]
        dsimp only [vSw]
        simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd, Equiv.refl_apply]
        split_ifs <;> omega
      · apply Fin.ext
        change (vSw (finFunTensor (Fin.natAdd d₁) (Fin.natAdd d₂) (Fin.natAdd c₁ b))).val =
          (Fin.natAdd (d₁ + d₂) (Fin.natAdd c₁ b)).val
        rw [finFunTensor_apply_natAdd]
        dsimp only [vSw]
        simp only [Equiv.trans_apply, finCongr_apply, finEquivTensor_apply_val,
          finEquivBraid_apply_val, Fin.val_cast, Fin.val_natAdd, Equiv.refl_apply]
        split_ifs <;> omega

/-- **Canonical Spider-Wired Decomposition**: inside `OpenHypergraphPROP S`, every raw open
hypergraph `A` equals its own spider-wired evaluation `evalRaw frob ofGen A`! -/
theorem mk_eq_evalRaw_self {m n : ℕ} (A : RawOpenHypergraph S m n) :
    OpenHypergraph.mk A =
      evalRaw (OpenHypergraphPROP.frob S) OpenHypergraphPROP.ofGen A := by
  have hCF : CospanFinSetPROP.elim (OpenHypergraphPROP.frob S) =
      OpenHypergraphPROP.ofCospanFunctor S := by
    symm
    exact CospanFinSetPROP.elim_unique (OpenHypergraphPROP.frob S)
      (OpenHypergraphPROP.ofCospanFunctor S) rfl rfl rfl rfl
  unfold evalRaw
  rw [hCF]
  dsimp only [tensorGens]
  rw [tensorGensAux_ofGen_eq]
  change OpenHypergraph.mk A =
    OpenHypergraph.mk
      ((RawOpenHypergraph.ofCospan A.left (Fin.addCases id (allSrc A.G))).comp
        (((RawOpenHypergraph.id A.G.V).tensor (rawTensorGensAux A.G.E A.G.lbl)).comp
          (RawOpenHypergraph.ofCospan (Fin.addCases id (allTgt A.G)) A.right)))
  apply OpenHypergraph.sound
  -- Compute the inner composition `M := (id V ⊗ rawTensorGensAux) ≫ outCospan`.
  let D := sumDom A.G
  let C := sumCod A.G
  let G_idT := ((RawOpenHypergraph.id A.G.V (S := S)).tensor (rawTensorGensAux A.G.E A.G.lbl)).G
  let M_raw : RawOpenHypergraph S (A.G.V + D) n :=
    { G :=
        { V := A.G.V + D
          E := A.G.E
          lbl := A.G.lbl
          src := fun e i => Fin.natAdd A.G.V (FinSetPROP.finSigmaEquiv A.G.E _ ⟨e, i⟩)
          tgt := fun e j => Fin.castAdd D (A.G.tgt e j) }
      left := id
      right := Fin.castAdd D ∘ A.right }
  have hM : RawOpenHypergraph.Equiv
      (((RawOpenHypergraph.id A.G.V).tensor (rawTensorGensAux A.G.E A.G.lbl)).comp
        (RawOpenHypergraph.ofCospan (Fin.addCases id (allTgt A.G)) A.right))
      M_raw := by
    let v₁ : Fin (A.G.V + (D + C)) → Fin (A.G.V + D) :=
      Fin.addCases (Fin.castAdd D) (Fin.addCases (Fin.natAdd A.G.V) (Fin.castAdd D ∘ allTgt A.G))
    let v₂ : Fin A.G.V → Fin (A.G.V + D) := Fin.castAdd D
    have hpoV : IsPushout
        (((RawOpenHypergraph.id A.G.V (S := S)).tensor (rawTensorGensAux A.G.E A.G.lbl)).right)
        (Fin.addCases id (allTgt A.G)) v₁ v₂ := by
      refine ⟨fun x => ?_, ?_⟩
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) x
        · change v₁ (finFunTensor id (Fin.natAdd D) (Fin.castAdd C a)) =
            v₂ (Fin.addCases id (allTgt A.G) (Fin.castAdd C a))
          rw [finFunTensor_apply_castAdd, Fin.addCases_left]
          dsimp only [v₁, v₂, id_eq]; rw [Fin.addCases_left]
        · change v₁ (finFunTensor id (Fin.natAdd D) (Fin.natAdd A.G.V b)) =
            v₂ (Fin.addCases id (allTgt A.G) (Fin.natAdd A.G.V b))
          rw [finFunTensor_apply_natAdd, Fin.addCases_right]
          dsimp only [v₁, v₂]; rw [Fin.addCases_right, Fin.addCases_right]; rfl
      · intro s u w huw
        have hV : ∀ v : Fin A.G.V, u (Fin.castAdd (D + C) v) = w v := fun v => by
          have h := huw (Fin.castAdd C v)
          change u (finFunTensor id (Fin.natAdd D) (Fin.castAdd C v)) =
            w (Fin.addCases id (allTgt A.G) (Fin.castAdd C v)) at h
          rw [finFunTensor_apply_castAdd, Fin.addCases_left] at h
          exact h
        have hC : ∀ c : Fin C, u (Fin.natAdd A.G.V (Fin.natAdd D c)) = w (allTgt A.G c) :=
          fun c => by
            have h := huw (Fin.natAdd A.G.V c)
            change u (finFunTensor id (Fin.natAdd D) (Fin.natAdd A.G.V c)) =
              w (Fin.addCases id (allTgt A.G) (Fin.natAdd A.G.V c)) at h
            rw [finFunTensor_apply_natAdd, Fin.addCases_right] at h
            exact h
        refine ⟨Fin.addCases (fun v => u (Fin.castAdd (D + C) v))
          (fun d => u (Fin.natAdd A.G.V (Fin.castAdd C d))), ⟨?_, ?_⟩, ?_⟩
        · intro x
          refine Fin.addCases (fun v => ?_) (fun dc => ?_) x
          · dsimp only [v₁]; rw [Fin.addCases_left, Fin.addCases_left]
          · refine Fin.addCases (fun d => ?_) (fun c => ?_) dc
            · dsimp only [v₁]; rw [Fin.addCases_right, Fin.addCases_left, Fin.addCases_right]
            · dsimp only [v₁]
              rw [Fin.addCases_right, Fin.addCases_right, Function.comp_apply,
                Fin.addCases_left, hV, hC]
        · intro v; dsimp only [v₂]; rw [Fin.addCases_left, hV]
        · intro h ⟨hl, _⟩
          funext x
          refine Fin.addCases (fun v => ?_) (fun d => ?_) x
          · have h' := hl (Fin.castAdd (D + C) v)
            dsimp only [v₁] at h'; rw [Fin.addCases_left] at h'
            rw [Fin.addCases_left]; exact h'
          · have h' := hl (Fin.natAdd A.G.V (Fin.castAdd C d))
            dsimp only [v₁] at h'; rw [Fin.addCases_right, Fin.addCases_left] at h'
            rw [Fin.addCases_right]; exact h'
    have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout
      G_idT (FinHypergraph.discrete S A.G.V) _ _ v₁ v₂ hpoV
    have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
      ((RawOpenHypergraph.id A.G.V).tensor (rawTensorGensAux A.G.E A.G.lbl))
      (RawOpenHypergraph.ofCospan (Fin.addCases id (allTgt A.G)) A.right) _ _ _ hsq
    refine hEq.symm.trans ⟨{
      vEquiv := Equiv.refl (Fin (A.G.V + D))
      eEquiv := (finCongr ((Nat.add_zero (0 + A.G.E)))).trans
        (finCongr ((Nat.zero_add A.G.E)))
      lbl_eq := fun e => by
        change A.G.lbl (Fin.cast (Nat.zero_add A.G.E) (Fin.cast (Nat.add_zero (0 + A.G.E)) e)) =
          FinHypergraph.disjUnionLbl G_idT (FinHypergraph.discrete S A.G.V) e
        simp only [FinHypergraph.disjUnionLbl, G_idT]
        have h1 : e.val < 0 + A.G.E := by have := e.isLt; omega
        simp only [h1, ↓reduceDIte, Nat.not_lt_zero, Nat.sub_zero]
        rfl
      src_eq := fun e i => by
        apply Fin.ext
        change (Fin.natAdd A.G.V (FinSetPROP.finSigmaEquiv A.G.E _
          ⟨Fin.cast (Nat.zero_add A.G.E) (Fin.cast (Nat.add_zero (0 + A.G.E)) e), _⟩)).val =
          ((Fin.addCases v₁ v₂ : Fin _ → Fin (A.G.V + D))
            (FinHypergraph.disjUnionSrc G_idT (FinHypergraph.discrete S A.G.V) e i)).val
        have h1 : e.val < 0 + A.G.E := by have := e.isLt; omega
        simp only [FinHypergraph.disjUnionSrc, G_idT, h1, ↓reduceDIte, Nat.not_lt_zero,
          Nat.sub_zero, v₁, D, C, sumDom, sumCod, Fin.addCases_left, Fin.addCases_right,
          Fin.val_natAdd]
        congr 2
      tgt_eq := fun e j => by
        apply Fin.ext
        change (Fin.castAdd D (A.G.tgt
          (Fin.cast (Nat.zero_add A.G.E) (Fin.cast (Nat.add_zero (0 + A.G.E)) e)) _)).val =
          ((Fin.addCases v₁ v₂ : Fin _ → Fin (A.G.V + D))
            (FinHypergraph.disjUnionTgt G_idT (FinHypergraph.discrete S A.G.V) e j)).val
        have h1 : e.val < 0 + A.G.E := by have := e.isLt; omega
        simp only [FinHypergraph.disjUnionTgt, G_idT, h1, ↓reduceDIte, Nat.not_lt_zero,
          Nat.sub_zero, v₁, D, C, sumDom, sumCod, Fin.addCases_left, Fin.addCases_right,
          Function.comp_apply, allTgt, Fin.val_castAdd]
        rw [Equiv.symm_apply_apply (FinSetPROP.finSigmaEquiv A.G.E (fun e => (A.G.lbl e).cod))]
        dsimp only
        have he : Fin.cast (Nat.zero_add A.G.E) (Fin.cast (Nat.add_zero (0 + A.G.E)) e) =
            ⟨e.val, by omega⟩ := Fin.ext (by simp)
        have htgt : ∀ {e₁ e₂ : Fin A.G.E} (he : e₁ = e₂)
            (a : Fin (A.G.lbl e₁).cod) (b : Fin (A.G.lbl e₂).cod),
            a.val = b.val → A.G.tgt e₁ a = A.G.tgt e₂ b := by
          rintro e₁ _ rfl a b h; congr 1; exact Fin.ext h
        exact congrArg Fin.val (htgt he _ _ rfl) },
      fun x => ?_, fun j => by
        dsimp only [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
          Function.comp_apply, Equiv.refl_apply, v₂, M_raw]
        rw [Fin.addCases_right]⟩
    refine Fin.addCases (fun v => ?_) (fun d => ?_) x
    · dsimp only [RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
        rawTensorGensAux, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
        Function.comp_apply, Equiv.refl_apply, M_raw, v₁]
      rw [finFunTensor_apply_castAdd, Fin.addCases_left, Fin.addCases_left]; rfl
    · dsimp only [RawOpenHypergraph.tensor, RawOpenHypergraph.id, RawOpenHypergraph.ofCospan,
        rawTensorGensAux, HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
        Function.comp_apply, Equiv.refl_apply, M_raw, v₁]
      rw [finFunTensor_apply_natAdd, Fin.addCases_left, Fin.addCases_right, Fin.addCases_left]; rfl
  -- Now compose `inCospan` with `M_raw` and show it is isomorphic to `A`!
  have hAM : RawOpenHypergraph.Equiv
      ((RawOpenHypergraph.ofCospan A.left (Fin.addCases id (allSrc A.G))).comp M_raw) A := by
    have hpoV : IsPushout (Fin.addCases id (allSrc A.G)) M_raw.left
        id (Fin.addCases id (allSrc A.G)) :=
      ⟨fun _ => rfl, fun u w huw => ⟨u, ⟨fun _ => rfl, fun j => huw j⟩,
        fun h ⟨hl, _⟩ => funext hl⟩⟩
    have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout
      (FinHypergraph.discrete S A.G.V) M_raw.G _ _ id (Fin.addCases id (allSrc A.G)) hpoV
    have hEq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
      (RawOpenHypergraph.ofCospan A.left (Fin.addCases id (allSrc A.G))) M_raw _ _ _ hsq
    refine hEq.symm.trans ⟨{
      vEquiv := Equiv.refl (Fin A.G.V)
      eEquiv := finCongr ((Nat.zero_add A.G.E))
      lbl_eq := fun e => by
        change A.G.lbl (Fin.cast (Nat.zero_add A.G.E) e) =
          FinHypergraph.disjUnionLbl (FinHypergraph.discrete S A.G.V) M_raw.G e
        simp only [FinHypergraph.disjUnionLbl, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
        rfl
      src_eq := fun e i => by
        apply Fin.ext
        change (A.G.src (Fin.cast (Nat.zero_add A.G.E) e) _).val =
          ((Fin.addCases id (Fin.addCases id (allSrc A.G)) : Fin _ → Fin A.G.V)
            (FinHypergraph.disjUnionSrc (FinHypergraph.discrete S A.G.V) M_raw.G e i)).val
        simp only [FinHypergraph.disjUnionSrc, M_raw, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
          D, sumDom, Fin.addCases_right, allSrc]
        rw [Equiv.symm_apply_apply (FinSetPROP.finSigmaEquiv A.G.E (fun e => (A.G.lbl e).dom))]
        dsimp only
        have he_lt : e.val < A.G.E := by
          have := e.isLt
          dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
            FinHypergraph.discrete, M_raw] at this
          omega
        have he : Fin.cast (Nat.zero_add A.G.E) e = ⟨e.val, he_lt⟩ := Fin.ext (by simp)
        exact congrArg Fin.val (FinHypergraph.src_congr he _ _ i)
      tgt_eq := fun e j => by
        apply Fin.ext
        change (A.G.tgt (Fin.cast (Nat.zero_add A.G.E) e) _).val =
          ((Fin.addCases id (Fin.addCases id (allSrc A.G)) : Fin _ → Fin A.G.V)
            (FinHypergraph.disjUnionTgt (FinHypergraph.discrete S A.G.V) M_raw.G e j)).val
        simp only [FinHypergraph.disjUnionTgt, M_raw, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero,
          D, sumDom, Fin.addCases_right, Fin.addCases_left, id_eq]
        have he_lt : e.val < A.G.E := by
          have := e.isLt
          dsimp only [FinHypergraph.mapVertices, FinHypergraph.disjUnion,
            FinHypergraph.discrete, M_raw] at this
          omega
        have he : Fin.cast (Nat.zero_add A.G.E) e = ⟨e.val, he_lt⟩ := Fin.ext (by simp)
        exact congrArg Fin.val (FinHypergraph.tgt_congr he _ _ j) },
      fun _ => by
        dsimp only [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
          Function.comp_apply, Equiv.refl_apply]
        rw [Fin.addCases_left]; rfl,
      fun _ => by
        dsimp only [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
          Function.comp_apply, Equiv.refl_apply, M_raw]
        rw [Fin.addCases_right, Fin.addCases_left]; rfl⟩
  exact hAM.symm.trans (RawOpenHypergraph.comp_congr (.refl _) hM.symm)

end OpenHypergraphs

/-! ### Main Theorem: BGKSZ Part I Universal Property of `OpenHypergraphPROP` -/

namespace OpenHypergraphPROP

variable {S : PROPSignature.{0}}

/-- **BGKSZ Part I Representation Theorem (Existence)**: for any PROP `P` equipped with a special
commutative Frobenius algebra `F` and any generator interpretation `interp`, there is a canonical
`PROPFunctor (OpenHypergraphPROP S) P` sending `OpenHypergraphPROP.frob` to `F` and `ofGen g` to
`interp g`. -/
noncomputable def elim {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    PROPFunctor (OpenHypergraphPROP S) P where
  map f := OpenHypergraph.lift (OpenHypergraphs.evalRaw F interp)
    (fun _ _ h => OpenHypergraphs.evalRaw_respects_equiv F interp h) f
  map_id n := OpenHypergraphs.evalRaw_id F interp n
  map_comp f g := Quot.inductionOn f fun A => Quot.inductionOn g fun B =>
    OpenHypergraphs.evalRaw_comp F interp A B
  map_tensor f g := Quot.inductionOn f fun A => Quot.inductionOn g fun B =>
    OpenHypergraphs.evalRaw_tensor F interp A B
  map_braid m n := OpenHypergraphs.evalRaw_braid F interp m n

@[simp]
theorem elim_map_ofGen {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n : ℕ} (g : S.Gen m n) :
    (elim F interp).map (ofGen g) = interp g :=
  OpenHypergraphs.evalRaw_ofGen F interp g

theorem elim_map_ofCospan {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) {m n : ℕ}
    (c : CospanFinSetPROP.Hom m n) :
    (elim F interp).map ((ofCospanFunctor S).map c) = (CospanFinSetPROP.elim F).map c := by
  induction c using ComposeHom.ind with
  | h f g => exact OpenHypergraphs.evalRaw_ofCospan F interp f g

@[simp]
theorem elim_map_frob_μ {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    (elim F interp).map (frob S).μ = F.μ := by
  rw [frob, elim_map_ofCospan]
  exact CospanFinSetPROP.elim_map_merge2 F

@[simp]
theorem elim_map_frob_η {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    (elim F interp).map (frob S).η = F.η := by
  rw [frob, elim_map_ofCospan]
  exact CospanFinSetPROP.elim_map_unit0 F

@[simp]
theorem elim_map_frob_δ {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    (elim F interp).map (frob S).δ = F.δ := by
  rw [frob, elim_map_ofCospan]
  exact CospanFinSetPROP.elim_map_split2 F

@[simp]
theorem elim_map_frob_ε {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n) :
    (elim F interp).map (frob S).ε = F.ε := by
  rw [frob, elim_map_ofCospan]
  exact CospanFinSetPROP.elim_map_counit0 F

/-- **BGKSZ Part I Representation Theorem (Uniqueness)**: `OpenHypergraphPROP.elim F interp` is
the unique `PROPFunctor (OpenHypergraphPROP S) P` sending `OpenHypergraphPROP.frob` to `F` and
`ofGen g` to `interp g`. -/
theorem elim_unique {P : PROP.{u}} (F : SpecialCommFrobInPROP P)
    (interp : ∀ {m n : ℕ}, S.Gen m n → P.Hom m n)
    (H : PROPFunctor (OpenHypergraphPROP S) P)
    (hμ : H.map (frob S).μ = F.μ) (hη : H.map (frob S).η = F.η)
    (hδ : H.map (frob S).δ = F.δ) (hε : H.map (frob S).ε = F.ε)
    (hgen : ∀ {m n : ℕ} (g : S.Gen m n), H.map (ofGen g) = interp g) :
    H = elim F interp := by
  have hCospan : (ofCospanFunctor S).comp H = CospanFinSetPROP.elim F :=
    CospanFinSetPROP.elim_unique F ((ofCospanFunctor S).comp H) hμ hη hδ hε
  have hCospanMap : ∀ {a b : ℕ} (c : CospanFinSetPROP.Hom a b),
      H.map ((ofCospanFunctor S).map c) = (CospanFinSetPROP.elim F).map c := fun c =>
    congrArg (fun K : PROPFunctor CospanFinSetPROP.toPROP P => K.map c) hCospan
  have hSelfCospan : CospanFinSetPROP.elim (frob S) = ofCospanFunctor S :=
    (CospanFinSetPROP.elim_unique (frob S) (ofCospanFunctor S) rfl rfl rfl rfl).symm
  have hTG : ∀ (E : ℕ) (lbl : Fin E → SigLabel S),
      H.map (OpenHypergraphs.tensorGensAux (P := OpenHypergraphPROP S) ofGen E lbl) =
        OpenHypergraphs.tensorGensAux interp E lbl := by
    intro E
    induction E with
    | zero => intro _; exact H.map_id 0
    | succ E ih =>
      intro lbl
      change H.map ((OpenHypergraphPROP S).tensor
          (OpenHypergraphs.tensorGensAux (P := OpenHypergraphPROP S) ofGen E
            (fun i => lbl i.castSucc))
          (ofGen (lbl (Fin.last E)).gen)) =
        P.tensor (OpenHypergraphs.tensorGensAux interp E (fun i => lbl i.castSucc))
          (interp (lbl (Fin.last E)).gen)
      rw [H.map_tensor, ih (fun i => lbl i.castSucc), hgen]
  ext m n f
  refine Quot.inductionOn f fun A => ?_
  have hdec := OpenHypergraphs.mk_eq_evalRaw_self A
  calc
    H.map (OpenHypergraph.mk A)
      = H.map (OpenHypergraphs.evalRaw (frob S) ofGen A) := congrArg H.map hdec
    _ = P.comp (H.map ((ofCospanFunctor S).map (OpenHypergraphs.inCospan A)))
          (P.comp (P.tensor (P.id A.G.V) (H.map (OpenHypergraphs.tensorGens ofGen A.G)))
            (H.map ((ofCospanFunctor S).map (OpenHypergraphs.outCospan A)))) := by
        unfold OpenHypergraphs.evalRaw
        rw [hSelfCospan, H.map_comp, H.map_comp, H.map_tensor, H.map_id]
    _ = OpenHypergraphs.evalRaw F interp A := by
        dsimp only [OpenHypergraphs.tensorGens]
        rw [hCospanMap, hCospanMap, hTG A.G.E A.G.lbl]
        rfl
    _ = (elim F interp).map (OpenHypergraph.mk A) := rfl

end OpenHypergraphPROP

end CoherenceTheorems
