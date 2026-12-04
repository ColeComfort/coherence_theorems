/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Algebra.Scalable
public import CoherenceTheorems.Coherence.OpenHypergraph.Universal

/-!
# Colored (Thick-Wire) Open Hypergraphs and Width-Expansion Functor

This file formalizes `C`-colored finite `Σ`-hypergraphs, colored open hypergraphs, colored
categorical pushouts, and the exact width-expansion functor `expand W` into monochrome
`RawOpenHypergraph (S.toMonoSig W)` given any color-to-width assignment `W : Fin C → ℕ`.

## Main definitions & results
* `ColoredSig C`, `ColoredSigLabel S`, `sumWidths W cs`, `listSigmaEquiv W cs`.
* `ColoredFinHypergraph S`, `ColoredHypergraphHom`, `ColoredHypergraphIso`,
  `ColoredRawOpenHypergraph S dom cod`, `ColoredIsPushoutSquare`.
* `ColoredSig.toMonoSig W`, `ColoredFinHypergraph.expand W`, `ColoredHypergraphHom.expand W`,
  `ColoredHypergraphIso.expand W`, `ColoredRawOpenHypergraph.expand W`.
* `expand_isPushoutSquare` and `expand_isPushoutSquare_discreteHom`: colored discrete pushout
  squares expand to monochrome `FinHypergraph.IsPushoutSquare`.
* `evalColored F W interp A`: semantics of colored open hypergraphs reducing directly to
  `OpenHypergraphPROP.elim`.
* Exact evaluation theorems: `evalColored_id`, `evalColored_braid`, `evalColored_thickMul`,
  `evalColored_thickUnit`, `evalColored_thickComul`, `evalColored_thickCounit`,
  `evalColored_cupN`, `evalColored_capN`, `evalColored_gen`, `evalColored_tensor`,
  `evalColored_comp`, and `evalColored_respects_iso`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Helper Lemmas on Dependent `Sigma` / `Fin` / `List` Indexing -/

theorem fin_addCases_left_const {m n : ℕ} {α : Type*}
    (f : Fin m → α) (g : Fin n → α) (i : Fin m) :
    Fin.addCases (motive := fun _ => α) f g (Fin.castAdd n i) = f i :=
  Fin.addCases_left (motive := fun _ => α) i

theorem fin_addCases_right_const {m n : ℕ} {α : Type*}
    (f : Fin m → α) (g : Fin n → α) (j : Fin n) :
    Fin.addCases (motive := fun _ => α) f g (Fin.natAdd m j) = g j :=
  Fin.addCases_right (motive := fun _ => α) j

private theorem sigma_fin_ext {α : Type*} (f : α → ℕ) {a₁ a₂ : α}
    {t₁ : Fin (f a₁)} {t₂ : Fin (f a₂)} (ha : a₁ = a₂) (ht : t₁.val = t₂.val) :
    (⟨a₁, t₁⟩ : Σ a : α, Fin (f a)) = ⟨a₂, t₂⟩ := by
  subst ha; congr 1; exact Fin.ext ht

private theorem list_getElem_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (i : Fin l₁.length) : l₂[Fin.cast (congrArg List.length h) i] = l₁[i] := by
  subst h; rfl

private def sigmaAddCasesEquiv {m n : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ) :
    (Σ v : Fin (m + n), Fin (Fin.addCases f g v)) ≃
      (Σ i : Fin m, Fin (f i)) ⊕ (Σ j : Fin n, Fin (g j)) where
  toFun := fun ⟨v, t⟩ =>
    Fin.addCases (motive := fun k => Fin (Fin.addCases f g k) →
        (Σ i : Fin m, Fin (f i)) ⊕ (Σ j : Fin n, Fin (g j)))
      (fun i t => Sum.inl ⟨i, Fin.cast (fin_addCases_left_const f g i) t⟩)
      (fun j t => Sum.inr ⟨j, Fin.cast (fin_addCases_right_const f g j) t⟩)
      v t
  invFun := Sum.elim
    (fun ⟨i, t⟩ =>
      ⟨Fin.castAdd n i, Fin.cast (fin_addCases_left_const f g i).symm t⟩)
    (fun ⟨j, t⟩ =>
      ⟨Fin.natAdd m j, Fin.cast (fin_addCases_right_const f g j).symm t⟩)
  left_inv := fun ⟨v, t⟩ => by
    revert t
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · intro t
      dsimp only
      rw [Fin.addCases_left (m := m) (n := n)]
      exact sigma_fin_ext (Fin.addCases f g) rfl rfl
    · intro t
      dsimp only
      rw [Fin.addCases_right (m := m) (n := n)]
      exact sigma_fin_ext (Fin.addCases f g) rfl rfl
  right_inv := fun s => by
    cases s with
    | inl p =>
      rcases p with ⟨i, t⟩
      dsimp only [Sum.elim_inl]
      rw [Fin.addCases_left (m := m) (n := n)]
      rfl
    | inr p =>
      rcases p with ⟨j, t⟩
      dsimp only [Sum.elim_inr]
      rw [Fin.addCases_right (m := m) (n := n)]
      rfl

private theorem sigmaAddCasesEquiv_inl {m n : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ)
    (i : Fin m) (t : Fin (Fin.addCases f g (Fin.castAdd n i))) :
    sigmaAddCasesEquiv f g ⟨Fin.castAdd n i, t⟩ =
      Sum.inl ⟨i, Fin.cast (fin_addCases_left_const f g i) t⟩ := by
  dsimp only [sigmaAddCasesEquiv, Equiv.coe_fn_mk]
  rw [Fin.addCases_left (m := m) (n := n)]

private theorem sigmaAddCasesEquiv_inr {m n : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ)
    (j : Fin n) (t : Fin (Fin.addCases f g (Fin.natAdd m j))) :
    sigmaAddCasesEquiv f g ⟨Fin.natAdd m j, t⟩ =
      Sum.inr ⟨j, Fin.cast (fin_addCases_right_const f g j) t⟩ := by
  dsimp only [sigmaAddCasesEquiv, Equiv.coe_fn_mk]
  rw [Fin.addCases_right (m := m) (n := n)]

private theorem mk_cast_eq_homCast {S : PROPSignature.{0}} {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂) (A : RawOpenHypergraph S m₁ n₁) :
    OpenHypergraph.mk (S := S)
      { G := A.G, left := A.left ∘ Fin.cast hm.symm, right := A.right ∘ Fin.cast hn.symm } =
      homCast (Hom := (OpenHypergraphPROP S).Hom) hm hn (OpenHypergraph.mk A) := by
  subst hm; subst hn; rfl

/-! ### Colored Signatures, Labels, Width Sums, and List Sigma Equivalences -/

/-- A `C`-colored PROP signature assigning a type of generators to each pair of colored
input/output wire lists. -/
structure ColoredSig (C : ℕ) where
  /-- Generators with colored input list `dom` and colored output list `cod`. -/
  Gen : List (Fin C) → List (Fin C) → Type 0

/-- A bundled generator label of a colored signature `S : ColoredSig C`. -/
structure ColoredSigLabel {C : ℕ} (S : ColoredSig C) where
  /-- Colored input boundary list. -/
  dom : List (Fin C)
  /-- Colored output boundary list. -/
  cod : List (Fin C)
  /-- The generator symbol itself. -/
  gen : S.Gen dom cod

/-- Total monochrome wire width of a list of wire colors `cs` under width assignment `W`. -/
@[reducible]
def sumWidths {C : ℕ} (W : Fin C → ℕ) (cs : List (Fin C)) : ℕ :=
  (cs.map W).sum

@[simp]
theorem sumWidths_nil {C : ℕ} (W : Fin C → ℕ) : sumWidths W [] = 0 := rfl

@[simp]
theorem sumWidths_cons {C : ℕ} (W : Fin C → ℕ) (c : Fin C) (cs : List (Fin C)) :
    sumWidths W (c :: cs) = W c + sumWidths W cs := rfl

@[simp]
theorem sumWidths_singleton {C : ℕ} (W : Fin C → ℕ) (c : Fin C) :
    sumWidths W [c] = W c := rfl

@[simp]
theorem sumWidths_pair {C : ℕ} (W : Fin C → ℕ) (c₁ c₂ : Fin C) :
    sumWidths W [c₁, c₂] = W c₁ + W c₂ := rfl

theorem sumWidths_append {C : ℕ} (W : Fin C → ℕ) (cs₁ cs₂ : List (Fin C)) :
    sumWidths W (cs₁ ++ cs₂) = sumWidths W cs₁ + sumWidths W cs₂ := by
  simp [sumWidths]

/-- Canonical equivalence between indexed thick-wire ports `Σ i : Fin cs.length, Fin (W cs[i])`
and monochrome ports `Fin (sumWidths W cs)`. -/
def listSigmaEquiv {C : ℕ} (W : Fin C → ℕ) :
    (cs : List (Fin C)) → (Σ i : Fin cs.length, Fin (W cs[i])) ≃ Fin (sumWidths W cs)
  | [] =>
    { toFun := fun p => p.1.elim0
      invFun := fun x => x.elim0
      left_inv := fun p => p.1.elim0
      right_inv := fun x => x.elim0 }
  | c :: cs =>
    let eSplit :
        (Σ i : Fin (c :: cs).length, Fin (W (c :: cs)[i])) ≃
          Fin (W c) ⊕ (Σ i : Fin cs.length, Fin (W cs[i])) :=
      { toFun := fun ⟨i, t⟩ =>
          Fin.cases
            (motive := fun k : Fin (cs.length + 1) =>
              Fin (W (c :: cs)[k]) → Fin (W c) ⊕ (Σ j : Fin cs.length, Fin (W cs[j])))
            (fun t => Sum.inl t)
            (fun j t => Sum.inr ⟨j, t⟩) i t
        invFun := Sum.elim (fun t => ⟨0, t⟩) (fun ⟨j, t⟩ => ⟨j.succ, t⟩)
        left_inv := fun ⟨i, t⟩ => by
          revert t
          refine Fin.cases ?_ (fun j => ?_) i
          · intro t; dsimp only; rw [Fin.cases_zero]; rfl
          · intro t; dsimp only; rw [Fin.cases_succ]; rfl
        right_inv := fun s => by
          cases s with
          | inl t => dsimp only [Sum.elim_inl]; rw [Fin.cases_zero]
          | inr p => rcases p with ⟨j, t⟩; dsimp only [Sum.elim_inr]; rw [Fin.cases_succ] }
    (eSplit.trans (Equiv.sumCongr (Equiv.refl _) (listSigmaEquiv W cs))).trans finSumFinEquiv

theorem listSigmaEquiv_cons_zero {C : ℕ} (W : Fin C → ℕ) (c : Fin C) (cs : List (Fin C))
    (t : Fin (W c)) :
    listSigmaEquiv W (c :: cs) ⟨0, t⟩ = Fin.castAdd (sumWidths W cs) t :=
  rfl

theorem listSigmaEquiv_cons_succ {C : ℕ} (W : Fin C → ℕ) (c : Fin C) (cs : List (Fin C))
    (i : Fin cs.length) (t : Fin (W cs[i])) :
    listSigmaEquiv W (c :: cs) ⟨i.succ, t⟩ =
      Fin.natAdd (W c) (listSigmaEquiv W cs ⟨i, t⟩) :=
  rfl

theorem listSigmaEquiv_singleton {C : ℕ} (W : Fin C → ℕ) (c : Fin C) (t : Fin (W c)) :
    listSigmaEquiv W [c] ⟨0, t⟩ = t := by
  apply Fin.ext
  change (listSigmaEquiv W (c :: []) ⟨0, t⟩).val = t.val
  rw [listSigmaEquiv_cons_zero]
  rfl

theorem listSigmaEquiv_pair_zero {C : ℕ} (W : Fin C → ℕ) (c₁ c₂ : Fin C) (t : Fin (W c₁)) :
    listSigmaEquiv W [c₁, c₂] ⟨0, t⟩ = Fin.castAdd (W c₂) t := by
  apply Fin.ext
  change (listSigmaEquiv W (c₁ :: [c₂]) ⟨0, t⟩).val = t.val
  rw [listSigmaEquiv_cons_zero]
  rfl

theorem listSigmaEquiv_pair_one {C : ℕ} (W : Fin C → ℕ) (c₁ c₂ : Fin C) (t : Fin (W c₂)) :
    listSigmaEquiv W [c₁, c₂] ⟨1, t⟩ = Fin.natAdd (W c₁) t := by
  apply Fin.ext
  change (listSigmaEquiv W (c₁ :: [c₂]) ⟨(0 : Fin 1).succ, t⟩).val = W c₁ + t.val
  rw [listSigmaEquiv_cons_succ, listSigmaEquiv_singleton]
  simp

private theorem listSigmaEquiv_cast {C : ℕ} (W : Fin C → ℕ) {cs₁ cs₂ : List (Fin C)}
    (h : cs₁ = cs₂) (i : Fin cs₁.length) (t : Fin (W cs₁[i])) :
    Fin.cast (congrArg (sumWidths W) h) (listSigmaEquiv W cs₁ ⟨i, t⟩) =
      listSigmaEquiv W cs₂
        ⟨Fin.cast (congrArg List.length h) i,
          Fin.cast (congrArg W (list_getElem_of_eq h i).symm) t⟩ := by
  subst h; rfl

private theorem list_sigma_ext {C : ℕ} (W : Fin C → ℕ) (cs : List (Fin C))
    {i₁ i₂ : Fin cs.length} {t₁ : Fin (W cs[i₁])} {t₂ : Fin (W cs[i₂])}
    (hi : i₁ = i₂) (ht : t₁.val = t₂.val) :
    (⟨i₁, t₁⟩ : Σ i : Fin cs.length, Fin (W cs[i])) = ⟨i₂, t₂⟩ :=
  sigma_fin_ext (fun i : Fin cs.length => W cs[i]) hi ht

theorem listSigmaEquiv_append_left {C : ℕ} (W : Fin C → ℕ) (cs₁ cs₂ : List (Fin C))
    (i : Fin cs₁.length) (t : Fin (W cs₁[i])) :
    listSigmaEquiv W (cs₁ ++ cs₂)
        ⟨Fin.cast List.length_append.symm (Fin.castAdd cs₂.length i),
          Fin.cast (by simp) t⟩ =
      Fin.cast (sumWidths_append W cs₁ cs₂).symm
        (Fin.castAdd (sumWidths W cs₂) (listSigmaEquiv W cs₁ ⟨i, t⟩)) := by
  induction cs₁ with
  | nil => exact i.elim0
  | cons c cs₁ ih =>
    revert t
    refine Fin.cases ?_ (fun i' => ?_) i
    · intro t
      apply Fin.ext
      let t₀ : Fin (W c) := t
      have h0 :
          listSigmaEquiv W ((c :: cs₁) ++ cs₂)
              ⟨Fin.cast List.length_append.symm (Fin.castAdd cs₂.length 0),
                Fin.cast (by simp) t⟩ =
            listSigmaEquiv W (c :: (cs₁ ++ cs₂)) ⟨0, t₀⟩ := rfl
      rw [h0, listSigmaEquiv_cons_zero]
      change t₀.val = (listSigmaEquiv W (c :: cs₁) ⟨0, t₀⟩).val
      rw [listSigmaEquiv_cons_zero]
      rfl
    · intro t
      apply Fin.ext
      have hval := congrArg Fin.val (ih i' t)
      have hcast :
          listSigmaEquiv W ((c :: cs₁) ++ cs₂)
              ⟨Fin.cast List.length_append.symm (Fin.castAdd cs₂.length i'.succ),
                Fin.cast (by simp) t⟩ =
            listSigmaEquiv W (c :: (cs₁ ++ cs₂))
              ⟨(Fin.cast List.length_append.symm (Fin.castAdd cs₂.length i')).succ,
                Fin.cast (by simp) t⟩ := rfl
      rw [hcast, listSigmaEquiv_cons_succ]
      change W c + (listSigmaEquiv W (cs₁ ++ cs₂)
        ⟨Fin.cast List.length_append.symm (Fin.castAdd cs₂.length i'),
          Fin.cast (by simp) t⟩).val =
        (listSigmaEquiv W (c :: cs₁) ⟨i'.succ, t⟩).val
      rw [listSigmaEquiv_cons_succ]
      simp only [Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd] at hval ⊢
      omega

theorem listSigmaEquiv_append_right {C : ℕ} (W : Fin C → ℕ) (cs₁ cs₂ : List (Fin C))
    (j : Fin cs₂.length) (t : Fin (W cs₂[j])) :
    listSigmaEquiv W (cs₁ ++ cs₂)
        ⟨Fin.cast List.length_append.symm (Fin.natAdd cs₁.length j),
          Fin.cast (by simp) t⟩ =
      Fin.cast (sumWidths_append W cs₁ cs₂).symm
        (Fin.natAdd (sumWidths W cs₁) (listSigmaEquiv W cs₂ ⟨j, t⟩)) := by
  induction cs₁ with
  | nil =>
    apply Fin.ext
    have hcast :
        listSigmaEquiv W ([] ++ cs₂)
            ⟨Fin.cast List.length_append.symm (Fin.natAdd ([] : List (Fin C)).length j),
              Fin.cast (by simp) t⟩ =
          listSigmaEquiv W cs₂ ⟨j, t⟩ := by
      congr 1
      exact list_sigma_ext W cs₂ (Fin.ext (by simp)) rfl
    rw [hcast]
    change (listSigmaEquiv W cs₂ ⟨j, t⟩).val = 0 + (listSigmaEquiv W cs₂ ⟨j, t⟩).val
    omega
  | cons c cs₁ ih =>
    apply Fin.ext
    have hval := congrArg Fin.val ih
    have hget : W cs₂[j] = W ((c :: cs₁) ++ cs₂)[Fin.cast List.length_append.symm
        (Fin.natAdd (c :: cs₁).length j)] := by
      change W cs₂[j.val] = W ((c :: cs₁) ++ cs₂)[(c :: cs₁).length + j.val]
      rw [List.getElem_append_right (by omega)]
      simp
    have hcast :
        listSigmaEquiv W ((c :: cs₁) ++ cs₂)
            ⟨Fin.cast List.length_append.symm (Fin.natAdd (c :: cs₁).length j),
              Fin.cast hget t⟩ =
          listSigmaEquiv W (c :: (cs₁ ++ cs₂))
            ⟨(Fin.cast List.length_append.symm (Fin.natAdd cs₁.length j)).succ,
              (Fin.cast (by simp) t :
                Fin (W (cs₁ ++ cs₂)[Fin.cast List.length_append.symm
                  (Fin.natAdd cs₁.length j)]))⟩ := by
      congr 1
      exact list_sigma_ext W (c :: (cs₁ ++ cs₂)) (Fin.ext (by simp; omega)) rfl
    rw [hcast, listSigmaEquiv_cons_succ]
    change W c + (listSigmaEquiv W (cs₁ ++ cs₂)
      ⟨Fin.cast List.length_append.symm (Fin.natAdd cs₁.length j),
        Fin.cast (by simp) t⟩).val =
      W c + sumWidths W cs₁ + (listSigmaEquiv W cs₂ ⟨j, t⟩).val
    rw [hval]
    change W c + (sumWidths W cs₁ + (listSigmaEquiv W cs₂ ⟨j, t⟩).val) =
      W c + sumWidths W cs₁ + (listSigmaEquiv W cs₂ ⟨j, t⟩).val
    omega

/-! ### Colored Finite Hypergraphs, Homomorphisms, Isomorphisms, and Pushouts -/

/-- A finite `C`-colored `Σ`-hypergraph over a colored signature `S : ColoredSig C`. -/
structure ColoredFinHypergraph {C : ℕ} (S : ColoredSig C) where
  /-- Number of vertices (`Fin V`). -/
  V : ℕ
  /-- Color assigned to each vertex. -/
  vColor : Fin V → Fin C
  /-- Number of hyperedges (`Fin E`). -/
  E : ℕ
  /-- Colored generator label of each hyperedge. -/
  lbl : Fin E → ColoredSigLabel S
  /-- Ordered input wires of each hyperedge. -/
  src : (e : Fin E) → Fin (lbl e).dom.length → Fin V
  /-- Input wires respect generator domain colors. -/
  src_color : ∀ (e : Fin E) (i : Fin (lbl e).dom.length),
    vColor (src e i) = (lbl e).dom[i]
  /-- Ordered output wires of each hyperedge. -/
  tgt : (e : Fin E) → Fin (lbl e).cod.length → Fin V
  /-- Output wires respect generator codomain colors. -/
  tgt_color : ∀ (e : Fin E) (j : Fin (lbl e).cod.length),
    vColor (tgt e j) = (lbl e).cod[j]

theorem ColoredFinHypergraph.src_congr {C : ℕ} {S : ColoredSig C} {G : ColoredFinHypergraph S}
    {e₁ e₂ : Fin G.E} (he : e₁ = e₂) {k : ℕ}
    (h1 : k = (G.lbl e₁).dom.length) (h2 : k = (G.lbl e₂).dom.length) (i : Fin k) :
    G.src e₁ (Fin.cast h1 i) = G.src e₂ (Fin.cast h2 i) := by
  subst he; rfl

theorem ColoredFinHypergraph.tgt_congr {C : ℕ} {S : ColoredSig C} {G : ColoredFinHypergraph S}
    {e₁ e₂ : Fin G.E} (he : e₁ = e₂) {k : ℕ}
    (h1 : k = (G.lbl e₁).cod.length) (h2 : k = (G.lbl e₂).cod.length) (j : Fin k) :
    G.tgt e₁ (Fin.cast h1 j) = G.tgt e₂ (Fin.cast h2 j) := by
  subst he; rfl

/-- A color-preserving homomorphism of finite colored `Σ`-hypergraphs. -/
structure ColoredHypergraphHom {C : ℕ} {S : ColoredSig C}
    (G H : ColoredFinHypergraph S) where
  /-- Map on vertices. -/
  vMap : Fin G.V → Fin H.V
  /-- Vertex map preserves colors. -/
  vColor_eq : ∀ v : Fin G.V, H.vColor (vMap v) = G.vColor v
  /-- Map on hyperedges. -/
  eMap : Fin G.E → Fin H.E
  /-- Labels are preserved on the nose. -/
  lbl_eq : ∀ e : Fin G.E, H.lbl (eMap e) = G.lbl e
  /-- Input wires are preserved up to `Fin.cast` along `lbl_eq`. -/
  src_eq : ∀ (e : Fin G.E) (i : Fin (G.lbl e).dom.length),
    H.src (eMap e) (Fin.cast (congrArg (fun l => l.dom.length) (lbl_eq e)).symm i) =
      vMap (G.src e i)
  /-- Output wires are preserved up to `Fin.cast` along `lbl_eq`. -/
  tgt_eq : ∀ (e : Fin G.E) (j : Fin (G.lbl e).cod.length),
    H.tgt (eMap e) (Fin.cast (congrArg (fun l => l.cod.length) (lbl_eq e)).symm j) =
      vMap (G.tgt e j)

namespace ColoredHypergraphHom

variable {C : ℕ} {S : ColoredSig C}

@[ext]
theorem ext {G H : ColoredFinHypergraph S} {f g : ColoredHypergraphHom G H}
    (hv : f.vMap = g.vMap) (he : f.eMap = g.eMap) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact ⟨hv, he⟩

/-- Identity colored hypergraph homomorphism. -/
def id (G : ColoredFinHypergraph S) : ColoredHypergraphHom G G where
  vMap := _root_.id
  vColor_eq _ := rfl
  eMap := _root_.id
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Composition of colored hypergraph homomorphisms in diagrammatic order. -/
def comp {G H K : ColoredFinHypergraph S}
    (f : ColoredHypergraphHom G H) (g : ColoredHypergraphHom H K) :
    ColoredHypergraphHom G K where
  vMap := g.vMap ∘ f.vMap
  vColor_eq v := (g.vColor_eq (f.vMap v)).trans (f.vColor_eq v)
  eMap := g.eMap ∘ f.eMap
  lbl_eq e := (g.lbl_eq (f.eMap e)).trans (f.lbl_eq e)
  src_eq e i := by
    have h := g.src_eq (f.eMap e)
      (Fin.cast (congrArg (fun l => l.dom.length) (f.lbl_eq e)).symm i)
    simpa only [Fin.cast_cast, Function.comp_apply, f.src_eq e i] using h
  tgt_eq e j := by
    have h := g.tgt_eq (f.eMap e)
      (Fin.cast (congrArg (fun l => l.cod.length) (f.lbl_eq e)).symm j)
    simpa only [Fin.cast_cast, Function.comp_apply, f.tgt_eq e j] using h

@[simp]
theorem id_comp {G H : ColoredFinHypergraph S} (f : ColoredHypergraphHom G H) :
    (ColoredHypergraphHom.id G).comp f = f := by
  apply ColoredHypergraphHom.ext <;> rfl

@[simp]
theorem comp_id {G H : ColoredFinHypergraph S} (f : ColoredHypergraphHom G H) :
    f.comp (ColoredHypergraphHom.id H) = f := by
  apply ColoredHypergraphHom.ext <;> rfl

theorem assoc {G H K L : ColoredFinHypergraph S}
    (f : ColoredHypergraphHom G H) (g : ColoredHypergraphHom H K)
    (h : ColoredHypergraphHom K L) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply ColoredHypergraphHom.ext <;> rfl

end ColoredHypergraphHom

/-- A color-preserving isomorphism of finite colored `Σ`-hypergraphs. -/
structure ColoredHypergraphIso {C : ℕ} {S : ColoredSig C}
    (G H : ColoredFinHypergraph S) where
  /-- Bijection on vertices. -/
  vEquiv : Fin G.V ≃ Fin H.V
  /-- Vertex bijection preserves colors. -/
  vColor_eq : ∀ v : Fin G.V, H.vColor (vEquiv v) = G.vColor v
  /-- Bijection on hyperedges. -/
  eEquiv : Fin G.E ≃ Fin H.E
  /-- Labels are preserved. -/
  lbl_eq : ∀ e : Fin G.E, H.lbl (eEquiv e) = G.lbl e
  /-- Input wires are preserved. -/
  src_eq : ∀ (e : Fin G.E) (i : Fin (G.lbl e).dom.length),
    H.src (eEquiv e) (Fin.cast (congrArg (fun l => l.dom.length) (lbl_eq e)).symm i) =
      vEquiv (G.src e i)
  /-- Output wires are preserved. -/
  tgt_eq : ∀ (e : Fin G.E) (j : Fin (G.lbl e).cod.length),
    H.tgt (eEquiv e) (Fin.cast (congrArg (fun l => l.cod.length) (lbl_eq e)).symm j) =
      vEquiv (G.tgt e j)

namespace ColoredHypergraphIso

variable {C : ℕ} {S : ColoredSig C}

/-- Reflexive colored isomorphism. -/
def refl (G : ColoredFinHypergraph S) : ColoredHypergraphIso G G where
  vEquiv := Equiv.refl _
  vColor_eq _ := rfl
  eEquiv := Equiv.refl _
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Inverse of a colored hypergraph isomorphism. -/
def symm {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    ColoredHypergraphIso H G where
  vEquiv := φ.vEquiv.symm
  vColor_eq v := by
    have h := φ.vColor_eq (φ.vEquiv.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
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
        exact congrArg (fun l => l.dom.length) he) i)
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
        exact congrArg (fun l => l.cod.length) he) j)
    rw [← h]
    generalize_proofs h1 h2
    have heq : φ.eEquiv (φ.eEquiv.symm e) = e := Equiv.apply_symm_apply _ _
    revert h1 h2
    generalize φ.eEquiv (φ.eEquiv.symm e) = e' at heq
    subst heq
    intro _ _
    simp

/-- Composition of colored hypergraph isomorphisms. -/
def trans {G H K : ColoredFinHypergraph S}
    (φ : ColoredHypergraphIso G H) (ψ : ColoredHypergraphIso H K) :
    ColoredHypergraphIso G K where
  vEquiv := φ.vEquiv.trans ψ.vEquiv
  vColor_eq v := (ψ.vColor_eq (φ.vEquiv v)).trans (φ.vColor_eq v)
  eEquiv := φ.eEquiv.trans ψ.eEquiv
  lbl_eq e := (ψ.lbl_eq (φ.eEquiv e)).trans (φ.lbl_eq e)
  src_eq e i := by
    have h := ψ.src_eq (φ.eEquiv e)
      (Fin.cast (congrArg (fun l => l.dom.length) (φ.lbl_eq e)).symm i)
    simpa only [Equiv.trans_apply, Fin.cast_cast, φ.src_eq e i] using h
  tgt_eq e j := by
    have h := ψ.tgt_eq (φ.eEquiv e)
      (Fin.cast (congrArg (fun l => l.cod.length) (φ.lbl_eq e)).symm j)
    simpa only [Equiv.trans_apply, Fin.cast_cast, φ.tgt_eq e j] using h

/-- Underlying forward `ColoredHypergraphHom`. -/
def toHom {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    ColoredHypergraphHom G H where
  vMap := φ.vEquiv
  vColor_eq := φ.vColor_eq
  eMap := φ.eEquiv
  lbl_eq := φ.lbl_eq
  src_eq := φ.src_eq
  tgt_eq := φ.tgt_eq

/-- Underlying inverse `ColoredHypergraphHom`. -/
def invHom {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    ColoredHypergraphHom H G :=
  φ.symm.toHom

theorem toHom_comp_invHom {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    φ.toHom.comp φ.invHom = ColoredHypergraphHom.id G := by
  apply ColoredHypergraphHom.ext <;> funext x
  · exact φ.vEquiv.symm_apply_apply x
  · exact φ.eEquiv.symm_apply_apply x

theorem invHom_comp_toHom {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    φ.invHom.comp φ.toHom = ColoredHypergraphHom.id H := by
  apply ColoredHypergraphHom.ext <;> funext x
  · exact φ.vEquiv.apply_symm_apply x
  · exact φ.eEquiv.apply_symm_apply x

/-- Construct a `ColoredHypergraphIso` from a pair of mutually inverse `ColoredHypergraphHom`s. -/
def ofHomInv {G H : ColoredFinHypergraph S}
    (f : ColoredHypergraphHom G H) (g : ColoredHypergraphHom H G)
    (hfg : f.comp g = ColoredHypergraphHom.id G)
    (hgf : g.comp f = ColoredHypergraphHom.id H) :
    ColoredHypergraphIso G H where
  vEquiv :=
    { toFun := f.vMap
      invFun := g.vMap
      left_inv := fun v => congrFun (congrArg ColoredHypergraphHom.vMap hfg) v
      right_inv := fun v => congrFun (congrArg ColoredHypergraphHom.vMap hgf) v }
  vColor_eq := f.vColor_eq
  eEquiv :=
    { toFun := f.eMap
      invFun := g.eMap
      left_inv := fun e => congrFun (congrArg ColoredHypergraphHom.eMap hfg) e
      right_inv := fun e => congrFun (congrArg ColoredHypergraphHom.eMap hgf) e }
  lbl_eq := f.lbl_eq
  src_eq := f.src_eq
  tgt_eq := f.tgt_eq

end ColoredHypergraphIso

/-- Categorical pushout square in `ColoredFinHypergraph S`. -/
structure ColoredIsPushoutSquare {C : ℕ} {S : ColoredSig C}
    {I G₁ G₂ P : ColoredFinHypergraph S}
    (i₁ : ColoredHypergraphHom I G₁) (i₂ : ColoredHypergraphHom I G₂)
    (p₁ : ColoredHypergraphHom G₁ P) (p₂ : ColoredHypergraphHom G₂ P) : Prop where
  /-- The square commutes: `i₁ ≫ p₁ = i₂ ≫ p₂`. -/
  comm : i₁.comp p₁ = i₂.comp p₂
  /-- Universal property for colored cocones out of `(i₁, i₂)`. -/
  universal : ∀ (H : ColoredFinHypergraph S)
    (u : ColoredHypergraphHom G₁ H) (v : ColoredHypergraphHom G₂ H),
    i₁.comp u = i₂.comp v →
    ∃! h : ColoredHypergraphHom P H, p₁.comp h = u ∧ p₂.comp h = v

/-- Any two colored pushout cocones of the same span are canonically isomorphic. -/
noncomputable def ColoredIsPushoutSquare.iso {C : ℕ} {S : ColoredSig C}
    {I G₁ G₂ P₁ P₂ : ColoredFinHypergraph S}
    {i₁ : ColoredHypergraphHom I G₁} {i₂ : ColoredHypergraphHom I G₂}
    {p₁ : ColoredHypergraphHom G₁ P₁} {q₁ : ColoredHypergraphHom G₂ P₁}
    {p₂ : ColoredHypergraphHom G₁ P₂} {q₂ : ColoredHypergraphHom G₂ P₂}
    (h₁ : ColoredIsPushoutSquare i₁ i₂ p₁ q₁) (h₂ : ColoredIsPushoutSquare i₁ i₂ p₂ q₂) :
    { e : ColoredHypergraphIso P₁ P₂ // p₁.comp e.toHom = p₂ ∧ q₁.comp e.toHom = q₂ } := by
  have ex₁ := h₁.universal P₂ p₂ q₂ h₂.comm
  have ex₂ := h₂.universal P₁ p₁ q₁ h₁.comm
  let φ := Classical.choose ex₁
  have hφ := Classical.choose_spec ex₁
  let ψ := Classical.choose ex₂
  have hψ := Classical.choose_spec ex₂
  have hφψ_id : φ.comp ψ = ColoredHypergraphHom.id P₁ := by
    have ex_id := h₁.universal P₁ p₁ q₁ h₁.comm
    have huniq := (Classical.choose_spec ex_id).2
    have h1 : φ.comp ψ = Classical.choose ex_id := huniq (φ.comp ψ)
      ⟨by rw [← ColoredHypergraphHom.assoc, hφ.1.1, hψ.1.1],
       by rw [← ColoredHypergraphHom.assoc, hφ.1.2, hψ.1.2]⟩
    have h2 : ColoredHypergraphHom.id P₁ = Classical.choose ex_id :=
      huniq (ColoredHypergraphHom.id P₁)
        ⟨ColoredHypergraphHom.comp_id _, ColoredHypergraphHom.comp_id _⟩
    exact h1.trans h2.symm
  have hψφ_id : ψ.comp φ = ColoredHypergraphHom.id P₂ := by
    have ex_id := h₂.universal P₂ p₂ q₂ h₂.comm
    have huniq := (Classical.choose_spec ex_id).2
    have h1 : ψ.comp φ = Classical.choose ex_id := huniq (ψ.comp φ)
      ⟨by rw [← ColoredHypergraphHom.assoc, hψ.1.1, hφ.1.1],
       by rw [← ColoredHypergraphHom.assoc, hψ.1.2, hφ.1.2]⟩
    have h2 : ColoredHypergraphHom.id P₂ = Classical.choose ex_id :=
      huniq (ColoredHypergraphHom.id P₂)
        ⟨ColoredHypergraphHom.comp_id _, ColoredHypergraphHom.comp_id _⟩
    exact h1.trans h2.symm
  exact ⟨ColoredHypergraphIso.ofHomInv φ ψ hφψ_id hψφ_id, hφ.1⟩

namespace ColoredFinHypergraph

variable {C : ℕ} {S : ColoredSig C}

/-- Discrete colored hypergraph with vertices colored by `cols : List (Fin C)` and `0` edges. -/
@[reducible]
def discrete (S : ColoredSig C) (cols : List (Fin C)) : ColoredFinHypergraph S where
  V := cols.length
  vColor := fun i => cols[i]
  E := 0
  lbl := fun e => e.elim0
  src := fun e => e.elim0
  src_color := fun e => e.elim0
  tgt := fun e => e.elim0
  tgt_color := fun e => e.elim0

/-- Color-preserving homomorphism out of a discrete colored hypergraph. -/
def discreteHom {G : ColoredFinHypergraph S} {cols : List (Fin C)}
    (f : Fin cols.length → Fin G.V) (hf : ∀ i : Fin cols.length, G.vColor (f i) = cols[i]) :
    ColoredHypergraphHom (discrete S cols) G where
  vMap := f
  vColor_eq := hf
  eMap := fun e => e.elim0
  lbl_eq := fun e => e.elim0
  src_eq := fun e => e.elim0
  tgt_eq := fun e => e.elim0

theorem discreteHom_comp {G H : ColoredFinHypergraph S} {cols : List (Fin C)}
    (f : Fin cols.length → Fin G.V) (hf : ∀ i, G.vColor (f i) = cols[i])
    (u : ColoredHypergraphHom G H) :
    (discreteHom f hf).comp u =
      discreteHom (u.vMap ∘ f) (fun i => (u.vColor_eq (f i)).trans (hf i)) := by
  apply ColoredHypergraphHom.ext <;> funext x
  · rfl
  · exact x.elim0

theorem discreteHom_eq_iff {G : ColoredFinHypergraph S} {cols : List (Fin C)}
    (f g : Fin cols.length → Fin G.V)
    (hf : ∀ i, G.vColor (f i) = cols[i]) (hg : ∀ i, G.vColor (g i) = cols[i]) :
    discreteHom f hf = discreteHom g hg ↔ ∀ i : Fin cols.length, f i = g i := by
  constructor
  · intro h i; exact congrFun (congrArg ColoredHypergraphHom.vMap h) i
  · intro h
    apply ColoredHypergraphHom.ext <;> funext x
    · exact h x
    · exact x.elim0

/-- Edge label function for disjoint union of two colored hypergraphs. -/
def disjUnionLbl (G₁ G₂ : ColoredFinHypergraph S) (e : Fin (G₁.E + G₂.E)) : ColoredSigLabel S :=
  if h : e.val < G₁.E then G₁.lbl ⟨e.val, h⟩
  else G₂.lbl ⟨e.val - G₁.E, by omega⟩

/-- Source wire function for disjoint union of two colored hypergraphs. -/
def disjUnionSrc (G₁ G₂ : ColoredFinHypergraph S) (e : Fin (G₁.E + G₂.E)) :
    Fin (disjUnionLbl G₁ G₂ e).dom.length → Fin (G₁.V + G₂.V) :=
  if h : e.val < G₁.E then
    fun i => Fin.castAdd G₂.V (G₁.src ⟨e.val, h⟩ (Fin.cast (by simp [disjUnionLbl, h]) i))
  else
    fun i => Fin.natAdd G₁.V
      (G₂.src ⟨e.val - G₁.E, by omega⟩ (Fin.cast (by simp [disjUnionLbl, h]) i))

/-- Target wire function for disjoint union of two colored hypergraphs. -/
def disjUnionTgt (G₁ G₂ : ColoredFinHypergraph S) (e : Fin (G₁.E + G₂.E)) :
    Fin (disjUnionLbl G₁ G₂ e).cod.length → Fin (G₁.V + G₂.V) :=
  if h : e.val < G₁.E then
    fun j => Fin.castAdd G₂.V (G₁.tgt ⟨e.val, h⟩ (Fin.cast (by simp [disjUnionLbl, h]) j))
  else
    fun j => Fin.natAdd G₁.V
      (G₂.tgt ⟨e.val - G₁.E, by omega⟩ (Fin.cast (by simp [disjUnionLbl, h]) j))

/-- Disjoint union `G₁ ⊔ G₂` of two colored finite `Σ`-hypergraphs. -/
@[reducible]
def disjUnion (G₁ G₂ : ColoredFinHypergraph S) : ColoredFinHypergraph S where
  V := G₁.V + G₂.V
  vColor := Fin.addCases G₁.vColor G₂.vColor
  E := G₁.E + G₂.E
  lbl := disjUnionLbl G₁ G₂
  src := disjUnionSrc G₁ G₂
  src_color e i := by
    dsimp only [disjUnionSrc]
    split_ifs with h
    · rw [Fin.addCases_left, G₁.src_color]
      exact list_getElem_of_eq (congrArg ColoredSigLabel.dom (by simp [disjUnionLbl, h])) i
    · rw [Fin.addCases_right, G₂.src_color]
      exact list_getElem_of_eq (congrArg ColoredSigLabel.dom (by simp [disjUnionLbl, h])) i
  tgt := disjUnionTgt G₁ G₂
  tgt_color e j := by
    dsimp only [disjUnionTgt]
    split_ifs with h
    · rw [Fin.addCases_left, G₁.tgt_color]
      exact list_getElem_of_eq (congrArg ColoredSigLabel.cod (by simp [disjUnionLbl, h])) j
    · rw [Fin.addCases_right, G₂.tgt_color]
      exact list_getElem_of_eq (congrArg ColoredSigLabel.cod (by simp [disjUnionLbl, h])) j

theorem disjUnion_lbl_castAdd (G₁ G₂ : ColoredFinHypergraph S) (e₁ : Fin G₁.E) :
    disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁) = G₁.lbl e₁ := by
  simp [disjUnionLbl, e₁.isLt]

theorem disjUnion_lbl_natAdd (G₁ G₂ : ColoredFinHypergraph S) (e₂ : Fin G₂.E) :
    disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂) = G₂.lbl e₂ := by
  simp [disjUnionLbl]

theorem disjUnionSrc_castAdd (G₁ G₂ : ColoredFinHypergraph S) (e₁ : Fin G₁.E)
    (i : Fin (disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁)).dom.length) :
    disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) i =
      Fin.castAdd G₂.V (G₁.src e₁ (Fin.cast (congrArg (fun l => l.dom.length)
        (disjUnion_lbl_castAdd G₁ G₂ e₁)) i)) := by
  simp only [disjUnionSrc, Fin.val_castAdd, e₁.isLt, ↓reduceDIte]

theorem disjUnionSrc_natAdd (G₁ G₂ : ColoredFinHypergraph S) (e₂ : Fin G₂.E)
    (i : Fin (disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂)).dom.length) :
    disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) i =
      Fin.natAdd G₁.V (G₂.src e₂ (Fin.cast (congrArg (fun l => l.dom.length)
        (disjUnion_lbl_natAdd G₁ G₂ e₂)) i)) := by
  have hnot : ¬ (G₁.E + e₂.val < G₁.E) := by omega
  simp only [disjUnionSrc, Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  exact src_congr (Fin.ext (by simp)) _ _ i

theorem disjUnionTgt_castAdd (G₁ G₂ : ColoredFinHypergraph S) (e₁ : Fin G₁.E)
    (j : Fin (disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁)).cod.length) :
    disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) j =
      Fin.castAdd G₂.V (G₁.tgt e₁ (Fin.cast (congrArg (fun l => l.cod.length)
        (disjUnion_lbl_castAdd G₁ G₂ e₁)) j)) := by
  simp only [disjUnionTgt, Fin.val_castAdd, e₁.isLt, ↓reduceDIte]

theorem disjUnionTgt_natAdd (G₁ G₂ : ColoredFinHypergraph S) (e₂ : Fin G₂.E)
    (j : Fin (disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂)).cod.length) :
    disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) j =
      Fin.natAdd G₁.V (G₂.tgt e₂ (Fin.cast (congrArg (fun l => l.cod.length)
        (disjUnion_lbl_natAdd G₁ G₂ e₂)) j)) := by
  have hnot : ¬ (G₁.E + e₂.val < G₁.E) := by omega
  simp only [disjUnionTgt, Fin.val_natAdd, hnot, ↓reduceDIte]
  congr 1
  exact tgt_congr (Fin.ext (by simp)) _ _ j

/-- Left inclusion `G₁ → disjUnion G₁ G₂`. -/
def disjInl (G₁ G₂ : ColoredFinHypergraph S) : ColoredHypergraphHom G₁ (disjUnion G₁ G₂) where
  vMap := Fin.castAdd G₂.V
  vColor_eq v := fin_addCases_left_const G₁.vColor G₂.vColor v
  eMap := Fin.castAdd G₂.E
  lbl_eq e₁ := disjUnion_lbl_castAdd G₁ G₂ e₁
  src_eq e₁ i := by
    change disjUnionSrc G₁ G₂ (Fin.castAdd G₂.E e₁) _ = _
    rw [disjUnionSrc_castAdd, Fin.cast_cast, Fin.cast_eq_self]
  tgt_eq e₁ j := by
    change disjUnionTgt G₁ G₂ (Fin.castAdd G₂.E e₁) _ = _
    rw [disjUnionTgt_castAdd, Fin.cast_cast, Fin.cast_eq_self]

/-- Right inclusion `G₂ → disjUnion G₁ G₂`. -/
def disjInr (G₁ G₂ : ColoredFinHypergraph S) : ColoredHypergraphHom G₂ (disjUnion G₁ G₂) where
  vMap := Fin.natAdd G₁.V
  vColor_eq v := fin_addCases_right_const G₁.vColor G₂.vColor v
  eMap := Fin.natAdd G₁.E
  lbl_eq e₂ := disjUnion_lbl_natAdd G₁ G₂ e₂
  src_eq e₂ i := by
    change disjUnionSrc G₁ G₂ (Fin.natAdd G₁.E e₂) _ = _
    rw [disjUnionSrc_natAdd, Fin.cast_cast, Fin.cast_eq_self]
  tgt_eq e₂ j := by
    change disjUnionTgt G₁ G₂ (Fin.natAdd G₁.E e₂) _ = _
    rw [disjUnionTgt_natAdd, Fin.cast_cast, Fin.cast_eq_self]

/-- Coproduct universal map `disjUnion G₁ G₂ → H`. -/
def disjElim {G₁ G₂ H : ColoredFinHypergraph S}
    (u : ColoredHypergraphHom G₁ H) (v : ColoredHypergraphHom G₂ H) :
    ColoredHypergraphHom (disjUnion G₁ G₂) H where
  vMap := Fin.addCases u.vMap v.vMap
  vColor_eq x := by
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) x
    · simp only [Fin.addCases_left, u.vColor_eq]
    · simp only [Fin.addCases_right, v.vColor_eq]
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

/-- Reindex/quotient the vertices of `G` along a color-preserving function `q : Fin G.V → Fin M`. -/
@[reducible]
def mapVertices (G : ColoredFinHypergraph S) {M : ℕ} (q : Fin G.V → Fin M)
    (qColor : Fin M → Fin C) (hq : ∀ v : Fin G.V, qColor (q v) = G.vColor v) :
    ColoredFinHypergraph S where
  V := M
  vColor := qColor
  E := G.E
  lbl := G.lbl
  src e i := q (G.src e i)
  src_color e i := (hq (G.src e i)).trans (G.src_color e i)
  tgt e j := q (G.tgt e j)
  tgt_color e j := (hq (G.tgt e j)).trans (G.tgt_color e j)

/-- Canonical color-preserving homomorphism `G → G.mapVertices q qColor hq`. -/
def mapVerticesHom (G : ColoredFinHypergraph S) {M : ℕ} (q : Fin G.V → Fin M)
    (qColor : Fin M → Fin C) (hq : ∀ v : Fin G.V, qColor (q v) = G.vColor v) :
    ColoredHypergraphHom G (G.mapVertices q qColor hq) where
  vMap := q
  vColor_eq := hq
  eMap := id
  lbl_eq _ := rfl
  src_eq _ _ := rfl
  tgt_eq _ _ := rfl

/-- Color of each equivalence class in `Pushout f₁ f₂` (well-defined because every class is
monochromatic). -/
def pushoutColor {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    Pushout f₁ f₂ → Fin C :=
  pushoutLift f₁ f₂ G₁.vColor G₂.vColor (fun i => (hf₁ i).trans (hf₂ i).symm)

theorem pushoutDiscrete_vColor_compat {cols : List (Fin C)}
    (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i])
    (x : Fin (G₁.V + G₂.V)) :
    let e := Fintype.equivFin (Pushout f₁ f₂)
    pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂
        (e.symm (Fin.addCases (fun v₁ => e (pushoutInl f₁ f₂ v₁))
          (fun v₂ => e (pushoutInr f₁ f₂ v₂)) x)) =
      (disjUnion G₁ G₂).vColor x := by
  refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) x
  · simp only [Fin.addCases_left, Equiv.symm_apply_apply, pushoutColor, pushoutLift_inl]
  · simp only [Fin.addCases_right, Equiv.symm_apply_apply, pushoutColor, pushoutLift_inr]

/-- Canonical finite colored pushout of `G₁` and `G₂` along discrete colored interfaces. -/
@[reducible]
noncomputable def pushoutDiscrete {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    ColoredFinHypergraph S :=
  let e := Fintype.equivFin (Pushout f₁ f₂)
  (disjUnion G₁ G₂).mapVertices
    (Fin.addCases (fun v₁ => e (pushoutInl f₁ f₂ v₁)) (fun v₂ => e (pushoutInr f₁ f₂ v₂)))
    (fun q => pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ (e.symm q))
    (pushoutDiscrete_vColor_compat G₁ G₂ f₁ f₂ hf₁ hf₂)

/-- Left coprojection into `ColoredFinHypergraph.pushoutDiscrete`. -/
noncomputable def pushoutInlHom {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    ColoredHypergraphHom G₁ (pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂) :=
  let e := Fintype.equivFin (Pushout f₁ f₂)
  (disjInl G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom
    (Fin.addCases (fun v₁ => e (pushoutInl f₁ f₂ v₁)) (fun v₂ => e (pushoutInr f₁ f₂ v₂)))
    (fun q => pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ (e.symm q))
    (pushoutDiscrete_vColor_compat G₁ G₂ f₁ f₂ hf₁ hf₂))

/-- Right coprojection into `ColoredFinHypergraph.pushoutDiscrete`. -/
noncomputable def pushoutInrHom {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    ColoredHypergraphHom G₂ (pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂) :=
  let e := Fintype.equivFin (Pushout f₁ f₂)
  (disjInr G₁ G₂).comp ((disjUnion G₁ G₂).mapVerticesHom
    (Fin.addCases (fun v₁ => e (pushoutInl f₁ f₂ v₁)) (fun v₂ => e (pushoutInr f₁ f₂ v₂)))
    (fun q => pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ (e.symm q))
    (pushoutDiscrete_vColor_compat G₁ G₂ f₁ f₂ hf₁ hf₂))

@[simp]
theorem pushoutInlHom_vMap {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i])
    (v₁ : Fin G₁.V) :
    (pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂).vMap v₁ =
      Fintype.equivFin (Pushout f₁ f₂) (pushoutInl f₁ f₂ v₁) := by
  dsimp only [pushoutInlHom, ColoredHypergraphHom.comp, disjInl, mapVerticesHom,
    Function.comp_apply]
  exact Fin.addCases_left (m := G₁.V) (n := G₂.V) v₁

@[simp]
theorem pushoutInrHom_vMap {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i])
    (v₂ : Fin G₂.V) :
    (pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂).vMap v₂ =
      Fintype.equivFin (Pushout f₁ f₂) (pushoutInr f₁ f₂ v₂) := by
  dsimp only [pushoutInrHom, ColoredHypergraphHom.comp, disjInr, mapVerticesHom,
    Function.comp_apply]
  exact Fin.addCases_right (m := G₁.V) (n := G₂.V) v₂

/-- Universal map out of `ColoredFinHypergraph.pushoutDiscrete`. -/
noncomputable def pushout_lift {cols : List (Fin C)} {G₁ G₂ H : ColoredFinHypergraph S}
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i])
    (u : ColoredHypergraphHom G₁ H) (v : ColoredHypergraphHom G₂ H)
    (hcomm : ∀ i : Fin cols.length, u.vMap (f₁ i) = v.vMap (f₂ i)) :
    ColoredHypergraphHom (pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂) H where
  vMap := pushoutLift f₁ f₂ u.vMap v.vMap hcomm ∘ (Fintype.equivFin (Pushout f₁ f₂)).symm
  vColor_eq q := by
    dsimp only [pushoutDiscrete, mapVertices, Function.comp_apply]
    generalize (Fintype.equivFin (Pushout f₁ f₂)).symm q = p
    induction p using Quotient.ind with
    | _ s =>
      cases s with
      | inl v₁ => exact u.vColor_eq v₁
      | inr v₂ => exact v.vColor_eq v₂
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

/-- `ColoredFinHypergraph.pushoutDiscrete` satisfies `ColoredIsPushoutSquare`. -/
theorem isPushoutSquare_pushoutDiscrete {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    ColoredIsPushoutSquare (discreteHom f₁ hf₁) (discreteHom f₂ hf₂)
      (pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂) (pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂) where
  comm := by
    rw [discreteHom_comp, discreteHom_comp, discreteHom_eq_iff]
    intro i
    simp only [Function.comp_apply, pushoutInlHom_vMap, pushoutInrHom_vMap]
    exact congrArg (Fintype.equivFin (Pushout f₁ f₂)) (CoherenceTheorems.pushout_comm f₁ f₂ i)
  universal H u v huv := by
    have hcomm : ∀ i : Fin cols.length, u.vMap (f₁ i) = v.vMap (f₂ i) := by
      rw [discreteHom_comp, discreteHom_comp, discreteHom_eq_iff] at huv
      exact huv
    refine ⟨pushout_lift f₁ f₂ hf₁ hf₂ u v hcomm, ⟨?_, ?_⟩, ?_⟩
    · apply ColoredHypergraphHom.ext <;> funext x
      · simp [ColoredHypergraphHom.comp, pushout_lift]
      · dsimp only [ColoredHypergraphHom.comp, pushoutInlHom, disjInl, mapVerticesHom,
          pushout_lift, disjElim, Function.comp_apply, id_eq]
        exact Fin.addCases_left x
    · apply ColoredHypergraphHom.ext <;> funext x
      · simp [ColoredHypergraphHom.comp, pushout_lift]
      · dsimp only [ColoredHypergraphHom.comp, pushoutInrHom, disjInr, mapVerticesHom,
          pushout_lift, disjElim, Function.comp_apply, id_eq]
        exact Fin.addCases_right x
    · intro h ⟨hl, hr⟩
      apply ColoredHypergraphHom.ext <;> funext x
      · let e := Fintype.equivFin (Pushout f₁ f₂)
        have hfun : h.vMap ∘ e = pushoutLift f₁ f₂ u.vMap v.vMap hcomm := by
          apply pushoutLift_unique f₁ f₂
          · intro v₁
            have := congrFun (congrArg ColoredHypergraphHom.vMap hl) v₁
            simpa [ColoredHypergraphHom.comp, e] using this
          · intro v₂
            have := congrFun (congrArg ColoredHypergraphHom.vMap hr) v₂
            simpa [ColoredHypergraphHom.comp, e] using this
        have := congrFun hfun (e.symm x)
        simpa [pushout_lift, e] using this
      · refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) x
        · have := congrFun (congrArg ColoredHypergraphHom.eMap hl) e₁
          simpa [ColoredHypergraphHom.comp, pushoutInlHom, disjInl, mapVerticesHom, pushout_lift,
            disjElim] using this
        · have := congrFun (congrArg ColoredHypergraphHom.eMap hr) e₂
          simpa [ColoredHypergraphHom.comp, pushoutInrHom, disjInr, mapVerticesHom, pushout_lift,
            disjElim] using this

end ColoredFinHypergraph

/-! ### Colored Raw Open Hypergraphs and Colored PROP Operations -/

/-- A raw colored open hypergraph with colored input boundary `dom` and output boundary `cod`. -/
structure ColoredRawOpenHypergraph {C : ℕ} (S : ColoredSig C) (dom cod : List (Fin C)) where
  /-- Underlying colored finite `Σ`-hypergraph. -/
  G : ColoredFinHypergraph S
  /-- Left boundary interface. -/
  left : Fin dom.length → Fin G.V
  /-- Left boundary ports match the colors of `dom`. -/
  left_color : ∀ i : Fin dom.length, G.vColor (left i) = dom[i]
  /-- Right boundary interface. -/
  right : Fin cod.length → Fin G.V
  /-- Right boundary ports match the colors of `cod`. -/
  right_color : ∀ j : Fin cod.length, G.vColor (right j) = cod[j]

namespace ColoredRawOpenHypergraph

variable {C : ℕ} {S : ColoredSig C}

/-- Boundary-preserving color-preserving isomorphism of colored raw open hypergraphs. -/
def Equiv {dom cod : List (Fin C)} (A B : ColoredRawOpenHypergraph S dom cod) : Prop :=
  ∃ φ : ColoredHypergraphIso A.G B.G,
    (∀ i : Fin dom.length, φ.vEquiv (A.left i) = B.left i) ∧
    (∀ j : Fin cod.length, φ.vEquiv (A.right j) = B.right j)

theorem Equiv.refl {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod) :
    Equiv A A :=
  ⟨ColoredHypergraphIso.refl A.G, fun _ => rfl, fun _ => rfl⟩

theorem Equiv.symm {dom cod : List (Fin C)} {A B : ColoredRawOpenHypergraph S dom cod}
    (h : Equiv A B) : Equiv B A := by
  obtain ⟨φ, hl, hr⟩ := h
  refine ⟨φ.symm, fun i => ?_, fun j => ?_⟩
  · change φ.vEquiv.symm (B.left i) = A.left i
    rw [← hl i, Equiv.symm_apply_apply]
  · change φ.vEquiv.symm (B.right j) = A.right j
    rw [← hr j, Equiv.symm_apply_apply]

theorem Equiv.trans {dom cod : List (Fin C)} {A B D : ColoredRawOpenHypergraph S dom cod}
    (h₁ : Equiv A B) (h₂ : Equiv B D) : Equiv A D := by
  obtain ⟨φ, hl₁, hr₁⟩ := h₁
  obtain ⟨ψ, hl₂, hr₂⟩ := h₂
  exact ⟨φ.trans ψ, fun i => by simp [ColoredHypergraphIso.trans, hl₁, hl₂],
    fun j => by simp [ColoredHypergraphIso.trans, hr₁, hr₂]⟩

/-- Combined boundary map `Fin (dom ++ cod).length → Fin A.G.V`. -/
def boundary {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod) :
    Fin (dom ++ cod).length → Fin A.G.V :=
  Fin.addCases A.left A.right ∘ Fin.cast List.length_append

theorem boundary_color {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod)
    (x : Fin (dom ++ cod).length) :
    A.G.vColor (A.boundary x) = (dom ++ cod)[x] := by
  unfold boundary
  dsimp only [Function.comp_apply]
  generalize hx : Fin.cast List.length_append x = y
  have hyx : x = Fin.cast List.length_append.symm y := by rw [← hx, Fin.cast_cast]; rfl
  subst hyx
  refine Fin.addCases (fun i => ?_) (fun j => ?_) y
  · rw [Fin.addCases_left, A.left_color]
    simp
  · rw [Fin.addCases_right, A.right_color]
    simp

/-- Identity colored open hypergraph on wire color list `cs`. -/
@[reducible]
def id (cs : List (Fin C)) : ColoredRawOpenHypergraph S cs cs where
  G := ColoredFinHypergraph.discrete S cs
  left := _root_.id
  left_color _ := rfl
  right := _root_.id
  right_color _ := rfl

/-- Braiding colored open hypergraph swapping wire lists `cs₁` and `cs₂`. -/
@[reducible]
def braid (cs₁ cs₂ : List (Fin C)) :
    ColoredRawOpenHypergraph S (cs₁ ++ cs₂) (cs₂ ++ cs₁) where
  G := ColoredFinHypergraph.discrete S (cs₁ ++ cs₂)
  left := _root_.id
  left_color _ := rfl
  right := Fin.cast List.length_append.symm ∘ finEquivBraid cs₂.length cs₁.length ∘
    Fin.cast List.length_append
  right_color j := by
    dsimp only [ColoredFinHypergraph.discrete, Function.comp_apply]
    generalize hy : Fin.cast List.length_append j = y
    have hjy : j = Fin.cast List.length_append.symm y := by rw [← hy, Fin.cast_cast]; rfl
    subst hjy
    refine Fin.addCases (fun b => ?_) (fun a => ?_) y
    · rw [finEquivBraid_apply_castAdd]; simp
    · rw [finEquivBraid_apply_natAdd]; simp

/-- Thick-wire multiplication `[c, c] ⟶ [c]` as a 1-vertex colored open hypergraph. -/
@[reducible]
def thickMul (c : Fin C) : ColoredRawOpenHypergraph S [c, c] [c] where
  G := ColoredFinHypergraph.discrete S [c]
  left := fun _ => 0
  left_color i := by fin_cases i <;> rfl
  right := fun _ => 0
  right_color j := by fin_cases j; rfl

/-- Thick-wire unit `[] ⟶ [c]` as a 1-vertex colored open hypergraph. -/
@[reducible]
def thickUnit (c : Fin C) : ColoredRawOpenHypergraph S [] [c] where
  G := ColoredFinHypergraph.discrete S [c]
  left := Fin.elim0
  left_color i := i.elim0
  right := fun _ => 0
  right_color j := by fin_cases j; rfl

/-- Thick-wire comultiplication `[c] ⟶ [c, c]` as a 1-vertex colored open hypergraph. -/
@[reducible]
def thickComul (c : Fin C) : ColoredRawOpenHypergraph S [c] [c, c] where
  G := ColoredFinHypergraph.discrete S [c]
  left := fun _ => 0
  left_color i := by fin_cases i; rfl
  right := fun _ => 0
  right_color j := by fin_cases j <;> rfl

/-- Thick-wire counit `[c] ⟶ []` as a 1-vertex colored open hypergraph. -/
@[reducible]
def thickCounit (c : Fin C) : ColoredRawOpenHypergraph S [c] [] where
  G := ColoredFinHypergraph.discrete S [c]
  left := fun _ => 0
  left_color i := by fin_cases i; rfl
  right := Fin.elim0
  right_color j := j.elim0

/-- Thick-wire cup `[] ⟶ [c, c]` as a 1-vertex colored open hypergraph. -/
@[reducible]
def cup (c : Fin C) : ColoredRawOpenHypergraph S [] [c, c] where
  G := ColoredFinHypergraph.discrete S [c]
  left := Fin.elim0
  left_color i := i.elim0
  right := fun _ => 0
  right_color j := by fin_cases j <;> rfl

/-- Thick-wire cap `[c, c] ⟶ []` as a 1-vertex colored open hypergraph. -/
@[reducible]
def cap (c : Fin C) : ColoredRawOpenHypergraph S [c, c] [] where
  G := ColoredFinHypergraph.discrete S [c]
  left := fun _ => 0
  left_color i := by fin_cases i <;> rfl
  right := Fin.elim0
  right_color j := j.elim0

/-- Single-hyperedge colored open hypergraph for a colored generator `g : S.Gen dom cod`. -/
@[reducible]
def ofGen {dom cod : List (Fin C)} (g : S.Gen dom cod) :
    ColoredRawOpenHypergraph S dom cod where
  G :=
    { V := dom.length + cod.length
      vColor := Fin.addCases (fun i => dom[i]) (fun j => cod[j])
      E := 1
      lbl := fun _ => ⟨dom, cod, g⟩
      src := fun _ i => Fin.castAdd cod.length i
      src_color := fun _ i => Fin.addCases_left i
      tgt := fun _ j => Fin.natAdd dom.length j
      tgt_color := fun _ j => Fin.addCases_right j }
  left := Fin.castAdd cod.length
  left_color i :=
    fin_addCases_left_const (fun k => dom[k]) (fun k => cod[k]) i
  right := Fin.natAdd dom.length
  right_color j :=
    fin_addCases_right_const (fun k => dom[k]) (fun k => cod[k]) j

/-- Parallel composition (tensor product) of colored open hypergraphs by disjoint union. -/
def tensor {dom₁ cod₁ dom₂ cod₂ : List (Fin C)}
    (A : ColoredRawOpenHypergraph S dom₁ cod₁) (B : ColoredRawOpenHypergraph S dom₂ cod₂) :
    ColoredRawOpenHypergraph S (dom₁ ++ dom₂) (cod₁ ++ cod₂) where
  G := ColoredFinHypergraph.disjUnion A.G B.G
  left := finFunTensor A.left B.left ∘ Fin.cast List.length_append
  left_color i := by
    dsimp only [ColoredFinHypergraph.disjUnion, Function.comp_apply]
    generalize hx : Fin.cast List.length_append i = y
    have hiy : i = Fin.cast List.length_append.symm y := by rw [← hx, Fin.cast_cast]; rfl
    subst hiy
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · rw [finFunTensor_apply_castAdd, Fin.addCases_left, A.left_color]; simp
    · rw [finFunTensor_apply_natAdd, Fin.addCases_right, B.left_color]; simp
  right := finFunTensor A.right B.right ∘ Fin.cast List.length_append
  right_color j := by
    dsimp only [ColoredFinHypergraph.disjUnion, Function.comp_apply]
    generalize hx : Fin.cast List.length_append j = y
    have hjy : j = Fin.cast List.length_append.symm y := by rw [← hx, Fin.cast_cast]; rfl
    subst hjy
    refine Fin.addCases (fun a => ?_) (fun b => ?_) y
    · rw [finFunTensor_apply_castAdd, Fin.addCases_left, A.right_color]; simp
    · rw [finFunTensor_apply_natAdd, Fin.addCases_right, B.right_color]; simp

/-- Sequential composition of colored open hypergraphs by colored discrete pushout. -/
noncomputable def comp {dom mid cod : List (Fin C)}
    (A : ColoredRawOpenHypergraph S dom mid) (B : ColoredRawOpenHypergraph S mid cod) :
    ColoredRawOpenHypergraph S dom cod where
  G := ColoredFinHypergraph.pushoutDiscrete A.G B.G A.right B.left A.right_color B.left_color
  left := (ColoredFinHypergraph.pushoutInlHom A.G B.G A.right B.left
    A.right_color B.left_color).vMap ∘ A.left
  left_color i := by
    have hc := (ColoredFinHypergraph.pushoutInlHom A.G B.G A.right B.left
      A.right_color B.left_color).vColor_eq (A.left i)
    exact hc.trans (A.left_color i)
  right := (ColoredFinHypergraph.pushoutInrHom A.G B.G A.right B.left
    A.right_color B.left_color).vMap ∘ B.right
  right_color j := by
    have hc := (ColoredFinHypergraph.pushoutInrHom A.G B.G A.right B.left
      A.right_color B.left_color).vColor_eq (B.right j)
    exact hc.trans (B.right_color j)

end ColoredRawOpenHypergraph

/-! ### Width-Expansion Functor `expand W` -/

/-- A generator of the width-expanded monochrome signature `S.toMonoSig W`: a colored generator
`g : S.Gen dom cod` whose expanded input/output widths match `(m, n)`. -/
structure ExpandedGen {C : ℕ} (S : ColoredSig C) (W : Fin C → ℕ) (m n : ℕ) : Type 0 where
  /-- Colored input boundary list. -/
  dom : List (Fin C)
  /-- Colored output boundary list. -/
  cod : List (Fin C)
  /-- Input width equals `m`. -/
  hdom : sumWidths W dom = m
  /-- Output width equals `n`. -/
  hcod : sumWidths W cod = n
  /-- Underlying colored generator. -/
  gen : S.Gen dom cod

/-- Width-expansion of a colored signature `S` into a monochrome `PROPSignature.{0}`. -/
def ColoredSig.toMonoSig {C : ℕ} (S : ColoredSig C) (W : Fin C → ℕ) : PROPSignature.{0} where
  Gen := ExpandedGen S W

/-- Width-expansion of a colored generator label into a monochrome `SigLabel (S.toMonoSig W)`. -/
@[reducible]
def expandLabel {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) (l : ColoredSigLabel S) :
    SigLabel (S.toMonoSig W) where
  dom := sumWidths W l.dom
  cod := sumWidths W l.cod
  gen := ⟨l.dom, l.cod, rfl, rfl, l.gen⟩

/-- Vertex sigma equivalence `(Σ v : Fin G.V, Fin (W (G.vColor v))) ≃ Fin (expanded V)`. -/
def expandVertEquiv {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) (G : ColoredFinHypergraph S) :
    (Σ v : Fin G.V, Fin (W (G.vColor v))) ≃
      Fin (FinSetPROP.sumFin G.V (fun v => W (G.vColor v))) :=
  FinSetPROP.finSigmaEquiv G.V (fun v => W (G.vColor v))

/-- Expand a color-preserving port map `f : Fin cols.length → Fin G.V` to monochrome ports
`Fin (sumWidths W cols) → Fin (expanded G.V)`. -/
def expandPortMap {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) {G : ColoredFinHypergraph S}
    {cols : List (Fin C)} (f : Fin cols.length → Fin G.V)
    (hf : ∀ i : Fin cols.length, G.vColor (f i) = cols[i]) :
    Fin (sumWidths W cols) → Fin (FinSetPROP.sumFin G.V (fun v => W (G.vColor v))) :=
  fun x =>
    match (listSigmaEquiv W cols).symm x with
    | ⟨i, t⟩ => expandVertEquiv W G ⟨f i, Fin.cast (congrArg W (hf i).symm) t⟩

theorem expandPortMap_listSigmaEquiv {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G : ColoredFinHypergraph S} {cols : List (Fin C)}
    (f : Fin cols.length → Fin G.V) (hf : ∀ i, G.vColor (f i) = cols[i])
    (i : Fin cols.length) (t : Fin (W cols[i])) :
    expandPortMap W f hf (listSigmaEquiv W cols ⟨i, t⟩) =
      expandVertEquiv W G ⟨f i, Fin.cast (congrArg W (hf i).symm) t⟩ := by
  dsimp only [expandPortMap]
  rw [Equiv.symm_apply_apply]

/-- Width-expansion of a colored finite hypergraph `G` into a monochrome `FinHypergraph`:
each vertex `v` of color `c` is replaced by `Fin (W c)` parallel vertices while keeping the
exact same `Fin G.E` hyperedges. -/
@[reducible]
def ColoredFinHypergraph.expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    (G : ColoredFinHypergraph S) : FinHypergraph (S.toMonoSig W) where
  V := FinSetPROP.sumFin G.V (fun v => W (G.vColor v))
  E := G.E
  lbl e := expandLabel W (G.lbl e)
  src e := expandPortMap W (G.src e) (G.src_color e)
  tgt e := expandPortMap W (G.tgt e) (G.tgt_color e)

/-- Expand a color-preserving vertex map `f : Fin G.V → Fin H.V` to monochrome vertices. -/
def expandVertMap {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G H : ColoredFinHypergraph S} (f : Fin G.V → Fin H.V)
    (hf : ∀ v : Fin G.V, H.vColor (f v) = G.vColor v) :
    Fin (G.expand W).V → Fin (H.expand W).V :=
  fun x =>
    match (expandVertEquiv W G).symm x with
    | ⟨v, t⟩ => expandVertEquiv W H ⟨f v, Fin.cast (congrArg W (hf v).symm) t⟩

theorem expandVertMap_apply {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G H : ColoredFinHypergraph S} (f : Fin G.V → Fin H.V)
    (hf : ∀ v, H.vColor (f v) = G.vColor v) (v : Fin G.V) (t : Fin (W (G.vColor v))) :
    expandVertMap W f hf (expandVertEquiv W G ⟨v, t⟩) =
      expandVertEquiv W H ⟨f v, Fin.cast (congrArg W (hf v).symm) t⟩ := by
  dsimp only [expandVertMap]
  rw [Equiv.symm_apply_apply]

private theorem vert_sigma_ext {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    (G : ColoredFinHypergraph S) {v₁ v₂ : Fin G.V}
    {t₁ : Fin (W (G.vColor v₁))} {t₂ : Fin (W (G.vColor v₂))}
    (hv : v₁ = v₂) (ht : t₁.val = t₂.val) :
    (⟨v₁, t₁⟩ : Σ v : Fin G.V, Fin (W (G.vColor v))) = ⟨v₂, t₂⟩ :=
  sigma_fin_ext (fun v : Fin G.V => W (G.vColor v)) hv ht

/-- Width-expansion of a color-preserving homomorphism `ColoredHypergraphHom G H`. -/
def ColoredHypergraphHom.expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G H : ColoredFinHypergraph S} (f : ColoredHypergraphHom G H) :
    HypergraphHom (G.expand W) (H.expand W) where
  vMap := expandVertMap W f.vMap f.vColor_eq
  eMap := f.eMap
  lbl_eq e := congrArg (expandLabel W) (f.lbl_eq e)
  src_eq e x := by
    obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W (G.lbl e).dom).surjective x
    change expandPortMap W (H.src (f.eMap e)) (H.src_color (f.eMap e))
        (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.dom (f.lbl_eq e)).symm)
          (listSigmaEquiv W (G.lbl e).dom ⟨i, t⟩)) =
      expandVertMap W f.vMap f.vColor_eq
        (expandPortMap W (G.src e) (G.src_color e) (listSigmaEquiv W (G.lbl e).dom ⟨i, t⟩))
    rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.dom (f.lbl_eq e).symm),
      expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
    congr 1
    exact vert_sigma_ext W H (f.src_eq e i) rfl
  tgt_eq e y := by
    obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W (G.lbl e).cod).surjective y
    change expandPortMap W (H.tgt (f.eMap e)) (H.tgt_color (f.eMap e))
        (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.cod (f.lbl_eq e)).symm)
          (listSigmaEquiv W (G.lbl e).cod ⟨j, t⟩)) =
      expandVertMap W f.vMap f.vColor_eq
        (expandPortMap W (G.tgt e) (G.tgt_color e) (listSigmaEquiv W (G.lbl e).cod ⟨j, t⟩))
    rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.cod (f.lbl_eq e).symm),
      expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
    congr 1
    exact vert_sigma_ext W H (f.tgt_eq e j) rfl

/-- Functoriality of `expand` on identity homomorphisms. -/
theorem expand_id {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) (G : ColoredFinHypergraph S) :
    (ColoredHypergraphHom.id G).expand W = HypergraphHom.id (G.expand W) := by
  apply HypergraphHom.ext
  · funext x
    obtain ⟨⟨v, t⟩, rfl⟩ := (expandVertEquiv W G).surjective x
    change expandVertMap W _root_.id (fun _ => rfl) (expandVertEquiv W G ⟨v, t⟩) = _
    rw [expandVertMap_apply]
    rfl
  · rfl

/-- Functoriality of `expand` on composition of homomorphisms. -/
theorem expand_comp {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G H K : ColoredFinHypergraph S}
    (f : ColoredHypergraphHom G H) (g : ColoredHypergraphHom H K) :
    (f.comp g).expand W = (f.expand W).comp (g.expand W) := by
  apply HypergraphHom.ext
  · funext x
    obtain ⟨⟨v, t⟩, rfl⟩ := (expandVertEquiv W G).surjective x
    change expandVertMap W (f.comp g).vMap (f.comp g).vColor_eq (expandVertEquiv W G ⟨v, t⟩) =
      expandVertMap W g.vMap g.vColor_eq
        (expandVertMap W f.vMap f.vColor_eq (expandVertEquiv W G ⟨v, t⟩))
    rw [expandVertMap_apply, expandVertMap_apply, expandVertMap_apply]
    rfl
  · rfl

/-- Width-expansion of a color-preserving isomorphism `ColoredHypergraphIso G H`. -/
def ColoredHypergraphIso.expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G H : ColoredFinHypergraph S} (φ : ColoredHypergraphIso G H) :
    HypergraphIso (G.expand W) (H.expand W) :=
  HypergraphIso.ofHomInv (φ.toHom.expand W) (φ.invHom.expand W)
    (by rw [← expand_comp, φ.toHom_comp_invHom, expand_id])
    (by rw [← expand_comp, φ.invHom_comp_toHom, expand_id])

/-- Width-expansion of a colored raw open hypergraph `A : ColoredRawOpenHypergraph S dom cod`
to a monochrome `RawOpenHypergraph (S.toMonoSig W) (sumWidths W dom) (sumWidths W cod)`. -/
@[reducible]
def ColoredRawOpenHypergraph.expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod) :
    RawOpenHypergraph (S.toMonoSig W) (sumWidths W dom) (sumWidths W cod) where
  G := A.G.expand W
  left := expandPortMap W A.left A.left_color
  right := expandPortMap W A.right A.right_color

/-- Color-preserving isomorphism of colored open hypergraphs induces monochrome isomorphism
after width-expansion. -/
theorem expand_equiv {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {dom cod : List (Fin C)} {A B : ColoredRawOpenHypergraph S dom cod}
    (h : ColoredRawOpenHypergraph.Equiv A B) :
    RawOpenHypergraph.Equiv (A.expand W) (B.expand W) := by
  obtain ⟨φ, hl, hr⟩ := h
  refine ⟨φ.expand W, fun x => ?_, fun y => ?_⟩
  · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W dom).surjective x
    change expandVertMap W φ.vEquiv φ.vColor_eq
        (expandPortMap W A.left A.left_color (listSigmaEquiv W dom ⟨i, t⟩)) =
      expandPortMap W B.left B.left_color (listSigmaEquiv W dom ⟨i, t⟩)
    rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
    congr 1
    exact vert_sigma_ext W B.G (hl i) rfl
  · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W cod).surjective y
    change expandVertMap W φ.vEquiv φ.vColor_eq
        (expandPortMap W A.right A.right_color (listSigmaEquiv W cod ⟨j, t⟩)) =
      expandPortMap W B.right B.right_color (listSigmaEquiv W cod ⟨j, t⟩)
    rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
    congr 1
    exact vert_sigma_ext W B.G (hr j) rfl

/-- Color-preserving isomorphism yields equal morphisms in `OpenHypergraphPROP (S.toMonoSig W)`. -/
theorem expand_mk_eq_of_equiv {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {dom cod : List (Fin C)} {A B : ColoredRawOpenHypergraph S dom cod}
    (h : ColoredRawOpenHypergraph.Equiv A B) :
    OpenHypergraph.mk (A.expand W) = OpenHypergraph.mk (B.expand W) :=
  OpenHypergraph.sound (expand_equiv W h)

/-! ### Expansion Preserves Discrete Pushout Squares -/

/-- Canonical bijection `Fin (sumWidths W cols) ≃ Fin ((discrete S cols).expand W).V`. -/
def discreteExpandEquiv {C : ℕ} (S : ColoredSig C) (W : Fin C → ℕ) (cols : List (Fin C)) :
    Fin (sumWidths W cols) ≃ Fin ((ColoredFinHypergraph.discrete S cols).expand W).V :=
  (listSigmaEquiv W cols).symm.trans (expandVertEquiv W (ColoredFinHypergraph.discrete S cols))

/-- Canonical isomorphism between `FinHypergraph.discrete (S.toMonoSig W) (sumWidths W cols)`
and `(ColoredFinHypergraph.discrete S cols).expand W`. -/
def discreteExpandIso {C : ℕ} (S : ColoredSig C) (W : Fin C → ℕ) (cols : List (Fin C)) :
    HypergraphIso (FinHypergraph.discrete (S.toMonoSig W) (sumWidths W cols))
      ((ColoredFinHypergraph.discrete S cols).expand W) where
  vEquiv := discreteExpandEquiv S W cols
  eEquiv := Equiv.refl _
  lbl_eq e := e.elim0
  src_eq e := e.elim0
  tgt_eq e := e.elim0

theorem discreteExpandIso_comp_expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {G : ColoredFinHypergraph S} {cols : List (Fin C)}
    (f : Fin cols.length → Fin G.V) (hf : ∀ i, G.vColor (f i) = cols[i]) :
    (discreteExpandIso S W cols).toHom.comp ((ColoredFinHypergraph.discreteHom f hf).expand W) =
      FinHypergraph.discreteHom (G := G.expand W) (expandPortMap W f hf) := by
  apply HypergraphHom.ext <;> funext x
  · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W cols).surjective x
    change expandVertMap W f hf
        (expandVertEquiv W (ColoredFinHypergraph.discrete S cols)
          ((listSigmaEquiv W cols).symm (listSigmaEquiv W cols ⟨i, t⟩))) =
      expandPortMap W f hf (listSigmaEquiv W cols ⟨i, t⟩)
    rw [Equiv.symm_apply_apply, expandVertMap_apply, expandPortMap_listSigmaEquiv]
  · exact x.elim0

/-- Transport a monochrome pushout square by precomposing its span legs with an apex isomorphism. -/
private theorem isPushoutSquare_preIso {S : PROPSignature.{0}}
    {I' I G₁ G₂ P : FinHypergraph S} (φ : HypergraphIso I' I)
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P} {p₂ : HypergraphHom G₂ P}
    (h : FinHypergraph.IsPushoutSquare i₁ i₂ p₁ p₂) :
    FinHypergraph.IsPushoutSquare (φ.toHom.comp i₁) (φ.toHom.comp i₂) p₁ p₂ where
  comm := by rw [HypergraphHom.assoc, HypergraphHom.assoc, h.comm]
  universal H u v huv := by
    have huv' : i₁.comp u = i₂.comp v := by
      have h1 := congrArg (φ.invHom.comp ·) huv
      simpa only [← HypergraphHom.assoc, φ.invHom_comp_toHom, HypergraphHom.id_comp] using h1
    exact h.universal H u v huv'

/-- Helper: dependent equality of `Fin (W c) → Fin s` functions across equal colors. -/
private theorem sigma_fun_ext {C s : ℕ} (W : Fin C → ℕ) {c₁ c₂ c : Fin C}
    (hc₁ : c₁ = c) (hc₂ : c₂ = c)
    (f₁ : Fin (W c₁) → Fin s) (f₂ : Fin (W c₂) → Fin s)
    (h : ∀ t : Fin (W c), f₁ (Fin.cast (congrArg W hc₁.symm) t) =
      f₂ (Fin.cast (congrArg W hc₂.symm) t)) :
    (⟨c₁, f₁⟩ : Σ a : Fin C, Fin (W a) → Fin s) = ⟨c₂, f₂⟩ := by
  subst hc₁; subst hc₂
  congr 1
  exact funext h

/-- Fiberwise vertex pushout: expanding the vertices of `pushoutDiscrete` along width `W`
satisfies `IsPushout` because every equivalence class in `Pushout f₁ f₂` is monochromatic. -/
private theorem expand_vertex_isPushout {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    let p₁ := ColoredFinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂
    let p₂ := ColoredFinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂
    IsPushout (expandPortMap W f₁ hf₁) (expandPortMap W f₂ hf₂)
      (p₁.expand W).vMap (p₂.expand W).vMap := by
  intro p₁ p₂
  let P := ColoredFinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂
  refine ⟨fun x => ?_, fun {s} u v huv => ?_⟩
  · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W cols).surjective x
    change expandVertMap W p₁.vMap p₁.vColor_eq
        (expandPortMap W f₁ hf₁ (listSigmaEquiv W cols ⟨i, t⟩)) =
      expandVertMap W p₂.vMap p₂.vColor_eq
        (expandPortMap W f₂ hf₂ (listSigmaEquiv W cols ⟨i, t⟩))
    rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv,
      expandVertMap_apply, expandVertMap_apply]
    have hp : p₁.vMap (f₁ i) = p₂.vMap (f₂ i) := by
      simp only [p₁, p₂, ColoredFinHypergraph.pushoutInlHom_vMap,
        ColoredFinHypergraph.pushoutInrHom_vMap]
      exact congrArg (Fintype.equivFin (Pushout f₁ f₂)) (CoherenceTheorems.pushout_comm f₁ f₂ i)
    congr 1
    exact vert_sigma_ext W P hp rfl
  · let eQ := Fintype.equivFin (Pushout f₁ f₂)
    let U : Fin G₁.V → (Σ c : Fin C, Fin (W c) → Fin s) :=
      fun v₁ => ⟨G₁.vColor v₁, fun t => u (expandVertEquiv W G₁ ⟨v₁, t⟩)⟩
    let V : Fin G₂.V → (Σ c : Fin C, Fin (W c) → Fin s) :=
      fun v₂ => ⟨G₂.vColor v₂, fun t => v (expandVertEquiv W G₂ ⟨v₂, t⟩)⟩
    have hUV : ∀ i : Fin cols.length, U (f₁ i) = V (f₂ i) := by
      intro i
      refine sigma_fun_ext W (hf₁ i) (hf₂ i) _ _ (fun t => ?_)
      have hx := huv (listSigmaEquiv W cols ⟨i, t⟩)
      simpa only [expandPortMap_listSigmaEquiv] using hx
    let L : Pushout f₁ f₂ → (Σ c : Fin C, Fin (W c) → Fin s) := pushoutLift f₁ f₂ U V hUV
    have hL1 : ∀ q : Pushout f₁ f₂,
        (L q).1 = ColoredFinHypergraph.pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ q :=
      fun q => congrFun (pushoutLift_unique f₁ f₂ (fun x => (L x).1)
        (ColoredFinHypergraph.pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂)
        (fun _ => rfl) (fun _ => rfl)) q
    let evalL : (q : Pushout f₁ f₂) →
        Fin (W (ColoredFinHypergraph.pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ q)) → Fin s :=
      fun q t => (L q).2 (Fin.cast (congrArg W (hL1 q).symm) t)
    have hevalL_inl : ∀ (v₁ : Fin G₁.V) (t : Fin (W (G₁.vColor v₁))),
        evalL (pushoutInl f₁ f₂ v₁) t = u (expandVertEquiv W G₁ ⟨v₁, t⟩) := fun _ _ => rfl
    have hevalL_inr : ∀ (v₂ : Fin G₂.V) (t : Fin (W (G₂.vColor v₂))),
        evalL (pushoutInr f₁ f₂ v₂) t = v (expandVertEquiv W G₂ ⟨v₂, t⟩) := fun _ _ => rfl
    let h : Fin (P.expand W).V → Fin s := fun x =>
      match (expandVertEquiv W P).symm x with
      | ⟨q, t⟩ => evalL (eQ.symm q) t
    have hh_apply : ∀ (q : Fin P.V) (t : Fin (W (P.vColor q))),
        h (expandVertEquiv W P ⟨q, t⟩) = evalL (eQ.symm q) t := by
      intro q t
      dsimp only [h]
      rw [Equiv.symm_apply_apply]
    have hevalL_congr : ∀ {q₁ q₂ : Pushout f₁ f₂} (hq : q₁ = q₂)
        (t₁ : Fin (W (ColoredFinHypergraph.pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ q₁)))
        (t₂ : Fin (W (ColoredFinHypergraph.pushoutColor G₁ G₂ f₁ f₂ hf₁ hf₂ q₂))),
        t₁.val = t₂.val → evalL q₁ t₁ = evalL q₂ t₂ := by
      intro q₁ q₂ hq t₁ t₂ ht; subst hq; congr 1; exact Fin.ext ht
    refine ⟨h, ⟨fun x₁ => ?_, fun x₂ => ?_⟩, fun g ⟨hg₁, hg₂⟩ => ?_⟩
    · obtain ⟨⟨v₁, t⟩, rfl⟩ := (expandVertEquiv W G₁).surjective x₁
      change h (expandVertMap W p₁.vMap p₁.vColor_eq (expandVertEquiv W G₁ ⟨v₁, t⟩)) = _
      rw [expandVertMap_apply, hh_apply]
      have hq : eQ.symm (p₁.vMap v₁) = pushoutInl f₁ f₂ v₁ := by
        simp [p₁, eQ]
      exact (hevalL_congr hq _ t rfl).trans (hevalL_inl v₁ t)
    · obtain ⟨⟨v₂, t⟩, rfl⟩ := (expandVertEquiv W G₂).surjective x₂
      change h (expandVertMap W p₂.vMap p₂.vColor_eq (expandVertEquiv W G₂ ⟨v₂, t⟩)) = _
      rw [expandVertMap_apply, hh_apply]
      have hq : eQ.symm (p₂.vMap v₂) = pushoutInr f₁ f₂ v₂ := by
        simp [p₂, eQ]
      exact (hevalL_congr hq _ t rfl).trans (hevalL_inr v₂ t)
    · funext x
      obtain ⟨⟨q, t⟩, rfl⟩ := (expandVertEquiv W P).surjective x
      rw [hh_apply]
      obtain ⟨q', rfl⟩ := eQ.surjective q
      induction q' using Quotient.ind with
      | _ a =>
        cases a with
        | inl v₁ =>
          have hq : eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inl v₁)) = p₁.vMap v₁ := by
            simp [p₁, eQ, pushoutInl]
          have hc : P.vColor (eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inl v₁))) =
              G₁.vColor v₁ := by
            rw [hq, p₁.vColor_eq]
          let t₁ : Fin (W (G₁.vColor v₁)) := Fin.cast (congrArg W hc) t
          have h1 := hg₁ (expandVertEquiv W G₁ ⟨v₁, t₁⟩)
          have hlhs :
              (p₁.expand W).vMap (expandVertEquiv W G₁ ⟨v₁, t₁⟩) =
                expandVertEquiv W P ⟨eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inl v₁)), t⟩ := by
            change expandVertMap W p₁.vMap p₁.vColor_eq _ = _
            rw [expandVertMap_apply]
            congr 1
            exact vert_sigma_ext W P hq.symm rfl
          rw [hlhs] at h1
          rw [h1, ← hevalL_inl v₁ t₁]
          exact (hevalL_congr (Equiv.symm_apply_apply eQ (pushoutInl f₁ f₂ v₁)) t t₁ rfl).symm
        | inr v₂ =>
          have hq : eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inr v₂)) = p₂.vMap v₂ := by
            simp [p₂, eQ, pushoutInr]
          have hc : P.vColor (eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inr v₂))) =
              G₂.vColor v₂ := by
            rw [hq, p₂.vColor_eq]
          let t₂ : Fin (W (G₂.vColor v₂)) := Fin.cast (congrArg W hc) t
          have h2 := hg₂ (expandVertEquiv W G₂ ⟨v₂, t₂⟩)
          have hrhs :
              (p₂.expand W).vMap (expandVertEquiv W G₂ ⟨v₂, t₂⟩) =
                expandVertEquiv W P ⟨eQ (Quotient.mk (pushoutSetoid f₁ f₂) (Sum.inr v₂)), t⟩ := by
            change expandVertMap W p₂.vMap p₂.vColor_eq _ = _
            rw [expandVertMap_apply]
            congr 1
            exact vert_sigma_ext W P hq.symm rfl
          rw [hrhs] at h2
          rw [h2, ← hevalL_inr v₂ t₂]
          exact (hevalL_congr (Equiv.symm_apply_apply eQ (pushoutInr f₁ f₂ v₂)) t t₂ rfl).symm

/-- Expanding the canonical colored pushout `pushoutDiscrete` yields a monochrome
`FinHypergraph.IsPushoutSquare`. -/
private theorem expand_pushoutDiscrete_isPushoutSquare {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]) :
    FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := G₁.expand W) (expandPortMap W f₁ hf₁))
      (FinHypergraph.discreteHom (G := G₂.expand W) (expandPortMap W f₂ hf₂))
      ((ColoredFinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂).expand W)
      ((ColoredFinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂).expand W) := by
  let P := ColoredFinHypergraph.pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂
  let p₁ := ColoredFinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂
  let p₂ := ColoredFinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂
  have hvpo := expand_vertex_isPushout W G₁ G₂ f₁ f₂ hf₁ hf₂
  have hsq := FinHypergraph.isPushoutSquare_of_vertex_pushout
    (G₁.expand W) (G₂.expand W)
    (expandPortMap W f₁ hf₁) (expandPortMap W f₂ hf₂)
    (p₁.expand W).vMap (p₂.expand W).vMap hvpo
  let M := ((G₁.expand W).disjUnion (G₂.expand W)).mapVertices
    (Fin.addCases (p₁.expand W).vMap (p₂.expand W).vMap)
  let iso : HypergraphIso M (P.expand W) :=
    { vEquiv := Equiv.refl _
      eEquiv := Equiv.refl _
      lbl_eq := fun e => by
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · change expandLabel W (ColoredFinHypergraph.disjUnionLbl G₁ G₂ (Fin.castAdd G₂.E e₁)) =
            FinHypergraph.disjUnionLbl (G₁.expand W) (G₂.expand W) (Fin.castAdd G₂.E e₁)
          rw [ColoredFinHypergraph.disjUnion_lbl_castAdd, FinHypergraph.disjUnion_lbl_castAdd]
        · change expandLabel W (ColoredFinHypergraph.disjUnionLbl G₁ G₂ (Fin.natAdd G₁.E e₂)) =
            FinHypergraph.disjUnionLbl (G₁.expand W) (G₂.expand W) (Fin.natAdd G₁.E e₂)
          rw [ColoredFinHypergraph.disjUnion_lbl_natAdd, FinHypergraph.disjUnion_lbl_natAdd]
      src_eq := fun e x => by
        revert x
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro x
          have h1 := (p₁.expand W).src_eq e₁
            (Fin.cast (congrArg SigLabel.dom
              (FinHypergraph.disjUnion_lbl_castAdd (G₁.expand W) (G₂.expand W) e₁)) x)
          have h2 : M.src (Fin.castAdd G₂.E e₁) x =
              (p₁.expand W).vMap ((G₁.expand W).src e₁
                (Fin.cast (congrArg SigLabel.dom
                  (FinHypergraph.disjUnion_lbl_castAdd (G₁.expand W) (G₂.expand W) e₁)) x)) := by
            dsimp only [M, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_castAdd, fin_addCases_left_const]
          rw [h2, ← h1, Fin.cast_cast]
          have he : (p₁.expand W).eMap e₁ = Fin.castAdd G₂.E e₁ := rfl
          exact FinHypergraph.src_congr (G := P.expand W) he.symm _ _ x
        · intro x
          have h1 := (p₂.expand W).src_eq e₂
            (Fin.cast (congrArg SigLabel.dom
              (FinHypergraph.disjUnion_lbl_natAdd (G₁.expand W) (G₂.expand W) e₂)) x)
          have h2 : M.src (Fin.natAdd G₁.E e₂) x =
              (p₂.expand W).vMap ((G₂.expand W).src e₂
                (Fin.cast (congrArg SigLabel.dom
                  (FinHypergraph.disjUnion_lbl_natAdd (G₁.expand W) (G₂.expand W) e₂)) x)) := by
            dsimp only [M, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionSrc_natAdd, fin_addCases_right_const]
          rw [h2, ← h1, Fin.cast_cast]
          have he : (p₂.expand W).eMap e₂ = Fin.natAdd G₁.E e₂ := rfl
          exact FinHypergraph.src_congr (G := P.expand W) he.symm _ _ x
      tgt_eq := fun e y => by
        revert y
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro y
          have h1 := (p₁.expand W).tgt_eq e₁
            (Fin.cast (congrArg SigLabel.cod
              (FinHypergraph.disjUnion_lbl_castAdd (G₁.expand W) (G₂.expand W) e₁)) y)
          have h2 : M.tgt (Fin.castAdd G₂.E e₁) y =
              (p₁.expand W).vMap ((G₁.expand W).tgt e₁
                (Fin.cast (congrArg SigLabel.cod
                  (FinHypergraph.disjUnion_lbl_castAdd (G₁.expand W) (G₂.expand W) e₁)) y)) := by
            dsimp only [M, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_castAdd, fin_addCases_left_const]
          rw [h2, ← h1, Fin.cast_cast]
          have he : (p₁.expand W).eMap e₁ = Fin.castAdd G₂.E e₁ := rfl
          exact FinHypergraph.tgt_congr (G := P.expand W) he.symm _ _ y
        · intro y
          have h1 := (p₂.expand W).tgt_eq e₂
            (Fin.cast (congrArg SigLabel.cod
              (FinHypergraph.disjUnion_lbl_natAdd (G₁.expand W) (G₂.expand W) e₂)) y)
          have h2 : M.tgt (Fin.natAdd G₁.E e₂) y =
              (p₂.expand W).vMap ((G₂.expand W).tgt e₂
                (Fin.cast (congrArg SigLabel.cod
                  (FinHypergraph.disjUnion_lbl_natAdd (G₁.expand W) (G₂.expand W) e₂)) y)) := by
            dsimp only [M, FinHypergraph.mapVertices, FinHypergraph.disjUnion]
            rw [FinHypergraph.disjUnionTgt_natAdd, fin_addCases_right_const]
          rw [h2, ← h1, Fin.cast_cast]
          have he : (p₂.expand W).eMap e₂ = Fin.natAdd G₁.E e₂ := rfl
          exact FinHypergraph.tgt_congr (G := P.expand W) he.symm _ _ y }
  have hsq' := hsq.postIso iso
  have hl : ((FinHypergraph.disjInl (G₁.expand W) (G₂.expand W)).comp
      (((G₁.expand W).disjUnion (G₂.expand W)).mapVerticesHom
        (Fin.addCases (p₁.expand W).vMap (p₂.expand W).vMap))).comp iso.toHom = p₁.expand W := by
    apply HypergraphHom.ext <;> funext x
    · simp [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
        iso, HypergraphIso.toHom]
    · simp [HypergraphHom.comp, FinHypergraph.disjInl, FinHypergraph.mapVerticesHom,
        iso, HypergraphIso.toHom, p₁, ColoredFinHypergraph.pushoutInlHom,
        ColoredFinHypergraph.disjInl, ColoredFinHypergraph.mapVerticesHom,
        ColoredHypergraphHom.comp, ColoredHypergraphHom.expand]
  have hr : ((FinHypergraph.disjInr (G₁.expand W) (G₂.expand W)).comp
      (((G₁.expand W).disjUnion (G₂.expand W)).mapVerticesHom
        (Fin.addCases (p₁.expand W).vMap (p₂.expand W).vMap))).comp iso.toHom = p₂.expand W := by
    apply HypergraphHom.ext <;> funext x
    · simp [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
        iso, HypergraphIso.toHom]
    · simp [HypergraphHom.comp, FinHypergraph.disjInr, FinHypergraph.mapVerticesHom,
        iso, HypergraphIso.toHom, p₂, ColoredFinHypergraph.pushoutInrHom,
        ColoredFinHypergraph.disjInr, ColoredFinHypergraph.mapVerticesHom,
        ColoredHypergraphHom.comp, ColoredHypergraphHom.expand]
  rwa [hl, hr] at hsq'

/-- **Fundamental Pushout Expansion Theorem (discrete-apex form)**: any colored discrete pushout
square `G₁ ← discrete cols → G₂ ⇒ P` expands to a monochrome `FinHypergraph.IsPushoutSquare`
with discrete apex `FinHypergraph.discrete (S.toMonoSig W) (sumWidths W cols)`. -/
theorem expand_isPushoutSquare_discreteHom {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {cols : List (Fin C)} {G₁ G₂ P : ColoredFinHypergraph S}
    {f₁ : Fin cols.length → Fin G₁.V} {f₂ : Fin cols.length → Fin G₂.V}
    {hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]} {hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]}
    {p₁ : ColoredHypergraphHom G₁ P} {p₂ : ColoredHypergraphHom G₂ P}
    (hpo : ColoredIsPushoutSquare
      (ColoredFinHypergraph.discreteHom f₁ hf₁) (ColoredFinHypergraph.discreteHom f₂ hf₂)
      p₁ p₂) :
    FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := G₁.expand W) (expandPortMap W f₁ hf₁))
      (FinHypergraph.discreteHom (G := G₂.expand W) (expandPortMap W f₂ hf₂))
      (p₁.expand W) (p₂.expand W) := by
  have hcan := ColoredFinHypergraph.isPushoutSquare_pushoutDiscrete G₁ G₂ f₁ f₂ hf₁ hf₂
  obtain ⟨φ, hφ₁, hφ₂⟩ := hcan.iso hpo
  have hsq := (expand_pushoutDiscrete_isPushoutSquare W G₁ G₂ f₁ f₂ hf₁ hf₂).postIso (φ.expand W)
  have h1 : ((ColoredFinHypergraph.pushoutInlHom G₁ G₂ f₁ f₂ hf₁ hf₂).expand W).comp
      (φ.expand W).toHom = p₁.expand W := by
    have hto : (φ.expand W).toHom = φ.toHom.expand W := by
      apply HypergraphHom.ext <;> rfl
    rw [hto, ← expand_comp, hφ₁]
  have h2 : ((ColoredFinHypergraph.pushoutInrHom G₁ G₂ f₁ f₂ hf₁ hf₂).expand W).comp
      (φ.expand W).toHom = p₂.expand W := by
    have hto : (φ.expand W).toHom = φ.toHom.expand W := by
      apply HypergraphHom.ext <;> rfl
    rw [hto, ← expand_comp, hφ₂]
  rwa [h1, h2] at hsq

/-- **Fundamental Pushout Expansion Theorem**: any colored discrete pushout square expands to a
monochrome `FinHypergraph.IsPushoutSquare`. -/
theorem expand_isPushoutSquare {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {cols : List (Fin C)} {G₁ G₂ P : ColoredFinHypergraph S}
    {f₁ : Fin cols.length → Fin G₁.V} {f₂ : Fin cols.length → Fin G₂.V}
    {hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]} {hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i]}
    {p₁ : ColoredHypergraphHom G₁ P} {p₂ : ColoredHypergraphHom G₂ P}
    (hpo : ColoredIsPushoutSquare
      (ColoredFinHypergraph.discreteHom f₁ hf₁) (ColoredFinHypergraph.discreteHom f₂ hf₂)
      p₁ p₂) :
    FinHypergraph.IsPushoutSquare
      ((ColoredFinHypergraph.discreteHom f₁ hf₁).expand W)
      ((ColoredFinHypergraph.discreteHom f₂ hf₂).expand W)
      (p₁.expand W) (p₂.expand W) := by
  have h := expand_isPushoutSquare_discreteHom W hpo
  have h' := isPushoutSquare_preIso (discreteExpandIso S W cols).symm h
  have h1 : (discreteExpandIso S W cols).symm.toHom.comp
      (FinHypergraph.discreteHom (G := G₁.expand W) (expandPortMap W f₁ hf₁)) =
      (ColoredFinHypergraph.discreteHom f₁ hf₁).expand W := by
    rw [← discreteExpandIso_comp_expand W f₁ hf₁, ← HypergraphHom.assoc]
    change ((discreteExpandIso S W cols).invHom.comp (discreteExpandIso S W cols).toHom).comp _ =
      _
    rw [HypergraphIso.invHom_comp_toHom, HypergraphHom.id_comp]
  have h2 : (discreteExpandIso S W cols).symm.toHom.comp
      (FinHypergraph.discreteHom (G := G₂.expand W) (expandPortMap W f₂ hf₂)) =
      (ColoredFinHypergraph.discreteHom f₂ hf₂).expand W := by
    rw [← discreteExpandIso_comp_expand W f₂ hf₂, ← HypergraphHom.assoc]
    change ((discreteExpandIso S W cols).invHom.comp (discreteExpandIso S W cols).toHom).comp _ =
      _
    rw [HypergraphIso.invHom_comp_toHom, HypergraphHom.id_comp]
  rwa [h1, h2] at h'

/-! ### Semantics `evalColored` and Exact Evaluation of Colored PROP Operations -/

/-- Lift a colored generator interpretation to the width-expanded monochrome signature
`S.toMonoSig W`. -/
def toMonoInterp {C : ℕ} {S : ColoredSig C} {P : PROP.{u}} (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod)) :
    ∀ {m n : ℕ}, (S.toMonoSig W).Gen m n → P.Hom m n :=
  fun g => homCast g.hdom g.hcod (interp g.gen)

/-- Semantics of a colored raw open hypergraph in an arbitrary PROP `P` equipped with a special
commutative Frobenius algebra `F`, via width-expansion `A.expand W` and
`OpenHypergraphPROP.elim`. -/
noncomputable def evalColored {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod) :
    P.Hom (sumWidths W dom) (sumWidths W cod) :=
  (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map (OpenHypergraph.mk (A.expand W))

/-- Color-preserving isomorphism invariance of `evalColored`. -/
theorem evalColored_respects_iso {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin C)} {A B : ColoredRawOpenHypergraph S dom cod}
    (h : ColoredRawOpenHypergraph.Equiv A B) :
    evalColored F W interp A = evalColored F W interp B :=
  congrArg (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map (expand_mk_eq_of_equiv W h)

private theorem propFunctor_map_homCast.{u₁, u₂} {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (G : PROPFunctor P Q) {a b c d : ℕ} (h1 : a = b) (h2 : c = d) (f : P.Hom a c) :
    G.map (homCast h1 h2 f) = homCast h1 h2 (G.map f) := by
  subst h1; subst h2; rfl

/-- Helper: `FinSetPROP.elim` evaluates `Fin.elim0 : FinSetPROP.Hom 0 w` to `F.thickUnit w`. -/
private theorem finSetPROP_elim_elim0 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetPROP.elim F.toCommMonInPROP).map (Fin.elim0 : FinSetPROP.Hom 0 w) = F.thickUnit w := by
  induction w with
  | zero =>
    have h0 : (Fin.elim0 : FinSetPROP.Hom 0 0) = FinSetPROP.id 0 := funext fun x => x.elim0
    rw [h0, (FinSetPROP.elim F.toCommMonInPROP).map_id]
    rfl
  | succ w ih =>
    let f₀ : FinSetPROP.Hom 0 w := Fin.elim0
    have hfac : (Fin.elim0 : FinSetPROP.Hom 0 (w + 1)) =
        homCast (Hom := FinSetPROP.Hom) (Nat.add_zero 0) rfl
          (FinSetPROP.tensor f₀ FinSetPROP.unit0) :=
      funext fun x => x.elim0
    rw [hfac, propFunctor_map_homCast (FinSetPROP.elim F.toCommMonInPROP),
      (FinSetPROP.elim F.toCommMonInPROP).map_tensor, ih, FinSetPROP.elim_map_unit0]
    rfl

/-- Helper: `FinSetOpPROP.elim` evaluates `Fin.elim0 : FinSetOpPROP.Hom w 0` to
`F.thickCounit w`. -/
private theorem finSetOpPROP_elim_elim0 {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetOpPROP.elim F.toCommComonInPROP).map (Fin.elim0 : FinSetOpPROP.Hom w 0) =
      F.thickCounit w := by
  induction w with
  | zero =>
    have h0 : (Fin.elim0 : FinSetOpPROP.Hom 0 0) = FinSetOpPROP.id 0 := funext fun x => x.elim0
    rw [h0, (FinSetOpPROP.elim F.toCommComonInPROP).map_id]
    rfl
  | succ w ih =>
    let f₀ : FinSetOpPROP.Hom w 0 := Fin.elim0
    have hfac : (Fin.elim0 : FinSetOpPROP.Hom (w + 1) 0) =
        homCast (Hom := FinSetOpPROP.Hom) rfl (Nat.add_zero 0)
          (FinSetOpPROP.tensor f₀ FinSetOpPROP.counit0) :=
      funext fun x => x.elim0
    rw [hfac, propFunctor_map_homCast (FinSetOpPROP.elim F.toCommComonInPROP),
      (FinSetOpPROP.elim F.toCommComonInPROP).map_tensor, ih, FinSetOpPROP.elim_map_counit0]
    rfl

/-- Adjacent pair merger `Fin (w + w) → Fin w` sending `2i, 2i + 1 ↦ i`. -/
private def adjMerge (w : ℕ) : Fin (w + w) → Fin w :=
  fun x => ⟨x.val / 2, by omega⟩

private theorem finSetPROP_homCast_apply {a b c d : ℕ} (h1 : a = b) (h2 : c = d)
    (f : FinSetPROP.Hom a c) (x : Fin b) :
    (homCast (Hom := FinSetPROP.Hom) h1 h2 f : Fin b → Fin d) x =
      Fin.cast h2 (f (Fin.cast h1.symm x)) := by
  subst h1; subst h2; rfl

private theorem finSetOpPROP_homCast_apply {a b c d : ℕ} (h1 : a = b) (h2 : c = d)
    (f : FinSetOpPROP.Hom a c) (x : Fin d) :
    (homCast (Hom := FinSetOpPROP.Hom) h1 h2 f : Fin d → Fin b) x =
      Fin.cast h1 (f (Fin.cast h2.symm x)) := by
  subst h1; subst h2; rfl

private theorem finSetPROP_elim_adjMerge {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetPROP.elim F.toCommMonInPROP).map (adjMerge w : FinSetPROP.Hom (w + w) w) =
      F.iterMul w := by
  induction w with
  | zero =>
    have h0 : (adjMerge 0 : FinSetPROP.Hom 0 0) = FinSetPROP.id 0 := funext fun x => x.elim0
    rw [h0, (FinSetPROP.elim F.toCommMonInPROP).map_id]
    rfl
  | succ w ih =>
    let aw : FinSetPROP.Hom (w + w) w := adjMerge w
    have hfac : (adjMerge (w + 1) : FinSetPROP.Hom ((w + 1) + (w + 1)) (w + 1)) =
        homCast (Hom := FinSetPROP.Hom) (by omega : (w + w) + 2 = (w + 1) + (w + 1)) rfl
          (FinSetPROP.tensor aw FinSetPROP.merge2) := by
      funext x
      rw [finSetPROP_homCast_apply]
      apply Fin.ext
      change x.val / 2 =
        (finFunTensor (adjMerge w) (fun _ : Fin 2 => (0 : Fin 1))
          (Fin.cast (by omega : (w + 1) + (w + 1) = (w + w) + 2) x)).val
      rw [finFunTensor_apply_val]
      simp only [Fin.val_cast, adjMerge]
      split_ifs <;> omega
    rw [hfac, propFunctor_map_homCast (FinSetPROP.elim F.toCommMonInPROP),
      (FinSetPROP.elim F.toCommMonInPROP).map_tensor, ih, FinSetPROP.elim_map_merge2]
    rfl

private theorem finSetOpPROP_elim_adjMerge {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetOpPROP.elim F.toCommComonInPROP).map (adjMerge w : FinSetOpPROP.Hom w (w + w)) =
      F.iterComul w := by
  induction w with
  | zero =>
    have h0 : (adjMerge 0 : FinSetOpPROP.Hom 0 0) = FinSetOpPROP.id 0 := funext fun x => x.elim0
    rw [h0, (FinSetOpPROP.elim F.toCommComonInPROP).map_id]
    rfl
  | succ w ih =>
    let aw : FinSetOpPROP.Hom w (w + w) := adjMerge w
    have hfac : (adjMerge (w + 1) : FinSetOpPROP.Hom (w + 1) ((w + 1) + (w + 1))) =
        homCast (Hom := FinSetOpPROP.Hom) rfl (by omega : (w + w) + 2 = (w + 1) + (w + 1))
          (FinSetOpPROP.tensor aw FinSetOpPROP.split2) := by
      funext x
      rw [finSetOpPROP_homCast_apply]
      apply Fin.ext
      change x.val / 2 =
        (finFunTensor (adjMerge w) (fun _ : Fin 2 => (0 : Fin 1))
          (Fin.cast (by omega : (w + 1) + (w + 1) = (w + w) + 2) x)).val
      rw [finFunTensor_apply_val]
      simp only [Fin.val_cast, adjMerge]
      split_ifs <;> omega
    rw [hfac, propFunctor_map_homCast (FinSetOpPROP.elim F.toCommComonInPROP),
      (FinSetOpPROP.elim F.toCommComonInPROP).map_tensor, ih, FinSetOpPROP.elim_map_split2]
    rfl

private theorem finSetPROP_elim_addCases_id {P : PROP.{u}} (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetPROP.elim F.toCommMonInPROP).map (Fin.addCases id id : FinSetPROP.Hom (w + w) w) =
      F.thickMul w := by
  let p : FinSetPROP.Hom (w + w) (w + w) :=
    PermPROP.elimMap FinSetPROP (SelfDualPROP.interleavePerm w).symm
  let aw : FinSetPROP.Hom (w + w) w := adjMerge w
  have hfac : (Fin.addCases id id : FinSetPROP.Hom (w + w) w) = FinSetPROP.comp p aw := by
    funext x
    change Fin.addCases id id x =
      adjMerge w (PermPROP.elimMap FinSetPROP (SelfDualPROP.interleavePerm w).symm x)
    rw [permPROP_elim_finSetPROP_map]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · apply Fin.ext
      rw [Fin.addCases_left]
      change a.val = (if (Fin.castAdd w a).val < w then 2 * (Fin.castAdd w a).val
        else 2 * ((Fin.castAdd w a).val - w) + 1) / 2
      simp only [Fin.val_castAdd, a.isLt, ↓reduceIte]
      omega
    · apply Fin.ext
      rw [Fin.addCases_right]
      change b.val = (if (Fin.natAdd w b).val < w then 2 * (Fin.natAdd w b).val
        else 2 * ((Fin.natAdd w b).val - w) + 1) / 2
      have hnot : ¬ (w + b.val < w) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceIte]
      omega
  have hperm :
      (FinSetPROP.elim F.toCommMonInPROP).map p =
        PermPROP.permHom P (SelfDualPROP.interleavePerm w).symm := by
    have huniq := PermPROP.elim_unique P
      ((PermPROP.elim FinSetPROP).comp (FinSetPROP.elim F.toCommMonInPROP))
    exact congrArg
      (fun G : PROPFunctor PermPROP P => G.map (SelfDualPROP.interleavePerm w).symm) huniq
  rw [hfac, (FinSetPROP.elim F.toCommMonInPROP).map_comp, hperm, finSetPROP_elim_adjMerge]
  rfl

private theorem finSetOpPROP_elim_addCases_id {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (w : ℕ) :
    (FinSetOpPROP.elim F.toCommComonInPROP).map
        (Fin.addCases id id : FinSetOpPROP.Hom w (w + w)) =
      F.thickComul w := by
  let aw : FinSetOpPROP.Hom w (w + w) := adjMerge w
  let p : FinSetOpPROP.Hom (w + w) (w + w) :=
    PermPROP.elimMap FinSetOpPROP (SelfDualPROP.interleavePerm w)
  have hfac : (Fin.addCases id id : FinSetOpPROP.Hom w (w + w)) = FinSetOpPROP.comp aw p := by
    funext x
    change Fin.addCases id id x =
      adjMerge w (PermPROP.elimMap FinSetOpPROP (SelfDualPROP.interleavePerm w) x)
    rw [permPROP_elim_finSetOpPROP_map]
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · apply Fin.ext
      rw [Fin.addCases_left]
      change a.val = (if (Fin.castAdd w a).val < w then 2 * (Fin.castAdd w a).val
        else 2 * ((Fin.castAdd w a).val - w) + 1) / 2
      simp only [Fin.val_castAdd, a.isLt, ↓reduceIte]
      omega
    · apply Fin.ext
      rw [Fin.addCases_right]
      change b.val = (if (Fin.natAdd w b).val < w then 2 * (Fin.natAdd w b).val
        else 2 * ((Fin.natAdd w b).val - w) + 1) / 2
      have hnot : ¬ (w + b.val < w) := by omega
      simp only [Fin.val_natAdd, hnot, ↓reduceIte]
      omega
  have hperm :
      (FinSetOpPROP.elim F.toCommComonInPROP).map p =
        PermPROP.permHom P (SelfDualPROP.interleavePerm w) := by
    have huniq := PermPROP.elim_unique P
      ((PermPROP.elim FinSetOpPROP).comp (FinSetOpPROP.elim F.toCommComonInPROP))
    exact congrArg
      (fun G : PROPFunctor PermPROP P => G.map (SelfDualPROP.interleavePerm w)) huniq
  rw [hfac, (FinSetOpPROP.elim F.toCommComonInPROP).map_comp, hperm, finSetOpPROP_elim_adjMerge]
  rfl

/-- Helper: evaluate a discrete colored open hypergraph on 1 vertex of color `c` as a cospan. -/
private theorem evalColored_ofCospan_single {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (dom cod : List (Fin C)) (c : Fin C)
    (left : Fin dom.length → Fin 1)
    (hl : ∀ i : Fin dom.length, (ColoredFinHypergraph.discrete S [c]).vColor (left i) = dom[i])
    (right : Fin cod.length → Fin 1)
    (hr : ∀ j : Fin cod.length, (ColoredFinHypergraph.discrete S [c]).vColor (right j) = cod[j])
    (f : Fin (sumWidths W dom) → Fin (W c)) (g : Fin (sumWidths W cod) → Fin (W c))
    (hf : ∀ x, (discreteExpandEquiv S W [c]).symm
      (expandPortMap W (G := ColoredFinHypergraph.discrete S [c]) left hl x) = f x)
    (hg : ∀ y, (discreteExpandEquiv S W [c]).symm
      (expandPortMap W (G := ColoredFinHypergraph.discrete S [c]) right hr y) = g y) :
    evalColored F W interp
        { G := ColoredFinHypergraph.discrete S [c]
          left := left, left_color := hl, right := right, right_color := hr } =
      (CospanFinSetPROP.elim F).map (CospanFinSetPROP.ofCospan f g) := by
  have heq :
      RawOpenHypergraph.Equiv (S := S.toMonoSig W)
        (ColoredRawOpenHypergraph.expand W
          { G := ColoredFinHypergraph.discrete S [c]
            left := left, left_color := hl, right := right, right_color := hr })
        (RawOpenHypergraph.ofCospan (S := S.toMonoSig W) f g) :=
    ⟨(discreteExpandIso S W [c]).symm, hf, hg⟩
  unfold evalColored
  rw [OpenHypergraph.sound heq, ← OpenHypergraphPROP.ofCospanFunctor_ofCospan,
    OpenHypergraphPROP.elim_map_ofCospan]

/-- Evaluation of the colored identity open hypergraph on any list `cs`. -/
theorem evalColored_id_list {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (cs : List (Fin C)) :
    evalColored F W interp (ColoredRawOpenHypergraph.id cs) = P.id (sumWidths W cs) := by
  have heq : RawOpenHypergraph.Equiv (S := S.toMonoSig W)
      ((ColoredRawOpenHypergraph.id (S := S) cs).expand W)
      (RawOpenHypergraph.id (S := S.toMonoSig W) (sumWidths W cs)) := by
    refine ⟨(discreteExpandIso S W cs).symm, fun x => ?_, fun y => ?_⟩
    · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W cs).surjective x
      change (discreteExpandEquiv S W cs).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S cs) _root_.id (fun _ => rfl)
          (listSigmaEquiv W cs ⟨i, t⟩)) = _
      rw [expandPortMap_listSigmaEquiv]
      simp [discreteExpandEquiv]
    · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W cs).surjective y
      change (discreteExpandEquiv S W cs).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S cs) _root_.id (fun _ => rfl)
          (listSigmaEquiv W cs ⟨j, t⟩)) = _
      rw [expandPortMap_listSigmaEquiv]
      simp [discreteExpandEquiv]
  unfold evalColored
  rw [OpenHypergraph.sound heq]
  exact (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map_id (sumWidths W cs)

/-- Evaluation of the single-wire colored identity open hypergraph on `[c]`. -/
theorem evalColored_id {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.id [c]) = P.id (W c) :=
  evalColored_id_list F W interp [c]

/-- Evaluation of the colored braiding on two wire lists `cs₁, cs₂`. -/
theorem evalColored_braid_list {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (cs₁ cs₂ : List (Fin C)) :
    evalColored F W interp (ColoredRawOpenHypergraph.braid cs₁ cs₂) =
      homCast (sumWidths_append W cs₁ cs₂).symm (sumWidths_append W cs₂ cs₁).symm
        (P.braid (sumWidths W cs₁) (sumWidths W cs₂)) := by
  let B := RawOpenHypergraph.braid (S := S.toMonoSig W) (sumWidths W cs₁) (sumWidths W cs₂)
  let T : RawOpenHypergraph (S.toMonoSig W)
      (sumWidths W (cs₁ ++ cs₂)) (sumWidths W (cs₂ ++ cs₁)) :=
    { G := B.G
      left := B.left ∘ Fin.cast (sumWidths_append W cs₁ cs₂)
      right := B.right ∘ Fin.cast (sumWidths_append W cs₂ cs₁) }
  have heq : RawOpenHypergraph.Equiv (S := S.toMonoSig W)
      ((ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).expand W) T := by
    refine ⟨(discreteExpandIso S W (cs₁ ++ cs₂)).symm.trans
      { vEquiv := finCongr (sumWidths_append W cs₁ cs₂)
        eEquiv := Equiv.refl _
        lbl_eq := fun e => e.elim0
        src_eq := fun e => e.elim0
        tgt_eq := fun e => e.elim0 }, fun x => ?_, fun y => ?_⟩
    · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W (cs₁ ++ cs₂)).surjective x
      change Fin.cast (sumWidths_append W cs₁ cs₂) ((discreteExpandEquiv S W (cs₁ ++ cs₂)).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S (cs₁ ++ cs₂)) _root_.id
          (fun _ => rfl) (listSigmaEquiv W (cs₁ ++ cs₂) ⟨i, t⟩))) = _
      rw [expandPortMap_listSigmaEquiv]
      simp [discreteExpandEquiv, T, B, RawOpenHypergraph.braid]
    · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W (cs₂ ++ cs₁)).surjective y
      change Fin.cast (sumWidths_append W cs₁ cs₂) ((discreteExpandEquiv S W (cs₁ ++ cs₂)).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S (cs₁ ++ cs₂))
          (ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right
          (ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right_color
          (listSigmaEquiv W (cs₂ ++ cs₁) ⟨j, t⟩))) =
        finEquivBraid (sumWidths W cs₂) (sumWidths W cs₁)
          (Fin.cast (sumWidths_append W cs₂ cs₁) (listSigmaEquiv W (cs₂ ++ cs₁) ⟨j, t⟩))
      rw [expandPortMap_listSigmaEquiv]
      simp only [discreteExpandEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
        Equiv.symm_apply_apply]
      generalize hz : Fin.cast List.length_append j = z
      have hj : j = Fin.cast List.length_append.symm z := by rw [← hz, Fin.cast_cast]; rfl
      subst hj
      revert t
      refine Fin.addCases (fun b => ?_) (fun a => ?_) z
      · intro t
        have hright :
            (ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right
              (Fin.cast List.length_append.symm (Fin.castAdd cs₁.length b)) =
              Fin.cast List.length_append.symm (Fin.natAdd cs₁.length b) := by
          simp [ColoredRawOpenHypergraph.braid, finEquivBraid_apply_castAdd]
        have hget : (cs₂ ++ cs₁)[Fin.cast List.length_append.symm (Fin.castAdd cs₁.length b)] =
            cs₂[b] := by simp
        let t' : Fin (W cs₂[b]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht]
        have hlhs : ∀ t₀, t₀.val = t'.val →
            listSigmaEquiv W (cs₁ ++ cs₂)
                ⟨(ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right
                    (Fin.cast List.length_append.symm (Fin.castAdd cs₁.length b)), t₀⟩ =
              listSigmaEquiv W (cs₁ ++ cs₂)
                ⟨Fin.cast List.length_append.symm (Fin.natAdd cs₁.length b),
                  Fin.cast (by simp) t'⟩ := fun t₀ ht₀ =>
          congrArg (listSigmaEquiv W (cs₁ ++ cs₂))
            (list_sigma_ext W (cs₁ ++ cs₂) hright ht₀)
        rw [hlhs _ rfl, listSigmaEquiv_append_right, listSigmaEquiv_append_left, Fin.cast_cast,
          Fin.cast_cast, Fin.cast_eq_self, Fin.cast_eq_self, finEquivBraid_apply_castAdd]
      · intro t
        have hright :
            (ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right
              (Fin.cast List.length_append.symm (Fin.natAdd cs₂.length a)) =
              Fin.cast List.length_append.symm (Fin.castAdd cs₂.length a) := by
          simp [ColoredRawOpenHypergraph.braid, finEquivBraid_apply_natAdd]
        have hget : (cs₂ ++ cs₁)[Fin.cast List.length_append.symm (Fin.natAdd cs₂.length a)] =
            cs₁[a] := by simp
        let t' : Fin (W cs₁[a]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht]
        have hlhs : ∀ t₀, t₀.val = t'.val →
            listSigmaEquiv W (cs₁ ++ cs₂)
                ⟨(ColoredRawOpenHypergraph.braid (S := S) cs₁ cs₂).right
                    (Fin.cast List.length_append.symm (Fin.natAdd cs₂.length a)), t₀⟩ =
              listSigmaEquiv W (cs₁ ++ cs₂)
                ⟨Fin.cast List.length_append.symm (Fin.castAdd cs₂.length a),
                  Fin.cast (by simp) t'⟩ := fun t₀ ht₀ =>
          congrArg (listSigmaEquiv W (cs₁ ++ cs₂))
            (list_sigma_ext W (cs₁ ++ cs₂) hright ht₀)
        rw [hlhs _ rfl, listSigmaEquiv_append_left, listSigmaEquiv_append_right, Fin.cast_cast,
          Fin.cast_cast, Fin.cast_eq_self, Fin.cast_eq_self, finEquivBraid_apply_natAdd]
  unfold evalColored
  rw [OpenHypergraph.sound heq]
  have hcast : OpenHypergraph.mk T =
      homCast (Hom := (OpenHypergraphPROP (S.toMonoSig W)).Hom)
        (sumWidths_append W cs₁ cs₂).symm (sumWidths_append W cs₂ cs₁).symm
        ((OpenHypergraphPROP (S.toMonoSig W)).braid (sumWidths W cs₁) (sumWidths W cs₂)) :=
    mk_cast_eq_homCast (sumWidths_append W cs₁ cs₂).symm (sumWidths_append W cs₂ cs₁).symm B
  rw [hcast, propFunctor_map_homCast (OpenHypergraphPROP.elim F (toMonoInterp W interp)),
    (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map_braid]

/-- Evaluation of the single-wire colored braiding `[c₁, c₂] ⟶ [c₂, c₁]`. -/
theorem evalColored_braid {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c₁ c₂ : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.braid [c₁] [c₂]) =
      P.braid (W c₁) (W c₂) :=
  evalColored_braid_list F W interp [c₁] [c₂]

/-- Helper for evaluating `expandPortMap` on `[c, c]` mapping both ports to vertex `0 : Fin 1`. -/
private theorem expandPortMap_pair_zero {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) (c : Fin C)
    (hf : ∀ i : Fin ([c, c] : List (Fin C)).length,
      (ColoredFinHypergraph.discrete S [c]).vColor (0 : Fin 1) = ([c, c] : List (Fin C))[i])
    (x : Fin (sumWidths W [c, c])) :
    (discreteExpandEquiv S W [c]).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S [c]) (fun _ => 0) hf x) =
      Fin.addCases id id x := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W [c, c]).surjective x
  rw [expandPortMap_listSigmaEquiv]
  simp only [discreteExpandEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  revert t
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro t
    let a : Fin (W c) := t
    change (listSigmaEquiv W [c] ⟨0, a⟩ : Fin (W c)) =
      Fin.addCases (motive := fun _ => Fin (W c)) id id (listSigmaEquiv W [c, c] ⟨0, a⟩)
    rw [listSigmaEquiv_singleton, listSigmaEquiv_pair_zero, fin_addCases_left_const]
    rfl
  · refine Fin.cases ?_ (fun i'' => i''.elim0) i'
    intro t
    let a : Fin (W c) := t
    change (listSigmaEquiv W [c] ⟨0, a⟩ : Fin (W c)) =
      Fin.addCases (motive := fun _ => Fin (W c)) id id (listSigmaEquiv W [c, c] ⟨1, a⟩)
    rw [listSigmaEquiv_singleton, listSigmaEquiv_pair_one, fin_addCases_right_const]
    rfl

/-- Helper for evaluating `expandPortMap` on `[c]` mapping port `0` to vertex `0 : Fin 1`. -/
private theorem expandPortMap_single_zero {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ) (c : Fin C)
    (hf : ∀ i : Fin ([c] : List (Fin C)).length,
      (ColoredFinHypergraph.discrete S [c]).vColor (0 : Fin 1) = ([c] : List (Fin C))[i])
    (x : Fin (sumWidths W [c])) :
    (discreteExpandEquiv S W [c]).symm
        (expandPortMap W (G := ColoredFinHypergraph.discrete S [c]) (fun _ => 0) hf x) = x := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W [c]).surjective x
  rw [expandPortMap_listSigmaEquiv]
  simp only [discreteExpandEquiv, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]
  fin_cases i
  rfl

/-- Evaluation of thick-wire multiplication `[c, c] ⟶ [c]`. -/
theorem evalColored_thickMul {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.thickMul c) = F.thickMul (W c) := by
  rw [evalColored_ofCospan_single F W interp [c, c] [c] c (fun _ => 0) _ (fun _ => 0) _
    (Fin.addCases id id) id
    (fun x => expandPortMap_pair_zero W c _ x)
    (fun y => expandPortMap_single_zero W c _ y)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map (Fin.addCases id id))
    ((FinSetOpPROP.elim F.toCommComonInPROP).map (FinSetOpPROP.id (W c))) = F.thickMul (W c)
  rw [(FinSetOpPROP.elim F.toCommComonInPROP).map_id, P.comp_id, finSetPROP_elim_addCases_id]

/-- Evaluation of thick-wire unit `[] ⟶ [c]`. -/
theorem evalColored_thickUnit {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.thickUnit c) = F.thickUnit (W c) := by
  rw [evalColored_ofCospan_single F W interp [] [c] c Fin.elim0 _ (fun _ => 0) _
    Fin.elim0 id
    (fun x => x.elim0)
    (fun y => expandPortMap_single_zero W c _ y)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map Fin.elim0)
    ((FinSetOpPROP.elim F.toCommComonInPROP).map (FinSetOpPROP.id (W c))) = F.thickUnit (W c)
  rw [(FinSetOpPROP.elim F.toCommComonInPROP).map_id, P.comp_id, finSetPROP_elim_elim0]

/-- Evaluation of thick-wire comultiplication `[c] ⟶ [c, c]`. -/
theorem evalColored_thickComul {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.thickComul c) = F.thickComul (W c) := by
  rw [evalColored_ofCospan_single F W interp [c] [c, c] c (fun _ => 0) _ (fun _ => 0) _
    id (Fin.addCases id id)
    (fun x => expandPortMap_single_zero W c _ x)
    (fun y => expandPortMap_pair_zero W c _ y)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id (W c)))
    ((FinSetOpPROP.elim F.toCommComonInPROP).map (Fin.addCases id id)) = F.thickComul (W c)
  rw [(FinSetPROP.elim F.toCommMonInPROP).map_id, P.id_comp, finSetOpPROP_elim_addCases_id]

/-- Evaluation of thick-wire counit `[c] ⟶ []`. -/
theorem evalColored_thickCounit {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.thickCounit c) = F.thickCounit (W c) := by
  rw [evalColored_ofCospan_single F W interp [c] [] c (fun _ => 0) _ Fin.elim0 _
    id Fin.elim0
    (fun x => expandPortMap_single_zero W c _ x)
    (fun y => y.elim0)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map (FinSetPROP.id (W c)))
    ((FinSetOpPROP.elim F.toCommComonInPROP).map Fin.elim0) = F.thickCounit (W c)
  rw [(FinSetPROP.elim F.toCommMonInPROP).map_id, P.id_comp, finSetOpPROP_elim_elim0]

/-- Evaluation of the thick-wire cup `[] ⟶ [c, c]` equals `SelfDualPROP.cupN P (W c)`. -/
theorem evalColored_cupN {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.cup c) =
      @SelfDualPROP.cupN P F.toSelfDualPROP (W c) := by
  rw [evalColored_ofCospan_single F W interp [] [c, c] c Fin.elim0 _ (fun _ => 0) _
    Fin.elim0 (Fin.addCases id id)
    (fun x => x.elim0)
    (fun y => expandPortMap_pair_zero W c _ y)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map Fin.elim0)
    ((FinSetOpPROP.elim F.toCommComonInPROP).map (Fin.addCases id id)) = _
  rw [finSetPROP_elim_elim0, finSetOpPROP_elim_addCases_id]
  exact F.thickCup_eq_cupN (W c)

/-- Evaluation of the thick-wire cap `[c, c] ⟶ []` equals `SelfDualPROP.capN P (W c)`. -/
theorem evalColored_capN {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin C) :
    evalColored F W interp (ColoredRawOpenHypergraph.cap c) =
      @SelfDualPROP.capN P F.toSelfDualPROP (W c) := by
  rw [evalColored_ofCospan_single F W interp [c, c] [] c (fun _ => 0) _ Fin.elim0 _
    (Fin.addCases id id) Fin.elim0
    (fun x => expandPortMap_pair_zero W c _ x)
    (fun y => y.elim0)]
  change P.comp
    ((FinSetPROP.elim F.toCommMonInPROP).map (Fin.addCases id id))
    ((FinSetOpPROP.elim F.toCommComonInPROP).map Fin.elim0) = _
  rw [finSetPROP_elim_addCases_id, finSetOpPROP_elim_elim0]
  exact F.thickCap_eq_capN (W c)

/-- Evaluation of a single colored generator `ofGen g` recovers `interp g`. -/
theorem evalColored_gen {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin C)} (g : S.Gen dom cod) :
    evalColored F W interp (ColoredRawOpenHypergraph.ofGen g) = interp g := by
  let A := ColoredRawOpenHypergraph.ofGen g
  have hW : (fun v : Fin (dom.length + cod.length) => W (A.G.vColor v)) =
      fun v => Fin.addCases (fun i : Fin dom.length => W dom[i])
        (fun j : Fin cod.length => W cod[j]) v := by
    funext v
    refine Fin.addCases (fun i => ?_) (fun j => ?_) v
    · simp [A]
    · simp [A]
  let eCast : (Σ v : Fin A.G.V, Fin (W (A.G.vColor v))) ≃
      (Σ v : Fin (dom.length + cod.length),
        Fin (Fin.addCases (fun i : Fin dom.length => W dom[i])
          (fun j : Fin cod.length => W cod[j]) v)) :=
    Equiv.sigmaCongrRight (fun v => finCongr (congrFun hW v))
  let eVert : Fin (A.G.expand W).V ≃ Fin (sumWidths W dom + sumWidths W cod) :=
    ((expandVertEquiv W A.G).symm.trans (eCast.trans
      (sigmaAddCasesEquiv (fun i : Fin dom.length => W dom[i])
        (fun j : Fin cod.length => W cod[j])))).trans
      ((Equiv.sumCongr (listSigmaEquiv W dom) (listSigmaEquiv W cod)).trans finSumFinEquiv)
  have hleft : ∀ x : Fin (sumWidths W dom),
      eVert ((A.expand W).left x) = Fin.castAdd (sumWidths W cod) x := by
    intro x
    obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W dom).surjective x
    change eVert (expandPortMap W A.left A.left_color (listSigmaEquiv W dom ⟨i, t⟩)) = _
    rw [expandPortMap_listSigmaEquiv]
    dsimp only [eVert, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSumFinEquiv (Sum.map (listSigmaEquiv W dom) (listSigmaEquiv W cod)
      (sigmaAddCasesEquiv (fun i => W dom[i]) (fun j => W cod[j]) ⟨Fin.castAdd cod.length i, _⟩)) =
      _
    rw [sigmaAddCasesEquiv_inl]
    simp
  have hright : ∀ y : Fin (sumWidths W cod),
      eVert ((A.expand W).right y) = Fin.natAdd (sumWidths W dom) y := by
    intro y
    obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W cod).surjective y
    change eVert (expandPortMap W A.right A.right_color (listSigmaEquiv W cod ⟨j, t⟩)) = _
    rw [expandPortMap_listSigmaEquiv]
    dsimp only [eVert, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSumFinEquiv (Sum.map (listSigmaEquiv W dom) (listSigmaEquiv W cod)
      (sigmaAddCasesEquiv (fun i => W dom[i]) (fun j => W cod[j]) ⟨Fin.natAdd dom.length j, _⟩)) =
      _
    rw [sigmaAddCasesEquiv_inr]
    simp
  have heq :
      RawOpenHypergraph.Equiv (S := S.toMonoSig W) (A.expand W)
        (RawOpenHypergraph.ofGen (S := S.toMonoSig W) ⟨dom, cod, rfl, rfl, g⟩) := by
    refine ⟨{
      vEquiv := eVert
      eEquiv := Equiv.refl _
      lbl_eq := fun _ => rfl
      src_eq := fun _ x => (hleft x).symm
      tgt_eq := fun _ y => (hright y).symm }, hleft, hright⟩
  unfold evalColored
  rw [OpenHypergraph.sound heq]
  exact OpenHypergraphPROP.elim_map_ofGen F (toMonoInterp W interp) ⟨dom, cod, rfl, rfl, g⟩

/-- Evaluation of the tensor product `A.tensor B` of two colored open hypergraphs. -/
theorem evalColored_tensor {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom₁ cod₁ dom₂ cod₂ : List (Fin C)}
    (A : ColoredRawOpenHypergraph S dom₁ cod₁) (B : ColoredRawOpenHypergraph S dom₂ cod₂) :
    evalColored F W interp (A.tensor B) =
      homCast (sumWidths_append W dom₁ dom₂).symm (sumWidths_append W cod₁ cod₂).symm
        (P.tensor (evalColored F W interp A) (evalColored F W interp B)) := by
  let G_ab := A.G.disjUnion B.G
  have hW : (fun v : Fin (A.G.V + B.G.V) => W (G_ab.vColor v)) =
      fun v => Fin.addCases (fun v₁ : Fin A.G.V => W (A.G.vColor v₁))
        (fun v₂ : Fin B.G.V => W (B.G.vColor v₂)) v := by
    funext v
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) v
    · simp [G_ab]
    · simp [G_ab]
  let eCast : (Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) ≃
      (Σ v : Fin (A.G.V + B.G.V),
        Fin (Fin.addCases (fun v₁ => W (A.G.vColor v₁))
          (fun v₂ => W (B.G.vColor v₂)) v)) :=
    Equiv.sigmaCongrRight (fun v => finCongr (congrFun hW v))
  let eVert : Fin (G_ab.expand W).V ≃ Fin ((A.expand W).G.V + (B.expand W).G.V) :=
    ((expandVertEquiv W G_ab).symm.trans (eCast.trans
      (sigmaAddCasesEquiv (fun v₁ => W (A.G.vColor v₁)) (fun v₂ => W (B.G.vColor v₂))))).trans
      ((Equiv.sumCongr (expandVertEquiv W A.G) (expandVertEquiv W B.G)).trans finSumFinEquiv)
  have heVert_inl : ∀ (v₁ : Fin A.G.V) (t : Fin (W (A.G.vColor v₁)))
      (t' : Fin (W (G_ab.vColor (Fin.castAdd B.G.V v₁)))),
      t'.val = t.val →
      eVert (expandVertEquiv W G_ab ⟨Fin.castAdd B.G.V v₁, t'⟩) =
        Fin.castAdd (B.expand W).G.V (expandVertEquiv W A.G ⟨v₁, t⟩) := by
    intro v₁ t t' ht
    dsimp only [eVert, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSumFinEquiv (Sum.map (expandVertEquiv W A.G) (expandVertEquiv W B.G)
      (sigmaAddCasesEquiv (fun v₁ => W (A.G.vColor v₁)) (fun v₂ => W (B.G.vColor v₂))
        ⟨Fin.castAdd B.G.V v₁, _⟩)) = _
    rw [sigmaAddCasesEquiv_inl]
    dsimp only [Sum.map_inl, finSumFinEquiv_apply_left]
    congr 2
    exact vert_sigma_ext W A.G rfl ht
  have heVert_inr : ∀ (v₂ : Fin B.G.V) (t : Fin (W (B.G.vColor v₂)))
      (t' : Fin (W (G_ab.vColor (Fin.natAdd A.G.V v₂)))),
      t'.val = t.val →
      eVert (expandVertEquiv W G_ab ⟨Fin.natAdd A.G.V v₂, t'⟩) =
        Fin.natAdd (A.expand W).G.V (expandVertEquiv W B.G ⟨v₂, t⟩) := by
    intro v₂ t t' ht
    dsimp only [eVert, Equiv.trans_apply]
    rw [Equiv.symm_apply_apply]
    change finSumFinEquiv (Sum.map (expandVertEquiv W A.G) (expandVertEquiv W B.G)
      (sigmaAddCasesEquiv (fun v₁ => W (A.G.vColor v₁)) (fun v₂ => W (B.G.vColor v₂))
        ⟨Fin.natAdd A.G.V v₂, _⟩)) = _
    rw [sigmaAddCasesEquiv_inr]
    dsimp only [Sum.map_inr, finSumFinEquiv_apply_right]
    congr 2
    exact vert_sigma_ext W B.G rfl ht
  let gIso : HypergraphIso (G_ab.expand W) ((A.expand W).tensor (B.expand W)).G :=
    { vEquiv := eVert
      eEquiv := Equiv.refl _
      lbl_eq := fun e => by
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · change FinHypergraph.disjUnionLbl (A.expand W).G (B.expand W).G (Fin.castAdd B.G.E e₁) =
            expandLabel W (ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.castAdd B.G.E e₁))
          rw [FinHypergraph.disjUnion_lbl_castAdd, ColoredFinHypergraph.disjUnion_lbl_castAdd]
        · change FinHypergraph.disjUnionLbl (A.expand W).G (B.expand W).G (Fin.natAdd A.G.E e₂) =
            expandLabel W (ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.natAdd A.G.E e₂))
          rw [FinHypergraph.disjUnion_lbl_natAdd, ColoredFinHypergraph.disjUnion_lbl_natAdd]
      src_eq := fun e x => by
        revert x
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro x
          refine (FinHypergraph.disjUnionSrc_castAdd (A.expand W).G (B.expand W).G e₁ _).trans ?_
          have hl : ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.castAdd B.G.E e₁) = A.G.lbl e₁ :=
            ColoredFinHypergraph.disjUnion_lbl_castAdd A.G B.G e₁
          obtain ⟨⟨i, t⟩, hx⟩ := (listSigmaEquiv W (A.G.lbl e₁).dom).surjective
            (Fin.cast (congrArg (fun l => sumWidths W l.dom) hl) x)
          have hx' : x = Fin.cast (congrArg (fun l => sumWidths W l.dom) hl).symm
              (listSigmaEquiv W (A.G.lbl e₁).dom ⟨i, t⟩) := by
            rw [hx, Fin.cast_cast, Fin.cast_eq_self]
          subst hx'
          change Fin.castAdd (B.expand W).G.V
              (expandPortMap W (A.G.src e₁) (A.G.src_color e₁)
                (listSigmaEquiv W (A.G.lbl e₁).dom ⟨i, t⟩)) =
            eVert (expandPortMap W (G := G_ab) (G_ab.src (Fin.castAdd B.G.E e₁))
              (G_ab.src_color (Fin.castAdd B.G.E e₁))
              (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.dom hl).symm)
                (listSigmaEquiv W (A.G.lbl e₁).dom ⟨i, t⟩)))
          rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.dom hl).symm,
            expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv]
          have hsrc : G_ab.src (Fin.castAdd B.G.E e₁)
              (Fin.cast (congrArg (fun l => l.dom.length) hl).symm i) =
              Fin.castAdd B.G.V (A.G.src e₁ i) := by
            change ColoredFinHypergraph.disjUnionSrc A.G B.G (Fin.castAdd B.G.E e₁) _ = _
            rw [ColoredFinHypergraph.disjUnionSrc_castAdd, Fin.cast_cast, Fin.cast_eq_self]
          have hsig : ∀ t₀, t₀.val = t.val →
              (⟨G_ab.src (Fin.castAdd B.G.E e₁)
                (Fin.cast (congrArg (fun l => l.dom.length) hl).symm i), t₀⟩ :
                Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
              ⟨Fin.castAdd B.G.V (A.G.src e₁ i), Fin.cast (by simp [G_ab, A.G.src_color]) t⟩ :=
            fun t₀ ht₀ => vert_sigma_ext W G_ab hsrc ht₀
          rw [hsig _ rfl]
          exact (heVert_inl (A.G.src e₁ i) (Fin.cast (congrArg W (A.G.src_color e₁ i).symm) t)
            _ rfl).symm
        · intro x
          refine (FinHypergraph.disjUnionSrc_natAdd (A.expand W).G (B.expand W).G e₂ _).trans ?_
          have hl : ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.natAdd A.G.E e₂) = B.G.lbl e₂ :=
            ColoredFinHypergraph.disjUnion_lbl_natAdd A.G B.G e₂
          obtain ⟨⟨i, t⟩, hx⟩ := (listSigmaEquiv W (B.G.lbl e₂).dom).surjective
            (Fin.cast (congrArg (fun l => sumWidths W l.dom) hl) x)
          have hx' : x = Fin.cast (congrArg (fun l => sumWidths W l.dom) hl).symm
              (listSigmaEquiv W (B.G.lbl e₂).dom ⟨i, t⟩) := by
            rw [hx, Fin.cast_cast, Fin.cast_eq_self]
          subst hx'
          change Fin.natAdd (A.expand W).G.V
              (expandPortMap W (B.G.src e₂) (B.G.src_color e₂)
                (listSigmaEquiv W (B.G.lbl e₂).dom ⟨i, t⟩)) =
            eVert (expandPortMap W (G := G_ab) (G_ab.src (Fin.natAdd A.G.E e₂))
              (G_ab.src_color (Fin.natAdd A.G.E e₂))
              (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.dom hl).symm)
                (listSigmaEquiv W (B.G.lbl e₂).dom ⟨i, t⟩)))
          rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.dom hl).symm,
            expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv]
          have hsrc : G_ab.src (Fin.natAdd A.G.E e₂)
              (Fin.cast (congrArg (fun l => l.dom.length) hl).symm i) =
              Fin.natAdd A.G.V (B.G.src e₂ i) := by
            change ColoredFinHypergraph.disjUnionSrc A.G B.G (Fin.natAdd A.G.E e₂) _ = _
            rw [ColoredFinHypergraph.disjUnionSrc_natAdd, Fin.cast_cast, Fin.cast_eq_self]
          have hsig : ∀ t₀, t₀.val = t.val →
              (⟨G_ab.src (Fin.natAdd A.G.E e₂)
                (Fin.cast (congrArg (fun l => l.dom.length) hl).symm i), t₀⟩ :
                Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
              ⟨Fin.natAdd A.G.V (B.G.src e₂ i), Fin.cast (by simp [G_ab, B.G.src_color]) t⟩ :=
            fun t₀ ht₀ => vert_sigma_ext W G_ab hsrc ht₀
          rw [hsig _ rfl]
          exact (heVert_inr (B.G.src e₂ i) (Fin.cast (congrArg W (B.G.src_color e₂ i).symm) t)
            _ rfl).symm
      tgt_eq := fun e y => by
        revert y
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro y
          refine (FinHypergraph.disjUnionTgt_castAdd (A.expand W).G (B.expand W).G e₁ _).trans ?_
          have hl : ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.castAdd B.G.E e₁) = A.G.lbl e₁ :=
            ColoredFinHypergraph.disjUnion_lbl_castAdd A.G B.G e₁
          obtain ⟨⟨j, t⟩, hy⟩ := (listSigmaEquiv W (A.G.lbl e₁).cod).surjective
            (Fin.cast (congrArg (fun l => sumWidths W l.cod) hl) y)
          have hy' : y = Fin.cast (congrArg (fun l => sumWidths W l.cod) hl).symm
              (listSigmaEquiv W (A.G.lbl e₁).cod ⟨j, t⟩) := by
            rw [hy, Fin.cast_cast, Fin.cast_eq_self]
          subst hy'
          change Fin.castAdd (B.expand W).G.V
              (expandPortMap W (A.G.tgt e₁) (A.G.tgt_color e₁)
                (listSigmaEquiv W (A.G.lbl e₁).cod ⟨j, t⟩)) =
            eVert (expandPortMap W (G := G_ab) (G_ab.tgt (Fin.castAdd B.G.E e₁))
              (G_ab.tgt_color (Fin.castAdd B.G.E e₁))
              (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.cod hl).symm)
                (listSigmaEquiv W (A.G.lbl e₁).cod ⟨j, t⟩)))
          rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.cod hl).symm,
            expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv]
          have htgt : G_ab.tgt (Fin.castAdd B.G.E e₁)
              (Fin.cast (congrArg (fun l => l.cod.length) hl).symm j) =
              Fin.castAdd B.G.V (A.G.tgt e₁ j) := by
            change ColoredFinHypergraph.disjUnionTgt A.G B.G (Fin.castAdd B.G.E e₁) _ = _
            rw [ColoredFinHypergraph.disjUnionTgt_castAdd, Fin.cast_cast, Fin.cast_eq_self]
          have hsig : ∀ t₀, t₀.val = t.val →
              (⟨G_ab.tgt (Fin.castAdd B.G.E e₁)
                (Fin.cast (congrArg (fun l => l.cod.length) hl).symm j), t₀⟩ :
                Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
              ⟨Fin.castAdd B.G.V (A.G.tgt e₁ j), Fin.cast (by simp [G_ab, A.G.tgt_color]) t⟩ :=
            fun t₀ ht₀ => vert_sigma_ext W G_ab htgt ht₀
          rw [hsig _ rfl]
          exact (heVert_inl (A.G.tgt e₁ j) (Fin.cast (congrArg W (A.G.tgt_color e₁ j).symm) t)
            _ rfl).symm
        · intro y
          refine (FinHypergraph.disjUnionTgt_natAdd (A.expand W).G (B.expand W).G e₂ _).trans ?_
          have hl : ColoredFinHypergraph.disjUnionLbl A.G B.G (Fin.natAdd A.G.E e₂) = B.G.lbl e₂ :=
            ColoredFinHypergraph.disjUnion_lbl_natAdd A.G B.G e₂
          obtain ⟨⟨j, t⟩, hy⟩ := (listSigmaEquiv W (B.G.lbl e₂).cod).surjective
            (Fin.cast (congrArg (fun l => sumWidths W l.cod) hl) y)
          have hy' : y = Fin.cast (congrArg (fun l => sumWidths W l.cod) hl).symm
              (listSigmaEquiv W (B.G.lbl e₂).cod ⟨j, t⟩) := by
            rw [hy, Fin.cast_cast, Fin.cast_eq_self]
          subst hy'
          change Fin.natAdd (A.expand W).G.V
              (expandPortMap W (B.G.tgt e₂) (B.G.tgt_color e₂)
                (listSigmaEquiv W (B.G.lbl e₂).cod ⟨j, t⟩)) =
            eVert (expandPortMap W (G := G_ab) (G_ab.tgt (Fin.natAdd A.G.E e₂))
              (G_ab.tgt_color (Fin.natAdd A.G.E e₂))
              (Fin.cast (congrArg (sumWidths W) (congrArg ColoredSigLabel.cod hl).symm)
                (listSigmaEquiv W (B.G.lbl e₂).cod ⟨j, t⟩)))
          rw [listSigmaEquiv_cast W (congrArg ColoredSigLabel.cod hl).symm,
            expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv]
          have htgt : G_ab.tgt (Fin.natAdd A.G.E e₂)
              (Fin.cast (congrArg (fun l => l.cod.length) hl).symm j) =
              Fin.natAdd A.G.V (B.G.tgt e₂ j) := by
            change ColoredFinHypergraph.disjUnionTgt A.G B.G (Fin.natAdd A.G.E e₂) _ = _
            rw [ColoredFinHypergraph.disjUnionTgt_natAdd, Fin.cast_cast, Fin.cast_eq_self]
          have hsig : ∀ t₀, t₀.val = t.val →
              (⟨G_ab.tgt (Fin.natAdd A.G.E e₂)
                (Fin.cast (congrArg (fun l => l.cod.length) hl).symm j), t₀⟩ :
                Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
              ⟨Fin.natAdd A.G.V (B.G.tgt e₂ j), Fin.cast (by simp [G_ab, B.G.tgt_color]) t⟩ :=
            fun t₀ ht₀ => vert_sigma_ext W G_ab htgt ht₀
          rw [hsig _ rfl]
          exact (heVert_inr (B.G.tgt e₂ j) (Fin.cast (congrArg W (B.G.tgt_color e₂ j).symm) t)
            _ rfl).symm }
  let T : RawOpenHypergraph (S.toMonoSig W) (sumWidths W (dom₁ ++ dom₂))
      (sumWidths W (cod₁ ++ cod₂)) :=
    { G := ((A.expand W).tensor (B.expand W)).G
      left := ((A.expand W).tensor (B.expand W)).left ∘ Fin.cast (sumWidths_append W dom₁ dom₂)
      right := ((A.expand W).tensor (B.expand W)).right ∘ Fin.cast (sumWidths_append W cod₁ cod₂) }
  have heq : RawOpenHypergraph.Equiv (S := S.toMonoSig W) ((A.tensor B).expand W) T := by
    let lMap : Fin (dom₁ ++ dom₂).length → Fin G_ab.V := (A.tensor B).left
    have hlMap : ∀ i, G_ab.vColor (lMap i) = (dom₁ ++ dom₂)[i] := (A.tensor B).left_color
    let rMap : Fin (cod₁ ++ cod₂).length → Fin G_ab.V := (A.tensor B).right
    have hrMap : ∀ j, G_ab.vColor (rMap j) = (cod₁ ++ cod₂)[j] := (A.tensor B).right_color
    refine ⟨gIso, fun x => ?_, fun y => ?_⟩
    · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W (dom₁ ++ dom₂)).surjective x
      change eVert (expandPortMap W (G := G_ab) lMap hlMap
          (listSigmaEquiv W (dom₁ ++ dom₂) ⟨i, t⟩)) = _
      rw [expandPortMap_listSigmaEquiv]
      generalize hz : Fin.cast List.length_append i = z
      have hi : i = Fin.cast List.length_append.symm z := by rw [← hz, Fin.cast_cast]; rfl
      subst hi
      revert t
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z
      · intro t
        have hget : (dom₁ ++ dom₂)[Fin.cast List.length_append.symm (Fin.castAdd dom₂.length a)] =
            dom₁[a] := by simp
        let t' : Fin (W dom₁[a]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht, listSigmaEquiv_append_left]
        dsimp only [T, RawOpenHypergraph.tensor, Function.comp_apply]
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        rw [finFunTensor_apply_castAdd, expandPortMap_listSigmaEquiv]
        have hlv : lMap (Fin.cast List.length_append.symm (Fin.castAdd dom₂.length a)) =
            Fin.castAdd B.G.V (A.left a) := by
          simp [lMap, ColoredRawOpenHypergraph.tensor, finFunTensor_apply_castAdd]
        have hsig : ∀ t₀, t₀.val = t'.val →
            (⟨lMap (Fin.cast List.length_append.symm (Fin.castAdd dom₂.length a)), t₀⟩ :
              Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
            ⟨Fin.castAdd B.G.V (A.left a), Fin.cast (by simp [G_ab, A.left_color]) t'⟩ :=
          fun t₀ ht₀ => vert_sigma_ext W G_ab hlv ht₀
        rw [hsig _ rfl]
        exact heVert_inl (A.left a) (Fin.cast (congrArg W (A.left_color a).symm) t') _ rfl
      · intro t
        have hget : (dom₁ ++ dom₂)[Fin.cast List.length_append.symm (Fin.natAdd dom₁.length b)] =
            dom₂[b] := by simp
        let t' : Fin (W dom₂[b]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht, listSigmaEquiv_append_right]
        dsimp only [T, RawOpenHypergraph.tensor, Function.comp_apply]
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        rw [finFunTensor_apply_natAdd, expandPortMap_listSigmaEquiv]
        have hlv : lMap (Fin.cast List.length_append.symm (Fin.natAdd dom₁.length b)) =
            Fin.natAdd A.G.V (B.left b) := by
          simp [lMap, ColoredRawOpenHypergraph.tensor, finFunTensor_apply_natAdd]
        have hsig : ∀ t₀, t₀.val = t'.val →
            (⟨lMap (Fin.cast List.length_append.symm (Fin.natAdd dom₁.length b)), t₀⟩ :
              Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
            ⟨Fin.natAdd A.G.V (B.left b), Fin.cast (by simp [G_ab, B.left_color]) t'⟩ :=
          fun t₀ ht₀ => vert_sigma_ext W G_ab hlv ht₀
        rw [hsig _ rfl]
        exact heVert_inr (B.left b) (Fin.cast (congrArg W (B.left_color b).symm) t') _ rfl
    · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W (cod₁ ++ cod₂)).surjective y
      change eVert (expandPortMap W (G := G_ab) rMap hrMap
          (listSigmaEquiv W (cod₁ ++ cod₂) ⟨j, t⟩)) = _
      rw [expandPortMap_listSigmaEquiv]
      generalize hz : Fin.cast List.length_append j = z
      have hj : j = Fin.cast List.length_append.symm z := by rw [← hz, Fin.cast_cast]; rfl
      subst hj
      revert t
      refine Fin.addCases (fun a => ?_) (fun b => ?_) z
      · intro t
        have hget : (cod₁ ++ cod₂)[Fin.cast List.length_append.symm (Fin.castAdd cod₂.length a)] =
            cod₁[a] := by simp
        let t' : Fin (W cod₁[a]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht, listSigmaEquiv_append_left]
        dsimp only [T, RawOpenHypergraph.tensor, Function.comp_apply]
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        rw [finFunTensor_apply_castAdd, expandPortMap_listSigmaEquiv]
        have hrv : rMap (Fin.cast List.length_append.symm (Fin.castAdd cod₂.length a)) =
            Fin.castAdd B.G.V (A.right a) := by
          simp [rMap, ColoredRawOpenHypergraph.tensor, finFunTensor_apply_castAdd]
        have hsig : ∀ t₀, t₀.val = t'.val →
            (⟨rMap (Fin.cast List.length_append.symm (Fin.castAdd cod₂.length a)), t₀⟩ :
              Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
            ⟨Fin.castAdd B.G.V (A.right a), Fin.cast (by simp [G_ab, A.right_color]) t'⟩ :=
          fun t₀ ht₀ => vert_sigma_ext W G_ab hrv ht₀
        rw [hsig _ rfl]
        exact heVert_inl (A.right a) (Fin.cast (congrArg W (A.right_color a).symm) t') _ rfl
      · intro t
        have hget : (cod₁ ++ cod₂)[Fin.cast List.length_append.symm (Fin.natAdd cod₁.length b)] =
            cod₂[b] := by simp
        let t' : Fin (W cod₂[b]) := Fin.cast (congrArg W hget) t
        have ht : t = Fin.cast (by simp) t' := by simp [t']
        rw [ht, listSigmaEquiv_append_right]
        dsimp only [T, RawOpenHypergraph.tensor, Function.comp_apply]
        simp only [Fin.cast_cast, Fin.cast_eq_self]
        rw [finFunTensor_apply_natAdd, expandPortMap_listSigmaEquiv]
        have hrv : rMap (Fin.cast List.length_append.symm (Fin.natAdd cod₁.length b)) =
            Fin.natAdd A.G.V (B.right b) := by
          simp [rMap, ColoredRawOpenHypergraph.tensor, finFunTensor_apply_natAdd]
        have hsig : ∀ t₀, t₀.val = t'.val →
            (⟨rMap (Fin.cast List.length_append.symm (Fin.natAdd cod₁.length b)), t₀⟩ :
              Σ v : Fin G_ab.V, Fin (W (G_ab.vColor v))) =
            ⟨Fin.natAdd A.G.V (B.right b), Fin.cast (by simp [G_ab, B.right_color]) t'⟩ :=
          fun t₀ ht₀ => vert_sigma_ext W G_ab hrv ht₀
        rw [hsig _ rfl]
        exact heVert_inr (B.right b) (Fin.cast (congrArg W (B.right_color b).symm) t') _ rfl
  unfold evalColored
  rw [OpenHypergraph.sound heq]
  let aM : (OpenHypergraphPROP (S.toMonoSig W)).Hom (sumWidths W dom₁) (sumWidths W cod₁) :=
    OpenHypergraph.mk (A.expand W)
  let bM : (OpenHypergraphPROP (S.toMonoSig W)).Hom (sumWidths W dom₂) (sumWidths W cod₂) :=
    OpenHypergraph.mk (B.expand W)
  have hcast : OpenHypergraph.mk T =
      homCast (Hom := (OpenHypergraphPROP (S.toMonoSig W)).Hom)
        (sumWidths_append W dom₁ dom₂).symm (sumWidths_append W cod₁ cod₂).symm
        ((OpenHypergraphPROP (S.toMonoSig W)).tensor aM bM) :=
    mk_cast_eq_homCast (sumWidths_append W dom₁ dom₂).symm (sumWidths_append W cod₁ cod₂).symm
      ((A.expand W).tensor (B.expand W))
  rw [hcast, propFunctor_map_homCast (OpenHypergraphPROP.elim F (toMonoInterp W interp)),
    (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map_tensor]

/-- Evaluation of sequential composition `A.comp B` of two colored open hypergraphs. -/
theorem evalColored_comp {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom mid cod : List (Fin C)}
    (A : ColoredRawOpenHypergraph S dom mid) (B : ColoredRawOpenHypergraph S mid cod) :
    evalColored F W interp (A.comp B) =
      P.comp (evalColored F W interp A) (evalColored F W interp B) := by
  let p₁ := ColoredFinHypergraph.pushoutInlHom A.G B.G A.right B.left A.right_color B.left_color
  let p₂ := ColoredFinHypergraph.pushoutInrHom A.G B.G A.right B.left A.right_color B.left_color
  have hpo := expand_isPushoutSquare_discreteHom W
    (ColoredFinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
      A.right_color B.left_color)
  have heq := RawOpenHypergraph.equiv_comp_of_isPushoutSquare
    (A.expand W) (B.expand W) ((A.comp B).G.expand W) (p₁.expand W) (p₂.expand W) hpo
  have heq' : RawOpenHypergraph.Equiv ((A.comp B).expand W) ((A.expand W).comp (B.expand W)) := by
    refine RawOpenHypergraph.Equiv.trans ?_ heq
    refine ⟨HypergraphIso.refl _, fun x => ?_, fun y => ?_⟩
    · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W dom).surjective x
      change expandPortMap W (A.comp B).left (A.comp B).left_color
          (listSigmaEquiv W dom ⟨i, t⟩) =
        expandVertMap W p₁.vMap p₁.vColor_eq
          (expandPortMap W A.left A.left_color (listSigmaEquiv W dom ⟨i, t⟩))
      rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
      congr 1
    · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W cod).surjective y
      change expandPortMap W (A.comp B).right (A.comp B).right_color
          (listSigmaEquiv W cod ⟨j, t⟩) =
        expandVertMap W p₂.vMap p₂.vColor_eq
          (expandPortMap W B.right B.right_color (listSigmaEquiv W cod ⟨j, t⟩))
      rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
      congr 1
  unfold evalColored
  rw [OpenHypergraph.sound heq']
  exact (OpenHypergraphPROP.elim F (toMonoInterp W interp)).map_comp
    (OpenHypergraph.mk (A.expand W)) (OpenHypergraph.mk (B.expand W))

end CoherenceTheorems
