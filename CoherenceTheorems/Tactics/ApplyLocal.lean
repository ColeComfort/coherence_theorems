/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Tactics.SmcWire
public import Mathlib.Data.Finset.Sort

/-!
# Local Wire-Focusing (`onWires`) and Diagrammatic Rewriting in PROPs

Provides the wire-focusing combinator `onWires P ι f` for applying a local `k`-wire morphism
`f : P.Hom k k` on an arbitrary ordered tuple of `k` distinct wires `ι : Fin k ↪ Fin n` inside
an `n`-wire diagram in any PROP `P`, together with its complete algebraic calculus derived
purely from the initiality of `PermPROP` (`PermPROP.elim` and `PermPROP.elim_unique`).

## Main Definitions
* `focusPerm ι : Equiv.Perm (Fin n)`: canonical permutation moving wire `ι j` to position `j`
  (`0 ≤ j < k`) and packing the remaining `n - k` wires in order into `[k, ..., n - 1]`.
* `onWires P ι f : P.Hom n n`: applies `f : P.Hom k k` on the wires selected by `ι`.
* `wireEmb1`, `wireEmb2`, `wireEmb3`, `wireEmbConcat`: convenient concrete wire embeddings.

## Main Theorems
* `onWires_eq_of_perm`: `onWires P ι f` is independent of the choice of focusing permutation `π`
  satisfying `∀ j, π (ι j) = ⟨j, _⟩`.
* `onWires_id`, `onWires_comp`: functoriality on fixed wires `ι`.
* `onWires_perm_conj` & `onWires_comp_perm`: conjugating / sliding any wire permutation `σ` past
  `onWires P ι f` reindexes `ι` to `ι.trans σ.toEmbedding`.
* `onWires_tensor`: on disjoint embeddings `ι₁, ι₂`, `onWires P (wireEmbConcat ι₁ ι₂ h) (f ⊗ g)`
  equals `P.comp (onWires P ι₁ f) (onWires P ι₂ g)`.
* `onWires_disjoint_comm`: any two morphisms on disjoint wire embeddings commute!
* `onWires_relabel`: permuting the local wire order of `ι` by `ρ : Equiv.Perm (Fin k)` conjugates
  `f` by `PermPROP.permHom P ρ`.
* `onWires_perm`: `onWires` of a pure permutation is a pure permutation (`embedPerm ι ρ`).
* `onWires_dagger`: `†` commutes with `onWires` in any `DaggerPROP`.
* `onWires_map`: every `PROPFunctor` commutes with `onWires`.
-/

@[expose] public section

namespace CoherenceTheorems

universe u v

/-! ### Wire Embeddings and Canonical Focusing Permutations -/

/-- Any embedding `Fin k ↪ Fin n` implies `k ≤ n`. -/
theorem card_le_of_emb {k n : ℕ} (ι : Fin k ↪ Fin n) : k ≤ n := by
  simpa using Fintype.card_le_of_injective ι ι.injective

/-- Embed a single wire `a : Fin n`. -/
def wireEmb1 {n : ℕ} (a : Fin n) : Fin 1 ↪ Fin n where
  toFun _ := a
  inj' i j _ := Subsingleton.elim i j

/-- Embed an ordered pair of distinct wires `(a, b)` in `Fin n`. -/
def wireEmb2 {n : ℕ} (a b : Fin n) (hab : a ≠ b) : Fin 2 ↪ Fin n where
  toFun i := if i.val = 0 then a else b
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Embed an ordered triple of pairwise distinct wires `(a, b, c)` in `Fin n`. -/
def wireEmb3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Fin 3 ↪ Fin n where
  toFun i := if i.val = 0 then a else if i.val = 1 then b else c
  inj' i j h := by
    fin_cases i <;> fin_cases j <;> simp_all

/-- Concatenate two disjoint wire embeddings `ι₁ : Fin k₁ ↪ Fin n` and `ι₂ : Fin k₂ ↪ Fin n`. -/
def wireEmbConcat {k₁ k₂ n : ℕ} (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n)
    (hdisj : ∀ i j, ι₁ i ≠ ι₂ j) : Fin (k₁ + k₂) ↪ Fin n where
  toFun x := Fin.addCases ι₁ ι₂ x
  inj' x y := by
    refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) x
    · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y
      · intro h
        simp only [Fin.addCases_left] at h
        exact congrArg (Fin.castAdd k₂) (ι₁.injective h)
      · intro h
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact (hdisj i₁ j₂ h).elim
    · refine Fin.addCases (fun i₂ => ?_) (fun j₂ => ?_) y
      · intro h
        simp only [Fin.addCases_left, Fin.addCases_right] at h
        exact (hdisj i₂ j₁ h.symm).elim
      · intro h
        simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd k₁) (ι₂.injective h)

@[simp]
theorem wireEmbConcat_castAdd {k₁ k₂ n : ℕ} (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n)
    (hdisj : ∀ i j, ι₁ i ≠ ι₂ j) (i : Fin k₁) :
    wireEmbConcat ι₁ ι₂ hdisj (Fin.castAdd k₂ i) = ι₁ i := by
  change Fin.addCases ι₁ ι₂ (Fin.castAdd k₂ i) = ι₁ i
  exact Fin.addCases_left i

@[simp]
theorem wireEmbConcat_natAdd {k₁ k₂ n : ℕ} (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n)
    (hdisj : ∀ i j, ι₁ i ≠ ι₂ j) (j : Fin k₂) :
    wireEmbConcat ι₁ ι₂ hdisj (Fin.natAdd k₁ j) = ι₂ j := by
  change Fin.addCases ι₁ ι₂ (Fin.natAdd k₁ j) = ι₂ j
  exact Fin.addCases_right j

/-- The set of wires in `Fin n` not selected by `ι : Fin k ↪ Fin n`. -/
def restFinset {k n : ℕ} (ι : Fin k ↪ Fin n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.map ι

theorem card_restFinset {k n : ℕ} (ι : Fin k ↪ Fin n) :
    (restFinset ι).card = n - k := by
  simp [restFinset, Finset.card_sdiff]

/-- Strictly increasing enumeration of the `n - k` wires not selected by `ι`. -/
def restEmb {k n : ℕ} (ι : Fin k ↪ Fin n) : Fin (n - k) ↪ Fin n :=
  ((restFinset ι).orderEmbOfFin (card_restFinset ι)).toEmbedding

theorem restEmb_ne {k n : ℕ} (ι : Fin k ↪ Fin n) (j : Fin k) (r : Fin (n - k)) :
    ι j ≠ restEmb ι r := by
  intro h
  have hmem : restEmb ι r ∈ restFinset ι := Finset.orderEmbOfFin_mem _ (card_restFinset ι) r
  rw [restFinset, Finset.mem_sdiff] at hmem
  apply hmem.2
  rw [← h]
  exact Finset.mem_map_of_mem ι (Finset.mem_univ j)

/-- Unpacking permutation sending `0, ..., k - 1` to `ι 0, ..., ι (k - 1)` and `k, ..., n - 1`
to the remaining wires in increasing order. -/
noncomputable def unpackPerm {k n : ℕ} (ι : Fin k ↪ Fin n) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun x =>
    if h : x.val < k then ι ⟨x.val, h⟩
    else restEmb ι ⟨x.val - k, by omega⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · have hval := congrArg Fin.val (ι.injective hxy)
      exact Fin.ext hval
    · exact (restEmb_ne ι _ _ hxy).elim
    · exact (restEmb_ne ι _ _ hxy.symm).elim
    · have hval := congrArg Fin.val ((restEmb ι).injective hxy)
      dsimp only at hval
      exact Fin.ext (by omega)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

theorem unpackPerm_lt {k n : ℕ} (ι : Fin k ↪ Fin n) (j : Fin k) :
    unpackPerm ι ⟨j.val, lt_of_lt_of_le j.isLt (card_le_of_emb ι)⟩ = ι j := by
  change (if h : j.val < k then ι ⟨j.val, h⟩ else _) = ι j
  simp [j.isLt]

/-- Canonical focusing permutation moving each selected wire `ι j` to position `j < k`. -/
noncomputable def focusPerm {k n : ℕ} (ι : Fin k ↪ Fin n) : Equiv.Perm (Fin n) :=
  (unpackPerm ι).symm

theorem focusPerm_apply_emb {k n : ℕ} (ι : Fin k ↪ Fin n) (j : Fin k) :
    focusPerm ι (ι j) = ⟨j.val, lt_of_lt_of_le j.isLt (card_le_of_emb ι)⟩ := by
  apply (unpackPerm ι).injective
  rw [focusPerm, Equiv.apply_symm_apply, unpackPerm_lt]

/-- Embed a local permutation `ρ : Equiv.Perm (Fin k)` on the wires selected by `ι`, acting as
the identity on all other wires. -/
noncomputable def embedPerm {k n : ℕ} (ι : Fin k ↪ Fin n) (ρ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) :=
  (focusPerm ι).trans
    ((homCast (Hom := fun a b => Fin a ≃ Fin b)
      (Nat.add_sub_of_le (card_le_of_emb ι)) (Nat.add_sub_of_le (card_le_of_emb ι))
      (finEquivTensor ρ (Equiv.refl (Fin (n - k))))).trans (focusPerm ι).symm)

/-! ### Key Commutation Lemma: Permutations Fixing `[0 .. k - 1]` Commute with `f ⊗ id (n - k)` -/

/-- Any permutation `τ : Equiv.Perm (Fin n)` fixing all wires `< k` restricts to a permutation
on the remaining `n - k` wires and factors as `id k ⊗ τ_rest`. -/
theorem perm_fixing_prefix_eq_tensor {k n : ℕ} (hk : k ≤ n) (τ : Equiv.Perm (Fin n))
    (hfix : ∀ x : Fin n, x.val < k → τ x = x) :
    ∃ τ' : Equiv.Perm (Fin (n - k)),
      τ = homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (finEquivTensor (Equiv.refl (Fin k)) τ') := by
  have hge : ∀ x : Fin n, k ≤ x.val → k ≤ (τ x).val := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have h1 := hfix (τ x) hlt
    have h2 : τ x = x := τ.injective h1
    rw [h2] at hlt
    omega
  have hfix_symm : ∀ x : Fin n, x.val < k → τ.symm x = x := by
    intro x hx
    apply τ.injective
    rw [Equiv.apply_symm_apply, hfix x hx]
  have hge_symm : ∀ x : Fin n, k ≤ x.val → k ≤ (τ.symm x).val := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have h1 := hfix_symm (τ.symm x) hlt
    have h2 : τ.symm x = x := τ.symm.injective h1
    rw [h2] at hlt
    omega
  let τ' : Equiv.Perm (Fin (n - k)) :=
    { toFun := fun r =>
        ⟨(τ ⟨k + r.val, by omega⟩).val - k, by
          have := (τ ⟨k + r.val, by omega⟩).isLt
          have := r.isLt; omega⟩
      invFun := fun r =>
        ⟨(τ.symm ⟨k + r.val, by omega⟩).val - k, by
          have := (τ.symm ⟨k + r.val, by omega⟩).isLt
          have := r.isLt; omega⟩
      left_inv := fun r => by
        apply Fin.ext
        have h1 := hge ⟨k + r.val, by omega⟩ (by simp)
        have hmk : (⟨k + ((τ ⟨k + r.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            τ ⟨k + r.val, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        dsimp only
        rw [hmk, Equiv.symm_apply_apply]
        dsimp only; omega
      right_inv := fun r => by
        apply Fin.ext
        have h1 := hge_symm ⟨k + r.val, by omega⟩ (by simp)
        have hmk : (⟨k + ((τ.symm ⟨k + r.val, by omega⟩).val - k), by omega⟩ : Fin n) =
            τ.symm ⟨k + r.val, by omega⟩ := by
          apply Fin.ext; dsimp only; omega
        dsimp only
        rw [hmk, Equiv.apply_symm_apply]
        dsimp only; omega }
  refine ⟨τ', ?_⟩
  apply Equiv.ext; intro x; apply Fin.ext
  rw [homCast_finEquiv]
  simp only [Fin.val_cast, finEquivTensor_apply_val, Equiv.refl_apply]
  split_ifs with hx
  · rw [hfix x hx]
  · have h1 := hge x (by omega)
    have hmk : (⟨k + (x.val - k), by omega⟩ : Fin n) = x := by
      apply Fin.ext; dsimp only; omega
    simp only [τ', Equiv.coe_fn_mk]
    rw [hmk]
    omega

/-- Any permutation fixing the first `k` wires commutes with `f ⊗ id (n - k)` in every PROP `P`. -/
theorem permHom_comm_tensor_id_right (P : PROP.{u}) {k n : ℕ} (hk : k ≤ n)
    (τ : Equiv.Perm (Fin n)) (hfix : ∀ x : Fin n, x.val < k → τ x = x)
    (f : P.Hom k k) :
    P.comp (PermPROP.permHom P τ)
      (homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk) (P.tensor f (P.id (n - k)))) =
    P.comp
      (homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk) (P.tensor f (P.id (n - k))))
      (PermPROP.permHom P τ) := by
  obtain ⟨τ', rfl⟩ := perm_fixing_prefix_eq_tensor hk τ hfix
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  rw [hcast, PermPROP.permHom_tensor, PermPROP.permHom_refl,
    PermPROP.homCast_comp, PermPROP.homCast_comp,
    P.tensor_comp, P.tensor_comp, P.id_comp, P.comp_id, P.comp_id, P.id_comp]

/-! ### `onWires`: Local Morphism Application on Arbitrary Wire Tuples -/

/-- Apply a local `k`-wire morphism `f : P.Hom k k` on the wires selected by `ι : Fin k ↪ Fin n`
inside an `n`-wire diagram in PROP `P`. -/
noncomputable def onWires (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f : P.Hom k k) :
    P.Hom n n :=
  P.comp
    (PermPROP.permHom P (focusPerm ι))
    (P.comp
      (homCast (Nat.add_sub_of_le (card_le_of_emb ι)) (Nat.add_sub_of_le (card_le_of_emb ι))
        (P.tensor f (P.id (n - k))))
      (PermPROP.permHom P (focusPerm ι).symm))

/-- **Permutation independence**: `onWires P ι f` can be computed using *any* permutation `π`
that sends `ι j` to `j` for all `j : Fin k`. -/
theorem onWires_eq_of_perm (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f : P.Hom k k)
    (π : Equiv.Perm (Fin n))
    (hπ : ∀ j : Fin k, π (ι j) = ⟨j.val, lt_of_lt_of_le j.isLt (card_le_of_emb ι)⟩) :
    onWires P ι f =
      P.comp (PermPROP.permHom P π)
        (P.comp
          (homCast (Nat.add_sub_of_le (card_le_of_emb ι)) (Nat.add_sub_of_le (card_le_of_emb ι))
            (P.tensor f (P.id (n - k))))
          (PermPROP.permHom P π.symm)) := by
  let hk := card_le_of_emb ι
  let τ : Equiv.Perm (Fin n) := (focusPerm ι).symm.trans π
  have hfix : ∀ x : Fin n, x.val < k → τ x = x := by
    intro x hx
    have h1 : (focusPerm ι).symm x = ι ⟨x.val, hx⟩ := by
      apply (focusPerm ι).injective
      rw [Equiv.apply_symm_apply, focusPerm_apply_emb]
    change π ((focusPerm ι).symm x) = x
    rw [h1, hπ ⟨x.val, hx⟩]
  have hπ_eq : π = (focusPerm ι).trans τ := by
    ext x; simp [τ]
  have hπ_symm : π.symm = τ.symm.trans (focusPerm ι).symm := by
    ext x; simp [τ]
  rw [hπ_symm, hπ_eq,
    PermPROP.permHom_trans P (focusPerm ι) τ,
    PermPROP.permHom_trans P τ.symm (focusPerm ι).symm]
  unfold onWires
  rw [P.assoc, ← P.assoc (PermPROP.permHom P τ)]
  rw [permHom_comm_tensor_id_right P hk τ hfix f]
  rw [P.assoc, ← P.assoc (PermPROP.permHom P τ)]
  rw [← PermPROP.permHom_trans P τ τ.symm, Equiv.self_trans_symm, PermPROP.permHom_refl, P.id_comp]

/-- Congruence: local equalities lift to `onWires`. -/
theorem onWires_congr (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) {f g : P.Hom k k}
    (h : f = g) : onWires P ι f = onWires P ι g :=
  congrArg (onWires P ι) h

/-- Applying the identity on any wire tuple is the identity. -/
theorem onWires_id (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) :
    onWires P ι (P.id k) = P.id n := by
  unfold onWires
  rw [P.tensor_id, PermPROP.homCast_id, P.id_comp, ← PermPROP.permHom_trans,
    Equiv.self_trans_symm, PermPROP.permHom_refl]

/-- Sequential composition on the same wire tuple `ι` fuses directly into `P.comp f g`. -/
theorem onWires_comp (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f g : P.Hom k k) :
    P.comp (onWires P ι f) (onWires P ι g) = onWires P ι (P.comp f g) := by
  unfold onWires
  rw [P.assoc, P.assoc, ← P.assoc (PermPROP.permHom P (focusPerm ι).symm),
    ← PermPROP.permHom_trans, Equiv.symm_trans_self, PermPROP.permHom_refl, P.id_comp,
    ← P.assoc (homCast _ _ _), PermPROP.homCast_comp, P.tensor_comp, P.id_comp]

/-- Apply a local rewrite `P.comp f g = h` on arbitrary wires `ι`. -/
theorem onWires_comp_eq (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) {f g h : P.Hom k k}
    (heq : P.comp f g = h) :
    P.comp (onWires P ι f) (onWires P ι g) = onWires P ι h := by
  rw [onWires_comp, heq]

/-- **Conjugation / sliding law**: conjugating `onWires P ι f` by a wire permutation `σ`
reindexes `ι` to `ι.trans σ.toEmbedding`. -/
theorem onWires_perm_conj (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f : P.Hom k k)
    (σ : Equiv.Perm (Fin n)) :
    P.comp (PermPROP.permHom P σ.symm) (P.comp (onWires P ι f) (PermPROP.permHom P σ)) =
      onWires P (ι.trans σ.toEmbedding) f := by
  have hπ : ∀ j : Fin k, (σ.symm.trans (focusPerm ι)) ((ι.trans σ.toEmbedding) j) =
      ⟨j.val, lt_of_lt_of_le j.isLt (card_le_of_emb (ι.trans σ.toEmbedding))⟩ := by
    intro j
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply,
      Equiv.symm_apply_apply]
    exact focusPerm_apply_emb ι j
  rw [onWires_eq_of_perm P (ι.trans σ.toEmbedding) f (σ.symm.trans (focusPerm ι)) hπ]
  have hsymm : (σ.symm.trans (focusPerm ι)).symm = (focusPerm ι).symm.trans σ := by
    ext x; simp
  rw [hsymm, PermPROP.permHom_trans, PermPROP.permHom_trans]
  unfold onWires
  simp only [P.assoc]

/-- **Slide a wire permutation past a local gate**:
`onWires P ι f ≫ permHom P σ = permHom P σ ≫ onWires P (ι.trans σ.toEmbedding) f`. -/
theorem onWires_comp_perm (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f : P.Hom k k)
    (σ : Equiv.Perm (Fin n)) :
    P.comp (onWires P ι f) (PermPROP.permHom P σ) =
      P.comp (PermPROP.permHom P σ) (onWires P (ι.trans σ.toEmbedding) f) := by
  rw [← onWires_perm_conj P ι f σ, ← P.assoc, ← PermPROP.permHom_trans,
    Equiv.self_trans_symm, PermPROP.permHom_refl, P.id_comp]

/-- On the standard prefix embedding `0, ..., k - 1`, `onWires` reduces to `f ⊗ id (n - k)`. -/
theorem onWires_prefix (P : PROP.{u}) {k n : ℕ} (hk : k ≤ n) (f : P.Hom k k) :
    onWires P (Fin.castLEEmb hk) f =
      homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk) (P.tensor f (P.id (n - k))) := by
  rw [onWires_eq_of_perm P (Fin.castLEEmb hk) f (Equiv.refl (Fin n)) (fun j => Fin.ext rfl)]
  simp [PermPROP.permHom_refl, P.id_comp, P.comp_id]

/-- **Parallel-to-sequential law**: on disjoint embeddings `ι₁, ι₂`, applying `f ⊗ g` on
`wireEmbConcat ι₁ ι₂ hdisj` equals `onWires P ι₁ f ≫ onWires P ι₂ g`. -/
theorem onWires_tensor (P : PROP.{u}) {k₁ k₂ n : ℕ}
    (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n) (hdisj : ∀ i j, ι₁ i ≠ ι₂ j)
    (f : P.Hom k₁ k₁) (g : P.Hom k₂ k₂) :
    onWires P (wireEmbConcat ι₁ ι₂ hdisj) (P.tensor f g) =
      P.comp (onWires P ι₁ f) (onWires P ι₂ g) := by
  let ι₁₂ := wireEmbConcat ι₁ ι₂ hdisj
  have hk₁₂ : k₁ + k₂ ≤ n := card_le_of_emb ι₁₂
  have hk₁ : k₁ ≤ n := card_le_of_emb ι₁
  have hk₂ : k₂ ≤ n := card_le_of_emb ι₂
  let r := n - (k₁ + k₂)
  let π := focusPerm ι₁₂
  have hπ₁ : ∀ i : Fin k₁, π (ι₁ i) = ⟨i.val, lt_of_lt_of_le i.isLt hk₁⟩ := by
    intro i
    have h := focusPerm_apply_emb ι₁₂ (Fin.castAdd k₂ i)
    rw [wireEmbConcat_castAdd] at h
    exact h
  let swap12 : Equiv.Perm (Fin n) :=
    homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : k₁ + k₂ + r = n)
      (by omega : k₂ + k₁ + r = n)
      (finEquivTensor (finEquivBraid k₁ k₂) (Equiv.refl (Fin r)))
  let π₂ : Equiv.Perm (Fin n) := π.trans swap12
  have hπ₂ : ∀ j : Fin k₂, π₂ (ι₂ j) = ⟨j.val, lt_of_lt_of_le j.isLt hk₂⟩ := by
    intro j
    have h := focusPerm_apply_emb ι₁₂ (Fin.natAdd k₁ j)
    rw [wireEmbConcat_natAdd] at h
    apply Fin.ext
    change (swap12 (π (ι₂ j))).val = j.val
    rw [h]
    dsimp only [swap12]
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, Fin.val_natAdd, finEquivTensor_apply_val, finEquivBraid_apply_val,
      Equiv.refl_apply]
    split_ifs <;> omega
  have hswap12 : PermPROP.permHom P swap12 =
      homCast (by omega : k₁ + k₂ + r = n) (by omega : k₂ + k₁ + r = n)
        (P.tensor (P.braid k₁ k₂) (P.id r)) := by
    have h := (PermPROP.elim P).map_homCast
      (hm := (by omega : k₁ + k₂ + r = n)) (hn := (by omega : k₂ + k₁ + r = n))
      (f := PermPROP.tensor (PermPROP.braid k₁ k₂) (PermPROP.id r))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h
    exact h
  have hswap12_symm_eq : swap12.symm =
      homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : k₂ + k₁ + r = n)
        (by omega : k₁ + k₂ + r = n)
        (finEquivTensor (finEquivBraid k₂ k₁) (Equiv.refl (Fin r))) := by
    apply Equiv.ext; intro x
    apply swap12.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp only [swap12]
    rw [homCast_finEquiv, homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
    split_ifs <;> omega
  have hswap12_symm : PermPROP.permHom P swap12.symm =
      homCast (by omega : k₂ + k₁ + r = n) (by omega : k₁ + k₂ + r = n)
        (P.tensor (P.braid k₂ k₁) (P.id r)) := by
    rw [hswap12_symm_eq]
    have h := (PermPROP.elim P).map_homCast
      (hm := (by omega : k₂ + k₁ + r = n)) (hn := (by omega : k₁ + k₂ + r = n))
      (f := PermPROP.tensor (PermPROP.braid k₂ k₁) (PermPROP.id r))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h
    exact h
  have hf_split : homCast (Nat.add_sub_of_le hk₁) (Nat.add_sub_of_le hk₁)
        (P.tensor f (P.id (n - k₁))) =
      homCast (by omega : k₁ + k₂ + r = n) (by omega : k₁ + k₂ + r = n)
        (P.tensor (P.tensor f (P.id k₂)) (P.id r)) := by
    have hkr : k₂ + r = n - k₁ := by omega
    have hid : P.id (n - k₁) = homCast hkr hkr (P.tensor (P.id k₂) (P.id r)) := by
      rw [P.tensor_id, PermPROP.homCast_id]
    rw [hid, PermPROP.homCast_tensor_right, homCast_trans,
      ← P.tensor_assoc f (P.id k₂) (P.id r), homCast_trans]
  have hg_split : homCast (Nat.add_sub_of_le hk₂) (Nat.add_sub_of_le hk₂)
        (P.tensor g (P.id (n - k₂))) =
      homCast (by omega : k₂ + k₁ + r = n) (by omega : k₂ + k₁ + r = n)
        (P.tensor (P.tensor g (P.id k₁)) (P.id r)) := by
    have hkr : k₁ + r = n - k₂ := by omega
    have hid : P.id (n - k₂) = homCast hkr hkr (P.tensor (P.id k₁) (P.id r)) := by
      rw [P.tensor_id, PermPROP.homCast_id]
    rw [hid, PermPROP.homCast_tensor_right, homCast_trans,
      ← P.tensor_assoc g (P.id k₁) (P.id r), homCast_trans]
  have hmid :
      homCast (Nat.add_sub_of_le hk₁₂) (Nat.add_sub_of_le hk₁₂) (P.tensor (P.tensor f g) (P.id r)) =
      P.comp
        (homCast (Nat.add_sub_of_le hk₁) (Nat.add_sub_of_le hk₁) (P.tensor f (P.id (n - k₁))))
        (P.comp (PermPROP.permHom P swap12)
          (P.comp
            (homCast (Nat.add_sub_of_le hk₂) (Nat.add_sub_of_le hk₂) (P.tensor g (P.id (n - k₂))))
            (PermPROP.permHom P swap12.symm))) := by
    rw [hf_split, hg_split, hswap12, hswap12_symm]
    rw [PermPROP.homCast_comp, PermPROP.homCast_comp, PermPROP.homCast_comp]
    congr 1
    rw [P.tensor_comp, P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp, P.id_comp]
    congr 1
    rw [← P.assoc, P.braid_natural, P.assoc, ← P.assoc (P.tensor (P.id k₂) f),
      P.tensor_comp, P.id_comp, P.comp_id, ← P.assoc, ← P.braid_natural, P.assoc,
      P.braid_symm, P.comp_id]
  rw [onWires_eq_of_perm P ι₁ f π hπ₁, onWires_eq_of_perm P ι₂ g π₂ hπ₂]
  have hπ₂_symm : π₂.symm = swap12.symm.trans π.symm := by ext x; simp [π₂]
  rw [hπ₂_symm, PermPROP.permHom_trans, PermPROP.permHom_trans]
  unfold onWires
  calc
    P.comp (PermPROP.permHom P π)
        (P.comp (homCast (Nat.add_sub_of_le hk₁₂) (Nat.add_sub_of_le hk₁₂)
          (P.tensor (P.tensor f g) (P.id r))) (PermPROP.permHom P π.symm))
      = P.comp (PermPROP.permHom P π)
          (P.comp
            (P.comp
              (homCast (Nat.add_sub_of_le hk₁) (Nat.add_sub_of_le hk₁)
                (P.tensor f (P.id (n - k₁))))
              (P.comp (PermPROP.permHom P swap12)
                (P.comp
                  (homCast (Nat.add_sub_of_le hk₂) (Nat.add_sub_of_le hk₂)
                    (P.tensor g (P.id (n - k₂))))
                  (PermPROP.permHom P swap12.symm))))
            (PermPROP.permHom P π.symm)) := by rw [hmid]
    _ = _ := by
        simp only [P.assoc]
        congr 2
        rw [← P.assoc (PermPROP.permHom P π.symm), ← PermPROP.permHom_trans P π.symm π,
          Equiv.symm_trans_self, PermPROP.permHom_refl, P.id_comp]

/-- **Disjoint wires commute**: any two morphisms `f, g` acting on disjoint wire sets commute! -/
theorem onWires_disjoint_comm (P : PROP.{u}) {k₁ k₂ n : ℕ}
    (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n) (hdisj : ∀ i j, ι₁ i ≠ ι₂ j)
    (f : P.Hom k₁ k₁) (g : P.Hom k₂ k₂) :
    P.comp (onWires P ι₁ f) (onWires P ι₂ g) = P.comp (onWires P ι₂ g) (onWires P ι₁ f) := by
  have hdisj' : ∀ j i, ι₂ j ≠ ι₁ i := fun j i h => hdisj i j h.symm
  rw [← onWires_tensor P ι₁ ι₂ hdisj f g, ← onWires_tensor P ι₂ ι₁ hdisj' g f]
  let ι₁₂ := wireEmbConcat ι₁ ι₂ hdisj
  let ι₂₁ := wireEmbConcat ι₂ ι₁ hdisj'
  have hk₁₂ : k₁ + k₂ ≤ n := card_le_of_emb ι₁₂
  have hk₂₁ : k₂ + k₁ ≤ n := card_le_of_emb ι₂₁
  let r := n - (k₁ + k₂)
  let swap12 : Equiv.Perm (Fin n) :=
    homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : k₁ + k₂ + r = n)
      (by omega : k₂ + k₁ + r = n)
      (finEquivTensor (finEquivBraid k₁ k₂) (Equiv.refl (Fin r)))
  have hπ₂₁ : ∀ x : Fin (k₂ + k₁), ((focusPerm ι₁₂).trans swap12) (ι₂₁ x) =
      ⟨x.val, lt_of_lt_of_le x.isLt hk₂₁⟩ := by
    intro x
    refine Fin.addCases (fun j => ?_) (fun i => ?_) x
    · have h := focusPerm_apply_emb ι₁₂ (Fin.natAdd k₁ j)
      rw [wireEmbConcat_natAdd] at h
      apply Fin.ext
      change (swap12 (focusPerm ι₁₂ (ι₂₁ (Fin.castAdd k₁ j)))).val = j.val
      rw [wireEmbConcat_castAdd, h]
      dsimp only [swap12]
      rw [homCast_finEquiv]
      simp only [Fin.val_cast, Fin.val_natAdd, finEquivTensor_apply_val, finEquivBraid_apply_val,
        Equiv.refl_apply]
      split_ifs <;> omega
    · have h := focusPerm_apply_emb ι₁₂ (Fin.castAdd k₂ i)
      rw [wireEmbConcat_castAdd] at h
      apply Fin.ext
      change (swap12 (focusPerm ι₁₂ (ι₂₁ (Fin.natAdd k₂ i)))).val = k₂ + i.val
      rw [wireEmbConcat_natAdd, h]
      dsimp only [swap12]
      rw [homCast_finEquiv]
      simp only [Fin.val_cast, Fin.val_castAdd, finEquivTensor_apply_val, finEquivBraid_apply_val,
        Equiv.refl_apply]
      split_ifs <;> omega
  have hswap12 : PermPROP.permHom P swap12 =
      homCast (by omega : k₁ + k₂ + r = n) (by omega : k₂ + k₁ + r = n)
        (P.tensor (P.braid k₁ k₂) (P.id r)) := by
    have h := (PermPROP.elim P).map_homCast
      (hm := (by omega : k₁ + k₂ + r = n)) (hn := (by omega : k₂ + k₁ + r = n))
      (f := PermPROP.tensor (PermPROP.braid k₁ k₂) (PermPROP.id r))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h
    exact h
  have hswap12_symm_eq : swap12.symm =
      homCast (Hom := fun a b => Fin a ≃ Fin b) (by omega : k₂ + k₁ + r = n)
        (by omega : k₁ + k₂ + r = n)
        (finEquivTensor (finEquivBraid k₂ k₁) (Equiv.refl (Fin r))) := by
    apply Equiv.ext; intro x
    apply swap12.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp only [swap12]
    rw [homCast_finEquiv, homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, finEquivBraid_apply_val, Equiv.refl_apply]
    split_ifs <;> omega
  have hswap12_symm : PermPROP.permHom P swap12.symm =
      homCast (by omega : k₂ + k₁ + r = n) (by omega : k₁ + k₂ + r = n)
        (P.tensor (P.braid k₂ k₁) (P.id r)) := by
    rw [hswap12_symm_eq]
    have h := (PermPROP.elim P).map_homCast
      (hm := (by omega : k₂ + k₁ + r = n)) (hn := (by omega : k₁ + k₂ + r = n))
      (f := PermPROP.tensor (PermPROP.braid k₂ k₁) (PermPROP.id r))
    rw [(PermPROP.elim P).map_tensor, (PermPROP.elim P).map_braid, (PermPROP.elim P).map_id] at h
    exact h
  have hmid :
      homCast (Nat.add_sub_of_le hk₁₂) (Nat.add_sub_of_le hk₁₂) (P.tensor (P.tensor f g) (P.id r)) =
      P.comp (PermPROP.permHom P swap12)
        (P.comp
          (homCast (Nat.add_sub_of_le hk₂₁) (Nat.add_sub_of_le hk₂₁)
            (P.tensor (P.tensor g f) (P.id (n - (k₂ + k₁)))))
          (PermPROP.permHom P swap12.symm)) := by
    have hsub : n - (k₂ + k₁) = r := by omega
    have hidr : P.id (n - (k₂ + k₁)) = homCast hsub.symm hsub.symm (P.id r) := by
      rw [PermPROP.homCast_id]
    rw [hidr, PermPROP.homCast_tensor_right, homCast_trans,
      hswap12, hswap12_symm, PermPROP.homCast_comp, PermPROP.homCast_comp]
    congr 1
    rw [P.tensor_comp, P.tensor_comp, P.id_comp, P.id_comp]
    congr 1
    rw [← P.assoc, ← P.braid_natural, P.assoc, P.braid_symm, P.comp_id]
  rw [onWires_eq_of_perm P ι₂₁ (P.tensor g f) ((focusPerm ι₁₂).trans swap12) hπ₂₁]
  have hsymm : ((focusPerm ι₁₂).trans swap12).symm = swap12.symm.trans (focusPerm ι₁₂).symm := by
    ext x; simp
  rw [hsymm, PermPROP.permHom_trans, PermPROP.permHom_trans]
  unfold onWires
  rw [hmid]
  simp only [P.assoc]
  rfl

/-- **Relabeling local wires**: pre-composing `ι` with a local permutation `ρ : Equiv.Perm (Fin k)`
conjugates `f` by `PermPROP.permHom P ρ`. -/
theorem onWires_relabel (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n)
    (ρ : Equiv.Perm (Fin k)) (f : P.Hom k k) :
    onWires P (ρ.toEmbedding.trans ι) f =
      onWires P ι
        (P.comp (PermPROP.permHom P ρ.symm) (P.comp f (PermPROP.permHom P ρ))) := by
  have hk : k ≤ n := card_le_of_emb ι
  let ρLift : Equiv.Perm (Fin n) :=
    homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
      (finEquivTensor ρ.symm (Equiv.refl (Fin (n - k))))
  have hπ : ∀ j : Fin k, ((focusPerm ι).trans ρLift) ((ρ.toEmbedding.trans ι) j) =
      ⟨j.val, lt_of_lt_of_le j.isLt (card_le_of_emb (ρ.toEmbedding.trans ι))⟩ := by
    intro j
    apply Fin.ext
    change (ρLift (focusPerm ι (ι (ρ j)))).val = j.val
    rw [focusPerm_apply_emb ι (ρ j)]
    dsimp only [ρLift]
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val]
    split_ifs with h
    · have heq : (⟨(ρ j).val, h⟩ : Fin k) = ρ j := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    · exact (h (ρ j).isLt).elim
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  have hρLift_symm : ρLift.symm =
      homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (finEquivTensor ρ (Equiv.refl (Fin (n - k)))) := by
    apply Equiv.ext; intro x
    apply ρLift.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp only [ρLift]
    rw [homCast_finEquiv, homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, Equiv.refl_apply]
    split_ifs with h1 h2 h2
    · have heq : (⟨(ρ ⟨x.val, h1⟩).val, h2⟩ : Fin k) = ρ ⟨x.val, h1⟩ := Fin.ext rfl
      rw [heq, Equiv.symm_apply_apply]
    · exact (h2 (ρ ⟨x.val, h1⟩).isLt).elim
    · omega
    · omega
  have hmid :
      P.comp (PermPROP.permHom P ρLift)
        (P.comp
          (homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk) (P.tensor f (P.id (n - k))))
          (PermPROP.permHom P ρLift.symm)) =
      homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (P.tensor (P.comp (PermPROP.permHom P ρ.symm) (P.comp f (PermPROP.permHom P ρ)))
          (P.id (n - k))) := by
    rw [hρLift_symm]
    dsimp only [ρLift]
    rw [hcast, hcast, PermPROP.permHom_tensor, PermPROP.permHom_tensor, PermPROP.permHom_refl,
      PermPROP.homCast_comp, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp,
      P.id_comp, P.id_comp]
  rw [onWires_eq_of_perm P (ρ.toEmbedding.trans ι) f ((focusPerm ι).trans ρLift) hπ]
  have hsymm : ((focusPerm ι).trans ρLift).symm = ρLift.symm.trans (focusPerm ι).symm := by
    ext x; simp
  rw [hsymm, PermPROP.permHom_trans, PermPROP.permHom_trans]
  unfold onWires
  calc
    P.comp (P.comp (PermPROP.permHom P (focusPerm ι)) (PermPROP.permHom P ρLift))
        (P.comp
          (homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk) (P.tensor f (P.id (n - k))))
          (P.comp (PermPROP.permHom P ρLift.symm) (PermPROP.permHom P (focusPerm ι).symm)))
      = P.comp (PermPROP.permHom P (focusPerm ι))
          (P.comp
            (P.comp (PermPROP.permHom P ρLift)
              (P.comp
                (homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
                  (P.tensor f (P.id (n - k))))
                (PermPROP.permHom P ρLift.symm)))
            (PermPROP.permHom P (focusPerm ι).symm)) := by simp only [P.assoc]
    _ = _ := by rw [hmid]

/-- `onWires` applied to a pure permutation `PermPROP.permHom P ρ` is `embedPerm ι ρ`. -/
theorem onWires_perm (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (ρ : Equiv.Perm (Fin k)) :
    onWires P ι (PermPROP.permHom P ρ) = PermPROP.permHom P (embedPerm ι ρ) := by
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  unfold onWires embedPerm
  rw [PermPROP.permHom_trans, PermPROP.permHom_trans, hcast, PermPROP.permHom_tensor,
    PermPROP.permHom_refl]

/-- In any `DaggerPROP`, `†` pushes directly inside `onWires`. -/
theorem onWires_dagger (D : DaggerPROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) (f : D.Hom k k) :
    D.dagger (onWires D.toPROP ι f) = onWires D.toPROP ι (D.dagger f) := by
  unfold onWires
  have hdcast : ∀ {a b : ℕ} (h : a = b) (g : D.Hom a a),
      D.dagger (homCast h h g) = homCast h h (D.dagger g) := by
    rintro a _ rfl g; rfl
  have hdperm : ∀ (σ : Equiv.Perm (Fin n)),
      D.dagger (PermPROP.permHom D.toPROP σ) = PermPROP.permHom D.toPROP σ.symm := fun σ =>
    ((PermDaggerPROP.elim D).map_dagger σ).symm
  rw [D.dagger_comp, D.dagger_comp, hdcast, D.dagger_tensor, D.dagger_id,
    hdperm, hdperm, Equiv.symm_symm, D.toPROP.assoc]

/-- Every `PROPFunctor` commutes with `onWires`. -/
theorem onWires_map {P : PROP.{u}} {Q : PROP.{v}} (F : PROPFunctor P Q)
    {k n : ℕ} (ι : Fin k ↪ Fin n) (f : P.Hom k k) :
    F.map (onWires P ι f) = onWires Q ι (F.map f) := by
  have hperm : ∀ (σ : Equiv.Perm (Fin n)),
      F.map (PermPROP.permHom P σ) = PermPROP.permHom Q σ := by
    intro σ
    have hu : (PermPROP.elim P).comp F = PermPROP.elim Q :=
      PermPROP.elim_unique Q ((PermPROP.elim P).comp F)
    have hmap := congrArg (fun G => G.map (m := n) (n := n) σ) hu
    exact hmap
  unfold onWires
  rw [F.map_comp, F.map_comp, F.map_homCast, F.map_tensor, F.map_id, hperm, hperm]

/-! ### Ergonomic Rewriting Macros -/

/-- Simplify compositions, identities, daggers, and functor applications involving `onWires`. -/
macro "on_wires_simp" : tactic =>
  `(tactic| simp only [
    onWires_id,
    onWires_comp,
    onWires_dagger,
    onWires_map,
    PROP.id_comp,
    PROP.comp_id,
    PROP.assoc
  ])

/-- Prove `P.comp (onWires P ι₁ f) (onWires P ι₂ g) = P.comp (onWires P ι₂ g) (onWires P ι₁ f)`
automatically for concrete disjoint wire embeddings `ι₁, ι₂`. -/
macro "on_wires_comm" : tactic =>
  `(tactic| (
    apply onWires_disjoint_comm
    decide))

/-! ### Local Rewriting Lemmas and `rewrite_local` Tactic -/

/-- Congruence in both the wire embedding (up to pointwise equality) and the local morphism. -/
theorem onWires_emb_congr (P : PROP.{u}) {k n : ℕ} {ι₁ ι₂ : Fin k ↪ Fin n}
    (hι : ∀ j : Fin k, ι₁ j = ι₂ j) {f g : P.Hom k k} (hf : f = g) :
    onWires P ι₁ f = onWires P ι₂ g := by
  have h : ι₁ = ι₂ := Function.Embedding.ext hι
  subst h
  exact onWires_congr P ι₁ hf

/-- Right-associated fusion of adjacent `onWires` morphisms on the same wire tuple `ι`. -/
theorem onWires_comp_assoc (P : PROP.{u}) {k n l : ℕ} (ι : Fin k ↪ Fin n)
    (f g : P.Hom k k) (post : P.Hom n l) :
    P.comp (onWires P ι f) (P.comp (onWires P ι g) post) =
      P.comp (onWires P ι (P.comp f g)) post := by
  rw [← P.assoc, onWires_comp]

/-- Fuse two sequential `onWires` morphisms whose embeddings agree pointwise. -/
theorem onWires_comp_same (P : PROP.{u}) {k n : ℕ} {ι₁ ι₂ : Fin k ↪ Fin n}
    (hι : ∀ j : Fin k, ι₁ j = ι₂ j) (f g : P.Hom k k) :
    P.comp (onWires P ι₁ f) (onWires P ι₂ g) = onWires P ι₁ (P.comp f g) := by
  have h : ι₁ = ι₂ := Function.Embedding.ext hι
  subst h
  exact onWires_comp P ι₁ f g

/-- Rewrite a local `onWires` sub-expression embedded inside a composition `pre ≫ _ ≫ post`. -/
theorem onWires_comp_eq_of_eq (P : PROP.{u}) {a k n b : ℕ} (ι : Fin k ↪ Fin n)
    (pre : P.Hom a n) {f g : P.Hom k k} (post : P.Hom n b) (hf : f = g) :
    P.comp pre (P.comp (onWires P ι f) post) = P.comp pre (P.comp (onWires P ι g) post) := by
  rw [hf]

/-- Rewrite `onWires P ι₁ f = onWires P ι₂ g` when `ι₂` permutes `ι₁` by `ρ` and `f` equals
`g` conjugated by `PermPROP.permHom P ρ`. -/
theorem onWires_eq_of_local_rule (P : PROP.{u}) {k n : ℕ} {ι₁ ι₂ : Fin k ↪ Fin n}
    (ρ : Equiv.Perm (Fin k)) (hι : ∀ j : Fin k, ι₂ j = ι₁ (ρ j))
    {f g : P.Hom k k}
    (hr : f = P.comp (PermPROP.permHom P ρ.symm) (P.comp g (PermPROP.permHom P ρ))) :
    onWires P ι₁ f = onWires P ι₂ g := by
  have h : ι₂ = ρ.toEmbedding.trans ι₁ := Function.Embedding.ext hι
  rw [h, onWires_relabel, ← hr]

/-- Rewrite a composition `onWires P ι₁ f ≫ onWires P ι₂ g` when `ι₂` is a permutation `ρ` of `ι₁`
using a local 2-gate relation `f ≫ (ρ⁻¹ ≫ g ≫ ρ) = rhs`. -/
theorem onWires_comp_relabel_eq (P : PROP.{u}) {k n : ℕ} {ι₁ ι₂ : Fin k ↪ Fin n}
    (ρ : Equiv.Perm (Fin k)) (hι : ∀ j : Fin k, ι₂ j = ι₁ (ρ j))
    {f g rhs : P.Hom k k}
    (hr : P.comp f (P.comp (PermPROP.permHom P ρ.symm) (P.comp g (PermPROP.permHom P ρ))) = rhs) :
    P.comp (onWires P ι₁ f) (onWires P ι₂ g) = onWires P ι₁ rhs := by
  have h : ι₂ = ρ.toEmbedding.trans ι₁ := Function.Embedding.ext hι
  rw [h, onWires_relabel, onWires_comp, hr]

/-- Right-associated commutation of disjoint `onWires` morphisms inside a larger composition. -/
theorem onWires_disjoint_comm_assoc (P : PROP.{u}) {k₁ k₂ n l : ℕ}
    (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n) (hdisj : ∀ i j, ι₁ i ≠ ι₂ j)
    (f : P.Hom k₁ k₁) (g : P.Hom k₂ k₂) (post : P.Hom n l) :
    P.comp (onWires P ι₁ f) (P.comp (onWires P ι₂ g) post) =
      P.comp (onWires P ι₂ g) (P.comp (onWires P ι₁ f) post) := by
  rw [← P.assoc, onWires_disjoint_comm P ι₁ ι₂ hdisj f g, P.assoc]

/-- **Nesting / functoriality of `onWires`**: applying `f` on a sub-tuple `sub.trans ι` equals
focusing onto `ι` and applying `onWires P sub f` locally. -/
theorem onWires_nest (P : PROP.{u}) {k₁ k n : ℕ}
    (sub : Fin k₁ ↪ Fin k) (ι : Fin k ↪ Fin n) (f : P.Hom k₁ k₁) :
    onWires P (sub.trans ι) f = onWires P ι (onWires P sub f) := by
  have hk₁ : k₁ ≤ k := card_le_of_emb sub
  have hk : k ≤ n := card_le_of_emb ι
  have hk₁n : k₁ ≤ n := card_le_of_emb (sub.trans ι)
  let ρLift : Equiv.Perm (Fin n) :=
    homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
      (finEquivTensor (focusPerm sub) (Equiv.refl (Fin (n - k))))
  have hπ : ∀ j : Fin k₁, ((focusPerm ι).trans ρLift) ((sub.trans ι) j) =
      ⟨j.val, lt_of_lt_of_le j.isLt hk₁n⟩ := by
    intro j
    apply Fin.ext
    change (ρLift (focusPerm ι (ι (sub j)))).val = j.val
    rw [focusPerm_apply_emb ι (sub j)]
    dsimp only [ρLift]
    rw [homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val]
    split_ifs with h
    · have heq : (⟨(sub j).val, h⟩ : Fin k) = sub j := Fin.ext rfl
      rw [heq, focusPerm_apply_emb sub j]
    · exact (h (sub j).isLt).elim
  have hcast : ∀ {a b : ℕ} (h : a = b) (σ : Equiv.Perm (Fin a)),
      PermPROP.permHom P (homCast (Hom := fun x y => Fin x ≃ Fin y) h h σ) =
        homCast h h (PermPROP.permHom P σ) := by
    rintro a _ rfl σ; rfl
  have hρLift_symm : ρLift.symm =
      homCast (Hom := fun a b => Fin a ≃ Fin b) (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (finEquivTensor (focusPerm sub).symm (Equiv.refl (Fin (n - k)))) := by
    apply Equiv.ext; intro x
    apply ρLift.injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    dsimp only [ρLift]
    rw [homCast_finEquiv, homCast_finEquiv]
    simp only [Fin.val_cast, finEquivTensor_apply_val, Equiv.refl_apply]
    split_ifs with h1 h2 h2
    · have heq : (⟨((focusPerm sub).symm ⟨x.val, h1⟩).val, h2⟩ : Fin k) =
          (focusPerm sub).symm ⟨x.val, h1⟩ := Fin.ext rfl
      rw [heq, Equiv.apply_symm_apply]
    · exact (h2 ((focusPerm sub).symm ⟨x.val, h1⟩).isLt).elim
    · omega
    · omega
  have hf_split :
      homCast (Nat.add_sub_of_le hk₁n) (Nat.add_sub_of_le hk₁n) (P.tensor f (P.id (n - k₁))) =
      homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (P.tensor
          (homCast (Nat.add_sub_of_le hk₁) (Nat.add_sub_of_le hk₁) (P.tensor f (P.id (k - k₁))))
          (P.id (n - k))) := by
    have hrem : (k - k₁) + (n - k) = n - k₁ := by omega
    have hid : P.id (n - k₁) = homCast hrem hrem (P.tensor (P.id (k - k₁)) (P.id (n - k))) := by
      rw [P.tensor_id, PermPROP.homCast_id]
    rw [hid, PermPROP.homCast_tensor_right, homCast_trans,
      ← P.tensor_assoc f (P.id (k - k₁)) (P.id (n - k)), homCast_trans,
      PermPROP.homCast_tensor_left, homCast_trans]
  have hmid :
      P.comp (PermPROP.permHom P ρLift)
        (P.comp
          (homCast (Nat.add_sub_of_le hk₁n) (Nat.add_sub_of_le hk₁n) (P.tensor f (P.id (n - k₁))))
          (PermPROP.permHom P ρLift.symm)) =
      homCast (Nat.add_sub_of_le hk) (Nat.add_sub_of_le hk)
        (P.tensor (onWires P sub f) (P.id (n - k))) := by
    rw [hf_split, hρLift_symm]
    dsimp only [ρLift]
    rw [hcast, hcast, PermPROP.permHom_tensor, PermPROP.permHom_tensor, PermPROP.permHom_refl,
      PermPROP.homCast_comp, PermPROP.homCast_comp, P.tensor_comp, P.tensor_comp,
      P.id_comp, P.id_comp]
    rfl
  rw [onWires_eq_of_perm P (sub.trans ι) f ((focusPerm ι).trans ρLift) hπ]
  have hsymm : ((focusPerm ι).trans ρLift).symm = ρLift.symm.trans (focusPerm ι).symm := by
    ext x; simp
  rw [hsymm, PermPROP.permHom_trans, PermPROP.permHom_trans]
  unfold onWires
  calc
    P.comp (P.comp (PermPROP.permHom P (focusPerm ι)) (PermPROP.permHom P ρLift))
        (P.comp
          (homCast (Nat.add_sub_of_le hk₁n) (Nat.add_sub_of_le hk₁n) (P.tensor f (P.id (n - k₁))))
          (P.comp (PermPROP.permHom P ρLift.symm) (PermPROP.permHom P (focusPerm ι).symm)))
      = P.comp (PermPROP.permHom P (focusPerm ι))
          (P.comp
            (P.comp (PermPROP.permHom P ρLift)
              (P.comp
                (homCast (Nat.add_sub_of_le hk₁n) (Nat.add_sub_of_le hk₁n)
                  (P.tensor f (P.id (n - k₁))))
                (PermPROP.permHom P ρLift.symm)))
            (PermPROP.permHom P (focusPerm ι).symm)) := by simp only [P.assoc]
    _ = _ := by rw [hmid]; rfl

/-- Rewrite a composition of two overlapping local gates `onWires P ι₁ f ≫ onWires P ι₂ g`
inside an `n`-wire diagram by lifting both into a common `k`-wire window `ι` via `sub₁`, `sub₂`
and applying a local `k`-wire relation `hr`. -/
theorem onWires_comp_sub_eq (P : PROP.{u}) {k₁ k₂ k n : ℕ}
    (ι : Fin k ↪ Fin n) (sub₁ : Fin k₁ ↪ Fin k) (sub₂ : Fin k₂ ↪ Fin k)
    {ι₁ : Fin k₁ ↪ Fin n} {ι₂ : Fin k₂ ↪ Fin n}
    (h₁ : ∀ j : Fin k₁, ι₁ j = ι (sub₁ j)) (h₂ : ∀ j : Fin k₂, ι₂ j = ι (sub₂ j))
    {f : P.Hom k₁ k₁} {g : P.Hom k₂ k₂} {rhs : P.Hom k k}
    (hr : P.comp (onWires P sub₁ f) (onWires P sub₂ g) = rhs) :
    P.comp (onWires P ι₁ f) (onWires P ι₂ g) = onWires P ι rhs := by
  have heq₁ : ι₁ = sub₁.trans ι := Function.Embedding.ext h₁
  have heq₂ : ι₂ = sub₂.trans ι := Function.Embedding.ext h₂
  rw [heq₁, heq₂, onWires_nest, onWires_nest, onWires_comp, hr]

/-- If a local morphism `f` equals `P.id k`, then `onWires P ι f = P.id n`. -/
theorem onWires_eq_id (P : PROP.{u}) {k n : ℕ} (ι : Fin k ↪ Fin n) {f : P.Hom k k}
    (h : f = P.id k) : onWires P ι f = P.id n := by
  rw [h, onWires_id]

/-- Normalize `onWires` expressions in the goal (`onWires_id`, `onWires_comp`,
`onWires_comp_assoc`, `onWires_dagger`, `onWires_map`, `PROP.id_comp`, `PROP.comp_id`, `PROP.assoc`)
and close trivial, extensional-embedding, disjoint-commutation, or local-wiring goals via
`decide` and `smc_wire`. -/
macro "rewrite_local" : tactic =>
  `(tactic| (
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    try first
      | rfl
      | (apply onWires_eq_id; first | rfl | smc_wire)
      | (apply onWires_congr; first | rfl | smc_wire)
      | (apply onWires_emb_congr; · (intro j; fin_cases j <;> decide); · first | rfl | smc_wire)
      | on_wires_comm))

/-- Apply local gate rewrite rules `[r₁, r₂, ...]` inside arbitrary `onWires` contexts!

First normalizes and fuses adjacent `onWires` terms on matching wire tuples (`onWires_comp`,
`onWires_comp_assoc`, `onWires_id`, `onWires_dagger`, `onWires_map`, `PROP.assoc`, `PROP.id_comp`,
`PROP.comp_id`), rewrites with `[r₁, r₂, ...]` (supporting `← r`), re-normalizes any newly exposed
identities or adjacent gates, and automatically discharges residual extensional-embedding or
local-wiring obligations via `decide` and `smc_wire`. -/
macro "rewrite_local" "[" rules:Lean.Parser.Tactic.simpLemma,+ "]" : tactic =>
  `(tactic| (
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    simp only [$rules,*]
    try simp only [
      onWires_id,
      onWires_comp,
      onWires_comp_assoc,
      onWires_dagger,
      onWires_map,
      PROP.id_comp,
      PROP.comp_id,
      PROP.assoc
    ]
    try first
      | rfl
      | (apply onWires_eq_id; first | rfl | smc_wire)
      | (apply onWires_congr; first | rfl | smc_wire)
      | (apply onWires_emb_congr; · (intro j; fin_cases j <;> decide); · first | rfl | smc_wire)))

/-! ### Self-Contained `rewrite_local` Verification Examples -/

section Examples

/-- Example 1: Cancel an involutive 2-wire gate inside an arbitrary 5-wire composition chain
using `rewrite_local [hinv]`. -/
example {P : PROP.{u}} (pre : P.Hom 5 5) (post : P.Hom 5 5) (g : P.Hom 2 2)
    (hinv : P.comp g g = P.id 2) :
    P.comp pre
      (P.comp (onWires P (wireEmb2 (0 : Fin 5) 3 (by decide)) g)
        (P.comp (onWires P (wireEmb2 (0 : Fin 5) 3 (by decide)) g) post)) =
      P.comp pre post := by
  rewrite_local [hinv]

/-- Example 2: Multi-step local simplification combining disjoint-wire commutation and
`rewrite_local` with two local gate identities on a 4-wire diagram. -/
example {P : PROP.{u}} (u : P.Hom 1 1) (v : P.Hom 2 2)
    (hu : P.comp u u = P.id 1) (hv : P.comp v v = P.id 2) :
    P.comp (onWires P (wireEmb1 (0 : Fin 4)) u)
      (P.comp (onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) v)
        (P.comp (onWires P (wireEmb1 (0 : Fin 4)) u)
          (onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) v))) = P.id 4 := by
  rw [onWires_disjoint_comm_assoc P (wireEmb2 (1 : Fin 4) 3 (by decide))
    (wireEmb1 (0 : Fin 4)) (by decide)]
  rewrite_local [hu, hv]

/-- Example 3: Overlapping 2-gate local rewrite lifted from a 3-wire window into a 5-wire diagram
via `onWires_comp_sub_eq` and `rewrite_local`. -/
example {P : PROP.{u}} (g₁ g₂ : P.Hom 2 2) (rhs : P.Hom 3 3)
    (hrel : P.comp (onWires P (wireEmb2 (0 : Fin 3) 1 (by decide)) g₁)
      (onWires P (wireEmb2 (1 : Fin 3) 2 (by decide)) g₂) = rhs) :
    P.comp (onWires P (wireEmb2 (2 : Fin 5) 0 (by decide)) g₁)
      (onWires P (wireEmb2 (0 : Fin 5) 4 (by decide)) g₂) =
    onWires P (wireEmb3 (2 : Fin 5) 0 4 (by decide) (by decide) (by decide)) rhs := by
  exact onWires_comp_sub_eq P
    (wireEmb3 (2 : Fin 5) 0 4 (by decide) (by decide) (by decide))
    (wireEmb2 (0 : Fin 3) 1 (by decide))
    (wireEmb2 (1 : Fin 3) 2 (by decide))
    (by intro j; fin_cases j <;> decide)
    (by intro j; fin_cases j <;> decide)
    hrel

/-- Example 4: Local wiring rewrite discharging the wire-permutation identity via `smc_wire`. -/
example {P : PROP.{u}} :
    onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) (P.comp (P.braid 1 1) (P.braid 1 1)) =
      onWires P (wireEmb2 (1 : Fin 4) 3 (by decide)) (P.id 2) := by
  rewrite_local

end Examples

end CoherenceTheorems

