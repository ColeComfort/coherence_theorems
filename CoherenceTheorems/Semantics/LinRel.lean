/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Basic.SelfDual
public import CoherenceTheorems.Coherence.PermPROP
public import CoherenceTheorems.Algebra.Frobenius
public import CoherenceTheorems.Algebra.SelfDualPROP
public import CoherenceTheorems.Semantics.CompletenessTransfer
public import CoherenceTheorems.Semantics.MatPROP

/-!
# The PROP of Linear Relations (`LinRelPROP`)

This file constructs the dagger self-dual compact closed PROP of linear relations over a
commutative ring `R`, following Bonchi–Sobociński–Zanasi (*Interacting Hopf Algebras*):

* `LinRelPROP R`:
  - `Hom m n := Submodule R ((Fin m → R) × (Fin n → R))`
  - `id n`: diagonal submodule `{(v, v)}`
  - `comp S₁ S₂`: relational composition `{(u, w) | ∃ v, (u, v) ∈ S₁ ∧ (v, w) ∈ S₂}`
  - `tensor S₁ S₂`: direct-sum product of linear relations via `Fin.castAdd` / `Fin.natAdd`
  - `braid m n`: graph of the wire-swapping isomorphism `finEquivBraid m n`
* `LinRelDaggerPROP R`: relational converse `{(w, v) | (v, w) ∈ S}`
* `SelfDualPROP (LinRelPROP R)` and `SelfDualDaggerPROP (LinRelDaggerPROP R)` via the diagonal cup
  `{((), (v, v))}` and cap `{((v, v), ())}` (inducing diamond-free `SelfDualCompactCategory` and
  `SelfDualDaggerCompactCategory` instances)
* `graphFunctor R : PROPFunctor (MatAddPROP R) (LinRelPROP R)` sending `A ↦ {(v, A *ᵥ v)}`
  (proved faithful!)
* `cographRel` (contravariant converse `{(A *ᵥ v, v)}`) and covariant
  `cographFunctor R : PROPFunctor (MatAddPROP R) (LinRelPROP R)` sending `A ↦ {(Aᵀ *ᵥ w, w)}`
  (proved faithful!)
* `LinRelDaggerPROP.copyFrob R` and `LinRelDaggerPROP.addFrob R`: the two canonical
  `SpecialCommDaggerFrobInPROP (LinRelDaggerPROP R)` structures (black copy/discard and white
  addition/zero) underlying Interacting Hopf Algebras `IH_R`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory Matrix

namespace CoherenceTheorems

section LinRelDefs

/-- Identity linear relation on `n` wires: the diagonal submodule `{(v, v)}`. -/
def linRelId (R : Type u) [CommRing R] (n : ℕ) :
    Submodule R ((Fin n → R) × (Fin n → R)) where
  carrier := {p | p.2 = p.1}
  zero_mem' := rfl
  add_mem' := by
    rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h₁ h₂
    change v₁ = u₁ at h₁
    change v₂ = u₂ at h₂
    change v₁ + v₂ = u₁ + u₂
    rw [h₁, h₂]
  smul_mem' := by
    rintro c ⟨u, v⟩ h
    change v = u at h
    change c • v = c • u
    rw [h]

@[simp]
theorem mem_linRelId {R : Type u} [CommRing R] {n : ℕ} {v w : Fin n → R} :
    (v, w) ∈ linRelId R n ↔ w = v :=
  Iff.rfl

/-- Relational composition of linear relations `S₁ : m ⟶ n` and `S₂ : n ⟶ k`. -/
def linRelComp {R : Type u} [CommRing R] {m n k : ℕ}
    (S₁ : Submodule R ((Fin m → R) × (Fin n → R)))
    (S₂ : Submodule R ((Fin n → R) × (Fin k → R))) :
    Submodule R ((Fin m → R) × (Fin k → R)) where
  carrier := {p | ∃ v : Fin n → R, (p.1, v) ∈ S₁ ∧ (v, p.2) ∈ S₂}
  zero_mem' := ⟨0, S₁.zero_mem, S₂.zero_mem⟩
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨v₁, h₁, h₁'⟩ ⟨v₂, h₂, h₂'⟩
    exact ⟨v₁ + v₂, S₁.add_mem h₁ h₂, S₂.add_mem h₁' h₂'⟩
  smul_mem' := by
    rintro c ⟨u, w⟩ ⟨v, h₁, h₂⟩
    exact ⟨c • v, S₁.smul_mem c h₁, S₂.smul_mem c h₂⟩

@[simp]
theorem mem_linRelComp {R : Type u} [CommRing R] {m n k : ℕ}
    {S₁ : Submodule R ((Fin m → R) × (Fin n → R))}
    {S₂ : Submodule R ((Fin n → R) × (Fin k → R))}
    {u : Fin m → R} {w : Fin k → R} :
    (u, w) ∈ linRelComp S₁ S₂ ↔ ∃ v : Fin n → R, (u, v) ∈ S₁ ∧ (v, w) ∈ S₂ :=
  Iff.rfl

/-- Direct-sum tensor product of linear relations `S₁ : m₁ ⟶ n₁` and `S₂ : m₂ ⟶ n₂`. -/
def linRelTensor {R : Type u} [CommRing R] {m₁ n₁ m₂ n₂ : ℕ}
    (S₁ : Submodule R ((Fin m₁ → R) × (Fin n₁ → R)))
    (S₂ : Submodule R ((Fin m₂ → R) × (Fin n₂ → R))) :
    Submodule R ((Fin (m₁ + m₂) → R) × (Fin (n₁ + n₂) → R)) where
  carrier := {p |
    (fun i => p.1 (Fin.castAdd m₂ i), fun i => p.2 (Fin.castAdd n₂ i)) ∈ S₁ ∧
    (fun j => p.1 (Fin.natAdd m₁ j), fun j => p.2 (Fin.natAdd n₁ j)) ∈ S₂}
  zero_mem' := ⟨S₁.zero_mem, S₂.zero_mem⟩
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    exact ⟨S₁.add_mem h₁ h₁', S₂.add_mem h₂ h₂'⟩
  smul_mem' := by
    rintro c ⟨u, w⟩ ⟨h₁, h₂⟩
    exact ⟨S₁.smul_mem c h₁, S₂.smul_mem c h₂⟩

@[simp]
theorem mem_linRelTensor {R : Type u} [CommRing R] {m₁ n₁ m₂ n₂ : ℕ}
    {S₁ : Submodule R ((Fin m₁ → R) × (Fin n₁ → R))}
    {S₂ : Submodule R ((Fin m₂ → R) × (Fin n₂ → R))}
    {u : Fin (m₁ + m₂) → R} {w : Fin (n₁ + n₂) → R} :
    (u, w) ∈ linRelTensor S₁ S₂ ↔
      ((fun i => u (Fin.castAdd m₂ i)), (fun i => w (Fin.castAdd n₂ i))) ∈ S₁ ∧
      ((fun j => u (Fin.natAdd m₁ j)), (fun j => w (Fin.natAdd n₁ j))) ∈ S₂ :=
  Iff.rfl

/-- Wire-swapping linear relation `m + n ⟶ n + m` (graph of `finEquivBraid m n`). -/
def linRelBraid (R : Type u) [CommRing R] (m n : ℕ) :
    Submodule R ((Fin (m + n) → R) × (Fin (n + m) → R)) where
  carrier := {p | ∀ x : Fin (m + n), p.2 (finEquivBraid m n x) = p.1 x}
  zero_mem' := fun _ => rfl
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h₁ h₂ x
    change ∀ y, w₁ (finEquivBraid m n y) = u₁ y at h₁
    change ∀ y, w₂ (finEquivBraid m n y) = u₂ y at h₂
    change w₁ (finEquivBraid m n x) + w₂ (finEquivBraid m n x) = u₁ x + u₂ x
    rw [h₁ x, h₂ x]
  smul_mem' := by
    rintro c ⟨u, w⟩ h x
    change ∀ y, w (finEquivBraid m n y) = u y at h
    change c • w (finEquivBraid m n x) = c • u x
    rw [h x]

@[simp]
theorem mem_linRelBraid {R : Type u} [CommRing R] {m n : ℕ}
    {u : Fin (m + n) → R} {w : Fin (n + m) → R} :
    (u, w) ∈ linRelBraid R m n ↔ ∀ x : Fin (m + n), w (finEquivBraid m n x) = u x :=
  Iff.rfl

/-- Relational converse (dagger) of a linear relation `S : m ⟶ n`. -/
def linRelConverse {R : Type u} [CommRing R] {m n : ℕ}
    (S : Submodule R ((Fin m → R) × (Fin n → R))) :
    Submodule R ((Fin n → R) × (Fin m → R)) where
  carrier := {p | (p.2, p.1) ∈ S}
  zero_mem' := S.zero_mem
  add_mem' := fun h₁ h₂ => S.add_mem h₁ h₂
  smul_mem' := fun c _ h => S.smul_mem c h

@[simp]
theorem mem_linRelConverse {R : Type u} [CommRing R] {m n : ℕ}
    {S : Submodule R ((Fin m → R) × (Fin n → R))}
    {v : Fin n → R} {u : Fin m → R} :
    (v, u) ∈ linRelConverse S ↔ (u, v) ∈ S :=
  Iff.rfl

@[simp]
theorem linRelConverse_converse {R : Type u} [CommRing R] {m n : ℕ}
    (S : Submodule R ((Fin m → R) × (Fin n → R))) :
    linRelConverse (linRelConverse S) = S := by
  apply Submodule.ext; rintro ⟨u, w⟩
  rfl

/-- Membership characterization of `homCast` on `Submodule R ((Fin m → R) × (Fin n → R))`. -/
theorem mem_homCast_linRel {R : Type u} [CommRing R] {m₁ m₂ n₁ n₂ : ℕ}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    (S : Submodule R ((Fin m₁ → R) × (Fin n₁ → R)))
    (u : Fin m₂ → R) (w : Fin n₂ → R) :
    (u, w) ∈ homCast (Hom := fun m n => Submodule R ((Fin m → R) × (Fin n → R))) hm hn S ↔
      ((fun i => u (Fin.cast hm i)), (fun j => w (Fin.cast hn j))) ∈ S := by
  subst hm; subst hn; rfl

end LinRelDefs

/-! ### `LinRelPROP` and `LinRelDaggerPROP` -/

/-- The PROP of linear relations over a commutative ring `R`. -/
def LinRelPROP (R : Type u) [CommRing R] : PROP.{u} where
  Hom m n := Submodule R ((Fin m → R) × (Fin n → R))
  id n := linRelId R n
  comp S₁ S₂ := linRelComp S₁ S₂
  tensor S₁ S₂ := linRelTensor S₁ S₂
  braid m n := linRelBraid R m n
  id_comp S := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp
  comp_id S := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp
  assoc S₁ S₂ S₃ := by
    apply Submodule.ext; rintro ⟨u, z⟩
    simp only [mem_linRelComp]
    constructor
    · rintro ⟨w, ⟨v, h₁, h₂⟩, h₃⟩; exact ⟨v, h₁, w, h₂, h₃⟩
    · rintro ⟨v, h₁, w, h₂, h₃⟩; exact ⟨w, ⟨v, h₁, h₂⟩, h₃⟩
  tensor_id m n := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp only [mem_linRelTensor, mem_linRelId]
    constructor
    · rintro ⟨h₁, h₂⟩
      funext x
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · exact congrFun h₁ i
      · exact congrFun h₂ j
    · rintro rfl; exact ⟨rfl, rfl⟩
  tensor_comp {m₁ n₁ k₁ m₂ n₂ k₂} f₁ g₁ f₂ g₂ := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp only [mem_linRelComp, mem_linRelTensor]
    constructor
    · rintro ⟨v, ⟨hf₁, hf₂⟩, ⟨hg₁, hg₂⟩⟩
      exact ⟨⟨fun i => v (Fin.castAdd n₂ i), hf₁, hg₁⟩,
        ⟨fun j => v (Fin.natAdd n₁ j), hf₂, hg₂⟩⟩
    · rintro ⟨⟨v₁, hf₁, hg₁⟩, ⟨v₂, hf₂, hg₂⟩⟩
      refine ⟨Fin.addCases v₁ v₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · simpa [Fin.addCases_left] using hf₁
      · simpa [Fin.addCases_right] using hf₂
      · simpa [Fin.addCases_left] using hg₁
      · simpa [Fin.addCases_right] using hg₂
  tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃} S₁ S₂ S₃ := by
    apply Submodule.ext; rintro ⟨u, w⟩
    rw [mem_homCast_linRel]
    simp only [mem_linRelTensor]
    have h1u : (fun i => u (Fin.cast (Nat.add_assoc m₁ m₂ m₃)
        (Fin.castAdd m₃ (Fin.castAdd m₂ i)))) = fun i => u (Fin.castAdd (m₂ + m₃) i) := by
      funext i; congr 1
    have h1w : (fun i => w (Fin.cast (Nat.add_assoc n₁ n₂ n₃)
        (Fin.castAdd n₃ (Fin.castAdd n₂ i)))) = fun i => w (Fin.castAdd (n₂ + n₃) i) := by
      funext i; congr 1
    have h2u : (fun j => u (Fin.cast (Nat.add_assoc m₁ m₂ m₃)
        (Fin.castAdd m₃ (Fin.natAdd m₁ j)))) =
        fun j => u (Fin.natAdd m₁ (Fin.castAdd m₃ j)) := by
      funext j; congr 1
    have h2w : (fun j => w (Fin.cast (Nat.add_assoc n₁ n₂ n₃)
        (Fin.castAdd n₃ (Fin.natAdd n₁ j)))) =
        fun j => w (Fin.natAdd n₁ (Fin.castAdd n₃ j)) := by
      funext j; congr 1
    have h3u : (fun k => u (Fin.cast (Nat.add_assoc m₁ m₂ m₃) (Fin.natAdd (m₁ + m₂) k))) =
        fun k => u (Fin.natAdd m₁ (Fin.natAdd m₂ k)) := by
      funext k; congr 1; apply Fin.ext; simp [Nat.add_assoc]
    have h3w : (fun k => w (Fin.cast (Nat.add_assoc n₁ n₂ n₃) (Fin.natAdd (n₁ + n₂) k))) =
        fun k => w (Fin.natAdd n₁ (Fin.natAdd n₂ k)) := by
      funext k; congr 1; apply Fin.ext; simp [Nat.add_assoc]
    rw [h1u, h1w, h2u, h2w, h3u, h3w, and_assoc]
  tensor_zero_left {m n} S := by
    apply Submodule.ext; rintro ⟨u, w⟩
    rw [mem_homCast_linRel]
    simp only [mem_linRelTensor, mem_linRelId]
    have h0 : (fun i : Fin 0 => w (Fin.cast (Nat.zero_add n) (Fin.castAdd n i))) =
        (fun i : Fin 0 => u (Fin.cast (Nat.zero_add m) (Fin.castAdd m i))) := by
      funext i; exact i.elim0
    have hu : (fun j => u (Fin.cast (Nat.zero_add m) (Fin.natAdd 0 j))) = u := by
      funext j; congr 1; apply Fin.ext; simp
    have hw : (fun j => w (Fin.cast (Nat.zero_add n) (Fin.natAdd 0 j))) = w := by
      funext j; congr 1; apply Fin.ext; simp
    rw [hu, hw]
    exact and_iff_right h0
  tensor_zero_right {m n} S := by
    apply Submodule.ext; rintro ⟨u, w⟩
    rw [mem_homCast_linRel]
    simp only [mem_linRelTensor, mem_linRelId]
    have h0 : (fun j : Fin 0 => w (Fin.cast (Nat.add_zero n) (Fin.natAdd n j))) =
        (fun j : Fin 0 => u (Fin.cast (Nat.add_zero m) (Fin.natAdd m j))) := by
      funext j; exact j.elim0
    have hu : (fun i => u (Fin.cast (Nat.add_zero m) (Fin.castAdd 0 i))) = u := by
      funext i; congr 1
    have hw : (fun i => w (Fin.cast (Nat.add_zero n) (Fin.castAdd 0 i))) = w := by
      funext i; congr 1
    rw [hu, hw]
    exact and_iff_left h0
  braid_natural {m₁ n₁ m₂ n₂} S₁ S₂ := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp only [mem_linRelComp, mem_linRelTensor, mem_linRelBraid]
    constructor
    · rintro ⟨v, ⟨h₁, h₂⟩, hbr⟩
      refine ⟨fun x => u ((finEquivBraid m₁ m₂).symm x), ?_, ?_, ?_⟩
      · intro x; simp
      · have hL : (fun i => u ((finEquivBraid m₁ m₂).symm (Fin.castAdd m₁ i))) =
            fun i => u (Fin.natAdd m₁ i) := by
          funext i; congr 1
          apply (finEquivBraid m₁ m₂).injective
          simp [finEquivBraid_apply_natAdd]
        have hW : (fun i => w (Fin.castAdd n₁ i)) = fun i => v (Fin.natAdd n₁ i) := by
          funext i
          simpa [finEquivBraid_apply_natAdd] using hbr (Fin.natAdd n₁ i)
        rw [hL, hW]; exact h₂
      · have hR : (fun j => u ((finEquivBraid m₁ m₂).symm (Fin.natAdd m₂ j))) =
            fun j => u (Fin.castAdd m₂ j) := by
          funext j; congr 1
          apply (finEquivBraid m₁ m₂).injective
          simp [finEquivBraid_apply_castAdd]
        have hW : (fun j => w (Fin.natAdd n₂ j)) = fun j => v (Fin.castAdd n₂ j) := by
          funext j
          simpa [finEquivBraid_apply_castAdd] using hbr (Fin.castAdd n₂ j)
        rw [hR, hW]; exact h₁
    · rintro ⟨v, hbr, h₂, h₁⟩
      refine ⟨fun x => w (finEquivBraid n₁ n₂ x), ⟨?_, ?_⟩, fun _ => rfl⟩
      · have hU : (fun i => v (Fin.natAdd m₂ i)) = fun i => u (Fin.castAdd m₂ i) := by
          funext i
          simpa [finEquivBraid_apply_castAdd] using hbr (Fin.castAdd m₂ i)
        have hW : (fun i => w (finEquivBraid n₁ n₂ (Fin.castAdd n₂ i))) =
            fun i => w (Fin.natAdd n₂ i) := by
          funext i; simp [finEquivBraid_apply_castAdd]
        rw [hW, ← hU]; exact h₁
      · have hU : (fun j => v (Fin.castAdd m₁ j)) = fun j => u (Fin.natAdd m₁ j) := by
          funext j
          simpa [finEquivBraid_apply_natAdd] using hbr (Fin.natAdd m₁ j)
        have hW : (fun j => w (finEquivBraid n₁ n₂ (Fin.natAdd n₁ j))) =
            fun j => w (Fin.castAdd n₁ j) := by
          funext j; simp [finEquivBraid_apply_natAdd]
        rw [hW, ← hU]; exact h₂
  braid_symm m n := by
    apply Submodule.ext; rintro ⟨u, w⟩
    simp only [mem_linRelComp, mem_linRelBraid, mem_linRelId]
    constructor
    · rintro ⟨v, h₁, h₂⟩
      funext x
      have hsymm : finEquivBraid n m (finEquivBraid m n x) = x :=
        congrArg (fun e : Fin (m + n) ≃ Fin (m + n) => e x) (PermPROP.braid_symm m n)
      calc
        w x = w (finEquivBraid n m (finEquivBraid m n x)) := by rw [hsymm]
        _ = v (finEquivBraid m n x) := h₂ _
        _ = u x := h₁ x
    · rintro rfl
      refine ⟨fun y => w ((finEquivBraid m n).symm y), fun x => by simp, ?_⟩
      intro y
      have hsymm : (finEquivBraid m n).symm y = finEquivBraid n m y := by
        apply (finEquivBraid m n).injective
        rw [Equiv.apply_symm_apply]
        have h := congrArg (fun e : Fin (n + m) ≃ Fin (n + m) => e y) (PermPROP.braid_symm n m)
        exact h.symm
      dsimp only
      rw [hsymm]
  braid_hexagon m n k := by
    apply Submodule.ext; rintro ⟨u, w⟩
    rw [mem_homCast_linRel]
    simp only [mem_linRelComp, mem_linRelTensor, mem_linRelBraid, mem_linRelId, mem_homCast_linRel]
    have hhex := PermPROP.braid_hexagon m n k
    have hhex_apply : ∀ x : Fin (m + n + k),
        Fin.cast (Nat.add_assoc n k m)
          (finEquivBraid m (n + k) (Fin.cast (Nat.add_assoc m n k) x)) =
          finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k)
            (Fin.cast (Nat.add_assoc n m k)
              (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k)) x)) := by
      intro x
      have h := congrArg (fun e : Fin (m + n + k) ≃ Fin (n + (k + m)) => e x) hhex
      simpa [PermPROP, homCast_finEquiv] using h
    constructor
    · intro hL
      refine ⟨fun y => u ((finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).symm y),
        ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro x
        dsimp only
        have heq : (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).symm
            (Fin.castAdd k (finEquivBraid m n x)) = Fin.castAdd k x := by
          apply (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).injective
          simp [finEquivTensor_apply_castAdd]
        rw [heq]
      · funext j
        dsimp only
        have heq : (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).symm
            (Fin.natAdd (n + m) j) = Fin.natAdd (m + n) j := by
          apply (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).injective
          simp [finEquivTensor_apply_natAdd]
        rw [heq]
      · funext i
        dsimp only
        let x0 : Fin (m + n + k) :=
          (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).symm
            (Fin.cast (Nat.add_assoc n m k).symm (Fin.castAdd (m + k) i))
        have h1 := hhex_apply x0
        have hx0 : finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k)) x0 =
            Fin.cast (Nat.add_assoc n m k).symm (Fin.castAdd (m + k) i) :=
          Equiv.apply_symm_apply _ _
        rw [hx0, Fin.cast_cast, Fin.cast_eq_self, finEquivTensor_apply_castAdd,
          Equiv.refl_apply] at h1
        have h2 := hL (Fin.cast (Nat.add_assoc m n k) x0)
        rw [h1] at h2
        simpa [x0] using h2
      · intro z
        dsimp only
        let x0 : Fin (m + n + k) :=
          (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k))).symm
            (Fin.cast (Nat.add_assoc n m k).symm (Fin.natAdd n z))
        have h1 := hhex_apply x0
        have hx0 : finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k)) x0 =
            Fin.cast (Nat.add_assoc n m k).symm (Fin.natAdd n z) :=
          Equiv.apply_symm_apply _ _
        rw [hx0, Fin.cast_cast, Fin.cast_eq_self, finEquivTensor_apply_natAdd] at h1
        have h2 := hL (Fin.cast (Nat.add_assoc m n k) x0)
        rw [h1] at h2
        simpa [x0] using h2
    · rintro ⟨v, ⟨hv₁, hv₂⟩, ⟨hw₁, hw₂⟩⟩ y
      let x : Fin (m + n + k) := Fin.cast (Nat.add_assoc m n k).symm y
      have hy : y = Fin.cast (Nat.add_assoc m n k) x := by simp [x]
      rw [hy, hhex_apply x]
      have hv_eq : ∀ z : Fin (m + n + k),
          v (finEquivTensor (finEquivBraid m n) (Equiv.refl (Fin k)) z) = u z := by
        intro z
        refine Fin.addCases (fun a => ?_) (fun b => ?_) z
        · rw [finEquivTensor_apply_castAdd]; exact hv₁ a
        · rw [finEquivTensor_apply_natAdd, Equiv.refl_apply]; exact congrFun hv₂ b
      have hw_eq : ∀ z : Fin (n + (m + k)),
          w (finEquivTensor (Equiv.refl (Fin n)) (finEquivBraid m k) z) =
            v (Fin.cast (Nat.add_assoc n m k).symm z) := by
        intro z
        refine Fin.addCases (fun a => ?_) (fun b => ?_) z
        · rw [finEquivTensor_apply_castAdd, Equiv.refl_apply]; exact congrFun hw₁ a
        · rw [finEquivTensor_apply_natAdd]; exact hw₂ b
      rw [hw_eq, Fin.cast_cast, Fin.cast_eq_self, hv_eq, Fin.cast_cast, Fin.cast_eq_self]

/-- The dagger PROP of linear relations (`dagger` = relational converse). -/
def LinRelDaggerPROP (R : Type u) [CommRing R] : DaggerPROP.{u} where
  toPROP := LinRelPROP R
  dagger S := linRelConverse S
  dagger_id n := by
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelConverse (linRelId R n) ↔ (u, w) ∈ linRelId R n
    simp [eq_comm]
  dagger_comp f g := by
    let f' : Submodule R ((Fin _ → R) × (Fin _ → R)) := f
    let g' : Submodule R ((Fin _ → R) × (Fin _ → R)) := g
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelConverse (linRelComp f' g') ↔
      (u, w) ∈ linRelComp (linRelConverse g') (linRelConverse f')
    simp [and_comm]
  dagger_dagger S := linRelConverse_converse S
  dagger_tensor f g := by
    let f' : Submodule R ((Fin _ → R) × (Fin _ → R)) := f
    let g' : Submodule R ((Fin _ → R) × (Fin _ → R)) := g
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelConverse (linRelTensor f' g') ↔
      (u, w) ∈ linRelTensor (linRelConverse f') (linRelConverse g')
    simp
  dagger_braid m n := by
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelConverse (linRelBraid R m n) ↔ (u, w) ∈ linRelBraid R n m
    simp only [mem_linRelConverse, mem_linRelBraid]
    have hinv₁ : ∀ x : Fin (m + n), finEquivBraid n m (finEquivBraid m n x) = x := fun x =>
      congrArg (fun e : Fin (m + n) ≃ Fin (m + n) => e x) (PermPROP.braid_symm m n)
    have hinv₂ : ∀ y : Fin (n + m), finEquivBraid m n (finEquivBraid n m y) = y := fun y =>
      congrArg (fun e : Fin (n + m) ≃ Fin (n + m) => e y) (PermPROP.braid_symm n m)
    constructor
    · intro h y
      have := h (finEquivBraid n m y)
      rw [hinv₂ y] at this
      exact this.symm
    · intro h x
      have := h (finEquivBraid m n x)
      rw [hinv₁ x] at this
      exact this.symm

/-! ### Self-Dual Dagger Compact Closed Structure on `LinRelPROP R` -/

section SelfDualLinRel

/-- Coerce a morphism in `(LinRelPROP R).Obj` explicitly to a `Submodule` for membership queries. -/
def linRelToSubmodule {R : Type u} [CommRing R] {X Y : (LinRelPROP R).Obj}
    (S : X ⟶ Y) : Submodule R ((Fin X.val → R) × (Fin Y.val → R)) :=
  S

/-- The diagonal cup `{((), (v, v))} : 0 ⟶ n + n` in `LinRelPROP R`. -/
def linRelCup (R : Type u) [CommRing R] (n : ℕ) :
    Submodule R ((Fin 0 → R) × (Fin (n + n) → R)) where
  carrier := {p | ∀ i : Fin n, p.2 (Fin.castAdd n i) = p.2 (Fin.natAdd n i)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    rintro ⟨_, w₁⟩ ⟨_, w₂⟩ h₁ h₂ i
    change ∀ j, w₁ (Fin.castAdd n j) = w₁ (Fin.natAdd n j) at h₁
    change ∀ j, w₂ (Fin.castAdd n j) = w₂ (Fin.natAdd n j) at h₂
    change w₁ (Fin.castAdd n i) + w₂ (Fin.castAdd n i) =
      w₁ (Fin.natAdd n i) + w₂ (Fin.natAdd n i)
    rw [h₁ i, h₂ i]
  smul_mem' := by
    rintro c ⟨_, w⟩ h i
    change ∀ j, w (Fin.castAdd n j) = w (Fin.natAdd n j) at h
    change c • w (Fin.castAdd n i) = c • w (Fin.natAdd n i)
    rw [h i]

/-- The diagonal cap `{((v, v), ())} : n + n ⟶ 0` in `LinRelPROP R`. -/
def linRelCap (R : Type u) [CommRing R] (n : ℕ) :
    Submodule R ((Fin (n + n) → R) × (Fin 0 → R)) where
  carrier := {p | ∀ i : Fin n, p.1 (Fin.castAdd n i) = p.1 (Fin.natAdd n i)}
  zero_mem' := fun _ => rfl
  add_mem' := by
    rintro ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ i
    change ∀ j, v₁ (Fin.castAdd n j) = v₁ (Fin.natAdd n j) at h₁
    change ∀ j, v₂ (Fin.castAdd n j) = v₂ (Fin.natAdd n j) at h₂
    change v₁ (Fin.castAdd n i) + v₂ (Fin.castAdd n i) =
      v₁ (Fin.natAdd n i) + v₂ (Fin.natAdd n i)
    rw [h₁ i, h₂ i]
  smul_mem' := by
    rintro c ⟨v, _⟩ h i
    change ∀ j, v (Fin.castAdd n j) = v (Fin.natAdd n j) at h
    change c • v (Fin.castAdd n i) = c • v (Fin.natAdd n i)
    rw [h i]

@[simp]
theorem mem_linRelCup {R : Type u} [CommRing R] {n : ℕ} {u : Fin 0 → R} {w : Fin (n + n) → R} :
    (u, w) ∈ linRelCup R n ↔ ∀ i : Fin n, w (Fin.castAdd n i) = w (Fin.natAdd n i) :=
  Iff.rfl

@[simp]
theorem mem_linRelCap {R : Type u} [CommRing R] {n : ℕ} {v : Fin (n + n) → R} {u : Fin 0 → R} :
    (v, u) ∈ linRelCap R n ↔ ∀ i : Fin n, v (Fin.castAdd n i) = v (Fin.natAdd n i) :=
  Iff.rfl

/-- Membership characterization of `eqToHom` in `(LinRelPROP R).Obj`. -/
theorem mem_linRel_eqToHom {R : Type u} [CommRing R] {X Y : (LinRelPROP R).Obj} (h : X = Y)
    (u : Fin X.val → R) (w : Fin Y.val → R) :
    (u, w) ∈ linRelToSubmodule (eqToHom h) ↔
      ∀ i : Fin Y.val, w i = u (Fin.cast (congrArg PROP.Obj.val h.symm) i) := by
  subst h
  rw [eqToHom_refl]
  change (u, w) ∈ linRelId R X.val ↔ ∀ i : Fin X.val, w i = u i
  rw [mem_linRelId, funext_iff]

/-- Direct `SelfDualCompactCategory` structure on `(LinRelPROP R).Obj` via `linRelCup` and
`linRelCap` (kept as a non-instance `def` so `SelfDualPROP.toSelfDualCompactCategory` provides
the unique diamond-free instance). -/
@[instance_reducible]
def instSelfDualCompactLinRel (R : Type u) [CommRing R] :
    SelfDualCompactCategory (LinRelPROP R).Obj where
  cup X := linRelCup R X.val
  cap X := linRelCap R X.val
  cup_cap X := by
    cases X with | mk n =>
    rw [← Category.assoc]
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelComp
        (linRelComp (linRelTensor (linRelId R n) (linRelCup R n))
          (linRelToSubmodule
            (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc n n n)).symm)))
        (linRelTensor (linRelCap R n) (linRelId R n)) ↔
      (u, w) ∈ linRelToSubmodule
        ((ρ_ (⟨n⟩ : (LinRelPROP R).Obj)).hom ≫ (λ_ (⟨n⟩ : (LinRelPROP R).Obj)).inv)
    have hRHS : (u, w) ∈ linRelToSubmodule
        ((ρ_ (⟨n⟩ : (LinRelPROP R).Obj)).hom ≫ (λ_ (⟨n⟩ : (LinRelPROP R).Obj)).inv) ↔
        ∀ i : Fin n, w (Fin.natAdd 0 i) = u (Fin.castAdd 0 i) := by
      simp only [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_trans, mem_linRel_eqToHom]
      constructor
      · intro h i
        simpa using h (Fin.natAdd 0 i)
      · intro h j
        have hj : j = Fin.natAdd 0 (Fin.cast (Nat.zero_add n) j) := by
          apply Fin.ext; simp
        rw [hj]
        simpa using h (Fin.cast (Nat.zero_add n) j)
    rw [hRHS]
    simp only [mem_linRelComp, mem_linRelTensor, mem_linRelId, mem_linRelCup, mem_linRelCap]
    constructor
    · rintro ⟨z, ⟨y, ⟨hy1, hy2⟩, hyz⟩, ⟨hz1, hz2⟩⟩ i
      have hyz' := (mem_linRel_eqToHom
        (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc n n n)).symm y z).mp hyz
      have h1 : w (Fin.natAdd 0 i) = z (Fin.natAdd (n + n) i) := congrFun hz2 i
      have h2 : z (Fin.natAdd (n + n) i) = y (Fin.natAdd n (Fin.natAdd n i)) := by
        have hc : Fin.cast (Nat.add_assoc n n n) (Fin.natAdd (n + n) i) =
            Fin.natAdd n (Fin.natAdd n i) := by apply Fin.ext; simp; omega
        simpa [hc] using hyz' (Fin.natAdd (n + n) i)
      have h3 : y (Fin.natAdd n (Fin.castAdd n i)) = y (Fin.natAdd n (Fin.natAdd n i)) := hy2 i
      have h4 : z (Fin.castAdd n (Fin.natAdd n i)) = y (Fin.natAdd n (Fin.castAdd n i)) := by
        have hc : Fin.cast (Nat.add_assoc n n n) (Fin.castAdd n (Fin.natAdd n i)) =
            Fin.natAdd n (Fin.castAdd n i) := by apply Fin.ext; simp; omega
        rw [← hc]
        exact hyz' (Fin.castAdd n (Fin.natAdd n i))
      have h5 : z (Fin.castAdd n (Fin.castAdd n i)) = z (Fin.castAdd n (Fin.natAdd n i)) := hz1 i
      have h6 : z (Fin.castAdd n (Fin.castAdd n i)) = y (Fin.castAdd (n + n) i) := by
        have hc : Fin.cast (Nat.add_assoc n n n) (Fin.castAdd n (Fin.castAdd n i)) =
            Fin.castAdd (n + n) i := by apply Fin.ext; simp
        rw [← hc]
        exact hyz' (Fin.castAdd n (Fin.castAdd n i))
      have h7 : y (Fin.castAdd (n + n) i) = u (Fin.castAdd 0 i) := congrFun hy1 i
      rw [h1, h2, ← h3, ← h4, ← h5, h6, h7]
    · intro h
      let v : Fin n → R := fun i => u (Fin.castAdd 0 i)
      let y : Fin (n + (n + n)) → R := Fin.addCases v (Fin.addCases v v)
      let z : Fin ((n + n) + n) → R := fun x => y (Fin.cast (Nat.add_assoc n n n) x)
      refine ⟨z, ⟨y, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
      · funext i; simp only [y, v, Fin.addCases_left]
      · intro i; simp only [y, Fin.addCases_right, Fin.addCases_left]
      · rw [mem_linRel_eqToHom]; intro _; rfl
      · intro i
        have hc1 : Fin.cast (Nat.add_assoc n n n) (Fin.castAdd n (Fin.castAdd n i)) =
            Fin.castAdd (n + n) i := by apply Fin.ext; simp
        have hc2 : Fin.cast (Nat.add_assoc n n n) (Fin.castAdd n (Fin.natAdd n i)) =
            Fin.natAdd n (Fin.castAdd n i) := by apply Fin.ext; simp; omega
        simp only [z, hc1, hc2, y, Fin.addCases_left, Fin.addCases_right]
      · funext i
        have hc : Fin.cast (Nat.add_assoc n n n) (Fin.natAdd (n + n) i) =
            Fin.natAdd n (Fin.natAdd n i) := by apply Fin.ext; simp; omega
        simp only [z, hc, y, Fin.addCases_right, v]
        exact h i
  cap_cup X := by
    cases X with | mk n =>
    rw [← Category.assoc]
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelComp
        (linRelComp (linRelTensor (linRelCup R n) (linRelId R n))
          (linRelToSubmodule (eqToHom (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc n n n)))))
        (linRelTensor (linRelId R n) (linRelCap R n)) ↔
      (u, w) ∈ linRelToSubmodule
        ((λ_ (⟨n⟩ : (LinRelPROP R).Obj)).hom ≫ (ρ_ (⟨n⟩ : (LinRelPROP R).Obj)).inv)
    have hRHS : (u, w) ∈ linRelToSubmodule
        ((λ_ (⟨n⟩ : (LinRelPROP R).Obj)).hom ≫ (ρ_ (⟨n⟩ : (LinRelPROP R).Obj)).inv) ↔
        ∀ i : Fin n, w (Fin.castAdd 0 i) = u (Fin.natAdd 0 i) := by
      simp only [PROP.rightUnitor_eqToIso, PROP.leftUnitor_eqToIso, eqToIso.hom, eqToIso.inv,
        eqToHom_trans, mem_linRel_eqToHom]
      constructor
      · intro h i
        simpa using h (Fin.castAdd 0 i)
      · intro h j
        have hj : j = Fin.castAdd 0 (Fin.cast (Nat.add_zero n) j) := by
          apply Fin.ext; simp
        rw [hj]
        simpa using h (Fin.cast (Nat.add_zero n) j)
    rw [hRHS]
    simp only [mem_linRelComp, mem_linRelTensor, mem_linRelId, mem_linRelCup, mem_linRelCap]
    constructor
    · rintro ⟨z, ⟨y, ⟨hy1, hy2⟩, hyz⟩, ⟨hz1, hz2⟩⟩ i
      have hyz' := (mem_linRel_eqToHom
        (PROP.obj_ext (LinRelPROP R) (Nat.add_assoc n n n)) y z).mp hyz
      have h1 : w (Fin.castAdd 0 i) = z (Fin.castAdd (n + n) i) := congrFun hz1 i
      have h2 : z (Fin.castAdd (n + n) i) = y (Fin.castAdd n (Fin.castAdd n i)) := by
        have hc : Fin.cast (Nat.add_assoc n n n).symm (Fin.castAdd (n + n) i) =
            Fin.castAdd n (Fin.castAdd n i) := by apply Fin.ext; simp
        rw [← hc]
        exact hyz' (Fin.castAdd (n + n) i)
      have h3 : y (Fin.castAdd n (Fin.castAdd n i)) = y (Fin.castAdd n (Fin.natAdd n i)) := hy1 i
      have h4 : z (Fin.natAdd n (Fin.castAdd n i)) = y (Fin.castAdd n (Fin.natAdd n i)) := by
        have hc : Fin.cast (Nat.add_assoc n n n).symm (Fin.natAdd n (Fin.castAdd n i)) =
            Fin.castAdd n (Fin.natAdd n i) := by apply Fin.ext; simp
        rw [← hc]
        exact hyz' (Fin.natAdd n (Fin.castAdd n i))
      have h5 : z (Fin.natAdd n (Fin.castAdd n i)) = z (Fin.natAdd n (Fin.natAdd n i)) := hz2 i
      have h6 : z (Fin.natAdd n (Fin.natAdd n i)) = y (Fin.natAdd (n + n) i) := by
        have hc : Fin.cast (Nat.add_assoc n n n).symm (Fin.natAdd n (Fin.natAdd n i)) =
            Fin.natAdd (n + n) i := by apply Fin.ext; simp; omega
        rw [← hc]
        exact hyz' (Fin.natAdd n (Fin.natAdd n i))
      have h7 : y (Fin.natAdd (n + n) i) = u (Fin.natAdd 0 i) := congrFun hy2 i
      rw [h1, h2, h3, ← h4, h5, h6, h7]
    · intro h
      let v : Fin n → R := fun i => u (Fin.natAdd 0 i)
      let y : Fin ((n + n) + n) → R := Fin.addCases (Fin.addCases v v) v
      let z : Fin (n + (n + n)) → R := fun x => y (Fin.cast (Nat.add_assoc n n n).symm x)
      refine ⟨z, ⟨y, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩
      · intro i; simp only [y, Fin.addCases_left, Fin.addCases_right]
      · funext i; simp only [y, v, Fin.addCases_right]
      · rw [mem_linRel_eqToHom]; intro _; rfl
      · funext i
        have hc : Fin.cast (Nat.add_assoc n n n).symm (Fin.castAdd (n + n) i) =
            Fin.castAdd n (Fin.castAdd n i) := by apply Fin.ext; simp
        simp only [z, hc, y, Fin.addCases_left, v]
        exact h i
      · intro i
        have hc1 : Fin.cast (Nat.add_assoc n n n).symm (Fin.natAdd n (Fin.castAdd n i)) =
            Fin.castAdd n (Fin.natAdd n i) := by apply Fin.ext; simp
        have hc2 : Fin.cast (Nat.add_assoc n n n).symm (Fin.natAdd n (Fin.natAdd n i)) =
            Fin.natAdd (n + n) i := by apply Fin.ext; simp; omega
        simp only [z, hc1, hc2, y, Fin.addCases_left, Fin.addCases_right]
  cup_symm X := by
    cases X with | mk n =>
    apply Submodule.ext; rintro ⟨u, w⟩
    change (u, w) ∈ linRelComp (linRelCup R n) (linRelBraid R n n) ↔ (u, w) ∈ linRelCup R n
    simp only [mem_linRelComp, mem_linRelCup, mem_linRelBraid]
    constructor
    · rintro ⟨v, hv, hbr⟩ i
      have h1 := hbr (Fin.natAdd n i)
      rw [finEquivBraid_apply_natAdd] at h1
      have h2 := hbr (Fin.castAdd n i)
      rw [finEquivBraid_apply_castAdd] at h2
      change w (Fin.castAdd n i) = w (Fin.natAdd n i)
      rw [h1, h2, hv i]
    · intro hw
      refine ⟨fun x => w (finEquivBraid n n x), ?_, fun _ => rfl⟩
      intro i
      simp only [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
      exact (hw i).symm

/-- Canonical `SelfDualPROP` instance on `LinRelPROP R` with diagonal cup `linRelCup R 1` and
cap `linRelCap R 1`. -/
instance LinRelPROP.instSelfDualPROP (R : Type u) [CommRing R] :
    SelfDualPROP (LinRelPROP R) :=
  @SelfDualPROP.ofObj (LinRelPROP R) (instSelfDualCompactLinRel R)

/-- Canonical `SelfDualPROP` instance on `(LinRelDaggerPROP R).toPROP`. -/
instance LinRelDaggerPROP.instSelfDualPROP (R : Type u) [CommRing R] :
    SelfDualPROP (LinRelDaggerPROP R).toPROP :=
  LinRelPROP.instSelfDualPROP R

/-- Canonical `SelfDualDaggerPROP` instance on `LinRelDaggerPROP R`. -/
instance LinRelDaggerPROP.instSelfDualDaggerPROP (R : Type u) [CommRing R] :
    SelfDualDaggerPROP (LinRelDaggerPROP R) where
  dagger_cup := by
    apply Submodule.ext; rintro ⟨v, u⟩
    change (v, u) ∈ linRelConverse (linRelCup R 1) ↔ (v, u) ∈ linRelCap R 1
    rfl

end SelfDualLinRel

/-! ### Graph and Cograph Functors `MatAddPROP R ⟶ LinRelPROP R` -/

section GraphCograph

/-- The linear graph `{(v, A *ᵥ v)}` of an `n × m` matrix `A` as a linear relation `m ⟶ n`. -/
def graphRel {R : Type u} [CommRing R] {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    Submodule R ((Fin m → R) × (Fin n → R)) where
  carrier := {p | p.2 = A.mulVec p.1}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ h₁ h₂
    change w₁ = A.mulVec u₁ at h₁
    change w₂ = A.mulVec u₂ at h₂
    change w₁ + w₂ = A.mulVec (u₁ + u₂)
    rw [Matrix.mulVec_add, h₁, h₂]
  smul_mem' := by
    rintro c ⟨u, w⟩ h
    change w = A.mulVec u at h
    change c • w = A.mulVec (c • u)
    rw [Matrix.mulVec_smul, h]

@[simp]
theorem mem_graphRel {R : Type u} [CommRing R] {m n : ℕ} {A : Matrix (Fin n) (Fin m) R}
    {u : Fin m → R} {w : Fin n → R} :
    (u, w) ∈ graphRel A ↔ w = A.mulVec u :=
  Iff.rfl

/-- The relational cograph `{(A *ᵥ v, v)} = (graphRel A)†` of an `n × m` matrix `A`,
as a linear relation `n ⟶ m`. -/
def cographRel {R : Type u} [CommRing R] {m n : ℕ} (A : Matrix (Fin n) (Fin m) R) :
    Submodule R ((Fin n → R) × (Fin m → R)) :=
  linRelConverse (graphRel A)

@[simp]
theorem mem_cographRel {R : Type u} [CommRing R] {m n : ℕ} {A : Matrix (Fin n) (Fin m) R}
    {w : Fin n → R} {u : Fin m → R} :
    (w, u) ∈ cographRel A ↔ w = A.mulVec u :=
  Iff.rfl

theorem graphRel_id {R : Type u} [CommRing R] (n : ℕ) :
    graphRel (1 : Matrix (Fin n) (Fin n) R) = linRelId R n := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp

theorem graphRel_mul {R : Type u} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin k) (Fin n) R) :
    graphRel (B * A) = linRelComp (graphRel A) (graphRel B) := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_graphRel, mem_linRelComp]
  constructor
  · intro h
    exact ⟨A.mulVec u, rfl, by rw [h, Matrix.mulVec_mulVec]⟩
  · rintro ⟨v, rfl, rfl⟩
    rw [Matrix.mulVec_mulVec]

theorem cographRel_mul {R : Type u} [CommRing R] {m n k : ℕ}
    (A : Matrix (Fin n) (Fin m) R) (B : Matrix (Fin k) (Fin n) R) :
    cographRel (B * A) = linRelComp (cographRel B) (cographRel A) := by
  unfold cographRel
  rw [graphRel_mul]
  exact (LinRelDaggerPROP R).dagger_comp (graphRel A) (graphRel B)

theorem graphRel_addTensor {R : Type u} [CommRing R] {m₁ n₁ m₂ n₂ : ℕ}
    (A : Matrix (Fin n₁) (Fin m₁) R) (B : Matrix (Fin n₂) (Fin m₂) R) :
    graphRel (addTensor A B) = linRelTensor (graphRel A) (graphRel B) := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_graphRel, mem_linRelTensor]
  have hmul : ∀ (i : Fin (n₁ + n₂)),
      (addTensor A B).mulVec u i =
        Fin.addCases
          (A.mulVec (fun j => u (Fin.castAdd m₂ j)))
          (B.mulVec (fun j => u (Fin.natAdd m₁ j))) i := by
    intro i
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · rw [Fin.addCases_left, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Fin.sum_univ_add]
      simp [addTensor_apply_castAdd_castAdd, addTensor_apply_castAdd_natAdd]
    · rw [Fin.addCases_right, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct,
        Fin.sum_univ_add]
      simp [addTensor_apply_natAdd_castAdd, addTensor_apply_natAdd_natAdd]
  constructor
  · intro h
    constructor
    · funext i₁
      rw [h, hmul (Fin.castAdd n₂ i₁), Fin.addCases_left]
    · funext i₂
      rw [h, hmul (Fin.natAdd n₁ i₂), Fin.addCases_right]
  · rintro ⟨h₁, h₂⟩
    funext i
    rw [hmul i]
    refine Fin.addCases (fun i₁ => ?_) (fun i₂ => ?_) i
    · rw [Fin.addCases_left]; exact congrFun h₁ i₁
    · rw [Fin.addCases_right]; exact congrFun h₂ i₂

theorem graphRel_addBraid {R : Type u} [CommRing R] (m n : ℕ) :
    graphRel (addBraid R m n) = linRelBraid R m n := by
  apply Submodule.ext; rintro ⟨u, w⟩
  simp only [mem_graphRel, mem_linRelBraid]
  have hmul : ∀ y : Fin (n + m),
      (addBraid R m n).mulVec u y = u ((finEquivBraid m n).symm y) := by
    intro y
    rw [Matrix.mulVec, dotProduct]
    have h : ∀ x : Fin (m + n), addBraid R m n y x * u x =
        if x = (finEquivBraid m n).symm y then u x else 0 := by
      intro x
      simp only [addBraid, permMatrix_apply]
      by_cases hx : x = (finEquivBraid m n).symm y
      · subst hx; simp
      · have hy : y ≠ finEquivBraid m n x := fun heq =>
          hx ((finEquivBraid m n).symm_apply_eq.mpr heq).symm
        simp [hx, hy]
    simp [h]
  constructor
  · intro h x
    rw [h, hmul, Equiv.symm_apply_apply]
  · intro h
    funext y
    rw [hmul]
    simpa using h ((finEquivBraid m n).symm y)

/-- The canonical graph PROP functor `MatAddPROP R ⟶ LinRelPROP R`, sending a matrix `A` to
its linear graph `{(v, A *ᵥ v)}`. -/
def graphFunctor (R : Type u) [CommRing R] :
    PROPFunctor (MatAddPROP R) (LinRelPROP R) where
  map A := graphRel A
  map_id n := graphRel_id n
  map_comp f g := graphRel_mul f g
  map_tensor f g := graphRel_addTensor f g
  map_braid m n := graphRel_addBraid m n

/-- `graphFunctor R` is **faithful**: distinct matrices have distinct linear graphs. -/
theorem graphFunctor_isFaithful (R : Type u) [CommRing R] :
    (graphFunctor R).IsFaithful := by
  intro m n A B hAB
  let A' : Matrix (Fin n) (Fin m) R := A
  let B' : Matrix (Fin n) (Fin m) R := B
  have hAB' : graphRel A' = graphRel B' := hAB
  have hEq : A' = B' := by
    apply Matrix.ext; intro i j
    have hmem : (Pi.single j (1 : R), A'.mulVec (Pi.single j 1)) ∈ graphRel B' := by
      rw [← hAB']
      exact rfl
    rw [mem_graphRel] at hmem
    have hi := congrFun hmem i
    simpa [Matrix.mulVec_single] using hi
  exact hEq

/-- The canonical covariant cograph PROP functor `MatAddPROP R ⟶ LinRelPROP R`, sending an
`n × m` matrix `A` to the cograph of its transpose `{(Aᵀ *ᵥ w, w)} = (graphRel Aᵀ)†`. -/
def cographFunctor (R : Type u) [CommRing R] :
    PROPFunctor (MatAddPROP R) (LinRelPROP R) where
  map A := cographRel Aᵀ
  map_id n := by
    change cographRel (1 : Matrix (Fin n) (Fin n) R)ᵀ = linRelId R n
    rw [Matrix.transpose_one, cographRel, graphRel_id]
    exact (LinRelDaggerPROP R).dagger_id n
  map_comp f g := by
    let f' : Matrix (Fin _) (Fin _) R := f
    let g' : Matrix (Fin _) (Fin _) R := g
    change cographRel (g' * f')ᵀ = linRelComp (cographRel f'ᵀ) (cographRel g'ᵀ)
    rw [Matrix.transpose_mul, cographRel_mul]
  map_tensor f g := by
    let f' : Matrix (Fin _) (Fin _) R := f
    let g' : Matrix (Fin _) (Fin _) R := g
    change cographRel (addTensor f' g')ᵀ = linRelTensor (cographRel f'ᵀ) (cographRel g'ᵀ)
    have ht : (addTensor f' g')ᵀ = addTensor f'ᵀ g'ᵀ :=
      (MatAddTransposeDaggerPROP R).dagger_tensor f' g'
    rw [ht, cographRel, graphRel_addTensor]
    exact (LinRelDaggerPROP R).dagger_tensor (graphRel f'ᵀ) (graphRel g'ᵀ)
  map_braid m n := by
    change cographRel (addBraid R m n)ᵀ = linRelBraid R m n
    have hb : (addBraid R m n)ᵀ = addBraid R n m :=
      (MatAddTransposeDaggerPROP R).dagger_braid m n
    rw [hb, cographRel, graphRel_addBraid]
    exact (LinRelDaggerPROP R).dagger_braid n m

/-- `cographFunctor R` is **faithful**: distinct matrices have distinct transpose-cographs. -/
theorem cographFunctor_isFaithful (R : Type u) [CommRing R] :
    (cographFunctor R).IsFaithful := by
  intro m n A B hAB
  let A' : Matrix (Fin n) (Fin m) R := A
  let B' : Matrix (Fin n) (Fin m) R := B
  have hAB' : cographRel A'ᵀ = cographRel B'ᵀ := hAB
  have hT : graphRel A'ᵀ = graphRel B'ᵀ := by
    have h := congrArg linRelConverse hAB'
    simpa [cographRel] using h
  have hAt : A'ᵀ = B'ᵀ := graphFunctor_isFaithful R hT
  have hEq : A' = B' := by
    have h := congrArg Matrix.transpose hAt
    simpa using h
  exact hEq

end GraphCograph

/-! ### Canonical Special Commutative Dagger Frobenius Algebras in `LinRelDaggerPROP R` -/

section FrobeniusAlgebras

private theorem mem_copyMul {R : Type u} [CommRing R] {u : Fin 2 → R} {w : Fin 1 → R} :
    (u, w) ∈ cographRel (addMul R)ᵀ ↔ u 0 = w 0 ∧ u 1 = w 0 := by
  rw [mem_cographRel]
  constructor
  · intro h
    exact ⟨by simpa [addMul, Matrix.mulVec, dotProduct] using congrFun h 0,
      by simpa [addMul, Matrix.mulVec, dotProduct] using congrFun h 1⟩
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · simpa [addMul, Matrix.mulVec, dotProduct] using h0
    · simpa [addMul, Matrix.mulVec, dotProduct] using h1

private theorem mem_addMul_graph {R : Type u} [CommRing R] {u : Fin 2 → R} {w : Fin 1 → R} :
    (u, w) ∈ graphRel (addMul R) ↔ w 0 = u 0 + u 1 := by
  rw [mem_graphRel]
  constructor
  · intro h
    simpa [addMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · intro h
    funext i
    fin_cases i
    simpa [addMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h

/-- The canonical **"black" (copy/discard)** special commutative dagger Frobenius algebra in
`LinRelDaggerPROP R`:
* `μ : 2 ⟶ 1` equates `(x, x) ↦ x` (`cographRel (addComul R)`)
* `η : 0 ⟶ 1` introduces any `() ↦ x` (`cographRel (addCounit R)`)
* `δ = μ† : 1 ⟶ 2` copies `x ↦ (x, x)` (`graphRel (addComul R)`)
* `ε = η† : 1 ⟶ 0` discards `x ↦ ()` (`graphRel (addCounit R)`). -/
def LinRelDaggerPROP.copyFrob (R : Type u) [CommRing R] :
    SpecialCommDaggerFrobInPROP (LinRelDaggerPROP R) :=
  SpecialCommDaggerFrobInPROP.ofCommMon
    ((MatAddPROP.commMon R).map (cographFunctor R))
    (by
      apply Submodule.ext; rintro ⟨u, w⟩
      change (u, w) ∈ linRelComp (n := 3)
          (linRelTensor (linRelConverse (cographRel (addMul R)ᵀ)) (linRelId R 1))
          (linRelTensor (linRelId R 1) (cographRel (addMul R)ᵀ)) ↔
        (u, w) ∈ linRelComp (cographRel (addMul R)ᵀ) (linRelConverse (cographRel (addMul R)ᵀ))
      rw [mem_linRelComp, mem_linRelComp]
      have hL : ∀ v : Fin 3 → R,
          ((u, v) ∈ linRelTensor (linRelConverse (cographRel (addMul R)ᵀ)) (linRelId R 1) ∧
            (v, w) ∈ linRelTensor (linRelId R 1) (cographRel (addMul R)ᵀ)) ↔
          ((v 0 = u 0 ∧ v 1 = u 0) ∧ v 2 = u 1) ∧ (w 0 = v 0 ∧ (v 1 = w 1 ∧ v 2 = w 1)) := by
        intro v
        refine and_congr ?_ ?_
        · change ((fun i => u (Fin.castAdd 1 i)), (fun i => v (Fin.castAdd 1 i))) ∈
              linRelConverse (cographRel (addMul R)ᵀ) ∧
            ((fun j => u (Fin.natAdd 1 j)), (fun j => v (Fin.natAdd 2 j))) ∈ linRelId R 1 ↔ _
          rw [mem_linRelConverse, mem_copyMul, mem_linRelId, funext_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 0⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun i => by fin_cases i; exact h2⟩⟩
        · change ((fun i => v (Fin.castAdd 2 i)), (fun i => w (Fin.castAdd 1 i))) ∈ linRelId R 1 ∧
            ((fun j => v (Fin.natAdd 1 j)), (fun j => w (Fin.natAdd 1 j))) ∈
              cographRel (addMul R)ᵀ ↔ _
          rw [mem_linRelId, funext_iff, mem_copyMul]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1 0, h2⟩,
            fun ⟨h1, h2⟩ => ⟨fun i => by fin_cases i; exact h1, h2⟩⟩
      simp_rw [hL, mem_linRelConverse, mem_copyMul]
      constructor
      · rintro ⟨v, ⟨⟨hv0, hv1⟩, hv2⟩, ⟨hw0, hw10, hw11⟩⟩
        refine ⟨fun _ => u 0, ⟨rfl, ?_⟩, ⟨?_, ?_⟩⟩
        · exact hv2.symm.trans (hw11.trans (hw10.symm.trans hv1))
        · exact hw0.trans hv0
        · exact hw10.symm.trans hv1
      · rintro ⟨v', ⟨hu0, hu1⟩, ⟨hw0, hw1⟩⟩
        exact ⟨fun _ => v' 0, ⟨⟨hu0.symm, hu0.symm⟩, hu1.symm⟩, ⟨hw0, hw1.symm, hw1.symm⟩⟩)
    (by
      apply Submodule.ext; rintro ⟨u, w⟩
      change (u, w) ∈ linRelComp (linRelConverse (cographRel (addMul R)ᵀ))
          (cographRel (addMul R)ᵀ) ↔
        (u, w) ∈ linRelId R 1
      simp only [mem_linRelComp, mem_linRelConverse, mem_linRelId, mem_copyMul]
      constructor
      · rintro ⟨v, ⟨hv0, _⟩, ⟨hw0, _⟩⟩
        funext i; fin_cases i
        exact hw0.symm.trans hv0
      · rintro rfl
        exact ⟨fun _ => w 0, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)

/-- The canonical **"white" (addition/zero)** special commutative dagger Frobenius algebra in
`LinRelDaggerPROP R`:
* `μ : 2 ⟶ 1` adds `(x, y) ↦ x + y` (`graphRel (addMul R)`)
* `η : 0 ⟶ 1` introduces zero `() ↦ 0` (`graphRel (addUnit R)`)
* `δ = μ† : 1 ⟶ 2` splits `z ↦ (x, y)` with `x + y = z` (`cographRel (addMul R)`)
* `ε = η† : 1 ⟶ 0` tests zero `0 ↦ ()` (`cographRel (addUnit R)`). -/
def LinRelDaggerPROP.addFrob (R : Type u) [CommRing R] :
    SpecialCommDaggerFrobInPROP (LinRelDaggerPROP R) :=
  SpecialCommDaggerFrobInPROP.ofCommMon
    ((MatAddPROP.commMon R).map (graphFunctor R))
    (by
      apply Submodule.ext; rintro ⟨u, w⟩
      change (u, w) ∈ linRelComp (n := 3)
          (linRelTensor (linRelConverse (graphRel (addMul R))) (linRelId R 1))
          (linRelTensor (linRelId R 1) (graphRel (addMul R))) ↔
        (u, w) ∈ linRelComp (graphRel (addMul R)) (linRelConverse (graphRel (addMul R)))
      rw [mem_linRelComp, mem_linRelComp]
      have hL : ∀ v : Fin 3 → R,
          ((u, v) ∈ linRelTensor (linRelConverse (graphRel (addMul R))) (linRelId R 1) ∧
            (v, w) ∈ linRelTensor (linRelId R 1) (graphRel (addMul R))) ↔
          (u 0 = v 0 + v 1 ∧ v 2 = u 1) ∧ (w 0 = v 0 ∧ w 1 = v 1 + v 2) := by
        intro v
        refine and_congr ?_ ?_
        · change ((fun i => u (Fin.castAdd 1 i)), (fun i => v (Fin.castAdd 1 i))) ∈
              linRelConverse (graphRel (addMul R)) ∧
            ((fun j => u (Fin.natAdd 1 j)), (fun j => v (Fin.natAdd 2 j))) ∈ linRelId R 1 ↔ _
          rw [mem_linRelConverse, mem_addMul_graph, mem_linRelId, funext_iff]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 0⟩,
            fun ⟨h1, h2⟩ => ⟨h1, fun i => by fin_cases i; exact h2⟩⟩
        · change ((fun i => v (Fin.castAdd 2 i)), (fun i => w (Fin.castAdd 1 i))) ∈ linRelId R 1 ∧
            ((fun j => v (Fin.natAdd 1 j)), (fun j => w (Fin.natAdd 1 j))) ∈
              graphRel (addMul R) ↔ _
          rw [mem_linRelId, funext_iff, mem_addMul_graph]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1 0, h2⟩,
            fun ⟨h1, h2⟩ => ⟨fun i => by fin_cases i; exact h1, h2⟩⟩
      simp_rw [hL, mem_linRelConverse, mem_addMul_graph]
      constructor
      · rintro ⟨v, ⟨hu0, hv2⟩, ⟨hw0, hw1⟩⟩
        refine ⟨fun _ => u 0 + u 1, rfl, ?_⟩
        rw [hu0, ← hv2, hw0, hw1, add_assoc]
      · rintro ⟨v', hu, hw⟩
        have hsum : u 0 + u 1 = w 0 + w 1 := hu.symm.trans hw
        let v : Fin 3 → R := ![w 0, u 0 - w 0, u 1]
        refine ⟨v, ⟨?_, rfl⟩, ⟨rfl, ?_⟩⟩
        · simp [v]
        · simp only [v, Matrix.cons_val_one, Matrix.cons_val_two]
          calc
            w 1 = w 0 + w 1 - w 0 := (add_sub_cancel_left (w 0) (w 1)).symm
            _ = u 0 + u 1 - w 0 := by rw [← hsum]
            _ = u 0 - w 0 + u 1 := by ring)
    (by
      apply Submodule.ext; rintro ⟨u, w⟩
      change (u, w) ∈ linRelComp (linRelConverse (graphRel (addMul R)))
          (graphRel (addMul R)) ↔
        (u, w) ∈ linRelId R 1
      simp only [mem_linRelComp, mem_linRelConverse, mem_linRelId, mem_addMul_graph]
      constructor
      · rintro ⟨v, hu, hw⟩
        funext i; fin_cases i
        exact hw.trans hu.symm
      · rintro rfl
        refine ⟨![w 0, 0], ?_, ?_⟩ <;> simp)

end FrobeniusAlgebras

end CoherenceTheorems
