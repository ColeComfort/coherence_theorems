/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Basic.PresentedPROP

/-!
# Semantic Completeness Transfer and Normal-Form Criteria for PROPs

This file establishes the universal completeness-transfer infrastructure for PROPs and
presented graphical calculi:

* `PROPFunctor.IsFull`, `PROPFunctor.IsFaithful`, `PROPFunctor.IsComplete` — fullness,
  faithfulness, and semantic completeness for `PROPFunctor`, together with bridges to
  Mathlib's `Functor.Full` and `Functor.Faithful` on `F.toFunctor`.
* `PROPEquiv P Q` — strict isomorphisms of PROPs (`toFun`, `invFun`, `left_inv`, `right_inv`).
* **Transfer along faithful functors**: if `G : PROPFunctor S T` is faithful, then
  `(F.comp G).IsComplete ↔ F.IsComplete`.
* **Transfer along `PROPEquiv`**: completeness is invariant under pre- and post-composition
  with PROP isomorphisms.
* **Normal-Form Completeness Criterion** (`completeness_of_normalForm`): to prove that a
  semantic functor `sem : PROPFunctor P S` is complete, it suffices to exhibit a family of
  normal forms `NF m n`, a reification `reify : NF m n → P.Hom m n`, and a normalization
  `norm : P.Hom m n → NF m n` such that `reify (norm f) = f` and `sem.map ∘ reify` is
  injective.
* **Presentation Completeness** (`PresentedPROP.completeness_of_normalForm` and
  `PresentedDaggerPROP.completeness_of_normalForm`): direct specializations for
  `PresentedPROP.lift` and `PresentedDaggerPROP.lift`.
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄

open CategoryTheory

namespace CoherenceTheorems

namespace PROPFunctor

@[simp]
theorem id_map {P : PROP.{u}} {m n : ℕ} (f : P.Hom m n) :
    (PROPFunctor.id P).map f = f :=
  rfl

@[simp]
theorem comp_map {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    (F : PROPFunctor P Q) (G : PROPFunctor Q R) {m n : ℕ} (f : P.Hom m n) :
    (F.comp G).map f = G.map (F.map f) :=
  rfl

@[simp]
theorem id_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    (PROPFunctor.id P).comp F = F :=
  rfl

@[simp]
theorem comp_id {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) :
    F.comp (PROPFunctor.id Q) = F :=
  rfl

@[simp]
theorem comp_assoc {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}} {S : PROP.{u₄}}
    (F : PROPFunctor P Q) (G : PROPFunctor Q R) (H : PROPFunctor R S) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  rfl

/-! ### Fullness, Faithfulness, and Completeness -/

/-- A `PROPFunctor` is full if it is surjective on every hom-set `P.Hom m n → Q.Hom m n`. -/
def IsFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : Prop :=
  ∀ {m n : ℕ} (g : Q.Hom m n), ∃ f : P.Hom m n, F.map f = g

/-- A `PROPFunctor` is faithful if it is injective on every hom-set `P.Hom m n → Q.Hom m n`. -/
def IsFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (F : PROPFunctor P Q) : Prop :=
  ∀ {m n : ℕ} {f g : P.Hom m n}, F.map f = F.map g → f = g

/-- Semantic completeness of a PROP `P` with respect to a semantic interpretation
`F : PROPFunctor P S`: semantically equal diagrams are provably equal in `P`. -/
def IsComplete {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S) : Prop :=
  ∀ {m n : ℕ} (f g : P.Hom m n), F.map f = F.map g → f = g

theorem isComplete_iff_isFaithful {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S) :
    F.IsComplete ↔ F.IsFaithful :=
  ⟨fun h _ _ _ _ hfg => h _ _ hfg, fun h _ _ _ _ hfg => h hfg⟩

theorem IsComplete.isFaithful {P : PROP.{u₁}} {S : PROP.{u₂}} {F : PROPFunctor P S}
    (h : F.IsComplete) : F.IsFaithful :=
  (isComplete_iff_isFaithful F).mp h

theorem IsFaithful.isComplete {P : PROP.{u₁}} {S : PROP.{u₂}} {F : PROPFunctor P S}
    (h : F.IsFaithful) : F.IsComplete :=
  (isComplete_iff_isFaithful F).mpr h

theorem isFaithful_id (P : PROP.{u}) : (PROPFunctor.id P).IsFaithful :=
  fun h => h

theorem isFull_id (P : PROP.{u}) : (PROPFunctor.id P).IsFull :=
  fun g => ⟨g, rfl⟩

theorem isComplete_id (P : PROP.{u}) : (PROPFunctor.id P).IsComplete :=
  fun _ _ h => h

/-- Bridge between `PROPFunctor.IsFaithful` and Mathlib's `Functor.Faithful F.toFunctor`. -/
theorem isFaithful_iff_toFunctor_faithful {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) :
    F.IsFaithful ↔ F.toFunctor.Faithful := by
  constructor
  · intro h
    exact ⟨fun hfg => h hfg⟩
  · intro h m n f g hfg
    exact h.map_injective (X := ⟨m⟩) (Y := ⟨n⟩) hfg

/-- Bridge between `PROPFunctor.IsFull` and Mathlib's `Functor.Full F.toFunctor`. -/
theorem isFull_iff_toFunctor_full {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) :
    F.IsFull ↔ F.toFunctor.Full := by
  constructor
  · intro h
    exact ⟨fun {X Y} g => h (m := X.val) (n := Y.val) g⟩
  · intro h m n g
    exact h.map_surjective (X := ⟨m⟩) (Y := ⟨n⟩) g

/-! ### Transfer Along Faithful Functors -/

theorem IsFaithful.comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsFaithful) (hG : G.IsFaithful) :
    (F.comp G).IsFaithful :=
  fun h => hF (hG h)

theorem IsFaithful.of_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hFG : (F.comp G).IsFaithful) :
    F.IsFaithful :=
  fun h => hFG (congrArg G.map h)

theorem IsFull.comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsFull) (hG : G.IsFull) :
    (F.comp G).IsFull := by
  intro m n h
  obtain ⟨g, rfl⟩ := hG h
  obtain ⟨f, rfl⟩ := hF g
  exact ⟨f, rfl⟩

/-- Completeness transfers forward along any faithful semantic functor `G : S ⟶ T`. -/
theorem IsComplete.comp_of_faithful {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    {F : PROPFunctor P S} {G : PROPFunctor S T}
    (hF : F.IsComplete) (hG : G.IsFaithful) :
    (F.comp G).IsComplete :=
  IsFaithful.isComplete (IsFaithful.comp (IsComplete.isFaithful hF) hG)

/-- Completeness reflects backward from any composite `F.comp G` to `F`. -/
theorem IsComplete.of_comp {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    {F : PROPFunctor P S} {G : PROPFunctor S T}
    (hFG : (F.comp G).IsComplete) :
    F.IsComplete :=
  IsFaithful.isComplete (IsFaithful.of_comp (IsComplete.isFaithful hFG))

/-- If `G : PROPFunctor S T` is faithful, then `F.comp G` is complete iff `F` is complete. -/
theorem isComplete_comp_iff_of_faithful {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    (F : PROPFunctor P S) {G : PROPFunctor S T} (hG : G.IsFaithful) :
    (F.comp G).IsComplete ↔ F.IsComplete :=
  ⟨IsComplete.of_comp, fun hF => hF.comp_of_faithful hG⟩

end PROPFunctor

/-! ### Isomorphisms of PROPs (`PROPEquiv`) -/

/-- A strict isomorphism between PROPs `P` and `Q`. -/
structure PROPEquiv (P : PROP.{u₁}) (Q : PROP.{u₂}) where
  toFun : PROPFunctor P Q
  invFun : PROPFunctor Q P
  left_inv : toFun.comp invFun = PROPFunctor.id P
  right_inv : invFun.comp toFun = PROPFunctor.id Q

namespace PROPEquiv

/-- Reflexivity of `PROPEquiv`. -/
def refl (P : PROP.{u}) : PROPEquiv P P where
  toFun := PROPFunctor.id P
  invFun := PROPFunctor.id P
  left_inv := rfl
  right_inv := rfl

/-- Symmetry (inverse) of `PROPEquiv`. -/
def symm {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) : PROPEquiv Q P where
  toFun := e.invFun
  invFun := e.toFun
  left_inv := e.right_inv
  right_inv := e.left_inv

/-- Transitivity (composition) of `PROPEquiv`. -/
def trans {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    (e₁ : PROPEquiv P Q) (e₂ : PROPEquiv Q R) : PROPEquiv P R where
  toFun := e₁.toFun.comp e₂.toFun
  invFun := e₂.invFun.comp e₁.invFun
  left_inv := by
    rw [PROPFunctor.comp_assoc, ← PROPFunctor.comp_assoc e₂.toFun, e₂.left_inv,
      PROPFunctor.id_comp, e₁.left_inv]
  right_inv := by
    rw [PROPFunctor.comp_assoc, ← PROPFunctor.comp_assoc e₁.invFun, e₁.right_inv,
      PROPFunctor.id_comp, e₂.right_inv]

@[simp]
theorem invFun_toFun_map {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q)
    {m n : ℕ} (f : P.Hom m n) :
    e.invFun.map (e.toFun.map f) = f := by
  have h := congrArg (fun F : PROPFunctor P P => F.map f) e.left_inv
  exact h

@[simp]
theorem toFun_invFun_map {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q)
    {m n : ℕ} (g : Q.Hom m n) :
    e.toFun.map (e.invFun.map g) = g := by
  have h := congrArg (fun F : PROPFunctor Q Q => F.map g) e.right_inv
  exact h

theorem toFun_isFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.toFun.IsFaithful := by
  intro m n f g h
  have h' := congrArg e.invFun.map h
  simpa using h'

theorem toFun_isFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.toFun.IsFull :=
  fun g => ⟨e.invFun.map g, e.toFun_invFun_map g⟩

theorem invFun_isFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.invFun.IsFaithful :=
  e.symm.toFun_isFaithful

theorem invFun_isFull {P : PROP.{u₁}} {Q : PROP.{u₂}} (e : PROPEquiv P Q) :
    e.invFun.IsFull :=
  e.symm.toFun_isFull

/-- Construct a `PROPEquiv` from a full and faithful `PROPFunctor` (via choice). -/
noncomputable def ofFullFaithful {P : PROP.{u₁}} {Q : PROP.{u₂}}
    (F : PROPFunctor P Q) (hFull : F.IsFull) (hFaith : F.IsFaithful) :
    PROPEquiv P Q :=
  let invMap : ∀ {m n : ℕ}, Q.Hom m n → P.Hom m n :=
    fun g => Classical.choose (hFull g)
  have hspec : ∀ {m n : ℕ} (g : Q.Hom m n), F.map (invMap g) = g :=
    fun g => Classical.choose_spec (hFull g)
  { toFun := F
    invFun :=
      { map := invMap
        map_id := fun n => hFaith (by rw [hspec, F.map_id])
        map_comp := fun f g => hFaith (by rw [hspec, F.map_comp, hspec, hspec])
        map_tensor := fun f g => hFaith (by rw [hspec, F.map_tensor, hspec, hspec])
        map_braid := fun m n => hFaith (by rw [hspec, F.map_braid]) }
    left_inv := by
      ext m n f
      exact hFaith (by simp [hspec])
    right_inv := by
      ext m n g
      exact hspec g }

/-- Completeness transfers across a `PROPEquiv` on the source PROP:
`e.toFun.comp F` is complete iff `F` is complete. -/
theorem isComplete_comp_iff {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (e : PROPEquiv P Q) (F : PROPFunctor Q S) :
    (e.toFun.comp F).IsComplete ↔ F.IsComplete := by
  constructor
  · intro h m n f g hfg
    have hinv : (e.toFun.comp F).map (e.invFun.map f) = (e.toFun.comp F).map (e.invFun.map g) := by
      simp [hfg]
    exact e.invFun_isFaithful (h _ _ hinv)
  · intro h
    exact PROPFunctor.IsFaithful.isComplete
      (PROPFunctor.IsFaithful.comp e.toFun_isFaithful (PROPFunctor.IsComplete.isFaithful h))

/-- Completeness transfers across a `PROPEquiv` on the target semantic PROP:
`F.comp e.toFun` is complete iff `F` is complete. -/
theorem isComplete_comp_target_iff {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    (F : PROPFunctor P S) (e : PROPEquiv S T) :
    (F.comp e.toFun).IsComplete ↔ F.IsComplete :=
  PROPFunctor.isComplete_comp_iff_of_faithful F e.toFun_isFaithful

end PROPEquiv

/-! ### Normal-Form Completeness Criteria -/

/-- **Normal-Form Completeness Criterion**:
Given a semantic functor `sem : PROPFunctor P S`, a family of normal forms `NF m n`,
a reification map `reify : NF m n → P.Hom m n`, and a normalization map
`norm : P.Hom m n → NF m n` such that:
1. every diagram is provably equal in `P` to its reified normal form (`norm_sound`), and
2. distinct normal forms have distinct semantics (`sem_reify_inj`),

then `sem` is **complete** (`sem.IsComplete`, equivalently `sem.IsFaithful`). -/
theorem completeness_of_normalForm {P : PROP.{u₁}} {S : PROP.{u₂}}
    (sem : PROPFunctor P S)
    (NF : ℕ → ℕ → Type u₃)
    (reify : ∀ {m n : ℕ}, NF m n → P.Hom m n)
    (norm : ∀ {m n : ℕ}, P.Hom m n → NF m n)
    (norm_sound : ∀ {m n : ℕ} (f : P.Hom m n), reify (norm f) = f)
    (sem_reify_inj : ∀ {m n : ℕ} (nf₁ nf₂ : NF m n),
      sem.map (reify nf₁) = sem.map (reify nf₂) → nf₁ = nf₂) :
    sem.IsComplete := by
  intro m n f g hfg
  have hnf : norm f = norm g := by
    apply sem_reify_inj
    rw [norm_sound, norm_sound]
    exact hfg
  rw [← norm_sound f, ← norm_sound g, hnf]

/-- If `sem ∘ reify` is additionally surjective on every hom-set of `S`, then `sem` is also full
(hence yields a `PROPEquiv P S`). -/
theorem fullness_of_normalForm {P : PROP.{u₁}} {S : PROP.{u₂}}
    (sem : PROPFunctor P S)
    (NF : ℕ → ℕ → Type u₃)
    (reify : ∀ {m n : ℕ}, NF m n → P.Hom m n)
    (sem_reify_surj : ∀ {m n : ℕ} (s : S.Hom m n), ∃ nf : NF m n, sem.map (reify nf) = s) :
    sem.IsFull := by
  intro m n s
  obtain ⟨nf, hnf⟩ := sem_reify_surj s
  exact ⟨reify nf, hnf⟩

/-- Normal-form criterion directly yielding a `PROPEquiv P S` when `sem ∘ reify` is bijective. -/
noncomputable def propEquiv_of_normalForm {P : PROP.{u₁}} {S : PROP.{u₂}}
    (sem : PROPFunctor P S)
    (NF : ℕ → ℕ → Type u₃)
    (reify : ∀ {m n : ℕ}, NF m n → P.Hom m n)
    (norm : ∀ {m n : ℕ}, P.Hom m n → NF m n)
    (norm_sound : ∀ {m n : ℕ} (f : P.Hom m n), reify (norm f) = f)
    (sem_reify_inj : ∀ {m n : ℕ} (nf₁ nf₂ : NF m n),
      sem.map (reify nf₁) = sem.map (reify nf₂) → nf₁ = nf₂)
    (sem_reify_surj : ∀ {m n : ℕ} (s : S.Hom m n), ∃ nf : NF m n, sem.map (reify nf) = s) :
    PROPEquiv P S :=
  PROPEquiv.ofFullFaithful sem
    (fullness_of_normalForm sem NF reify sem_reify_surj)
    (PROPFunctor.IsComplete.isFaithful
      (completeness_of_normalForm sem NF reify norm norm_sound sem_reify_inj))

/-! ### Presentation Completeness -/

namespace PresentedPROP

/-- **Presentation Completeness Criterion**:
For a presented PROP `PresentedPROP Sig Rel` and semantics `lift interp hR`, if every morphism
normalizes provably into `NF m n` and `lift interp hR` is injective on reified normal forms,
then `lift interp hR` is complete. -/
theorem completeness_of_normalForm {Sig : PROPSignature.{u₁}} {Rel : PROPRel Sig}
    {S : PROP.{u₂}}
    (interp : ∀ {m n : ℕ}, Sig.Gen m n → S.Hom m n)
    (hR : ∀ {m n : ℕ} {t₁ t₂ : FreePROPTerm Sig m n},
      Rel t₁ t₂ → t₁.eval interp = t₂.eval interp)
    (NF : ℕ → ℕ → Type u₃)
    (reify : ∀ {m n : ℕ}, NF m n → (PresentedPROP Sig Rel).Hom m n)
    (norm : ∀ {m n : ℕ}, (PresentedPROP Sig Rel).Hom m n → NF m n)
    (norm_sound : ∀ {m n : ℕ} (f : (PresentedPROP Sig Rel).Hom m n), reify (norm f) = f)
    (sem_reify_inj : ∀ {m n : ℕ} (nf₁ nf₂ : NF m n),
      (PresentedPROP.lift interp hR).map (reify nf₁) =
        (PresentedPROP.lift interp hR).map (reify nf₂) → nf₁ = nf₂) :
    (PresentedPROP.lift interp hR).IsComplete :=
  CoherenceTheorems.completeness_of_normalForm (PresentedPROP.lift interp hR)
    NF reify norm norm_sound sem_reify_inj

/-- Term-level completeness statement for `PresentedPROP Sig Rel`:
if `PresentedPROP.lift interp hR` is complete, then any two formal terms with equal semantics
denote the same morphism in `PresentedPROP Sig Rel`. -/
theorem ofTerm_eq_of_eval_eq {Sig : PROPSignature.{u₁}} {Rel : PROPRel Sig}
    {S : PROP.{u₂}}
    (interp : ∀ {m n : ℕ}, Sig.Gen m n → S.Hom m n)
    (hR : ∀ {m n : ℕ} {t₁ t₂ : FreePROPTerm Sig m n},
      Rel t₁ t₂ → t₁.eval interp = t₂.eval interp)
    (hComp : (PresentedPROP.lift interp hR).IsComplete)
    {m n : ℕ} {t₁ t₂ : FreePROPTerm Sig m n}
    (heval : t₁.eval interp = t₂.eval interp) :
    PresentedPROP.ofTerm (R := Rel) t₁ = PresentedPROP.ofTerm (R := Rel) t₂ :=
  hComp (ofTerm t₁) (ofTerm t₂) heval

end PresentedPROP

namespace PresentedDaggerPROP

/-- **Dagger Presentation Completeness Criterion**:
Specialization of `completeness_of_normalForm` for `PresentedDaggerPROP.lift`. -/
theorem completeness_of_normalForm {Sig : PROPSignature.{u₁}} {Rel : DaggerPROPRel Sig}
    {S : DaggerPROP.{u₂}}
    (interp : ∀ {m n : ℕ}, Sig.Gen m n → S.Hom m n)
    (hR : ∀ {m n : ℕ} {t₁ t₂ : FreeDaggerPROPTerm Sig m n},
      Rel t₁ t₂ → t₁.eval interp = t₂.eval interp)
    (NF : ℕ → ℕ → Type u₃)
    (reify : ∀ {m n : ℕ}, NF m n → (PresentedDaggerPROP Sig Rel).Hom m n)
    (norm : ∀ {m n : ℕ}, (PresentedDaggerPROP Sig Rel).Hom m n → NF m n)
    (norm_sound : ∀ {m n : ℕ} (f : (PresentedDaggerPROP Sig Rel).Hom m n), reify (norm f) = f)
    (sem_reify_inj : ∀ {m n : ℕ} (nf₁ nf₂ : NF m n),
      (PresentedDaggerPROP.lift interp hR).map (reify nf₁) =
        (PresentedDaggerPROP.lift interp hR).map (reify nf₂) → nf₁ = nf₂) :
    (PresentedDaggerPROP.lift interp hR).toPROPFunctor.IsComplete :=
  CoherenceTheorems.completeness_of_normalForm (PresentedDaggerPROP.lift interp hR).toPROPFunctor
    NF reify norm norm_sound sem_reify_inj

end PresentedDaggerPROP

end CoherenceTheorems
