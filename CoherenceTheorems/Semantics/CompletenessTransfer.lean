/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Basic.PROP
public import CoherenceTheorems.Basic.PresentedPROP
public import CoherenceTheorems.Basic.PROPCombinators
public import CoherenceTheorems.Coherence.ComposingPROPs
public import CoherenceTheorems.Coherence.Scalable

/-!
# Semantic Completeness Transfer and Normal-Form Criteria for PROPs

This file establishes the universal completeness-transfer infrastructure for PROPs and
presented graphical calculi:

* `PROPFunctor.IsFull`, `PROPFunctor.IsFaithful`, `PROPFunctor.IsComplete` — fullness,
  faithfulness, and semantic completeness for `PROPFunctor`, together with bridges to
  Mathlib's `Functor.Full` and `Functor.Faithful` on `F.toFunctor`.
* `PROPEquiv P Q` — strict isomorphisms of PROPs (`toFun`, `invFun`, `left_inv`, `right_inv`).
* **Transfer along faithful functors and 2-out-of-3 lemmas**: composition and cancellation
  criteria for `IsComplete` and `IsFull`.
* **Transfer along `PROPEquiv`**: completeness and fullness are invariant under pre- and
  post-composition with PROP isomorphisms.
* **Translation and Retract Transfer** (`isComplete_of_faithful_translation`,
  `isComplete_of_retract_translation`, `isComplete_of_translation`,
  `isFull_of_section_translation`): the Jeandel–Perdrix–Vilmart completeness-by-translation
  pattern between graphical calculi.
* **Normal-Form Completeness Criterion** (`completeness_of_normalForm`): to prove that a
  semantic functor `sem : PROPFunctor P S` is complete, it suffices to exhibit a family of
  normal forms `NF m n`, a reification `reify : NF m n → P.Hom m n`, and a normalization
  `norm : P.Hom m n → NF m n` such that `reify (norm f) = f` and `sem.map ∘ reify` is
  injective.
* **Presentation Completeness** (`PresentedPROP.completeness_of_normalForm` and
  `PresentedDaggerPROP.completeness_of_normalForm`): direct specializations for
  `PresentedPROP.lift` and `PresentedDaggerPROP.lift`.
* **Lack-Factorization Completeness Combinators** (`ComposePROP.isComplete_of_factor_unique`,
  `ComposePROP.isComplete_lift_of_factor_unique`, `completeness_of_lack_factorization`):
  transfer completeness from unique `P ; Q` factorizations along any distributive law `L`.
* **`Scalable`-Conservative Completeness Transfer** (`Scalable.mapFunctor`,
  `PROPFunctor.isComplete_iff_scalable_faithful`, `PROPFunctor.isFull_iff_scalable_full`):
  completeness and fullness of `F : PROPFunctor P S` transfer equivalently to `ScalableObj P`.
* **`QuotPROP` and `CoprodPROP` Completeness Characterizations** (`QuotPROP.isComplete_lift_iff`,
  `DaggerQuotPROP.isComplete_lift_iff`, `CoprodPROP.isComplete_elim_iff`,
  `CoprodPROP.isComplete_quot_elim_iff`): exact completeness criteria for quotient and coproduct
  PROPs and dagger PROPs.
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

/-! ### Lack-Factorization Completeness Combinators (`ComposePROP`) -/

namespace ComposePROP

/-- **Lack-Factorization Completeness Criterion**: a functor `I : ComposePROP P Q L → S` is
complete whenever semantically equal `P ; Q` normal forms `inl f₁ ≫ inr g₁` and `inl f₂ ≫ inr g₂`
are related by a middle permutation `e : Fin k₁ ≃ Fin k₂`. -/
theorem isComplete_of_factor_unique {P Q : PROP.{u₁}} {S : PROP.{u₂}}
    (L : DistributiveLaw P Q) (I : PROPFunctor (ComposePROP P Q L) S)
    (huniq : ∀ {m n k₁ k₂ : ℕ}
      (f₁ : P.Hom m k₁) (g₁ : Q.Hom k₁ n) (f₂ : P.Hom m k₂) (g₂ : Q.Hom k₂ n),
      S.comp (I.map ((inl L).map f₁)) (I.map ((inr L).map g₁)) =
        S.comp (I.map ((inl L).map f₂)) (I.map ((inr L).map g₂)) →
      ∃ e : Fin k₁ ≃ Fin k₂,
        P.comp f₁ ((PermPROP.elim P).map e) = f₂ ∧
        Q.comp ((PermPROP.elim Q).map e) g₂ = g₁) :
    I.IsComplete := by
  intro m n c₁ c₂ hEq
  induction c₁ using ComposeHom.ind with
  | h f₁ g₁ =>
    induction c₂ using ComposeHom.ind with
    | h f₂ g₂ =>
      have hfactor : S.comp (I.map ((inl L).map f₁)) (I.map ((inr L).map g₁)) =
          S.comp (I.map ((inl L).map f₂)) (I.map ((inr L).map g₂)) := by
        rw [← I.map_comp, ← I.map_comp, ← mk_eq_comp_inl_inr, ← mk_eq_comp_inl_inr]
        exact hEq
      obtain ⟨e, hf, hg⟩ := huniq f₁ g₁ f₂ g₂ hfactor
      exact ComposeHom.sound e hf hg

/-- **Lack-Factorization Completeness for `ComposePROP.lift`**: given compatible functors
`F : P → S` and `G : Q → S`, `ComposePROP.lift L F G hcompat` is complete if and only if
semantically equal composites `F f₁ ≫ G g₁ = F f₂ ≫ G g₂` agree up to a middle permutation. -/
theorem isComplete_lift_iff {P Q : PROP.{u₁}} {S : PROP.{u₂}}
    (L : DistributiveLaw P Q) (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      S.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f)) :
    (lift L F G hcompat).IsComplete ↔
      ∀ {m n k₁ k₂ : ℕ}
        (f₁ : P.Hom m k₁) (g₁ : Q.Hom k₁ n) (f₂ : P.Hom m k₂) (g₂ : Q.Hom k₂ n),
        S.comp (F.map f₁) (G.map g₁) = S.comp (F.map f₂) (G.map g₂) →
        ∃ e : Fin k₁ ≃ Fin k₂,
          P.comp f₁ ((PermPROP.elim P).map e) = f₂ ∧
          Q.comp ((PermPROP.elim Q).map e) g₂ = g₁ := by
  constructor
  · intro hComp m n k₁ k₂ f₁ g₁ f₂ g₂ hEq
    exact ComposeHom.exact (hComp (ComposeHom.mk f₁ g₁) (ComposeHom.mk f₂ g₂) hEq)
  · intro huniq
    refine isComplete_of_factor_unique L (lift L F G hcompat) ?_
    intro m n k₁ k₂ f₁ g₁ f₂ g₂ hEq
    have hEq' : S.comp (F.map f₁) (G.map g₁) = S.comp (F.map f₂) (G.map g₂) := by
      simpa [lift, inl, inr, ComposeHom.evalPair_inl, ComposeHom.evalPair_inr] using hEq
    exact huniq f₁ g₁ f₂ g₂ hEq'

/-- Direct sufficient criterion for completeness of `ComposePROP.lift L F G hcompat`. -/
theorem isComplete_lift_of_factor_unique {P Q : PROP.{u₁}} {S : PROP.{u₂}}
    (L : DistributiveLaw P Q) (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      S.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f))
    (huniq : ∀ {m n k₁ k₂ : ℕ}
      (f₁ : P.Hom m k₁) (g₁ : Q.Hom k₁ n) (f₂ : P.Hom m k₂) (g₂ : Q.Hom k₂ n),
      S.comp (F.map f₁) (G.map g₁) = S.comp (F.map f₂) (G.map g₂) →
      ∃ e : Fin k₁ ≃ Fin k₂,
        P.comp f₁ ((PermPROP.elim P).map e) = f₂ ∧
        Q.comp ((PermPROP.elim Q).map e) g₂ = g₁) :
    (lift L F G hcompat).IsComplete :=
  (isComplete_lift_iff L F G hcompat).mpr huniq

/-- Fullness of `ComposePROP.lift L F G hcompat` from existence of `F f ≫ G g` factorizations. -/
theorem isFull_lift_of_factor_exists {P Q : PROP.{u₁}} {S : PROP.{u₂}}
    (L : DistributiveLaw P Q) (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      S.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f))
    (hfac : ∀ {m n : ℕ} (s : S.Hom m n),
      ∃ (k : ℕ) (f : P.Hom m k) (g : Q.Hom k n), S.comp (F.map f) (G.map g) = s) :
    (lift L F G hcompat).IsFull := by
  intro m n s
  obtain ⟨k, f, g, hfg⟩ := hfac s
  exact ⟨ComposeHom.mk f g, hfg⟩

/-- Strict PROP isomorphism `ComposePROP P Q L ≅ S` from existence and uniqueness (up to middle
permutation) of `F f ≫ G g` factorizations in `S`. -/
noncomputable def propEquiv_lift_of_factor {P Q : PROP.{u₁}} {S : PROP.{u₂}}
    (L : DistributiveLaw P Q) (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (hcompat : ∀ {m k n : ℕ} (g : Q.Hom m k) (f : P.Hom k n),
      S.comp (G.map g) (F.map f) = ComposeHom.evalPair F G (L.swap g f))
    (hfac : ∀ {m n : ℕ} (s : S.Hom m n),
      ∃ (k : ℕ) (f : P.Hom m k) (g : Q.Hom k n), S.comp (F.map f) (G.map g) = s)
    (huniq : ∀ {m n k₁ k₂ : ℕ}
      (f₁ : P.Hom m k₁) (g₁ : Q.Hom k₁ n) (f₂ : P.Hom m k₂) (g₂ : Q.Hom k₂ n),
      S.comp (F.map f₁) (G.map g₁) = S.comp (F.map f₂) (G.map g₂) →
      ∃ e : Fin k₁ ≃ Fin k₂,
        P.comp f₁ ((PermPROP.elim P).map e) = f₂ ∧
        Q.comp ((PermPROP.elim Q).map e) g₂ = g₁) :
    PROPEquiv (ComposePROP P Q L) S :=
  PROPEquiv.ofFullFaithful (lift L F G hcompat)
    (isFull_lift_of_factor_exists L F G hcompat hfac)
    (PROPFunctor.IsComplete.isFaithful (isComplete_lift_of_factor_unique L F G hcompat huniq))

end ComposePROP

/-- **Lack Completeness Transfer**: if a PROP `R` receives a full comparison functor
`E : ComposePROP P Q L → R` (every morphism in `R` factors into `P ; Q` normal form) and the
composite semantics `E.comp sem : ComposePROP P Q L → S` is complete, then `sem : R → S` is
complete. -/
theorem completeness_of_lack_factorization {P Q : PROP.{u₁}} {R : PROP.{u₂}} {S : PROP.{u₃}}
    (L : DistributiveLaw P Q)
    (E : PROPFunctor (ComposePROP P Q L) R) (sem : PROPFunctor R S)
    (hFull : E.IsFull) (hComp : (E.comp sem).IsComplete) :
    sem.IsComplete := by
  intro m n r₁ r₂ hEq
  obtain ⟨c₁, rfl⟩ := hFull r₁
  obtain ⟨c₂, rfl⟩ := hFull r₂
  exact congrArg E.map (hComp c₁ c₂ hEq)

/-- Under the hypotheses of `completeness_of_lack_factorization`, the full functor
`E : ComposePROP P Q L → R` is also faithful, yielding a strict isomorphism
`PROPEquiv (ComposePROP P Q L) R`. -/
noncomputable def propEquiv_of_lack_factorization {P Q : PROP.{u₁}} {R : PROP.{u₂}} {S : PROP.{u₃}}
    (L : DistributiveLaw P Q)
    (E : PROPFunctor (ComposePROP P Q L) R) (sem : PROPFunctor R S)
    (hFull : E.IsFull) (hComp : (E.comp sem).IsComplete) :
    PROPEquiv (ComposePROP P Q L) R :=
  PROPEquiv.ofFullFaithful E hFull
    (PROPFunctor.IsComplete.isFaithful (PROPFunctor.IsComplete.of_comp hComp))

/-! ### `Scalable`-Conservative Completeness Transfer -/

namespace Scalable

/-- Lift any `PROPFunctor F : P → S` to a functor `ScalableObj P ⥤ ScalableObj S` acting as the
identity on thick-wire width lists and applying `F.map` on morphisms. -/
def mapFunctor {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S) :
    ScalableObj P ⥤ ScalableObj S where
  obj X := ⟨X.widths⟩
  map f := F.map f
  map_id X := F.map_id X.widths.sum
  map_comp f g := F.map_comp f g

@[simp]
theorem mapFunctor_obj {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S)
    (X : ScalableObj P) :
    (mapFunctor F).obj X = ⟨X.widths⟩ := rfl

@[simp]
theorem mapFunctor_map {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S)
    {X Y : ScalableObj P} (f : X ⟶ Y) :
    (mapFunctor F).map f = F.map f := rfl

/-- `mapFunctor F` commutes strictly with the wire-summing functor `sumFunctor`. -/
theorem mapFunctor_comp_sumFunctor {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S) :
    mapFunctor F ⋙ sumFunctor S = sumFunctor P ⋙ F.toFunctor :=
  rfl

/-- `mapFunctor F` commutes strictly with the singleton-wire embedding `singleFunctor`. -/
theorem singleFunctor_comp_mapFunctor {P : PROP.{u₁}} {S : PROP.{u₂}} (F : PROPFunctor P S) :
    singleFunctor P ⋙ mapFunctor F = F.toFunctor ⋙ singleFunctor S :=
  CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y f =>
    heq_of_eq (F.map_homCast (sum_singleton' X.val).symm (sum_singleton' Y.val).symm f))

/-- Completeness of `F : PROPFunctor P S` transfers directly to equality reflection in
`ScalableObj P`. -/
theorem eq_of_sem_eq {P : PROP.{u₁}} {S : PROP.{u₂}} {F : PROPFunctor P S}
    (hComp : F.IsComplete) {X Y : ScalableObj P} {f g : X ⟶ Y}
    (hfg : (mapFunctor F).map f = (mapFunctor F).map g) : f = g :=
  hComp f g hfg

/-- Under a complete semantic functor `F : PROPFunctor P S`, two thick-wire morphisms in
`ScalableObj P` are equal iff their images in `ScalableObj S` are equal. -/
theorem mapFunctor_map_eq_iff_of_isComplete {P : PROP.{u₁}} {S : PROP.{u₂}} {F : PROPFunctor P S}
    (hComp : F.IsComplete) {X Y : ScalableObj P} (f g : X ⟶ Y) :
    (mapFunctor F).map f = (mapFunctor F).map g ↔ f = g :=
  ⟨eq_of_sem_eq hComp, fun h => congrArg (mapFunctor F).map h⟩

end Scalable

namespace PROPFunctor

/-- **`Scalable`-Conservative Completeness Transfer**: a `PROPFunctor F : P → S` is complete
if and only if its scalable lift `Scalable.mapFunctor F : ScalableObj P ⥤ ScalableObj S` is
faithful. -/
theorem isComplete_iff_scalable_faithful {P : PROP.{u₁}} {S : PROP.{u₂}}
    (F : PROPFunctor P S) :
    F.IsComplete ↔ (Scalable.mapFunctor F).Faithful := by
  constructor
  · intro hComp
    exact ⟨fun hfg => Scalable.eq_of_sem_eq hComp hfg⟩
  · intro hFaith m n f g hfg
    have hsf : (Scalable.mapFunctor F).map
        ((Scalable.singleFunctor P).map (f : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩)) =
        (Scalable.mapFunctor F).map
          ((Scalable.singleFunctor P).map (g : (⟨m⟩ : P.Obj) ⟶ ⟨n⟩)) := by
      change F.map (homCast (Scalable.sum_singleton' m).symm (Scalable.sum_singleton' n).symm f) =
        F.map (homCast (Scalable.sum_singleton' m).symm (Scalable.sum_singleton' n).symm g)
      rw [F.map_homCast, F.map_homCast, hfg]
    exact (Scalable.scalable_conservative_hom P f g).mp (hFaith.map_injective hsf)

/-- **`Scalable`-Conservative Fullness Transfer**: a `PROPFunctor F : P → S` is full if and only
if its scalable lift `Scalable.mapFunctor F : ScalableObj P ⥤ ScalableObj S` is full. -/
theorem isFull_iff_scalable_full {P : PROP.{u₁}} {S : PROP.{u₂}}
    (F : PROPFunctor P S) :
    F.IsFull ↔ (Scalable.mapFunctor F).Full := by
  constructor
  · intro hFull
    exact ⟨fun {X Y} g => hFull (m := X.widths.sum) (n := Y.widths.sum) g⟩
  · intro hFull m n g
    obtain ⟨f, hf⟩ := hFull.map_surjective (X := ⟨[m]⟩) (Y := ⟨[n]⟩)
      (homCast (Scalable.sum_singleton' m).symm (Scalable.sum_singleton' n).symm g)
    refine ⟨homCast (Scalable.sum_singleton' m) (Scalable.sum_singleton' n) f, ?_⟩
    rw [F.map_homCast]
    have hf' : F.map f =
        homCast (Scalable.sum_singleton' m).symm (Scalable.sum_singleton' n).symm g := hf
    rw [hf', homCast_trans, homCast_rfl]

/-- Completeness of `F : PROPFunctor P S` is equivalent to faithfulness of the composite
`Scalable.sumFunctor P ⋙ F.toFunctor : ScalableObj P ⥤ S.Obj`. -/
theorem isComplete_iff_sumFunctor_comp_faithful {P : PROP.{u₁}} {S : PROP.{u₂}}
    (F : PROPFunctor P S) :
    F.IsComplete ↔ (Scalable.sumFunctor P ⋙ F.toFunctor).Faithful := by
  rw [isComplete_iff_scalable_faithful]
  constructor
  · intro hFaith
    exact ⟨fun hfg => hFaith.map_injective hfg⟩
  · intro hFaith
    exact ⟨fun hfg => hFaith.map_injective hfg⟩

end PROPFunctor

/-! ### 2-out-of-3 Composition Lemmas for Completeness and Fullness -/

namespace PROPFunctor

/-- Composition of complete (faithful) PROP functors is complete. -/
theorem isComplete_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsComplete) (hG : G.IsComplete) :
    (F.comp G).IsComplete :=
  hF.comp_of_faithful hG.isFaithful

/-- Left cancellation for completeness: if `F.comp G` is complete, then `F` is complete. -/
theorem isComplete_of_comp_left {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hFG : (F.comp G).IsComplete) :
    F.IsComplete :=
  hFG.of_comp

/-- Right cancellation for completeness under fullness: if `F` is full (surjective on hom-sets)
and `F.comp G` is complete, then `G` is complete. -/
theorem isComplete_of_full_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hF : F.IsFull) (hFG : (F.comp G).IsComplete) :
    G.IsComplete := by
  intro m n g₁ g₂ hEq
  obtain ⟨f₁, rfl⟩ := hF g₁
  obtain ⟨f₂, rfl⟩ := hF g₂
  exact congrArg F.map (hFG f₁ f₂ hEq)

/-- Right cancellation for fullness: if `F.comp G` is full, then `G` is full. -/
theorem isFull_of_comp_right {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hFG : (F.comp G).IsFull) :
    G.IsFull := by
  intro m n r
  obtain ⟨f, hf⟩ := hFG r
  exact ⟨F.map f, hf⟩

/-- Left cancellation for fullness under faithfulness: if `G` is faithful and `F.comp G` is full,
then `F` is full. -/
theorem isFull_of_faithful_comp {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} {G : PROPFunctor Q R}
    (hG : G.IsFaithful) (hFG : (F.comp G).IsFull) :
    F.IsFull := by
  intro m n q
  obtain ⟨f, hf⟩ := hFG (G.map q)
  exact ⟨f, hG hf⟩

/-- If `F` is both full and faithful, then `F.comp G` is complete iff `G` is complete. -/
theorem isComplete_comp_iff_of_full_faithful {P : PROP.{u₁}} {Q : PROP.{u₂}} {R : PROP.{u₃}}
    {F : PROPFunctor P Q} (G : PROPFunctor Q R)
    (hFull : F.IsFull) (hFaith : F.IsFaithful) :
    (F.comp G).IsComplete ↔ G.IsComplete :=
  ⟨isComplete_of_full_comp hFull, fun hG => isComplete_comp hFaith.isComplete hG⟩

end PROPFunctor

/-! ### Translation and Retract Completeness Transfer -/

/-- **Faithful Translation Completeness Transfer**: if `T : P ⟶ Q` is faithful, commutes with the
semantics (`I_P = I_Q ∘ T`), and `I_Q` is complete, then `I_P` is complete. -/
theorem isComplete_of_faithful_translation {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (T : PROPFunctor P Q) (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hT : T.IsFaithful)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (T.map f))
    (hQ : I_Q.IsComplete) :
    I_P.IsComplete := by
  intro m n f g hfg
  rw [hsem, hsem] at hfg
  exact hT (hQ (T.map f) (T.map g) hfg)

/-- **Retract Translation Completeness Transfer**: if `T : P ⟶ Q` has a left inverse `U : Q ⟶ P`
(`U ∘ T = id`), commutes with semantics (`I_P = I_Q ∘ T`), and `I_Q` is complete, then `I_P` is
complete. -/
theorem isComplete_of_retract_translation {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (T : PROPFunctor P Q) (U : PROPFunctor Q P)
    (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hUT : ∀ {m n : ℕ} (f : P.Hom m n), U.map (T.map f) = f)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (T.map f))
    (hQ : I_Q.IsComplete) :
    I_P.IsComplete := by
  refine isComplete_of_faithful_translation T I_P I_Q ?_ hsem hQ
  intro m n f g hfg
  rw [← hUT f, ← hUT g, hfg]

/-- **Completeness by Translation** (Jeandel–Perdrix–Vilmart pattern): alias for
`isComplete_of_retract_translation`. -/
theorem isComplete_of_translation {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (T : PROPFunctor P Q) (U : PROPFunctor Q P)
    (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hUT : ∀ {m n : ℕ} (f : P.Hom m n), U.map (T.map f) = f)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (T.map f))
    (hQ : I_Q.IsComplete) :
    I_P.IsComplete :=
  isComplete_of_retract_translation T U I_P I_Q hUT hsem hQ

/-- **Full Translation Fullness Transfer**: if `T : P ⟶ Q` is full, commutes with semantics
(`I_P = I_Q ∘ T`), and `I_Q` is full, then `I_P` is full. -/
theorem isFull_of_full_translation {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (T : PROPFunctor P Q) (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hT : T.IsFull)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (T.map f))
    (hQ : I_Q.IsFull) :
    I_P.IsFull := by
  intro m n s
  obtain ⟨g, hg⟩ := hQ s
  obtain ⟨f, hf⟩ := hT g
  refine ⟨f, ?_⟩
  rw [hsem, hf, hg]

/-- **Section Translation Fullness Transfer**: if `T : P ⟶ Q` has a right inverse `U : Q ⟶ P`
(`T ∘ U = id`), commutes with semantics (`I_P = I_Q ∘ T`), and `I_Q` is full, then `I_P` is
full. -/
theorem isFull_of_section_translation {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (T : PROPFunctor P Q) (U : PROPFunctor Q P)
    (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hTU : ∀ {m n : ℕ} (g : Q.Hom m n), T.map (U.map g) = g)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (T.map f))
    (hQ : I_Q.IsFull) :
    I_P.IsFull :=
  isFull_of_full_translation T I_P I_Q (fun g => ⟨U.map g, hTU g⟩) hsem hQ

/-! ### `PROPEquiv` Transfer Aliases and Fullness Transfer -/

namespace PROPEquiv

/-- Transfer completeness across a `PROPEquiv` on the left (source PROP). -/
theorem isComplete_iff_left {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (e : PROPEquiv P Q) (F : PROPFunctor Q S) :
    (e.toFun.comp F).IsComplete ↔ F.IsComplete :=
  e.isComplete_comp_iff F

/-- Transfer completeness across a `PROPEquiv` on the right (target semantic PROP). -/
theorem isComplete_iff_right {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    (F : PROPFunctor P S) (e : PROPEquiv S T) :
    (F.comp e.toFun).IsComplete ↔ F.IsComplete :=
  isComplete_comp_target_iff F e

/-- Transfer completeness across a `PROPEquiv` given pointwise semantic agreement. -/
theorem isComplete_iff_of_sem {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (e : PROPEquiv P Q) (I_P : PROPFunctor P S) (I_Q : PROPFunctor Q S)
    (hsem : ∀ {m n : ℕ} (f : P.Hom m n), I_P.map f = I_Q.map (e.toFun.map f)) :
    I_P.IsComplete ↔ I_Q.IsComplete := by
  have heq : I_P = e.toFun.comp I_Q := PROPFunctor.ext hsem
  rw [heq]
  exact e.isComplete_iff_left I_Q

/-- Transfer fullness across a `PROPEquiv` on the left (source PROP). -/
theorem isFull_iff_left {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (e : PROPEquiv P Q) (F : PROPFunctor Q S) :
    (e.toFun.comp F).IsFull ↔ F.IsFull :=
  ⟨PROPFunctor.isFull_of_comp_right, fun hF => PROPFunctor.IsFull.comp e.toFun_isFull hF⟩

/-- Transfer fullness across a `PROPEquiv` on the right (target semantic PROP). -/
theorem isFull_iff_right {P : PROP.{u₁}} {S : PROP.{u₂}} {T : PROP.{u₃}}
    (F : PROPFunctor P S) (e : PROPEquiv S T) :
    (F.comp e.toFun).IsFull ↔ F.IsFull :=
  ⟨PROPFunctor.isFull_of_faithful_comp e.toFun_isFaithful,
    fun hF => PROPFunctor.IsFull.comp hF e.toFun_isFull⟩

end PROPEquiv

/-! ### `QuotPROP` and `DaggerQuotPROP` Completeness Characterizations -/

namespace QuotPROP

/-- The quotient projection `QuotPROP.proj P R` is full. -/
theorem proj_isFull (P : PROP.{u₁}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    (proj P R).IsFull :=
  fun q => proj_surjective P R q

/-- **Quotient PROP Completeness Characterization**: `QuotPROP.lift F hR` is complete if and only
if semantically equal morphisms of `P` are related by the monoidal congruence `PROPCon P R`. -/
theorem isComplete_lift_iff {P : PROP.{u₁}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {S : PROP.{u₂}}
    (F : PROPFunctor P S)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (lift F hR).IsComplete ↔
      ∀ {m n : ℕ} (f g : P.Hom m n), F.map f = F.map g → PROPCon P R f g := by
  constructor
  · intro hComp m n f g hEq
    exact exact (hComp ((proj P R).map f) ((proj P R).map g) hEq)
  · intro hCon m n q₁ q₂ hEq
    obtain ⟨f₁, rfl⟩ := proj_surjective P R q₁
    obtain ⟨f₂, rfl⟩ := proj_surjective P R q₂
    exact sound_con (hCon f₁ f₂ hEq)

/-- Fullness of `QuotPROP.lift F hR` is equivalent to fullness of `F`. -/
theorem isFull_lift_iff {P : PROP.{u₁}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {S : PROP.{u₂}}
    (F : PROPFunctor P S)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (lift F hR).IsFull ↔ F.IsFull := by
  constructor
  · intro hFull
    exact PROPFunctor.IsFull.comp (proj_isFull P R) hFull
  · intro hFull
    exact PROPFunctor.isFull_of_comp_right (F := proj P R) hFull

end QuotPROP

namespace DaggerQuotPROP

/-- The dagger quotient projection `DaggerQuotPROP.proj P R` is full. -/
theorem proj_isFull (P : DaggerPROP.{u₁}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    (proj P R).toPROPFunctor.IsFull :=
  fun q => proj_surjective P R q

/-- **Dagger Quotient PROP Completeness Characterization**: `DaggerQuotPROP.lift F hR` is complete
if and only if semantically equal morphisms of `P` are related by `DaggerPROPCon P R`. -/
theorem isComplete_lift_iff {P : DaggerPROP.{u₁}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {S : DaggerPROP.{u₂}}
    (F : DaggerPROPFunctor P S)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (lift F hR).toPROPFunctor.IsComplete ↔
      ∀ {m n : ℕ} (f g : P.Hom m n), F.map f = F.map g → DaggerPROPCon P R f g := by
  constructor
  · intro hComp m n f g hEq
    exact exact (hComp ((proj P R).map f) ((proj P R).map g) hEq)
  · intro hCon m n q₁ q₂ hEq
    obtain ⟨f₁, rfl⟩ := proj_surjective P R q₁
    obtain ⟨f₂, rfl⟩ := proj_surjective P R q₂
    exact sound_con (hCon f₁ f₂ hEq)

/-- Fullness of `DaggerQuotPROP.lift F hR` is equivalent to fullness of `F`. -/
theorem isFull_lift_iff {P : DaggerPROP.{u₁}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {S : DaggerPROP.{u₂}}
    (F : DaggerPROPFunctor P S)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (lift F hR).toPROPFunctor.IsFull ↔ F.toPROPFunctor.IsFull := by
  constructor
  · intro hFull
    exact PROPFunctor.IsFull.comp (proj_isFull P R) hFull
  · intro hFull
    exact PROPFunctor.isFull_of_comp_right (F := (proj P R).toPROPFunctor) hFull

end DaggerQuotPROP

/-! ### `CoprodPROP` and `DaggerCoprodPROP` Completeness Helpers -/

namespace CoprodPROP

/-- **Coproduct PROP Completeness Characterization**: `CoprodPROP.elim F G` is complete if and only
if semantically equal coproduct terms are related by `CoprodCon P Q`. -/
theorem isComplete_elim_iff {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) :
    (elim F G).IsComplete ↔
      ∀ {m n : ℕ} (t₁ t₂ : CoprodTerm P Q m n),
        t₁.eval F G = t₂.eval F G → CoprodCon P Q t₁ t₂ := by
  constructor
  · intro hComp m n t₁ t₂ hEq
    exact exact (hComp (ofTerm t₁) (ofTerm t₂) hEq)
  · intro hCon m n c₁ c₂ hEq
    refine Quot.inductionOn c₁ (fun t₁ => Quot.inductionOn c₂ (fun t₂ hEq' => ?_)) hEq
    exact Quot.sound (hCon t₁ t₂ hEq')

/-- **Quotient-of-Coproduct Completeness Characterization**: characterizes completeness of the
induced semantic functor out of `QuotPROP (CoprodPROP P Q) R` directly on syntactic coproduct
terms `CoprodTerm P Q`. -/
theorem isComplete_quot_elim_iff {P : PROP.{u₁}} {Q : PROP.{u₂}} {S : PROP.{u₃}}
    {R : ∀ {m n : ℕ}, (CoprodPROP P Q).Hom m n → (CoprodPROP P Q).Hom m n → Prop}
    (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (hR : ∀ {m n : ℕ} {f g : (CoprodPROP P Q).Hom m n},
      R f g → (elim F G).map f = (elim F G).map g) :
    (QuotPROP.lift (elim F G) hR).IsComplete ↔
      ∀ {m n : ℕ} (t₁ t₂ : CoprodTerm P Q m n),
        t₁.eval F G = t₂.eval F G →
          PROPCon (CoprodPROP P Q) R (ofTerm t₁) (ofTerm t₂) := by
  rw [QuotPROP.isComplete_lift_iff]
  constructor
  · intro hCon m n t₁ t₂ hEq
    exact hCon (ofTerm t₁) (ofTerm t₂) hEq
  · intro hCon m n c₁ c₂ hEq
    refine Quot.inductionOn c₁ (fun t₁ => Quot.inductionOn c₂ (fun t₂ hEq' => ?_)) hEq
    exact hCon t₁ t₂ hEq'

end CoprodPROP

namespace DaggerCoprodPROP

/-- **Dagger Coproduct PROP Completeness Characterization**: `DaggerCoprodPROP.elim F G` is
complete if and only if semantically equal dagger coproduct terms are related by
`DaggerCoprodCon P Q`. -/
theorem isComplete_elim_iff {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {S : DaggerPROP.{u₃}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) :
    (elim F G).toPROPFunctor.IsComplete ↔
      ∀ {m n : ℕ} (t₁ t₂ : DaggerCoprodTerm P Q m n),
        t₁.eval F G = t₂.eval F G → DaggerCoprodCon P Q t₁ t₂ := by
  constructor
  · intro hComp m n t₁ t₂ hEq
    exact exact (hComp (ofTerm t₁) (ofTerm t₂) hEq)
  · intro hCon m n c₁ c₂ hEq
    refine Quot.inductionOn c₁ (fun t₁ => Quot.inductionOn c₂ (fun t₂ hEq' => ?_)) hEq
    exact Quot.sound (hCon t₁ t₂ hEq')

/-- **Dagger Quotient-of-Coproduct Completeness Characterization**: characterizes completeness of
the induced semantic functor out of `DaggerQuotPROP (DaggerCoprodPROP P Q) R` directly on
syntactic dagger coproduct terms. -/
theorem isComplete_quot_elim_iff {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {S : DaggerPROP.{u₃}}
    {R : ∀ {m n : ℕ}, (DaggerCoprodPROP P Q).Hom m n → (DaggerCoprodPROP P Q).Hom m n → Prop}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S)
    (hR : ∀ {m n : ℕ} {f g : (DaggerCoprodPROP P Q).Hom m n},
      R f g → (elim F G).map f = (elim F G).map g) :
    (DaggerQuotPROP.lift (elim F G) hR).toPROPFunctor.IsComplete ↔
      ∀ {m n : ℕ} (t₁ t₂ : DaggerCoprodTerm P Q m n),
        t₁.eval F G = t₂.eval F G →
          DaggerPROPCon (DaggerCoprodPROP P Q) R (ofTerm t₁) (ofTerm t₂) := by
  rw [DaggerQuotPROP.isComplete_lift_iff]
  constructor
  · intro hCon m n t₁ t₂ hEq
    exact hCon (ofTerm t₁) (ofTerm t₂) hEq
  · intro hCon m n c₁ c₂ hEq
    refine Quot.inductionOn c₁ (fun t₁ => Quot.inductionOn c₂ (fun t₂ hEq' => ?_)) hEq
    exact hCon t₁ t₂ hEq'

end DaggerCoprodPROP

end CoherenceTheorems
