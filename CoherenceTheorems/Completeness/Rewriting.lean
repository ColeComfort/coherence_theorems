/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Basic
public import CoherenceTheorems.Rewriting.ARS
public import CoherenceTheorems.Rewriting.DPO

/-!
# Rewriting-Based Completeness Bridges for PROPs and DPOI

Connects pure abstract rewriting (`Rewriting.ARS`) and DPOI hypergraph rewriting
(`Rewriting.DPO`) to semantic completeness of PROPs:

* `ARS.eq_of_rewriting_normalForm`, `ARS.prop_faithful_of_rewriting`
* `ARS.DPOIStepQuot`, `ARS.dpoi_complete_of_rewriting`, `ARS.dpoi_faithful_of_rewriting`,
  `ARS.dpoiStar_joinable_of_rewriting`.
-/

@[expose] public section

universe u v w u₁ u₂ u₃

namespace CoherenceTheorems

namespace ARS

/-! ### Section 5: Completeness-by-Rewriting Bridges -/

section CompletenessBridges

/-- If `r` is terminating, `sem` is invariant under `r`-steps, and `sem` is injective on
`r`-normal forms, then `r` is automatically confluent. -/
theorem confluent_of_terminating_sem_inj {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b) :
    Confluent r := by
  intro a b c hab hac
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  obtain ⟨c', hcc', hnc'⟩ := exists_normalForm_of_terminating hT c
  have hsb' : sem b' = sem a := (reflTransGen_map_eq hsem (hab.trans hbb')).symm
  have hsc' : sem c' = sem a := (reflTransGen_map_eq hsem (hac.trans hcc')).symm
  have heq : b' = c' := hinj b' c' hnb' hnc' (hsb'.trans hsc'.symm)
  exact ⟨c', heq ▸ hbb', hcc'⟩

/-- If `r` is terminating, `sem` is invariant under `r`-steps, and `sem` is injective on
`r`-normal forms, then semantically equal elements are joinable under `r`. -/
theorem joinable_of_rewriting_normalForm {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} (h : sem a = sem b) :
    Joinable r a b := by
  obtain ⟨a', haa', hna'⟩ := exists_normalForm_of_terminating hT a
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  have hsa : sem a' = sem b' :=
    (reflTransGen_map_eq hsem haa').symm.trans (h.trans (reflTransGen_map_eq hsem hbb'))
  have heq : a' = b' := hinj a' b' hna' hnb' hsa
  exact ⟨b', heq ▸ haa', hbb'⟩

/-- Under termination, soundness of `sem`, and injectivity of `sem` on normal forms, semantic
equality coincides with `r`-convertibility (`Relation.EqvGen r`). -/
theorem eqvGen_iff_sem_eq_of_rewriting {α : Type u} {β : Type v}
    {r : α → α → Prop} {sem : α → β}
    (hT : Terminating r)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} :
    sem a = sem b ↔ Relation.EqvGen r a b := by
  constructor
  · intro h
    obtain ⟨c, hac, hbc⟩ := joinable_of_rewriting_normalForm hT hsem hinj h
    exact .trans _ _ _ (eqvGen_of_reflTransGen hac) (.symm _ _ (eqvGen_of_reflTransGen hbc))
  · exact eqvGen_map_eq hsem

/-- **Generic Rewriting Completeness (up to `toSyntax`)**: if `r` is terminating, sound for
both `toSyntax` and `sem`, and `sem` separates normal forms up to `toSyntax`, then semantic
equality implies syntactic equality `toSyntax a = toSyntax b`. -/
theorem eq_of_rewriting_normalForm_upTo {α : Type u} {β : Type v} {γ : Type w}
    {r : α → α → Prop} {toSyntax : α → γ} {sem : α → β}
    (hT : Terminating r)
    (hsyn : ∀ a b, r a b → toSyntax a = toSyntax b)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → toSyntax a = toSyntax b)
    {a b : α} (h : sem a = sem b) :
    toSyntax a = toSyntax b := by
  obtain ⟨a', haa', hna'⟩ := exists_normalForm_of_terminating hT a
  obtain ⟨b', hbb', hnb'⟩ := exists_normalForm_of_terminating hT b
  have hsa : sem a' = sem b' :=
    (reflTransGen_map_eq hsem haa').symm.trans (h.trans (reflTransGen_map_eq hsem hbb'))
  have hsyn' : toSyntax a' = toSyntax b' := hinj a' b' hna' hnb' hsa
  exact (reflTransGen_map_eq hsyn haa').trans (hsyn'.trans (reflTransGen_map_eq hsyn hbb').symm)

/-- **Generic Rewriting Completeness**: if `r` is terminating, sound for both `toSyntax` and
`sem`, and `sem` is injective on `r`-normal forms, then `sem a = sem b → toSyntax a = toSyntax b`.
(Termination and injectivity of `sem` on normal forms already entail confluence via
`confluent_of_terminating_sem_inj`.) -/
theorem eq_of_rewriting_normalForm {α : Type u} {β : Type v} {γ : Type w}
    {r : α → α → Prop} {toSyntax : α → γ} {sem : α → β}
    (hT : Terminating r)
    (hsyn : ∀ a b, r a b → toSyntax a = toSyntax b)
    (hsem : ∀ a b, r a b → sem a = sem b)
    (hinj : ∀ a b, NormalForm r a → NormalForm r b → sem a = sem b → a = b)
    {a b : α} (h : sem a = sem b) :
    toSyntax a = toSyntax b :=
  eq_of_rewriting_normalForm_upTo hT hsyn hsem
    (fun a b ha hb h' => congrArg toSyntax (hinj a b ha hb h')) h

/-- **PROP Completeness by Rewriting (up to `proj`)**: given a surjective PROP functor
`proj : PROPFunctor F P`, a semantic PROP functor `I : PROPFunctor P S`, and a terminating
rewrite family `r` on `F` that is sound for `proj`, if `I.map ∘ proj.map` separates `r`-normal
forms up to `proj.map`, then `I` is faithful on every hom-set of `P`. -/
theorem prop_faithful_of_rewriting_upTo {F : PROP.{u₁}} {P : PROP.{u₂}} {S : PROP.{u₃}}
    (proj : PROPFunctor F P) (I : PROPFunctor P S)
    (r : ∀ {m n : ℕ}, F.Hom m n → F.Hom m n → Prop)
    (hsurj : ∀ {m n : ℕ} (f : P.Hom m n), ∃ x : F.Hom m n, proj.map x = f)
    (hT : ∀ {m n : ℕ}, Terminating (@r m n))
    (hsound : ∀ {m n : ℕ} (x y : F.Hom m n), r x y → proj.map x = proj.map y)
    (hinj : ∀ {m n : ℕ} (x y : F.Hom m n), NormalForm (@r m n) x → NormalForm (@r m n) y →
      I.map (proj.map x) = I.map (proj.map y) → proj.map x = proj.map y)
    {m n : ℕ} (f g : P.Hom m n) (h : I.map f = I.map g) :
    f = g := by
  obtain ⟨x, rfl⟩ := hsurj f
  obtain ⟨y, rfl⟩ := hsurj g
  exact eq_of_rewriting_normalForm_upTo (r := @r m n) (toSyntax := proj.map)
    (sem := fun z => I.map (proj.map z))
    hT (fun a b hab => hsound a b hab) (fun a b hab => congrArg I.map (hsound a b hab))
    (fun a b ha hb hsem => hinj a b ha hb hsem) h

/-- **PROP Completeness by Rewriting**: given a surjective PROP functor `proj : PROPFunctor F P`,
a semantic PROP functor `I : PROPFunctor P S`, and a terminating rewrite family `r` on `F` that is
sound for `proj`, if `I.map ∘ proj.map` is injective on `r`-normal forms, then `I` is faithful
on every hom-set of `P`. -/
theorem prop_faithful_of_rewriting {F : PROP.{u₁}} {P : PROP.{u₂}} {S : PROP.{u₃}}
    (proj : PROPFunctor F P) (I : PROPFunctor P S)
    (r : ∀ {m n : ℕ}, F.Hom m n → F.Hom m n → Prop)
    (hsurj : ∀ {m n : ℕ} (f : P.Hom m n), ∃ x : F.Hom m n, proj.map x = f)
    (hT : ∀ {m n : ℕ}, Terminating (@r m n))
    (hsound : ∀ {m n : ℕ} (x y : F.Hom m n), r x y → proj.map x = proj.map y)
    (hinj : ∀ {m n : ℕ} (x y : F.Hom m n), NormalForm (@r m n) x → NormalForm (@r m n) y →
      I.map (proj.map x) = I.map (proj.map y) → x = y)
    {m n : ℕ} (f g : P.Hom m n) (h : I.map f = I.map g) :
    f = g :=
  prop_faithful_of_rewriting_upTo proj I (@r) hsurj hT hsound
    (fun x y hx hy hsem => congrArg proj.map (hinj x y hx hy hsem)) f g h

end CompletenessBridges

/-! ### Section 6: DPOI Rewriting Specialization -/

section DPOIBridge

open OpenHypergraphs DPORewriting

/-- Single-step DPOI rewriting lifted to isomorphism classes of open hypergraphs
(`OpenHypergraph S p q`, the hom-sets of `OpenHypergraphPROP S`). -/
def DPOIStepQuot {S : PROPSignature.{0}} (rules : Set (DPORule S))
    {p q : ℕ} (x y : OpenHypergraph S p q) : Prop :=
  ∃ G H : RawOpenHypergraph S p q,
    OpenHypergraph.mk G = x ∧ OpenHypergraph.mk H = y ∧ DPOIStepOnSet rules G H

/-- Soundness of single-step quotiented DPOI rewriting with respect to
`OpenHypergraphPROP.elim F interp`. -/
theorem dpoiStepQuot_sound {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ} {x y : OpenHypergraph S p q} (hstep : DPOIStepQuot rules x y) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y := by
  rcases hstep with ⟨G, H, rfl, rfl, r, hr, ⟨step⟩⟩
  exact dpoi_sound F interp step (hrules r hr)

/-- Soundness of multi-step quotiented DPOI rewriting with respect to
`OpenHypergraphPROP.elim F interp`. -/
theorem dpoiStepQuot_star_sound {S : PROPSignature.{0}} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ} {x y : OpenHypergraph S p q}
    (hstar : Relation.ReflTransGen (DPOIStepQuot rules) x y) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  reflTransGen_map_eq (fun _ _ h => dpoiStepQuot_sound F interp rules hrules h) hstar

/-- Newman's Lemma specialized to quotiented DPOI rewriting on `OpenHypergraph S p q`. -/
theorem dpoi_confluent_of_terminating_locallyConfluent {S : PROPSignature.{0}}
    (rules : Set (DPORule S)) {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hLC : LocallyConfluent (@DPOIStepQuot S rules p q)) :
    Confluent (@DPOIStepQuot S rules p q) :=
  newman_lemma hT hLC

/-- Newman's Lemma specialized to raw DPOI rewriting (`DPOIStepOnSet`) on
`RawOpenHypergraph S p q`. -/
theorem dpoi_raw_confluent_of_terminating_locallyConfluent {S : PROPSignature.{0}}
    (rules : Set (DPORule S)) {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hLC : LocallyConfluent (@DPOIStepOnSet S rules p q)) :
    Confluent (@DPOIStepOnSet S rules p q) :=
  newman_lemma hT hLC

/-- **DPOI Rewriting Completeness on `OpenHypergraph S p q` (up to `elim`)**: if a DPOI rule set
`rules` is validated in `(P, F, interp)`, `DPOIStepQuot rules` is terminating at `(p, q)`, and a
semantic PROP functor `I : PROPFunctor P M` separates `DPOIStepQuot`-normal forms up to
`OpenHypergraphPROP.elim F interp`, then `I` is complete on the image of `elim` at `(p, q)`. -/
theorem dpoi_complete_of_rewriting_upTo {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ x y : OpenHypergraph S p q,
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y)
    {x y : OpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map x) =
      I.map ((OpenHypergraphPROP.elim F interp).map y)) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  eq_of_rewriting_normalForm_upTo
    (r := @DPOIStepQuot S rules p q)
    (toSyntax := (OpenHypergraphPROP.elim F interp).map)
    (sem := fun z => I.map ((OpenHypergraphPROP.elim F interp).map z))
    hT
    (fun _ _ hstep => dpoiStepQuot_sound F interp rules hrules hstep)
    (fun _ _ hstep => congrArg I.map (dpoiStepQuot_sound F interp rules hrules hstep))
    hinj h

/-- **DPOI Rewriting Completeness on `OpenHypergraph S p q`**: if a DPOI rule set `rules` is
validated in `(P, F, interp)`, `DPOIStepQuot rules` is terminating at `(p, q)`, and a semantic PROP
functor `I : PROPFunctor P M` is injective on `DPOIStepQuot`-normal forms, then `I` is complete
on the `OpenHypergraphPROP.elim F interp` image at `(p, q)`.
(Termination plus semantic injectivity on normal forms already implies confluence via
`confluent_of_terminating_sem_inj`; see `dpoi_confluent_of_terminating_locallyConfluent` when
establishing confluence independently via Newman's Lemma.) -/
theorem dpoi_complete_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ x y : OpenHypergraph S p q,
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      x = y)
    {x y : OpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map x) =
      I.map ((OpenHypergraphPROP.elim F interp).map y)) :
    (OpenHypergraphPROP.elim F interp).map x = (OpenHypergraphPROP.elim F interp).map y :=
  dpoi_complete_of_rewriting_upTo F interp I rules hrules hT
    (fun x y hx hy hsem => congrArg (OpenHypergraphPROP.elim F interp).map (hinj x y hx hy hsem)) h

/-- **DPOI Faithfulness on `P`**: if `OpenHypergraphPROP.elim F interp` is surjective on hom-sets,
`rules` is sound in `(P, F, interp)`, `DPOIStepQuot rules` is terminating, and `I` is injective on
`DPOIStepQuot`-normal forms, then `I : PROPFunctor P M` is faithful on every hom-set of `P`. -/
theorem dpoi_faithful_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hsurj : ∀ {p q : ℕ} (f : P.Hom p q),
      ∃ x : OpenHypergraph S p q, (OpenHypergraphPROP.elim F interp).map x = f)
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    (hT : ∀ {p q : ℕ}, Terminating (@DPOIStepQuot S rules p q))
    (hinj : ∀ {p q : ℕ} (x y : OpenHypergraph S p q),
      NormalForm (@DPOIStepQuot S rules p q) x → NormalForm (@DPOIStepQuot S rules p q) y →
      I.map ((OpenHypergraphPROP.elim F interp).map x) =
        I.map ((OpenHypergraphPROP.elim F interp).map y) →
      x = y)
    {p q : ℕ} (f g : P.Hom p q) (h : I.map f = I.map g) :
    f = g :=
  prop_faithful_of_rewriting (OpenHypergraphPROP.elim F interp) I (@DPOIStepQuot S rules)
    hsurj hT (fun _ _ hstep => dpoiStepQuot_sound F interp rules hrules hstep) hinj f g h

/-- **Raw DPOI Rewriting Completeness**: direct specialization to `DPORewriting.DPOIStepOnSet`
on `RawOpenHypergraph S p q`. If `rules` is sound in `(P, F, interp)`, `DPOIStepOnSet rules` is
terminating, and `I` separates `DPOIStepOnSet`-normal forms up to `elim ∘ mk`, then `I` is
complete on the `elim ∘ mk` image. -/
theorem dpoi_raw_complete_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hinj : ∀ G H : RawOpenHypergraph S p q,
      NormalForm (@DPOIStepOnSet S rules p q) G → NormalForm (@DPOIStepOnSet S rules p q) H →
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
        I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H)) →
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))
    {G H : RawOpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))) :
    (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G) =
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H) :=
  eq_of_rewriting_normalForm_upTo
    (r := @DPOIStepOnSet S rules p q)
    (toSyntax := fun G => (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G))
    (sem := fun G => I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)))
    hT
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => dpoi_sound F interp step (hrules r hr))
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => congrArg I.map (dpoi_sound F interp step (hrules r hr)))
    hinj h

/-- **`DPOIStar`-Joinability from Semantic Equality**: if `rules` is sound in `(P, F, interp)`,
`DPOIStepOnSet rules` is terminating, and `I.map ∘ elim.map ∘ mk` is injective on
`DPOIStepOnSet`-normal forms, then semantically equal raw open hypergraphs admit a common
`DPOIStar`-reduct. -/
theorem dpoiStar_joinable_of_rewriting {S : PROPSignature.{0}} {P : PROP.{u₁}} {M : PROP.{u₂}}
    (F : SpecialCommFrobInPROP P) (interp : ∀ {a b : ℕ}, S.Gen a b → P.Hom a b)
    (I : PROPFunctor P M) (rules : Set (DPORule S))
    (hrules : ∀ r ∈ rules,
      (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.lhs) =
        (OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk r.rhs))
    {p q : ℕ}
    (hT : Terminating (@DPOIStepOnSet S rules p q))
    (hinj : ∀ G H : RawOpenHypergraph S p q,
      NormalForm (@DPOIStepOnSet S rules p q) G → NormalForm (@DPOIStepOnSet S rules p q) H →
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
        I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H)) →
      G = H)
    {G H : RawOpenHypergraph S p q}
    (h : I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk G)) =
      I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk H))) :
    ∃ K : RawOpenHypergraph S p q, DPOIStar rules G K ∧ DPOIStar rules H K :=
  joinable_of_rewriting_normalForm
    (r := @DPOIStepOnSet S rules p q)
    (sem := fun X => I.map ((OpenHypergraphPROP.elim F interp).map (OpenHypergraph.mk X)))
    hT
    (fun _ _ ⟨r, hr, ⟨step⟩⟩ => congrArg I.map (dpoi_sound F interp step (hrules r hr)))
    hinj h

end DPOIBridge

end ARS

end CoherenceTheorems
