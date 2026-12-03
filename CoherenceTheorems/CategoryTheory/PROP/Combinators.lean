/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Basic

/-!
# PROP Combinators: Quotients and Coproducts

This file constructs universal combinators on bundled PROPs and dagger PROPs:

* **`DaggerPROPFunctor` helpers**: extensionality (`DaggerPROPFunctor.ext`), identity
  (`DaggerPROPFunctor.id`), composition (`DaggerPROPFunctor.comp`), and `homCast` preservation.
* **Quotients of PROPs (`QuotPROP` and `DaggerQuotPROP`)**:
  given a PROP `P` and a family of relations `R` on its hom-sets, `PROPCon P R` is the smallest
  monoidal congruence containing `R`, and `QuotPROP P R` is the quotient PROP equipped with
  canonical projection `QuotPROP.proj` and universal property `QuotPROP.lift` /
  `QuotPROP.lift_unique`. `DaggerQuotPROP` does the same for dagger PROPs via `DaggerPROPCon`.
* **Coproducts of PROPs (`CoprodPROP` and `DaggerCoprodPROP`)**:
  the coproduct of two PROPs `P` and `Q` (equivalently, the pushout over the permutation PROP)
  constructed from syntactic terms `CoprodTerm P Q` quotiented by the PROP axioms and
  functoriality of `ofLeft` and `ofRight`, equipped with `CoprodPROP.inl`, `CoprodPROP.inr`,
  `CoprodPROP.elim`, and uniqueness `CoprodPROP.elim_unique`. `DaggerCoprodPROP` provides the
  dagger-PROP counterpart.
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄ v w

namespace CoherenceTheorems

/-! ### `DaggerPROPFunctor` Helpers -/

namespace DaggerPROPFunctor

@[ext]
theorem ext {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {F G : DaggerPROPFunctor P Q}
    (h : ∀ {m n : ℕ} (f : P.Hom m n), F.map f = G.map f) : F = G := by
  cases F; cases G
  simp only [mk.injEq]
  exact PROPFunctor.ext h

/-- Identity dagger PROP functor. -/
def id (P : DaggerPROP.{u}) : DaggerPROPFunctor P P where
  toPROPFunctor := PROPFunctor.id P.toPROP
  map_dagger _ := rfl

/-- Composition of dagger PROP functors. -/
def comp {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {R : DaggerPROP.{u₃}}
    (F : DaggerPROPFunctor P Q) (G : DaggerPROPFunctor Q R) : DaggerPROPFunctor P R where
  toPROPFunctor := F.toPROPFunctor.comp G.toPROPFunctor
  map_dagger f := by
    change G.map (F.map (P.dagger f)) = R.dagger (G.map (F.map f))
    rw [F.map_dagger, G.map_dagger]

@[simp]
theorem id_map {P : DaggerPROP.{u}} {m n : ℕ} (f : P.Hom m n) :
    (DaggerPROPFunctor.id P).map f = f :=
  rfl

@[simp]
theorem comp_map {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {R : DaggerPROP.{u₃}}
    (F : DaggerPROPFunctor P Q) (G : DaggerPROPFunctor Q R) {m n : ℕ} (f : P.Hom m n) :
    (F.comp G).map f = G.map (F.map f) :=
  rfl

@[simp]
theorem id_comp {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} (F : DaggerPROPFunctor P Q) :
    (DaggerPROPFunctor.id P).comp F = F :=
  rfl

@[simp]
theorem comp_id {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} (F : DaggerPROPFunctor P Q) :
    F.comp (DaggerPROPFunctor.id Q) = F :=
  rfl

@[simp]
theorem comp_assoc {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} {R : DaggerPROP.{u₃}}
    {S : DaggerPROP.{u₄}} (F : DaggerPROPFunctor P Q) (G : DaggerPROPFunctor Q R)
    (H : DaggerPROPFunctor R S) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  rfl

/-- Any `DaggerPROPFunctor` preserves `homCast`. -/
theorem map_homCast {P : DaggerPROP.{u₁}} {Q : DaggerPROP.{u₂}} (F : DaggerPROPFunctor P Q)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    F.map (homCast hm hn f) = homCast hm hn (F.map f) := by
  subst hm; subst hn; rfl

end DaggerPROPFunctor

/-! ### Quotient of a `PROP` (`QuotPROP`) -/

/-- The smallest monoidal congruence on a PROP `P` containing a relation `R`. -/
inductive PROPCon (P : PROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop
  | of {m n : ℕ} {f g : P.Hom m n} : R f g → PROPCon P R f g
  | refl {m n : ℕ} (f : P.Hom m n) : PROPCon P R f f
  | symm {m n : ℕ} {f g : P.Hom m n} : PROPCon P R f g → PROPCon P R g f
  | trans {m n : ℕ} {f g h : P.Hom m n} :
      PROPCon P R f g → PROPCon P R g h → PROPCon P R f h
  | comp {m n k : ℕ} {f₁ f₂ : P.Hom m n} {g₁ g₂ : P.Hom n k} :
      PROPCon P R f₁ f₂ → PROPCon P R g₁ g₂ → PROPCon P R (P.comp f₁ g₁) (P.comp f₂ g₂)
  | tensor {m₁ n₁ m₂ n₂ : ℕ} {f₁ f₂ : P.Hom m₁ n₁} {g₁ g₂ : P.Hom m₂ n₂} :
      PROPCon P R f₁ f₂ → PROPCon P R g₁ g₂ → PROPCon P R (P.tensor f₁ g₁) (P.tensor f₂ g₂)

theorem PROPCon.equivalence (P : PROP.{u})
    (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) (m n : ℕ) :
    Equivalence (@PROPCon P R m n) where
  refl := .refl
  symm := .symm
  trans := .trans

private theorem quot_exact_of_equiv {α : Sort u} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ {x y}, r x y → r y x)
    (htrans : ∀ {x y z}, r x y → r y z → r x z)
    {a b : α} (h : Quot.mk r a = Quot.mk r b) : r a b := by
  let P : Quot r → Prop := Quot.lift (r a) (fun _ _ hxy =>
    propext ⟨fun hax => htrans hax hxy, fun hay => htrans hay (hsymm hxy)⟩)
  exact (congrArg P h).mp (hrefl a)

theorem PROPCon.exact {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n}
    (h : Quot.mk (@PROPCon P R m n) f = Quot.mk (@PROPCon P R m n) g) :
    PROPCon P R f g :=
  quot_exact_of_equiv PROPCon.refl PROPCon.symm PROPCon.trans h

private theorem homCast_quotPROP_mk {P : PROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    homCast (Hom := fun m n => Quot (@PROPCon P R m n)) hm hn (Quot.mk _ f) =
      Quot.mk _ (homCast hm hn f) := by
  subst hm; subst hn; rfl

/-- The quotient of a PROP `P` by the monoidal congruence generated by `R`. -/
def QuotPROP (P : PROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) : PROP.{u} where
  Hom m n := Quot (@PROPCon P R m n)
  id n := Quot.mk _ (P.id n)
  comp := Quot.lift₂ (fun f g => Quot.mk _ (P.comp f g))
    (fun _ _ _ h => Quot.sound (.comp (.refl _) h))
    (fun _ _ _ h => Quot.sound (.comp h (.refl _)))
  tensor := Quot.lift₂ (fun f g => Quot.mk _ (P.tensor f g))
    (fun _ _ _ h => Quot.sound (.tensor (.refl _) h))
    (fun _ _ _ h => Quot.sound (.tensor h (.refl _)))
  braid m n := Quot.mk _ (P.braid m n)
  id_comp f := Quot.inductionOn f fun a => congrArg (Quot.mk _) (P.id_comp a)
  comp_id f := Quot.inductionOn f fun a => congrArg (Quot.mk _) (P.comp_id a)
  assoc f g h :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.inductionOn h fun c =>
      congrArg (Quot.mk _) (P.assoc a b c)
  tensor_id m n := congrArg (Quot.mk _) (P.tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn g₁ fun b₁ =>
      Quot.inductionOn f₂ fun a₂ => Quot.inductionOn g₂ fun b₂ =>
        congrArg (Quot.mk _) (P.tensor_comp a₁ b₁ a₂ b₂)
  tensor_assoc f₁ f₂ f₃ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn f₂ fun a₂ => Quot.inductionOn f₃ fun a₃ => by
      change homCast (Hom := fun m n => Quot (@PROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor (P.tensor a₁ a₂) a₃)) = Quot.mk _ (P.tensor a₁ (P.tensor a₂ a₃))
      rw [homCast_quotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_assoc a₁ a₂ a₃)
  tensor_zero_left f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@PROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor (P.id 0) a)) = Quot.mk _ a
      rw [homCast_quotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_zero_left a)
  tensor_zero_right f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@PROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor a (P.id 0))) = Quot.mk _ a
      rw [homCast_quotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_zero_right a)
  braid_natural f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b =>
      congrArg (Quot.mk _) (P.braid_natural a b)
  braid_symm m n := congrArg (Quot.mk _) (P.braid_symm m n)
  braid_hexagon m n k := by
    change homCast (Hom := fun m n => Quot (@PROPCon P R m n)) _ _
        (Quot.mk _ (P.braid m (n + k))) =
      Quot.lift₂ (fun f g => Quot.mk _ (P.comp f g)) _ _
        (Quot.mk _ (P.tensor (P.braid m n) (P.id k)))
        (homCast (Hom := fun m n => Quot (@PROPCon P R m n)) _ _
          (Quot.mk _ (P.tensor (P.id n) (P.braid m k))))
    rw [homCast_quotPROP_mk, homCast_quotPROP_mk]
    exact congrArg (Quot.mk _) (P.braid_hexagon m n k)

namespace QuotPROP

/-- The canonical quotient projection `P ⟶ QuotPROP P R`. -/
def proj (P : PROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    PROPFunctor P (QuotPROP P R) where
  map f := Quot.mk _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_braid _ _ := rfl

/-- The quotient projection `QuotPROP.proj P R` is surjective on every hom-set. -/
theorem proj_surjective (P : PROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop)
    {m n : ℕ} (q : (QuotPROP P R).Hom m n) :
    ∃ f : P.Hom m n, (proj P R).map f = q :=
  Quot.inductionOn q fun f => ⟨f, rfl⟩

/-- Induction principle for morphisms in `QuotPROP P R`. -/
theorem inductionOn {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {motive : (QuotPROP P R).Hom m n → Prop}
    (h : ∀ f : P.Hom m n, motive ((proj P R).map f))
    (q : (QuotPROP P R).Hom m n) : motive q :=
  Quot.inductionOn q h

/-- Morphisms related by `R` become equal in `QuotPROP P R`. -/
theorem sound {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} (h : R f g) :
    (proj P R).map f = (proj P R).map g :=
  Quot.sound (.of h)

/-- Morphisms related by `PROPCon P R` become equal in `QuotPROP P R`. -/
theorem sound_con {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} (h : PROPCon P R f g) :
    (proj P R).map f = (proj P R).map g :=
  Quot.sound h

/-- Exactness of `QuotPROP`: equality of projected morphisms implies `PROPCon P R`. -/
theorem exact {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n}
    (h : (proj P R).map f = (proj P R).map g) :
    PROPCon P R f g :=
  PROPCon.exact h

/-- Two morphisms of `P` have the same image in `QuotPROP P R` iff they are related by
`PROPCon P R`. -/
theorem proj_map_eq_iff {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} :
    (proj P R).map f = (proj P R).map g ↔ PROPCon P R f g :=
  ⟨exact, sound_con⟩

theorem map_respects_con {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : PROP.{v}} (F : PROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    {m n : ℕ} {f g : P.Hom m n} (h : PROPCon P R f g) :
    F.map f = F.map g := by
  induction h with
  | of hr => exact hR hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => rw [F.map_comp, F.map_comp, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => rw [F.map_tensor, F.map_tensor, ih₁, ih₂]

/-- Universal property of `QuotPROP P R`: any `PROPFunctor P Q` respecting `R` descends to a
`PROPFunctor (QuotPROP P R) Q`. -/
def lift {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {Q : PROP.{v}}
    (F : PROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    PROPFunctor (QuotPROP P R) Q where
  map := Quot.lift F.map (fun _ _ h => map_respects_con F hR h)
  map_id n := F.map_id n
  map_comp f g := Quot.inductionOn f fun a => Quot.inductionOn g fun b => F.map_comp a b
  map_tensor f g := Quot.inductionOn f fun a => Quot.inductionOn g fun b => F.map_tensor a b
  map_braid m n := F.map_braid m n

@[simp]
theorem lift_proj_map {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : PROP.{v}} (F : PROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    {m n : ℕ} (f : P.Hom m n) :
    (lift F hR).map ((proj P R).map f) = F.map f :=
  rfl

@[simp]
theorem lift_comp_proj {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : PROP.{v}} (F : PROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (proj P R).comp (lift F hR) = F :=
  rfl

/-- Extensionality for PROP functors out of `QuotPROP P R`. -/
theorem hom_ext {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : PROP.{v}} {G₁ G₂ : PROPFunctor (QuotPROP P R) Q}
    (h : (proj P R).comp G₁ = (proj P R).comp G₂) :
    G₁ = G₂ := by
  ext m n q
  refine inductionOn (motive := fun q => G₁.map q = G₂.map q) (fun f => ?_) q
  exact congrArg (fun H : PROPFunctor P Q => H.map f) h

/-- Uniqueness of the universal lift out of `QuotPROP P R`. -/
theorem lift_unique {P : PROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : PROP.{v}} (F : PROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    (G : PROPFunctor (QuotPROP P R) Q)
    (hG : (proj P R).comp G = F) :
    G = lift F hR :=
  hom_ext (hG.trans (lift_comp_proj F hR).symm)

end QuotPROP

/-! ### Quotient of a `DaggerPROP` (`DaggerQuotPROP`) -/

/-- The smallest dagger-monoidal congruence on a dagger PROP `P` containing a relation `R`. -/
inductive DaggerPROPCon (P : DaggerPROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop
  | of {m n : ℕ} {f g : P.Hom m n} : R f g → DaggerPROPCon P R f g
  | refl {m n : ℕ} (f : P.Hom m n) : DaggerPROPCon P R f f
  | symm {m n : ℕ} {f g : P.Hom m n} : DaggerPROPCon P R f g → DaggerPROPCon P R g f
  | trans {m n : ℕ} {f g h : P.Hom m n} :
      DaggerPROPCon P R f g → DaggerPROPCon P R g h → DaggerPROPCon P R f h
  | comp {m n k : ℕ} {f₁ f₂ : P.Hom m n} {g₁ g₂ : P.Hom n k} :
      DaggerPROPCon P R f₁ f₂ → DaggerPROPCon P R g₁ g₂ →
        DaggerPROPCon P R (P.comp f₁ g₁) (P.comp f₂ g₂)
  | tensor {m₁ n₁ m₂ n₂ : ℕ} {f₁ f₂ : P.Hom m₁ n₁} {g₁ g₂ : P.Hom m₂ n₂} :
      DaggerPROPCon P R f₁ f₂ → DaggerPROPCon P R g₁ g₂ →
        DaggerPROPCon P R (P.tensor f₁ g₁) (P.tensor f₂ g₂)
  | dagger {m n : ℕ} {f g : P.Hom m n} :
      DaggerPROPCon P R f g → DaggerPROPCon P R (P.dagger f) (P.dagger g)

theorem DaggerPROPCon.equivalence (P : DaggerPROP.{u})
    (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) (m n : ℕ) :
    Equivalence (@DaggerPROPCon P R m n) where
  refl := .refl
  symm := .symm
  trans := .trans

theorem DaggerPROPCon.exact {P : DaggerPROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n}
    (h : Quot.mk (@DaggerPROPCon P R m n) f = Quot.mk (@DaggerPROPCon P R m n) g) :
    DaggerPROPCon P R f g :=
  quot_exact_of_equiv DaggerPROPCon.refl DaggerPROPCon.symm DaggerPROPCon.trans h

private theorem homCast_daggerQuotPROP_mk {P : DaggerPROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (f : P.Hom m₁ n₁) :
    homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) hm hn (Quot.mk _ f) =
      Quot.mk _ (homCast hm hn f) := by
  subst hm; subst hn; rfl

/-- The quotient of a dagger PROP `P` by the dagger-monoidal congruence generated by `R`. -/
def DaggerQuotPROP (P : DaggerPROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    DaggerPROP.{u} where
  Hom m n := Quot (@DaggerPROPCon P R m n)
  id n := Quot.mk _ (P.id n)
  comp := Quot.lift₂ (fun f g => Quot.mk _ (P.comp f g))
    (fun _ _ _ h => Quot.sound (.comp (.refl _) h))
    (fun _ _ _ h => Quot.sound (.comp h (.refl _)))
  tensor := Quot.lift₂ (fun f g => Quot.mk _ (P.tensor f g))
    (fun _ _ _ h => Quot.sound (.tensor (.refl _) h))
    (fun _ _ _ h => Quot.sound (.tensor h (.refl _)))
  braid m n := Quot.mk _ (P.braid m n)
  id_comp f := Quot.inductionOn f fun a => congrArg (Quot.mk _) (P.id_comp a)
  comp_id f := Quot.inductionOn f fun a => congrArg (Quot.mk _) (P.comp_id a)
  assoc f g h :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.inductionOn h fun c =>
      congrArg (Quot.mk _) (P.assoc a b c)
  tensor_id m n := congrArg (Quot.mk _) (P.tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn g₁ fun b₁ =>
      Quot.inductionOn f₂ fun a₂ => Quot.inductionOn g₂ fun b₂ =>
        congrArg (Quot.mk _) (P.tensor_comp a₁ b₁ a₂ b₂)
  tensor_assoc f₁ f₂ f₃ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn f₂ fun a₂ => Quot.inductionOn f₃ fun a₃ => by
      change homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor (P.tensor a₁ a₂) a₃)) = Quot.mk _ (P.tensor a₁ (P.tensor a₂ a₃))
      rw [homCast_daggerQuotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_assoc a₁ a₂ a₃)
  tensor_zero_left f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor (P.id 0) a)) = Quot.mk _ a
      rw [homCast_daggerQuotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_zero_left a)
  tensor_zero_right f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) _ _
        (Quot.mk _ (P.tensor a (P.id 0))) = Quot.mk _ a
      rw [homCast_daggerQuotPROP_mk]
      exact congrArg (Quot.mk _) (P.tensor_zero_right a)
  braid_natural f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b =>
      congrArg (Quot.mk _) (P.braid_natural a b)
  braid_symm m n := congrArg (Quot.mk _) (P.braid_symm m n)
  braid_hexagon m n k := by
    change homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) _ _
        (Quot.mk _ (P.braid m (n + k))) =
      Quot.lift₂ (fun f g => Quot.mk _ (P.comp f g)) _ _
        (Quot.mk _ (P.tensor (P.braid m n) (P.id k)))
        (homCast (Hom := fun m n => Quot (@DaggerPROPCon P R m n)) _ _
          (Quot.mk _ (P.tensor (P.id n) (P.braid m k))))
    rw [homCast_daggerQuotPROP_mk, homCast_daggerQuotPROP_mk]
    exact congrArg (Quot.mk _) (P.braid_hexagon m n k)
  dagger := Quot.lift (fun f => Quot.mk _ (P.dagger f))
    (fun _ _ h => Quot.sound (.dagger h))
  dagger_id n := congrArg (Quot.mk _) (P.dagger_id n)
  dagger_comp f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b =>
      congrArg (Quot.mk _) (P.dagger_comp a b)
  dagger_dagger f := Quot.inductionOn f fun a => congrArg (Quot.mk _) (P.dagger_dagger a)
  dagger_tensor f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b =>
      congrArg (Quot.mk _) (P.dagger_tensor a b)
  dagger_braid m n := congrArg (Quot.mk _) (P.dagger_braid m n)

namespace DaggerQuotPROP

/-- The canonical dagger quotient projection `P ⟶ DaggerQuotPROP P R`. -/
def proj (P : DaggerPROP.{u}) (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop) :
    DaggerPROPFunctor P (DaggerQuotPROP P R) where
  map f := Quot.mk _ f
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_braid _ _ := rfl
  map_dagger _ := rfl

/-- The quotient projection `DaggerQuotPROP.proj P R` is surjective on every hom-set. -/
theorem proj_surjective (P : DaggerPROP.{u})
    (R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop)
    {m n : ℕ} (q : (DaggerQuotPROP P R).Hom m n) :
    ∃ f : P.Hom m n, (proj P R).map f = q :=
  Quot.inductionOn q fun f => ⟨f, rfl⟩

/-- Induction principle for morphisms in `DaggerQuotPROP P R`. -/
theorem inductionOn {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {motive : (DaggerQuotPROP P R).Hom m n → Prop}
    (h : ∀ f : P.Hom m n, motive ((proj P R).map f))
    (q : (DaggerQuotPROP P R).Hom m n) : motive q :=
  Quot.inductionOn q h

/-- Morphisms related by `R` become equal in `DaggerQuotPROP P R`. -/
theorem sound {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} (h : R f g) :
    (proj P R).map f = (proj P R).map g :=
  Quot.sound (.of h)

/-- Morphisms related by `DaggerPROPCon P R` become equal in `DaggerQuotPROP P R`. -/
theorem sound_con {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} (h : DaggerPROPCon P R f g) :
    (proj P R).map f = (proj P R).map g :=
  Quot.sound h

/-- Exactness of `DaggerQuotPROP`: equality of projected morphisms implies `DaggerPROPCon P R`. -/
theorem exact {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n}
    (h : (proj P R).map f = (proj P R).map g) :
    DaggerPROPCon P R f g :=
  DaggerPROPCon.exact h

/-- Two morphisms of `P` have the same image in `DaggerQuotPROP P R` iff they are related by
`DaggerPROPCon P R`. -/
theorem proj_map_eq_iff {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {m n : ℕ} {f g : P.Hom m n} :
    (proj P R).map f = (proj P R).map g ↔ DaggerPROPCon P R f g :=
  ⟨exact, sound_con⟩

theorem map_respects_con {P : DaggerPROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {Q : DaggerPROP.{v}}
    (F : DaggerPROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    {m n : ℕ} {f g : P.Hom m n} (h : DaggerPROPCon P R f g) :
    F.map f = F.map g := by
  induction h with
  | of hr => exact hR hr
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => rw [F.map_comp, F.map_comp, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => rw [F.map_tensor, F.map_tensor, ih₁, ih₂]
  | dagger _ ih => rw [F.map_dagger, F.map_dagger, ih]

/-- Universal property of `DaggerQuotPROP P R`: any `DaggerPROPFunctor P Q` respecting `R`
descends to a `DaggerPROPFunctor (DaggerQuotPROP P R) Q`. -/
def lift {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    DaggerPROPFunctor (DaggerQuotPROP P R) Q where
  map := Quot.lift F.map (fun _ _ h => map_respects_con F hR h)
  map_id n := F.map_id n
  map_comp f g := Quot.inductionOn f fun a => Quot.inductionOn g fun b => F.map_comp a b
  map_tensor f g := Quot.inductionOn f fun a => Quot.inductionOn g fun b => F.map_tensor a b
  map_braid m n := F.map_braid m n
  map_dagger f := Quot.inductionOn f fun a => F.map_dagger a

@[simp]
theorem lift_proj_map {P : DaggerPROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {Q : DaggerPROP.{v}}
    (F : DaggerPROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    {m n : ℕ} (f : P.Hom m n) :
    (lift F hR).map ((proj P R).map f) = F.map f :=
  rfl

@[simp]
theorem lift_comp_proj {P : DaggerPROP.{u}}
    {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop} {Q : DaggerPROP.{v}}
    (F : DaggerPROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g) :
    (proj P R).comp (lift F hR) = F :=
  rfl

/-- Extensionality for dagger PROP functors out of `DaggerQuotPROP P R`. -/
theorem hom_ext {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : DaggerPROP.{v}} {G₁ G₂ : DaggerPROPFunctor (DaggerQuotPROP P R) Q}
    (h : (proj P R).comp G₁ = (proj P R).comp G₂) :
    G₁ = G₂ := by
  ext m n q
  refine inductionOn (motive := fun q => G₁.map q = G₂.map q) (fun f => ?_) q
  exact congrArg (fun H : DaggerPROPFunctor P Q => H.map f) h

/-- Uniqueness of the universal lift out of `DaggerQuotPROP P R`. -/
theorem lift_unique {P : DaggerPROP.{u}} {R : ∀ {m n : ℕ}, P.Hom m n → P.Hom m n → Prop}
    {Q : DaggerPROP.{v}} (F : DaggerPROPFunctor P Q)
    (hR : ∀ {m n : ℕ} {f g : P.Hom m n}, R f g → F.map f = F.map g)
    (G : DaggerPROPFunctor (DaggerQuotPROP P R) Q)
    (hG : (proj P R).comp G = F) :
    G = lift F hR :=
  hom_ext (hG.trans (lift_comp_proj F hR).symm)

end DaggerQuotPROP

/-! ### Coproduct of Two `PROP`s (`CoprodPROP`) -/

/-- Formal syntactic terms in the coproduct of two PROPs `P` and `Q`. -/
inductive CoprodTerm (P : PROP.{u}) (Q : PROP.{v}) : ℕ → ℕ → Type (max u v)
  | ofLeft {m n : ℕ} (f : P.Hom m n) : CoprodTerm P Q m n
  | ofRight {m n : ℕ} (g : Q.Hom m n) : CoprodTerm P Q m n
  | id (n : ℕ) : CoprodTerm P Q n n
  | comp {m n k : ℕ} (f : CoprodTerm P Q m n) (g : CoprodTerm P Q n k) : CoprodTerm P Q m k
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : CoprodTerm P Q m₁ n₁) (g : CoprodTerm P Q m₂ n₂) :
      CoprodTerm P Q (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : CoprodTerm P Q (m + n) (n + m)

/-- Evaluate a `CoprodTerm P Q` in any target PROP `S` given functors from `P` and `Q`. -/
def CoprodTerm.eval {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) :
    ∀ {m n : ℕ}, CoprodTerm P Q m n → S.Hom m n
  | _, _, .ofLeft f => F.map f
  | _, _, .ofRight g => G.map g
  | _, _, .id n => S.id n
  | _, _, .comp f g => S.comp (f.eval F G) (g.eval F G)
  | _, _, .tensor f g => S.tensor (f.eval F G) (g.eval F G)
  | _, _, .braid m n => S.braid m n

theorem CoprodTerm.eval_homCast {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (t : CoprodTerm P Q m₁ n₁) :
    (homCast hm hn t).eval F G = homCast hm hn (t.eval F G) := by
  subst hm; subst hn; rfl

/-- The monoidal congruence on `CoprodTerm P Q` generated by the PROP axioms together with
strict PROP-functoriality of `ofLeft` and `ofRight`. -/
inductive CoprodCon (P : PROP.{u}) (Q : PROP.{v}) :
    ∀ {m n : ℕ}, CoprodTerm P Q m n → CoprodTerm P Q m n → Prop
  | refl {m n : ℕ} (t : CoprodTerm P Q m n) : CoprodCon P Q t t
  | symm {m n : ℕ} {t₁ t₂ : CoprodTerm P Q m n} :
      CoprodCon P Q t₁ t₂ → CoprodCon P Q t₂ t₁
  | trans {m n : ℕ} {t₁ t₂ t₃ : CoprodTerm P Q m n} :
      CoprodCon P Q t₁ t₂ → CoprodCon P Q t₂ t₃ → CoprodCon P Q t₁ t₃
  | comp_congr {m n k : ℕ} {f₁ f₂ : CoprodTerm P Q m n} {g₁ g₂ : CoprodTerm P Q n k} :
      CoprodCon P Q f₁ f₂ → CoprodCon P Q g₁ g₂ →
        CoprodCon P Q (.comp f₁ g₁) (.comp f₂ g₂)
  | tensor_congr {m₁ n₁ m₂ n₂ : ℕ}
      {f₁ f₂ : CoprodTerm P Q m₁ n₁} {g₁ g₂ : CoprodTerm P Q m₂ n₂} :
      CoprodCon P Q f₁ f₂ → CoprodCon P Q g₁ g₂ →
        CoprodCon P Q (.tensor f₁ g₁) (.tensor f₂ g₂)
  | id_comp {m n : ℕ} (f : CoprodTerm P Q m n) : CoprodCon P Q (.comp (.id m) f) f
  | comp_id {m n : ℕ} (f : CoprodTerm P Q m n) : CoprodCon P Q (.comp f (.id n)) f
  | assoc {m n k l : ℕ} (f : CoprodTerm P Q m n) (g : CoprodTerm P Q n k)
      (h : CoprodTerm P Q k l) :
      CoprodCon P Q (.comp (.comp f g) h) (.comp f (.comp g h))
  | tensor_id (m n : ℕ) : CoprodCon P Q (.tensor (.id m) (.id n)) (.id (m + n))
  | tensor_comp {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
      (f₁ : CoprodTerm P Q m₁ n₁) (g₁ : CoprodTerm P Q n₁ k₁)
      (f₂ : CoprodTerm P Q m₂ n₂) (g₂ : CoprodTerm P Q n₂ k₂) :
      CoprodCon P Q (.comp (.tensor f₁ f₂) (.tensor g₁ g₂))
        (.tensor (.comp f₁ g₁) (.comp f₂ g₂))
  | tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      (f₁ : CoprodTerm P Q m₁ n₁) (f₂ : CoprodTerm P Q m₂ n₂) (f₃ : CoprodTerm P Q m₃ n₃) :
      CoprodCon P Q (homCast (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
          (.tensor (.tensor f₁ f₂) f₃))
        (.tensor f₁ (.tensor f₂ f₃))
  | tensor_zero_left {m n : ℕ} (f : CoprodTerm P Q m n) :
      CoprodCon P Q (homCast (Nat.zero_add m) (Nat.zero_add n) (.tensor (.id 0) f)) f
  | tensor_zero_right {m n : ℕ} (f : CoprodTerm P Q m n) :
      CoprodCon P Q (homCast (Nat.add_zero m) (Nat.add_zero n) (.tensor f (.id 0))) f
  | braid_natural {m₁ n₁ m₂ n₂ : ℕ}
      (f : CoprodTerm P Q m₁ n₁) (g : CoprodTerm P Q m₂ n₂) :
      CoprodCon P Q (.comp (.tensor f g) (.braid n₁ n₂)) (.comp (.braid m₁ m₂) (.tensor g f))
  | braid_symm (m n : ℕ) : CoprodCon P Q (.comp (.braid m n) (.braid n m)) (.id (m + n))
  | braid_hexagon (m n k : ℕ) :
      CoprodCon P Q (homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (.braid m (n + k)))
        (.comp (.tensor (.braid m n) (.id k))
          (homCast (Nat.add_assoc n m k).symm rfl (.tensor (.id n) (.braid m k))))
  | ofLeft_id (n : ℕ) : CoprodCon P Q (.ofLeft (P.id n)) (.id n)
  | ofLeft_comp {m n k : ℕ} (f : P.Hom m n) (g : P.Hom n k) :
      CoprodCon P Q (.ofLeft (P.comp f g)) (.comp (.ofLeft f) (.ofLeft g))
  | ofLeft_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
      CoprodCon P Q (.ofLeft (P.tensor f g)) (.tensor (.ofLeft f) (.ofLeft g))
  | ofLeft_braid (m n : ℕ) : CoprodCon P Q (.ofLeft (P.braid m n)) (.braid m n)
  | ofRight_id (n : ℕ) : CoprodCon P Q (.ofRight (Q.id n)) (.id n)
  | ofRight_comp {m n k : ℕ} (f : Q.Hom m n) (g : Q.Hom n k) :
      CoprodCon P Q (.ofRight (Q.comp f g)) (.comp (.ofRight f) (.ofRight g))
  | ofRight_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : Q.Hom m₁ n₁) (g : Q.Hom m₂ n₂) :
      CoprodCon P Q (.ofRight (Q.tensor f g)) (.tensor (.ofRight f) (.ofRight g))
  | ofRight_braid (m n : ℕ) : CoprodCon P Q (.ofRight (Q.braid m n)) (.braid m n)

theorem CoprodCon.exact {P : PROP.{u}} {Q : PROP.{v}}
    {m n : ℕ} {t₁ t₂ : CoprodTerm P Q m n}
    (h : Quot.mk (@CoprodCon P Q m n) t₁ = Quot.mk (@CoprodCon P Q m n) t₂) :
    CoprodCon P Q t₁ t₂ :=
  quot_exact_of_equiv CoprodCon.refl CoprodCon.symm CoprodCon.trans h

private theorem homCast_coprod_mk {P : PROP.{u}} {Q : PROP.{v}}
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (t : CoprodTerm P Q m₁ n₁) :
    homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) hm hn (Quot.mk _ t) =
      Quot.mk _ (homCast hm hn t) := by
  subst hm; subst hn; rfl

/-- The coproduct of two PROPs `P` and `Q` (equivalently, their pushout over `PermPROP`). -/
def CoprodPROP (P : PROP.{u}) (Q : PROP.{v}) : PROP.{max u v} where
  Hom m n := Quot (@CoprodCon P Q m n)
  id n := Quot.mk _ (.id n)
  comp := Quot.lift₂ (fun f g => Quot.mk _ (.comp f g))
    (fun _ _ _ h => Quot.sound (.comp_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.comp_congr h (.refl _)))
  tensor := Quot.lift₂ (fun f g => Quot.mk _ (.tensor f g))
    (fun _ _ _ h => Quot.sound (.tensor_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.tensor_congr h (.refl _)))
  braid m n := Quot.mk _ (.braid m n)
  id_comp f := Quot.inductionOn f fun t => Quot.sound (.id_comp t)
  comp_id f := Quot.inductionOn f fun t => Quot.sound (.comp_id t)
  assoc f g h :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.inductionOn h fun c =>
      Quot.sound (.assoc a b c)
  tensor_id m n := Quot.sound (.tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn g₁ fun b₁ =>
      Quot.inductionOn f₂ fun a₂ => Quot.inductionOn g₂ fun b₂ =>
        Quot.sound (.tensor_comp a₁ b₁ a₂ b₂)
  tensor_assoc f₁ f₂ f₃ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn f₂ fun a₂ => Quot.inductionOn f₃ fun a₃ => by
      change homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor (.tensor a₁ a₂) a₃)) = Quot.mk _ (.tensor a₁ (.tensor a₂ a₃))
      rw [homCast_coprod_mk]
      exact Quot.sound (.tensor_assoc a₁ a₂ a₃)
  tensor_zero_left f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor (.id 0) a)) = Quot.mk _ a
      rw [homCast_coprod_mk]
      exact Quot.sound (.tensor_zero_left a)
  tensor_zero_right f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor a (.id 0))) = Quot.mk _ a
      rw [homCast_coprod_mk]
      exact Quot.sound (.tensor_zero_right a)
  braid_natural f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.sound (.braid_natural a b)
  braid_symm m n := Quot.sound (.braid_symm m n)
  braid_hexagon m n k := by
    change homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) _ _
        (Quot.mk _ (.braid m (n + k))) =
      Quot.lift₂ (fun f g => Quot.mk _ (.comp f g)) _ _
        (Quot.mk _ (.tensor (.braid m n) (.id k)))
        (homCast (Hom := fun m n => Quot (@CoprodCon P Q m n)) _ _
          (Quot.mk _ (.tensor (.id n) (.braid m k))))
    rw [homCast_coprod_mk, homCast_coprod_mk]
    exact Quot.sound (.braid_hexagon m n k)

namespace CoprodPROP

/-- Embed a syntactic coproduct term into `CoprodPROP P Q`. -/
def ofTerm {P : PROP.{u}} {Q : PROP.{v}} {m n : ℕ} (t : CoprodTerm P Q m n) :
    (CoprodPROP P Q).Hom m n :=
  Quot.mk _ t

/-- Left coproduct injection `P ⟶ CoprodPROP P Q`. -/
def inl (P : PROP.{u}) (Q : PROP.{v}) : PROPFunctor P (CoprodPROP P Q) where
  map f := ofTerm (.ofLeft f)
  map_id n := Quot.sound (.ofLeft_id n)
  map_comp f g := Quot.sound (.ofLeft_comp f g)
  map_tensor f g := Quot.sound (.ofLeft_tensor f g)
  map_braid m n := Quot.sound (.ofLeft_braid m n)

/-- Right coproduct injection `Q ⟶ CoprodPROP P Q`. -/
def inr (P : PROP.{u}) (Q : PROP.{v}) : PROPFunctor Q (CoprodPROP P Q) where
  map g := ofTerm (.ofRight g)
  map_id n := Quot.sound (.ofRight_id n)
  map_comp f g := Quot.sound (.ofRight_comp f g)
  map_tensor f g := Quot.sound (.ofRight_tensor f g)
  map_braid m n := Quot.sound (.ofRight_braid m n)

@[simp]
theorem ofTerm_ofLeft {P : PROP.{u}} {Q : PROP.{v}} {m n : ℕ} (f : P.Hom m n) :
    ofTerm (Q := Q) (.ofLeft f) = (inl P Q).map f := rfl

@[simp]
theorem ofTerm_ofRight {P : PROP.{u}} {Q : PROP.{v}} {m n : ℕ} (g : Q.Hom m n) :
    ofTerm (P := P) (.ofRight g) = (inr P Q).map g := rfl

@[simp]
theorem ofTerm_id {P : PROP.{u}} {Q : PROP.{v}} (n : ℕ) :
    ofTerm (P := P) (Q := Q) (.id n) = (CoprodPROP P Q).id n := rfl

@[simp]
theorem ofTerm_comp {P : PROP.{u}} {Q : PROP.{v}} {m n k : ℕ}
    (f : CoprodTerm P Q m n) (g : CoprodTerm P Q n k) :
    ofTerm (.comp f g) = (CoprodPROP P Q).comp (ofTerm f) (ofTerm g) := rfl

@[simp]
theorem ofTerm_tensor {P : PROP.{u}} {Q : PROP.{v}} {m₁ n₁ m₂ n₂ : ℕ}
    (f : CoprodTerm P Q m₁ n₁) (g : CoprodTerm P Q m₂ n₂) :
    ofTerm (.tensor f g) = (CoprodPROP P Q).tensor (ofTerm f) (ofTerm g) := rfl

@[simp]
theorem ofTerm_braid {P : PROP.{u}} {Q : PROP.{v}} (m n : ℕ) :
    ofTerm (P := P) (Q := Q) (.braid m n) = (CoprodPROP P Q).braid m n := rfl

/-- Exactness of `CoprodPROP`: two terms denote the same morphism iff related by `CoprodCon`. -/
theorem exact {P : PROP.{u}} {Q : PROP.{v}} {m n : ℕ} {t₁ t₂ : CoprodTerm P Q m n}
    (h : ofTerm t₁ = ofTerm t₂) :
    CoprodCon P Q t₁ t₂ :=
  CoprodCon.exact h

/-- Two syntactic terms denote the same morphism in `CoprodPROP P Q` iff related by
`CoprodCon P Q`. -/
theorem ofTerm_eq_iff {P : PROP.{u}} {Q : PROP.{v}} {m n : ℕ} {t₁ t₂ : CoprodTerm P Q m n} :
    ofTerm t₁ = ofTerm t₂ ↔ CoprodCon P Q t₁ t₂ :=
  ⟨exact, Quot.sound⟩

/-- Induction principle for morphisms in `CoprodPROP P Q`. -/
theorem inductionOn {P : PROP.{u}} {Q : PROP.{v}}
    {motive : ∀ {m n : ℕ}, (CoprodPROP P Q).Hom m n → Prop}
    (hleft : ∀ {m n} (f : P.Hom m n), motive ((inl P Q).map f))
    (hright : ∀ {m n} (g : Q.Hom m n), motive ((inr P Q).map g))
    (hid : ∀ n, motive ((CoprodPROP P Q).id n))
    (hcomp : ∀ {m n k} {f : (CoprodPROP P Q).Hom m n} {g : (CoprodPROP P Q).Hom n k},
      motive f → motive g → motive ((CoprodPROP P Q).comp f g))
    (htensor : ∀ {m₁ n₁ m₂ n₂} {f : (CoprodPROP P Q).Hom m₁ n₁}
      {g : (CoprodPROP P Q).Hom m₂ n₂},
      motive f → motive g → motive ((CoprodPROP P Q).tensor f g))
    (hbraid : ∀ m n, motive ((CoprodPROP P Q).braid m n))
    {m n : ℕ} (f : (CoprodPROP P Q).Hom m n) : motive f := by
  refine Quot.inductionOn f fun t => ?_
  clear f
  induction t with
  | ofLeft a => exact hleft a
  | ofRight b => exact hright b
  | id n => exact hid n
  | comp _ _ ih₁ ih₂ => exact hcomp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact htensor ih₁ ih₂
  | braid m n => exact hbraid m n

theorem eval_respects_con {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S)
    {m n : ℕ} {t₁ t₂ : CoprodTerm P Q m n} (h : CoprodCon P Q t₁ t₂) :
    t₁.eval F G = t₂.eval F G := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => simp [CoprodTerm.eval, ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => simp [CoprodTerm.eval, ih₁, ih₂]
  | id_comp _ => exact S.id_comp _
  | comp_id _ => exact S.comp_id _
  | assoc _ _ _ => exact S.assoc _ _ _
  | tensor_id m n => exact S.tensor_id m n
  | tensor_comp _ _ _ _ => exact S.tensor_comp _ _ _ _
  | tensor_assoc _ _ _ =>
      rw [CoprodTerm.eval_homCast]
      exact S.tensor_assoc _ _ _
  | tensor_zero_left _ =>
      rw [CoprodTerm.eval_homCast]
      exact S.tensor_zero_left _
  | tensor_zero_right _ =>
      rw [CoprodTerm.eval_homCast]
      exact S.tensor_zero_right _
  | braid_natural _ _ => exact S.braid_natural _ _
  | braid_symm m n => exact S.braid_symm m n
  | braid_hexagon m n k =>
      rw [CoprodTerm.eval_homCast]
      simpa [CoprodTerm.eval, CoprodTerm.eval_homCast] using S.braid_hexagon m n k
  | ofLeft_id n => exact F.map_id n
  | ofLeft_comp f g => exact F.map_comp f g
  | ofLeft_tensor f g => exact F.map_tensor f g
  | ofLeft_braid m n => exact F.map_braid m n
  | ofRight_id n => exact G.map_id n
  | ofRight_comp f g => exact G.map_comp f g
  | ofRight_tensor f g => exact G.map_tensor f g
  | ofRight_braid m n => exact G.map_braid m n

/-- Universal eliminator for `CoprodPROP P Q`: any pair of functors `F : P ⟶ S` and `G : Q ⟶ S`
determines a unique functor `CoprodPROP P Q ⟶ S`. -/
def elim {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) :
    PROPFunctor (CoprodPROP P Q) S where
  map := Quot.lift (CoprodTerm.eval F G) (fun _ _ h => eval_respects_con F G h)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  map_tensor f g := Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  map_braid _ _ := rfl

@[simp]
theorem elim_ofTerm {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) {m n : ℕ} (t : CoprodTerm P Q m n) :
    (elim F G).map (ofTerm t) = t.eval F G :=
  rfl

@[simp]
theorem elim_inl_map {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) {m n : ℕ} (f : P.Hom m n) :
    (elim F G).map ((inl P Q).map f) = F.map f :=
  rfl

@[simp]
theorem elim_inr_map {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) {m n : ℕ} (g : Q.Hom m n) :
    (elim F G).map ((inr P Q).map g) = G.map g :=
  rfl

@[simp]
theorem elim_inl {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) :
    (inl P Q).comp (elim F G) = F :=
  rfl

@[simp]
theorem elim_inr {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S) :
    (inr P Q).comp (elim F G) = G :=
  rfl

/-- Extensionality for PROP functors out of `CoprodPROP P Q`. -/
theorem hom_ext {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    {H₁ H₂ : PROPFunctor (CoprodPROP P Q) S}
    (hl : (inl P Q).comp H₁ = (inl P Q).comp H₂)
    (hr : (inr P Q).comp H₁ = (inr P Q).comp H₂) :
    H₁ = H₂ := by
  ext m n f
  refine inductionOn (motive := fun f => H₁.map f = H₂.map f)
    (fun a => congrArg (fun K : PROPFunctor P S => K.map a) hl)
    (fun b => congrArg (fun K : PROPFunctor Q S => K.map b) hr)
    (fun n => by rw [H₁.map_id, H₂.map_id])
    (fun ih₁ ih₂ => by rw [H₁.map_comp, H₂.map_comp, ih₁, ih₂])
    (fun ih₁ ih₂ => by rw [H₁.map_tensor, H₂.map_tensor, ih₁, ih₂])
    (fun m n => by rw [H₁.map_braid, H₂.map_braid]) f

/-- Uniqueness of the universal eliminator out of `CoprodPROP P Q`. -/
theorem elim_unique {P : PROP.{u}} {Q : PROP.{v}} {S : PROP.{w}}
    (F : PROPFunctor P S) (G : PROPFunctor Q S)
    (H : PROPFunctor (CoprodPROP P Q) S)
    (hl : (inl P Q).comp H = F) (hr : (inr P Q).comp H = G) :
    H = elim F G :=
  hom_ext (hl.trans (elim_inl F G).symm) (hr.trans (elim_inr F G).symm)

end CoprodPROP

/-! ### Coproduct of Two `DaggerPROP`s (`DaggerCoprodPROP`) -/

/-- Formal syntactic terms in the coproduct of two dagger PROPs `P` and `Q`. -/
inductive DaggerCoprodTerm (P : DaggerPROP.{u}) (Q : DaggerPROP.{v}) :
    ℕ → ℕ → Type (max u v)
  | ofLeft {m n : ℕ} (f : P.Hom m n) : DaggerCoprodTerm P Q m n
  | ofRight {m n : ℕ} (g : Q.Hom m n) : DaggerCoprodTerm P Q m n
  | id (n : ℕ) : DaggerCoprodTerm P Q n n
  | comp {m n k : ℕ} (f : DaggerCoprodTerm P Q m n) (g : DaggerCoprodTerm P Q n k) :
      DaggerCoprodTerm P Q m k
  | tensor {m₁ n₁ m₂ n₂ : ℕ} (f : DaggerCoprodTerm P Q m₁ n₁)
      (g : DaggerCoprodTerm P Q m₂ n₂) :
      DaggerCoprodTerm P Q (m₁ + m₂) (n₁ + n₂)
  | braid (m n : ℕ) : DaggerCoprodTerm P Q (m + n) (n + m)
  | dagger {m n : ℕ} (f : DaggerCoprodTerm P Q m n) : DaggerCoprodTerm P Q n m

/-- Evaluate a `DaggerCoprodTerm P Q` in any target dagger PROP `S`. -/
def DaggerCoprodTerm.eval {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) :
    ∀ {m n : ℕ}, DaggerCoprodTerm P Q m n → S.Hom m n
  | _, _, .ofLeft f => F.map f
  | _, _, .ofRight g => G.map g
  | _, _, .id n => S.id n
  | _, _, .comp f g => S.comp (f.eval F G) (g.eval F G)
  | _, _, .tensor f g => S.tensor (f.eval F G) (g.eval F G)
  | _, _, .braid m n => S.braid m n
  | _, _, .dagger f => S.dagger (f.eval F G)

theorem DaggerCoprodTerm.eval_homCast {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {S : DaggerPROP.{w}} (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S)
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (t : DaggerCoprodTerm P Q m₁ n₁) :
    (homCast hm hn t).eval F G = homCast hm hn (t.eval F G) := by
  subst hm; subst hn; rfl

/-- The dagger-monoidal congruence on `DaggerCoprodTerm P Q` generated by the dagger PROP axioms
and strict dagger-PROP functoriality of `ofLeft` and `ofRight`. -/
inductive DaggerCoprodCon (P : DaggerPROP.{u}) (Q : DaggerPROP.{v}) :
    ∀ {m n : ℕ}, DaggerCoprodTerm P Q m n → DaggerCoprodTerm P Q m n → Prop
  | refl {m n : ℕ} (t : DaggerCoprodTerm P Q m n) : DaggerCoprodCon P Q t t
  | symm {m n : ℕ} {t₁ t₂ : DaggerCoprodTerm P Q m n} :
      DaggerCoprodCon P Q t₁ t₂ → DaggerCoprodCon P Q t₂ t₁
  | trans {m n : ℕ} {t₁ t₂ t₃ : DaggerCoprodTerm P Q m n} :
      DaggerCoprodCon P Q t₁ t₂ → DaggerCoprodCon P Q t₂ t₃ → DaggerCoprodCon P Q t₁ t₃
  | comp_congr {m n k : ℕ} {f₁ f₂ : DaggerCoprodTerm P Q m n}
      {g₁ g₂ : DaggerCoprodTerm P Q n k} :
      DaggerCoprodCon P Q f₁ f₂ → DaggerCoprodCon P Q g₁ g₂ →
        DaggerCoprodCon P Q (.comp f₁ g₁) (.comp f₂ g₂)
  | tensor_congr {m₁ n₁ m₂ n₂ : ℕ}
      {f₁ f₂ : DaggerCoprodTerm P Q m₁ n₁} {g₁ g₂ : DaggerCoprodTerm P Q m₂ n₂} :
      DaggerCoprodCon P Q f₁ f₂ → DaggerCoprodCon P Q g₁ g₂ →
        DaggerCoprodCon P Q (.tensor f₁ g₁) (.tensor f₂ g₂)
  | dagger_congr {m n : ℕ} {f₁ f₂ : DaggerCoprodTerm P Q m n} :
      DaggerCoprodCon P Q f₁ f₂ → DaggerCoprodCon P Q (.dagger f₁) (.dagger f₂)
  | id_comp {m n : ℕ} (f : DaggerCoprodTerm P Q m n) :
      DaggerCoprodCon P Q (.comp (.id m) f) f
  | comp_id {m n : ℕ} (f : DaggerCoprodTerm P Q m n) :
      DaggerCoprodCon P Q (.comp f (.id n)) f
  | assoc {m n k l : ℕ} (f : DaggerCoprodTerm P Q m n) (g : DaggerCoprodTerm P Q n k)
      (h : DaggerCoprodTerm P Q k l) :
      DaggerCoprodCon P Q (.comp (.comp f g) h) (.comp f (.comp g h))
  | tensor_id (m n : ℕ) : DaggerCoprodCon P Q (.tensor (.id m) (.id n)) (.id (m + n))
  | tensor_comp {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
      (f₁ : DaggerCoprodTerm P Q m₁ n₁) (g₁ : DaggerCoprodTerm P Q n₁ k₁)
      (f₂ : DaggerCoprodTerm P Q m₂ n₂) (g₂ : DaggerCoprodTerm P Q n₂ k₂) :
      DaggerCoprodCon P Q (.comp (.tensor f₁ f₂) (.tensor g₁ g₂))
        (.tensor (.comp f₁ g₁) (.comp f₂ g₂))
  | tensor_assoc {m₁ n₁ m₂ n₂ m₃ n₃ : ℕ}
      (f₁ : DaggerCoprodTerm P Q m₁ n₁) (f₂ : DaggerCoprodTerm P Q m₂ n₂)
      (f₃ : DaggerCoprodTerm P Q m₃ n₃) :
      DaggerCoprodCon P Q (homCast (Nat.add_assoc m₁ m₂ m₃) (Nat.add_assoc n₁ n₂ n₃)
          (.tensor (.tensor f₁ f₂) f₃))
        (.tensor f₁ (.tensor f₂ f₃))
  | tensor_zero_left {m n : ℕ} (f : DaggerCoprodTerm P Q m n) :
      DaggerCoprodCon P Q (homCast (Nat.zero_add m) (Nat.zero_add n) (.tensor (.id 0) f)) f
  | tensor_zero_right {m n : ℕ} (f : DaggerCoprodTerm P Q m n) :
      DaggerCoprodCon P Q (homCast (Nat.add_zero m) (Nat.add_zero n) (.tensor f (.id 0))) f
  | braid_natural {m₁ n₁ m₂ n₂ : ℕ}
      (f : DaggerCoprodTerm P Q m₁ n₁) (g : DaggerCoprodTerm P Q m₂ n₂) :
      DaggerCoprodCon P Q (.comp (.tensor f g) (.braid n₁ n₂))
        (.comp (.braid m₁ m₂) (.tensor g f))
  | braid_symm (m n : ℕ) : DaggerCoprodCon P Q (.comp (.braid m n) (.braid n m)) (.id (m + n))
  | braid_hexagon (m n k : ℕ) :
      DaggerCoprodCon P Q
        (homCast (Nat.add_assoc m n k).symm (Nat.add_assoc n k m) (.braid m (n + k)))
        (.comp (.tensor (.braid m n) (.id k))
          (homCast (Nat.add_assoc n m k).symm rfl (.tensor (.id n) (.braid m k))))
  | dagger_id (n : ℕ) : DaggerCoprodCon P Q (.dagger (.id n)) (.id n)
  | dagger_comp {m n k : ℕ} (f : DaggerCoprodTerm P Q m n) (g : DaggerCoprodTerm P Q n k) :
      DaggerCoprodCon P Q (.dagger (.comp f g)) (.comp (.dagger g) (.dagger f))
  | dagger_dagger {m n : ℕ} (f : DaggerCoprodTerm P Q m n) :
      DaggerCoprodCon P Q (.dagger (.dagger f)) f
  | dagger_tensor {m₁ n₁ m₂ n₂ : ℕ}
      (f : DaggerCoprodTerm P Q m₁ n₁) (g : DaggerCoprodTerm P Q m₂ n₂) :
      DaggerCoprodCon P Q (.dagger (.tensor f g)) (.tensor (.dagger f) (.dagger g))
  | dagger_braid (m n : ℕ) : DaggerCoprodCon P Q (.dagger (.braid m n)) (.braid n m)
  | ofLeft_id (n : ℕ) : DaggerCoprodCon P Q (.ofLeft (P.id n)) (.id n)
  | ofLeft_comp {m n k : ℕ} (f : P.Hom m n) (g : P.Hom n k) :
      DaggerCoprodCon P Q (.ofLeft (P.comp f g)) (.comp (.ofLeft f) (.ofLeft g))
  | ofLeft_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : P.Hom m₁ n₁) (g : P.Hom m₂ n₂) :
      DaggerCoprodCon P Q (.ofLeft (P.tensor f g)) (.tensor (.ofLeft f) (.ofLeft g))
  | ofLeft_braid (m n : ℕ) : DaggerCoprodCon P Q (.ofLeft (P.braid m n)) (.braid m n)
  | ofLeft_dagger {m n : ℕ} (f : P.Hom m n) :
      DaggerCoprodCon P Q (.ofLeft (P.dagger f)) (.dagger (.ofLeft f))
  | ofRight_id (n : ℕ) : DaggerCoprodCon P Q (.ofRight (Q.id n)) (.id n)
  | ofRight_comp {m n k : ℕ} (f : Q.Hom m n) (g : Q.Hom n k) :
      DaggerCoprodCon P Q (.ofRight (Q.comp f g)) (.comp (.ofRight f) (.ofRight g))
  | ofRight_tensor {m₁ n₁ m₂ n₂ : ℕ} (f : Q.Hom m₁ n₁) (g : Q.Hom m₂ n₂) :
      DaggerCoprodCon P Q (.ofRight (Q.tensor f g)) (.tensor (.ofRight f) (.ofRight g))
  | ofRight_braid (m n : ℕ) : DaggerCoprodCon P Q (.ofRight (Q.braid m n)) (.braid m n)
  | ofRight_dagger {m n : ℕ} (g : Q.Hom m n) :
      DaggerCoprodCon P Q (.ofRight (Q.dagger g)) (.dagger (.ofRight g))

theorem DaggerCoprodCon.exact {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {m n : ℕ} {t₁ t₂ : DaggerCoprodTerm P Q m n}
    (h : Quot.mk (@DaggerCoprodCon P Q m n) t₁ = Quot.mk (@DaggerCoprodCon P Q m n) t₂) :
    DaggerCoprodCon P Q t₁ t₂ :=
  quot_exact_of_equiv DaggerCoprodCon.refl DaggerCoprodCon.symm DaggerCoprodCon.trans h

private theorem homCast_daggerCoprod_mk {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂) (t : DaggerCoprodTerm P Q m₁ n₁) :
    homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) hm hn (Quot.mk _ t) =
      Quot.mk _ (homCast hm hn t) := by
  subst hm; subst hn; rfl

/-- The coproduct of two dagger PROPs `P` and `Q`. -/
def DaggerCoprodPROP (P : DaggerPROP.{u}) (Q : DaggerPROP.{v}) : DaggerPROP.{max u v} where
  Hom m n := Quot (@DaggerCoprodCon P Q m n)
  id n := Quot.mk _ (.id n)
  comp := Quot.lift₂ (fun f g => Quot.mk _ (.comp f g))
    (fun _ _ _ h => Quot.sound (.comp_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.comp_congr h (.refl _)))
  tensor := Quot.lift₂ (fun f g => Quot.mk _ (.tensor f g))
    (fun _ _ _ h => Quot.sound (.tensor_congr (.refl _) h))
    (fun _ _ _ h => Quot.sound (.tensor_congr h (.refl _)))
  braid m n := Quot.mk _ (.braid m n)
  id_comp f := Quot.inductionOn f fun t => Quot.sound (.id_comp t)
  comp_id f := Quot.inductionOn f fun t => Quot.sound (.comp_id t)
  assoc f g h :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.inductionOn h fun c =>
      Quot.sound (.assoc a b c)
  tensor_id m n := Quot.sound (.tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn g₁ fun b₁ =>
      Quot.inductionOn f₂ fun a₂ => Quot.inductionOn g₂ fun b₂ =>
        Quot.sound (.tensor_comp a₁ b₁ a₂ b₂)
  tensor_assoc f₁ f₂ f₃ :=
    Quot.inductionOn f₁ fun a₁ => Quot.inductionOn f₂ fun a₂ => Quot.inductionOn f₃ fun a₃ => by
      change homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor (.tensor a₁ a₂) a₃)) = Quot.mk _ (.tensor a₁ (.tensor a₂ a₃))
      rw [homCast_daggerCoprod_mk]
      exact Quot.sound (.tensor_assoc a₁ a₂ a₃)
  tensor_zero_left f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor (.id 0) a)) = Quot.mk _ a
      rw [homCast_daggerCoprod_mk]
      exact Quot.sound (.tensor_zero_left a)
  tensor_zero_right f :=
    Quot.inductionOn f fun a => by
      change homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) _ _
        (Quot.mk _ (.tensor a (.id 0))) = Quot.mk _ a
      rw [homCast_daggerCoprod_mk]
      exact Quot.sound (.tensor_zero_right a)
  braid_natural f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.sound (.braid_natural a b)
  braid_symm m n := Quot.sound (.braid_symm m n)
  braid_hexagon m n k := by
    change homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) _ _
        (Quot.mk _ (.braid m (n + k))) =
      Quot.lift₂ (fun f g => Quot.mk _ (.comp f g)) _ _
        (Quot.mk _ (.tensor (.braid m n) (.id k)))
        (homCast (Hom := fun m n => Quot (@DaggerCoprodCon P Q m n)) _ _
          (Quot.mk _ (.tensor (.id n) (.braid m k))))
    rw [homCast_daggerCoprod_mk, homCast_daggerCoprod_mk]
    exact Quot.sound (.braid_hexagon m n k)
  dagger := Quot.lift (fun f => Quot.mk _ (.dagger f))
    (fun _ _ h => Quot.sound (.dagger_congr h))
  dagger_id n := Quot.sound (.dagger_id n)
  dagger_comp f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.sound (.dagger_comp a b)
  dagger_dagger f := Quot.inductionOn f fun a => Quot.sound (.dagger_dagger a)
  dagger_tensor f g :=
    Quot.inductionOn f fun a => Quot.inductionOn g fun b => Quot.sound (.dagger_tensor a b)
  dagger_braid m n := Quot.sound (.dagger_braid m n)

namespace DaggerCoprodPROP

/-- Embed a syntactic dagger coproduct term into `DaggerCoprodPROP P Q`. -/
def ofTerm {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m n : ℕ}
    (t : DaggerCoprodTerm P Q m n) : (DaggerCoprodPROP P Q).Hom m n :=
  Quot.mk _ t

/-- Left coproduct injection `P ⟶ DaggerCoprodPROP P Q`. -/
def inl (P : DaggerPROP.{u}) (Q : DaggerPROP.{v}) :
    DaggerPROPFunctor P (DaggerCoprodPROP P Q) where
  map f := ofTerm (.ofLeft f)
  map_id n := Quot.sound (.ofLeft_id n)
  map_comp f g := Quot.sound (.ofLeft_comp f g)
  map_tensor f g := Quot.sound (.ofLeft_tensor f g)
  map_braid m n := Quot.sound (.ofLeft_braid m n)
  map_dagger f := Quot.sound (.ofLeft_dagger f)

/-- Right coproduct injection `Q ⟶ DaggerCoprodPROP P Q`. -/
def inr (P : DaggerPROP.{u}) (Q : DaggerPROP.{v}) :
    DaggerPROPFunctor Q (DaggerCoprodPROP P Q) where
  map g := ofTerm (.ofRight g)
  map_id n := Quot.sound (.ofRight_id n)
  map_comp f g := Quot.sound (.ofRight_comp f g)
  map_tensor f g := Quot.sound (.ofRight_tensor f g)
  map_braid m n := Quot.sound (.ofRight_braid m n)
  map_dagger g := Quot.sound (.ofRight_dagger g)

@[simp]
theorem ofTerm_ofLeft {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m n : ℕ} (f : P.Hom m n) :
    ofTerm (Q := Q) (.ofLeft f) = (inl P Q).map f := rfl

@[simp]
theorem ofTerm_ofRight {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m n : ℕ} (g : Q.Hom m n) :
    ofTerm (P := P) (.ofRight g) = (inr P Q).map g := rfl

@[simp]
theorem ofTerm_id {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} (n : ℕ) :
    ofTerm (P := P) (Q := Q) (.id n) = (DaggerCoprodPROP P Q).id n := rfl

@[simp]
theorem ofTerm_comp {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m n k : ℕ}
    (f : DaggerCoprodTerm P Q m n) (g : DaggerCoprodTerm P Q n k) :
    ofTerm (.comp f g) = (DaggerCoprodPROP P Q).comp (ofTerm f) (ofTerm g) := rfl

@[simp]
theorem ofTerm_tensor {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m₁ n₁ m₂ n₂ : ℕ}
    (f : DaggerCoprodTerm P Q m₁ n₁) (g : DaggerCoprodTerm P Q m₂ n₂) :
    ofTerm (.tensor f g) = (DaggerCoprodPROP P Q).tensor (ofTerm f) (ofTerm g) := rfl

@[simp]
theorem ofTerm_braid {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} (m n : ℕ) :
    ofTerm (P := P) (Q := Q) (.braid m n) = (DaggerCoprodPROP P Q).braid m n := rfl

@[simp]
theorem ofTerm_dagger {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {m n : ℕ}
    (f : DaggerCoprodTerm P Q m n) :
    ofTerm (.dagger f) = (DaggerCoprodPROP P Q).dagger (ofTerm f) := rfl

/-- Exactness of `DaggerCoprodPROP`: two terms denote the same morphism iff related by
`DaggerCoprodCon`. -/
theorem exact {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {m n : ℕ} {t₁ t₂ : DaggerCoprodTerm P Q m n}
    (h : ofTerm t₁ = ofTerm t₂) :
    DaggerCoprodCon P Q t₁ t₂ :=
  DaggerCoprodCon.exact h

/-- Two syntactic terms denote the same morphism in `DaggerCoprodPROP P Q` iff related by
`DaggerCoprodCon P Q`. -/
theorem ofTerm_eq_iff {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {m n : ℕ} {t₁ t₂ : DaggerCoprodTerm P Q m n} :
    ofTerm t₁ = ofTerm t₂ ↔ DaggerCoprodCon P Q t₁ t₂ :=
  ⟨exact, Quot.sound⟩

/-- Induction principle for morphisms in `DaggerCoprodPROP P Q`. -/
theorem inductionOn {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}}
    {motive : ∀ {m n : ℕ}, (DaggerCoprodPROP P Q).Hom m n → Prop}
    (hleft : ∀ {m n} (f : P.Hom m n), motive ((inl P Q).map f))
    (hright : ∀ {m n} (g : Q.Hom m n), motive ((inr P Q).map g))
    (hid : ∀ n, motive ((DaggerCoprodPROP P Q).id n))
    (hcomp : ∀ {m n k} {f : (DaggerCoprodPROP P Q).Hom m n}
      {g : (DaggerCoprodPROP P Q).Hom n k},
      motive f → motive g → motive ((DaggerCoprodPROP P Q).comp f g))
    (htensor : ∀ {m₁ n₁ m₂ n₂} {f : (DaggerCoprodPROP P Q).Hom m₁ n₁}
      {g : (DaggerCoprodPROP P Q).Hom m₂ n₂},
      motive f → motive g → motive ((DaggerCoprodPROP P Q).tensor f g))
    (hbraid : ∀ m n, motive ((DaggerCoprodPROP P Q).braid m n))
    (hdagger : ∀ {m n} {f : (DaggerCoprodPROP P Q).Hom m n},
      motive f → motive ((DaggerCoprodPROP P Q).dagger f))
    {m n : ℕ} (f : (DaggerCoprodPROP P Q).Hom m n) : motive f := by
  refine Quot.inductionOn f fun t => ?_
  clear f
  induction t with
  | ofLeft a => exact hleft a
  | ofRight b => exact hright b
  | id n => exact hid n
  | comp _ _ ih₁ ih₂ => exact hcomp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => exact htensor ih₁ ih₂
  | braid m n => exact hbraid m n
  | dagger _ ih => exact hdagger ih

theorem eval_respects_con {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S)
    {m n : ℕ} {t₁ t₂ : DaggerCoprodTerm P Q m n} (h : DaggerCoprodCon P Q t₁ t₂) :
    t₁.eval F G = t₂.eval F G := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => simp [DaggerCoprodTerm.eval, ih₁, ih₂]
  | tensor_congr _ _ ih₁ ih₂ => simp [DaggerCoprodTerm.eval, ih₁, ih₂]
  | dagger_congr _ ih => simp [DaggerCoprodTerm.eval, ih]
  | id_comp _ => exact S.id_comp _
  | comp_id _ => exact S.comp_id _
  | assoc _ _ _ => exact S.assoc _ _ _
  | tensor_id m n => exact S.tensor_id m n
  | tensor_comp _ _ _ _ => exact S.tensor_comp _ _ _ _
  | tensor_assoc _ _ _ =>
      rw [DaggerCoprodTerm.eval_homCast]
      exact S.tensor_assoc _ _ _
  | tensor_zero_left _ =>
      rw [DaggerCoprodTerm.eval_homCast]
      exact S.tensor_zero_left _
  | tensor_zero_right _ =>
      rw [DaggerCoprodTerm.eval_homCast]
      exact S.tensor_zero_right _
  | braid_natural _ _ => exact S.braid_natural _ _
  | braid_symm m n => exact S.braid_symm m n
  | braid_hexagon m n k =>
      rw [DaggerCoprodTerm.eval_homCast]
      simpa [DaggerCoprodTerm.eval, DaggerCoprodTerm.eval_homCast] using S.braid_hexagon m n k
  | dagger_id n => exact S.dagger_id n
  | dagger_comp _ _ => exact S.dagger_comp _ _
  | dagger_dagger _ => exact S.dagger_dagger _
  | dagger_tensor _ _ => exact S.dagger_tensor _ _
  | dagger_braid m n => exact S.dagger_braid m n
  | ofLeft_id n => exact F.map_id n
  | ofLeft_comp f g => exact F.map_comp f g
  | ofLeft_tensor f g => exact F.map_tensor f g
  | ofLeft_braid m n => exact F.map_braid m n
  | ofLeft_dagger f => exact F.map_dagger f
  | ofRight_id n => exact G.map_id n
  | ofRight_comp f g => exact G.map_comp f g
  | ofRight_tensor f g => exact G.map_tensor f g
  | ofRight_braid m n => exact G.map_braid m n
  | ofRight_dagger g => exact G.map_dagger g

/-- Universal eliminator for `DaggerCoprodPROP P Q`. -/
def elim {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) :
    DaggerPROPFunctor (DaggerCoprodPROP P Q) S where
  map := Quot.lift (DaggerCoprodTerm.eval F G) (fun _ _ h => eval_respects_con F G h)
  map_id _ := rfl
  map_comp f g := Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  map_tensor f g := Quot.inductionOn f fun _ => Quot.inductionOn g fun _ => rfl
  map_braid _ _ := rfl
  map_dagger f := Quot.inductionOn f fun _ => rfl

@[simp]
theorem elim_ofTerm {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S)
    {m n : ℕ} (t : DaggerCoprodTerm P Q m n) :
    (elim F G).map (ofTerm t) = t.eval F G :=
  rfl

@[simp]
theorem elim_inl_map {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) {m n : ℕ} (f : P.Hom m n) :
    (elim F G).map ((inl P Q).map f) = F.map f :=
  rfl

@[simp]
theorem elim_inr_map {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) {m n : ℕ} (g : Q.Hom m n) :
    (elim F G).map ((inr P Q).map g) = G.map g :=
  rfl

@[simp]
theorem elim_inl {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) :
    (inl P Q).comp (elim F G) = F :=
  rfl

@[simp]
theorem elim_inr {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S) :
    (inr P Q).comp (elim F G) = G :=
  rfl

/-- Extensionality for dagger PROP functors out of `DaggerCoprodPROP P Q`. -/
theorem hom_ext {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    {H₁ H₂ : DaggerPROPFunctor (DaggerCoprodPROP P Q) S}
    (hl : (inl P Q).comp H₁ = (inl P Q).comp H₂)
    (hr : (inr P Q).comp H₁ = (inr P Q).comp H₂) :
    H₁ = H₂ := by
  ext m n f
  refine inductionOn (motive := fun f => H₁.map f = H₂.map f)
    (fun a => congrArg (fun K : DaggerPROPFunctor P S => K.map a) hl)
    (fun b => congrArg (fun K : DaggerPROPFunctor Q S => K.map b) hr)
    (fun n => by rw [H₁.map_id, H₂.map_id])
    (fun ih₁ ih₂ => by rw [H₁.map_comp, H₂.map_comp, ih₁, ih₂])
    (fun ih₁ ih₂ => by rw [H₁.map_tensor, H₂.map_tensor, ih₁, ih₂])
    (fun m n => by rw [H₁.map_braid, H₂.map_braid])
    (fun ih => by rw [H₁.map_dagger, H₂.map_dagger, ih]) f

/-- Uniqueness of the universal eliminator out of `DaggerCoprodPROP P Q`. -/
theorem elim_unique {P : DaggerPROP.{u}} {Q : DaggerPROP.{v}} {S : DaggerPROP.{w}}
    (F : DaggerPROPFunctor P S) (G : DaggerPROPFunctor Q S)
    (H : DaggerPROPFunctor (DaggerCoprodPROP P Q) S)
    (hl : (inl P Q).comp H = F) (hr : (inr P Q).comp H = G) :
    H = elim F G :=
  hom_ext (hl.trans (elim_inl F G).symm) (hr.trans (elim_inr F G).symm)

end DaggerCoprodPROP

end CoherenceTheorems
