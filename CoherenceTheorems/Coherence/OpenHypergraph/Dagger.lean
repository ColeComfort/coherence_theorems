/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Universal

/-!
# Dagger Open Hypergraphs and `OpenHypergraphDaggerPROP`

Formalizes dagger PROP signatures (`DaggerPROPSignature`), the free dagger signature
`PROPSignature.withDagger`, the involutive hypergraph dagger reversing generator labels and
swapping input/output interfaces, the bundled dagger PROP `OpenHypergraphDaggerPROP S`, its
canonical special commutative dagger Frobenius algebra `OpenHypergraphDaggerPROP.frob`, and the
dagger universal property (`OpenHypergraphDaggerPROP.elim`, `OpenHypergraphDaggerPROP.elim_unique`).
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Dagger PROP Signatures -/

/-- A monochrome PROP signature equipped with an involutive dagger on generators. -/
structure DaggerPROPSignature extends PROPSignature.{u} where
  /-- Involutive dagger reversing generator input and output arities. -/
  dag : ∀ {m n : ℕ}, Gen m n → Gen n m
  /-- Involution law: `dag (dag g) = g`. -/
  dag_dag : ∀ {m n : ℕ} (g : Gen m n), dag (dag g) = g

/-- Canonical free dagger signature obtained by adjoining formal reversed generators to `S`. -/
def PROPSignature.withDagger (S : PROPSignature.{0}) : DaggerPROPSignature.{0} where
  Gen m n := S.Gen m n ⊕ S.Gen n m
  dag
    | .inl g => .inr g
    | .inr g => .inl g
  dag_dag
    | .inl _ => rfl
    | .inr _ => rfl

/-! ### Dagger on Labels, Finite Hypergraphs, Morphisms, and Pushout Squares -/

section FinHypergraphDagger

variable {S : DaggerPROPSignature.{0}}

/-- Dagger on bundled generator labels, swapping `dom ↔ cod` and applying `S.dag`. -/
@[reducible]
def SigLabel.dagger (l : SigLabel S.toPROPSignature) : SigLabel S.toPROPSignature where
  dom := l.cod
  cod := l.dom
  gen := S.dag l.gen

@[simp]
theorem SigLabel.dagger_dagger (l : SigLabel S.toPROPSignature) :
    l.dagger.dagger = l := by
  cases l with | mk dom cod gen =>
  simp only [SigLabel.dagger, S.dag_dag]

/-- Dagger on finite `Σ`-hypergraphs, keeping `V, E`, applying `S.dag` to labels, and swapping
`src ↔ tgt`. -/
@[reducible]
def FinHypergraph.dagger (G : FinHypergraph S.toPROPSignature) :
    FinHypergraph S.toPROPSignature where
  V := G.V
  E := G.E
  lbl e := (G.lbl e).dagger
  src e := G.tgt e
  tgt e := G.src e

@[simp]
theorem FinHypergraph.dagger_dagger (G : FinHypergraph S.toPROPSignature) :
    G.dagger.dagger = G := by
  cases G with | mk V E lbl src tgt =>
  have hlbl : (fun e => (lbl e).dagger.dagger) = lbl :=
    funext fun e => SigLabel.dagger_dagger (S := S) (lbl e)
  simp only [FinHypergraph.dagger, FinHypergraph.mk.injEq, true_and]
  exact ⟨heq_of_eq hlbl, heq_of_eq rfl, heq_of_eq rfl⟩

/-- Dagger on discrete hypergraphs is the identity. -/
theorem FinHypergraph.dagger_discrete (k : ℕ) :
    (FinHypergraph.discrete S.toPROPSignature k).dagger =
      FinHypergraph.discrete S.toPROPSignature k := by
  simp only [FinHypergraph.dagger, FinHypergraph.discrete, FinHypergraph.mk.injEq, true_and]
  refine ⟨heq_of_eq (funext fun e : Fin 0 => e.elim0), ?_, ?_⟩ <;>
    exact Function.hfunext rfl fun e _ _ => e.elim0

/-- Action of dagger on hypergraph homomorphisms. -/
def HypergraphHom.dagger {G H : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H) : HypergraphHom G.dagger H.dagger where
  vMap := f.vMap
  eMap := f.eMap
  lbl_eq e := congrArg (SigLabel.dagger (S := S)) (f.lbl_eq e)
  src_eq e i := f.tgt_eq e i
  tgt_eq e j := f.src_eq e j

/-- Transport a homomorphism `G.dagger → H` to `G → H.dagger` without casting `G.dagger.dagger`. -/
def HypergraphHom.toDaggerRight {G H : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G.dagger H) : HypergraphHom G H.dagger where
  vMap := f.vMap
  eMap := f.eMap
  lbl_eq e := by
    change (H.lbl (f.eMap e)).dagger = G.lbl e
    rw [f.lbl_eq e, SigLabel.dagger_dagger]
  src_eq e i := f.tgt_eq e i
  tgt_eq e j := f.src_eq e j

/-- Inverse transport `G → H.dagger` to `G.dagger → H`. -/
def HypergraphHom.ofDaggerRight {G H : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H.dagger) : HypergraphHom G.dagger H where
  vMap := f.vMap
  eMap := f.eMap
  lbl_eq e := by
    have h := congrArg (SigLabel.dagger (S := S)) (f.lbl_eq e)
    simpa only [FinHypergraph.dagger, SigLabel.dagger_dagger] using h
  src_eq e i := f.tgt_eq e i
  tgt_eq e j := f.src_eq e j

@[simp]
theorem HypergraphHom.dagger_comp {G H K : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H) (g : HypergraphHom H K) :
    (f.comp g).dagger = f.dagger.comp g.dagger :=
  HypergraphHom.ext rfl rfl

@[simp]
theorem HypergraphHom.toDaggerRight_ofDaggerRight {G H : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H.dagger) :
    f.ofDaggerRight.toDaggerRight = f :=
  HypergraphHom.ext rfl rfl

@[simp]
theorem HypergraphHom.ofDaggerRight_toDaggerRight {G H : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G.dagger H) :
    f.toDaggerRight.ofDaggerRight = f :=
  HypergraphHom.ext rfl rfl

theorem HypergraphHom.comp_toDaggerRight {G H K : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H) (g : HypergraphHom H.dagger K) :
    (f.dagger.comp g).toDaggerRight = f.comp g.toDaggerRight :=
  HypergraphHom.ext rfl rfl

theorem HypergraphHom.comp_ofDaggerRight {G H K : FinHypergraph S.toPROPSignature}
    (f : HypergraphHom G H) (g : HypergraphHom H K.dagger) :
    (f.comp g).ofDaggerRight = f.dagger.comp g.ofDaggerRight :=
  HypergraphHom.ext rfl rfl

/-- Action of dagger on hypergraph isomorphisms. -/
def HypergraphIso.dagger {G H : FinHypergraph S.toPROPSignature}
    (φ : HypergraphIso G H) : HypergraphIso G.dagger H.dagger where
  vEquiv := φ.vEquiv
  eEquiv := φ.eEquiv
  lbl_eq e := congrArg (SigLabel.dagger (S := S)) (φ.lbl_eq e)
  src_eq e i := φ.tgt_eq e i
  tgt_eq e j := φ.src_eq e j

/-- Dagger preserves pushout squares in `FinHypergraph`. -/
theorem FinHypergraph.IsPushoutSquare.dagger {I G₁ G₂ P : FinHypergraph S.toPROPSignature}
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P} {p₂ : HypergraphHom G₂ P}
    (h : FinHypergraph.IsPushoutSquare i₁ i₂ p₁ p₂) :
    FinHypergraph.IsPushoutSquare i₁.dagger i₂.dagger p₁.dagger p₂.dagger where
  comm := by rw [← HypergraphHom.dagger_comp, ← HypergraphHom.dagger_comp, h.comm]
  universal H u v huv := by
    have huv' : i₁.comp u.toDaggerRight = i₂.comp v.toDaggerRight := by
      rw [← HypergraphHom.comp_toDaggerRight, ← HypergraphHom.comp_toDaggerRight, huv]
    obtain ⟨k, ⟨hk₁, hk₂⟩, huniq⟩ := h.universal H.dagger u.toDaggerRight v.toDaggerRight huv'
    refine ⟨k.ofDaggerRight,
      ⟨by rw [← HypergraphHom.comp_ofDaggerRight, hk₁, HypergraphHom.ofDaggerRight_toDaggerRight],
       by rw [← HypergraphHom.comp_ofDaggerRight, hk₂, HypergraphHom.ofDaggerRight_toDaggerRight]⟩,
      ?_⟩
    intro g ⟨hg₁, hg₂⟩
    have hgt : g.toDaggerRight = k := huniq g.toDaggerRight
      ⟨by rw [← HypergraphHom.comp_toDaggerRight, hg₁],
       by rw [← HypergraphHom.comp_toDaggerRight, hg₂]⟩
    rw [← HypergraphHom.ofDaggerRight_toDaggerRight g, hgt]

/-- Dagger preserves disjoint unions up to canonical isomorphism. -/
def FinHypergraph.daggerDisjUnionIso (G₁ G₂ : FinHypergraph S.toPROPSignature) :
    HypergraphIso (FinHypergraph.disjUnion G₁ G₂).dagger
      (FinHypergraph.disjUnion G₁.dagger G₂.dagger) where
  vEquiv := Equiv.refl _
  eEquiv := Equiv.refl _
  lbl_eq e := by
    refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
    · simp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion,
        FinHypergraph.disjUnion_lbl_castAdd]
    · simp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion,
        FinHypergraph.disjUnion_lbl_natAdd]
  src_eq e i := by
    revert i
    refine Fin.addCases (fun e₁ i => ?_) (fun e₂ i => ?_) e
    · dsimp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion]
      rw [FinHypergraph.disjUnionSrc_castAdd, FinHypergraph.disjUnionTgt_castAdd]
      congr 2
    · dsimp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion]
      rw [FinHypergraph.disjUnionSrc_natAdd, FinHypergraph.disjUnionTgt_natAdd]
      congr 2
  tgt_eq e j := by
    revert j
    refine Fin.addCases (fun e₁ j => ?_) (fun e₂ j => ?_) e
    · dsimp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion]
      rw [FinHypergraph.disjUnionTgt_castAdd, FinHypergraph.disjUnionSrc_castAdd]
      congr 2
    · dsimp only [Equiv.refl_apply, FinHypergraph.dagger, FinHypergraph.disjUnion]
      rw [FinHypergraph.disjUnionTgt_natAdd, FinHypergraph.disjUnionSrc_natAdd]
      congr 2

end FinHypergraphDagger

/-! ### Dagger on `RawOpenHypergraph` and `OpenHypergraphDaggerPROP` -/

namespace RawOpenHypergraph

variable {S : DaggerPROPSignature.{0}}

/-- Dagger of a raw open hypergraph: reverses hyperedges and swaps left/right boundaries. -/
@[reducible]
def dagger {m n : ℕ} (A : RawOpenHypergraph S.toPROPSignature m n) :
    RawOpenHypergraph S.toPROPSignature n m where
  G := A.G.dagger
  left := A.right
  right := A.left

@[simp]
theorem dagger_dagger {m n : ℕ} (A : RawOpenHypergraph S.toPROPSignature m n) :
    A.dagger.dagger = A := by
  cases A with | mk G left right =>
  simp only [dagger, RawOpenHypergraph.mk.injEq]
  exact ⟨FinHypergraph.dagger_dagger G, heq_of_eq rfl, heq_of_eq rfl⟩

theorem dagger_equiv {m n : ℕ} {A B : RawOpenHypergraph S.toPROPSignature m n}
    (h : Equiv A B) : Equiv A.dagger B.dagger := by
  obtain ⟨φ, hl, hr⟩ := h
  exact ⟨φ.dagger, hr, hl⟩

theorem dagger_ofCospan {m k n : ℕ} (f : Fin m → Fin k) (g : Fin n → Fin k) :
    (ofCospan (S := S.toPROPSignature) f g).dagger = ofCospan g f := by
  simp only [dagger, ofCospan, RawOpenHypergraph.mk.injEq]
  exact ⟨FinHypergraph.dagger_discrete (S := S) k, heq_of_eq rfl, heq_of_eq rfl⟩

theorem dagger_id (n : ℕ) :
    (id (S := S.toPROPSignature) n).dagger = id n :=
  dagger_ofCospan _root_.id _root_.id

theorem dagger_braid (m n : ℕ) :
    Equiv (braid (S := S.toPROPSignature) m n).dagger (braid n m) := by
  refine ⟨{ vEquiv := finEquivBraid m n
            eEquiv := _root_.Equiv.refl _
            lbl_eq := fun e => e.elim0
            src_eq := fun e => e.elim0
            tgt_eq := fun e => e.elim0 }, fun i => ?_, fun j => rfl⟩
  change finEquivBraid m n (finEquivBraid n m i) = i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [finEquivBraid_apply_castAdd, finEquivBraid_apply_natAdd]
  · rw [finEquivBraid_apply_natAdd, finEquivBraid_apply_castAdd]

theorem dagger_comp {m n k : ℕ}
    (A : RawOpenHypergraph S.toPROPSignature m n)
    (B : RawOpenHypergraph S.toPROPSignature n k) :
    Equiv (A.comp B).dagger (B.dagger.comp A.dagger) := by
  have hpo := (FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left).dagger.symm
  have hpo' : FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := B.G.dagger) B.left)
      (FinHypergraph.discreteHom (G := A.G.dagger) A.right)
      (FinHypergraph.pushoutInrHom A.G B.G A.right B.left).dagger
      (FinHypergraph.pushoutInlHom A.G B.G A.right B.left).dagger := by
    refine ⟨?_, ?_⟩
    · apply HypergraphHom.ext <;> funext x
      · exact congrFun (congrArg HypergraphHom.vMap hpo.comm) x
      · exact x.elim0
    · intro H u v huv
      have huv' : (FinHypergraph.discreteHom (G := B.G) B.left).dagger.comp u =
          (FinHypergraph.discreteHom (G := A.G) A.right).dagger.comp v := by
        apply HypergraphHom.ext <;> funext x
        · exact congrFun (congrArg HypergraphHom.vMap huv) x
        · exact x.elim0
      exact hpo.universal H u v huv'
  exact equiv_comp_of_isPushoutSquare B.dagger A.dagger (A.comp B).G.dagger _ _ hpo'

theorem dagger_tensor {m₁ n₁ m₂ n₂ : ℕ}
    (A : RawOpenHypergraph S.toPROPSignature m₁ n₁)
    (B : RawOpenHypergraph S.toPROPSignature m₂ n₂) :
    Equiv (A.tensor B).dagger (A.dagger.tensor B.dagger) :=
  ⟨FinHypergraph.daggerDisjUnionIso A.G B.G, fun _ => rfl, fun _ => rfl⟩

theorem dagger_ofGen {m n : ℕ} (g : S.Gen m n) :
    Equiv (ofGen (S := S.toPROPSignature) g).dagger (ofGen (S.dag g)) := by
  refine ⟨{ vEquiv := finEquivBraid m n
            eEquiv := _root_.Equiv.refl _
            lbl_eq := fun _ => rfl
            src_eq := fun _ i => by
              change Fin.castAdd m i = finEquivBraid m n (Fin.natAdd m i)
              rw [finEquivBraid_apply_natAdd]
            tgt_eq := fun _ j => by
              change Fin.natAdd n j = finEquivBraid m n (Fin.castAdd n j)
              rw [finEquivBraid_apply_castAdd] },
    fun i => by
      change finEquivBraid m n (Fin.natAdd m i) = Fin.castAdd m i
      rw [finEquivBraid_apply_natAdd],
    fun j => by
      change finEquivBraid m n (Fin.castAdd n j) = Fin.natAdd n j
      rw [finEquivBraid_apply_castAdd]⟩

end RawOpenHypergraph

/-- **The Dagger Open Hypergraph PROP `OpenHypergraphDaggerPROP S`**: equips
`OpenHypergraphPROP S.toPROPSignature` with the involutive hypergraph dagger reversing edges and
swapping input/output boundaries. -/
noncomputable def OpenHypergraphDaggerPROP (S : DaggerPROPSignature.{0}) : DaggerPROP.{0} where
  toPROP := OpenHypergraphPROP S.toPROPSignature
  dagger := OpenHypergraph.lift (fun A => OpenHypergraph.mk A.dagger)
    (fun _ _ h => OpenHypergraph.sound (RawOpenHypergraph.dagger_equiv h))
  dagger_id n := by
    change OpenHypergraph.mk (RawOpenHypergraph.id (S := S.toPROPSignature) n).dagger =
      OpenHypergraph.mk (RawOpenHypergraph.id n)
    rw [RawOpenHypergraph.dagger_id]
  dagger_comp f g := Quot.inductionOn f fun A => Quot.inductionOn g fun B =>
    OpenHypergraph.sound (RawOpenHypergraph.dagger_comp A B)
  dagger_dagger f := Quot.inductionOn f fun A => by
    change OpenHypergraph.mk A.dagger.dagger = OpenHypergraph.mk A
    rw [RawOpenHypergraph.dagger_dagger]
  dagger_tensor f g := Quot.inductionOn f fun A => Quot.inductionOn g fun B =>
    OpenHypergraph.sound (RawOpenHypergraph.dagger_tensor A B)
  dagger_braid m n := OpenHypergraph.sound (RawOpenHypergraph.dagger_braid m n)

namespace OpenHypergraphDaggerPROP

variable {S : DaggerPROPSignature.{0}}

@[simp]
theorem dagger_mk {m n : ℕ} (A : RawOpenHypergraph S.toPROPSignature m n) :
    (OpenHypergraphDaggerPROP S).dagger (OpenHypergraph.mk A) = OpenHypergraph.mk A.dagger :=
  rfl

@[simp]
theorem dagger_ofGen {m n : ℕ} (g : S.Gen m n) :
    (OpenHypergraphDaggerPROP S).dagger (OpenHypergraphPROP.ofGen g) =
      OpenHypergraphPROP.ofGen (S.dag g) :=
  OpenHypergraph.sound (RawOpenHypergraph.dagger_ofGen g)

/-- The canonical cospan embedding `CospanFinSetPROP ⟶ OpenHypergraphDaggerPROP S` is a
dagger PROP functor. -/
noncomputable def ofCospanDaggerFunctor (S : DaggerPROPSignature.{0}) :
    DaggerPROPFunctor CospanFinSetPROP (OpenHypergraphDaggerPROP S) where
  toPROPFunctor := OpenHypergraphPROP.ofCospanFunctor S.toPROPSignature
  map_dagger c := by
    induction c using ComposeHom.ind with
    | h f g =>
      let f' : Fin _ → Fin _ := f
      let g' : Fin _ → Fin _ := g
      change OpenHypergraph.mk (RawOpenHypergraph.ofCospan g' f') =
        OpenHypergraph.mk (RawOpenHypergraph.ofCospan f' g').dagger
      rw [RawOpenHypergraph.dagger_ofCospan]

/-- The canonical special commutative dagger Frobenius algebra in `OpenHypergraphDaggerPROP S`. -/
noncomputable def frob (S : DaggerPROPSignature.{0}) :
    SpecialCommDaggerFrobInPROP (OpenHypergraphDaggerPROP S) where
  toSpecialCommFrobInPROP := OpenHypergraphPROP.frob S.toPROPSignature
  dagger_μ := ((ofCospanDaggerFunctor S).map_dagger CospanFinSetPROP.commDaggerFrob.μ).symm
  dagger_η := ((ofCospanDaggerFunctor S).map_dagger CospanFinSetPROP.commDaggerFrob.η).symm

/-- **Dagger Universal Property of `OpenHypergraphDaggerPROP` (Existence)**: for any dagger PROP
`D`, any `SpecialCommDaggerFrobInPROP D`, and any dagger-equivariant generator interpretation
`interp`, `OpenHypergraphPROP.elim` lifts to a `DaggerPROPFunctor`. -/
noncomputable def elim {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (interp : ∀ {m n : ℕ}, S.Gen m n → D.Hom m n)
    (hdag : ∀ {m n : ℕ} (g : S.Gen m n), D.dagger (interp g) = interp (S.dag g)) :
    DaggerPROPFunctor (OpenHypergraphDaggerPROP S) D where
  toPROPFunctor := OpenHypergraphPROP.elim F.toSpecialCommFrobInPROP interp
  map_dagger {m n} f := by
    let OD := OpenHypergraphDaggerPROP S
    let E := OpenHypergraphPROP.elim (S := S.toPROPSignature) F.toSpecialCommFrobInPROP interp
    let Fop : SpecialCommFrobInPROP D.toPROP.op :=
      { toCommMonInPROP := F.toCommComonInPROP.toOp
        toCommComonInPROP := F.toCommMonInPROP.toOp
        frob_left := F.toSpecialCommFrobInPROP.frob_right
        special := F.special }
    let interpOp : ∀ {a b : ℕ}, S.toPROPSignature.Gen a b → D.toPROP.op.Hom a b :=
      fun g => interp (S.dag g)
    let H₁ : PROPFunctor (OpenHypergraphPROP S.toPROPSignature) D.toPROP.op :=
      { map := fun x => E.map (OD.dagger x)
        map_id := fun k => by
          have h := OD.dagger_id k
          exact (congrArg E.map h).trans (E.map_id k)
        map_comp := fun x y => by
          have h := OD.dagger_comp x y
          exact (congrArg E.map h).trans (E.map_comp _ _)
        map_tensor := fun x y => by
          have h := OD.dagger_tensor x y
          exact (congrArg E.map h).trans (E.map_tensor _ _)
        map_braid := fun a b => by
          have h := OD.dagger_braid a b
          exact (congrArg E.map h).trans (E.map_braid b a) }
    let H₂ : PROPFunctor (OpenHypergraphPROP S.toPROPSignature) D.toPROP.op :=
      { map := fun x => D.dagger (E.map x)
        map_id := fun k => by rw [E.map_id, D.dagger_id]; rfl
        map_comp := fun x y => by rw [E.map_comp, D.dagger_comp]; rfl
        map_tensor := fun x y => by rw [E.map_tensor, D.dagger_tensor]; rfl
        map_braid := fun a b => by rw [E.map_braid, D.dagger_braid]; rfl }
    have h₁ : H₁ = OpenHypergraphPROP.elim Fop interpOp := by
      refine OpenHypergraphPROP.elim_unique Fop interpOp H₁ ?_ ?_ ?_ ?_ ?_
      · have hμ : OD.dagger (OpenHypergraphPROP.frob S.toPROPSignature).μ =
            (OpenHypergraphPROP.frob S.toPROPSignature).δ := (frob S).dagger_μ
        exact (congrArg E.map hμ).trans
          (OpenHypergraphPROP.elim_map_frob_δ F.toSpecialCommFrobInPROP interp)
      · have hη : OD.dagger (OpenHypergraphPROP.frob S.toPROPSignature).η =
            (OpenHypergraphPROP.frob S.toPROPSignature).ε := (frob S).dagger_η
        exact (congrArg E.map hη).trans
          (OpenHypergraphPROP.elim_map_frob_ε F.toSpecialCommFrobInPROP interp)
      · have hδ : OD.dagger (OpenHypergraphPROP.frob S.toPROPSignature).δ =
            (OpenHypergraphPROP.frob S.toPROPSignature).μ := (frob S).dagger_δ
        exact (congrArg E.map hδ).trans
          (OpenHypergraphPROP.elim_map_frob_μ F.toSpecialCommFrobInPROP interp)
      · have hε : OD.dagger (OpenHypergraphPROP.frob S.toPROPSignature).ε =
            (OpenHypergraphPROP.frob S.toPROPSignature).η := (frob S).dagger_ε
        exact (congrArg E.map hε).trans
          (OpenHypergraphPROP.elim_map_frob_η F.toSpecialCommFrobInPROP interp)
      · intro a b g
        change E.map (OD.dagger (OpenHypergraphPROP.ofGen g)) = interp (S.dag g)
        rw [dagger_ofGen]; exact OpenHypergraphPROP.elim_map_ofGen _ _ _
    have h₂ : H₂ = OpenHypergraphPROP.elim Fop interpOp := by
      refine OpenHypergraphPROP.elim_unique Fop interpOp H₂ ?_ ?_ ?_ ?_ ?_
      · change D.dagger (E.map (OpenHypergraphPROP.frob _).μ) = F.δ
        rw [OpenHypergraphPROP.elim_map_frob_μ, F.dagger_μ]
      · change D.dagger (E.map (OpenHypergraphPROP.frob _).η) = F.ε
        rw [OpenHypergraphPROP.elim_map_frob_η, F.dagger_η]
      · change D.dagger (E.map (OpenHypergraphPROP.frob _).δ) = F.μ
        rw [OpenHypergraphPROP.elim_map_frob_δ, F.dagger_δ]
      · change D.dagger (E.map (OpenHypergraphPROP.frob _).ε) = F.η
        rw [OpenHypergraphPROP.elim_map_frob_ε, F.dagger_ε]
      · intro a b g
        change D.dagger (E.map (OpenHypergraphPROP.ofGen g)) = interp (S.dag g)
        rw [OpenHypergraphPROP.elim_map_ofGen, hdag]
    exact congrArg (fun K : PROPFunctor (OpenHypergraphPROP S.toPROPSignature) D.toPROP.op =>
      K.map f) (h₁.trans h₂.symm)

/-- **Dagger Universal Property of `OpenHypergraphDaggerPROP` (Uniqueness)**: any
`DaggerPROPFunctor` sending `frob S` to `F` (just `μ`, `η` suffice by dagger!) and `ofGen g` to
`interp g` equals `elim F interp hdag`. -/
theorem elim_unique {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
    (interp : ∀ {m n : ℕ}, S.Gen m n → D.Hom m n)
    (hdag : ∀ {m n : ℕ} (g : S.Gen m n), D.dagger (interp g) = interp (S.dag g))
    (H : DaggerPROPFunctor (OpenHypergraphDaggerPROP S) D)
    (hμ : H.map (frob S).μ = F.μ) (hη : H.map (frob S).η = F.η)
    (hgen : ∀ {m n : ℕ} (g : S.Gen m n), H.map (OpenHypergraphPROP.ofGen g) = interp g) :
    H.toPROPFunctor = (elim F interp hdag).toPROPFunctor := by
  refine OpenHypergraphPROP.elim_unique F.toSpecialCommFrobInPROP interp H.toPROPFunctor
    hμ hη ?_ ?_ hgen
  · change H.map (frob S).δ = F.δ
    rw [← (frob S).dagger_μ, H.map_dagger, hμ, F.dagger_μ]
  · change H.map (frob S).ε = F.ε
    rw [← (frob S).dagger_η, H.map_dagger, hη, F.dagger_η]

end OpenHypergraphDaggerPROP

end CoherenceTheorems
