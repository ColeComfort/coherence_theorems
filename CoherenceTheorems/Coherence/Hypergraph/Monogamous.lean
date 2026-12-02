/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.Hypergraph.DPO

/-!
# Monogamous Acyclic Open Hypergraphs and Convex Matching (BGKSZ Part II)

Formalizes monogamy (`inDegree`, `outDegree`, `IsMonogamous`), acyclicity (`EdgeStep`,
`EdgeReachable`, `IsAcyclic`), convex matching (`IsConvexMatch`), the sub-PROP
`MonogamousAcyclicPROP S` with canonical functor from `FreePROP S`, and the convexity
preservation theorem (`dpoi_convex_preserves_monogamous_acyclic`).
-/

@[expose] public section

namespace CoherenceTheorems

open OpenHypergraphs

namespace DPORewriting

variable {S : PROPSignature.{0}}

/-! ### Section 3: Part II — Monogamous Acyclic Open Hypergraphs -/

/-- Number of incoming incidences (boundary inputs + hyperedge target ports) at vertex `v`. -/
def inDegree {m n : ℕ} (A : RawOpenHypergraph S m n) (v : Fin A.G.V) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => A.left i = v)).card +
    (Finset.univ.filter (fun p : (e : Fin A.G.E) × Fin (A.G.lbl e).cod =>
      A.G.tgt p.1 p.2 = v)).card

/-- Number of outgoing incidences (boundary outputs + hyperedge source ports) at vertex `v`. -/
def outDegree {m n : ℕ} (A : RawOpenHypergraph S m n) (v : Fin A.G.V) : ℕ :=
  (Finset.univ.filter (fun j : Fin n => A.right j = v)).card +
    (Finset.univ.filter (fun p : (e : Fin A.G.E) × Fin (A.G.lbl e).dom =>
      A.G.src p.1 p.2 = v)).card

/-- An open hypergraph is *monogamous* if every vertex has in-degree 1 and out-degree 1
(equivalently, a unique producer and a unique consumer). -/
def IsMonogamous {m n : ℕ} (A : RawOpenHypergraph S m n) : Prop :=
  ∀ v : Fin A.G.V, inDegree A v = 1 ∧ outDegree A v = 1

/-- Producer (incoming) port type of an open hypergraph: boundary inputs plus hyperedge targets. -/
abbrev InPort {m n : ℕ} (A : RawOpenHypergraph S m n) : Type :=
  Fin m ⊕ ((e : Fin A.G.E) × Fin (A.G.lbl e).cod)

/-- Consumer (outgoing) port type of an open hypergraph: boundary outputs plus hyperedge sources. -/
abbrev OutPort {m n : ℕ} (A : RawOpenHypergraph S m n) : Type :=
  Fin n ⊕ ((e : Fin A.G.E) × Fin (A.G.lbl e).dom)

/-- Vertex incident to an incoming port. -/
def inPortVertex {m n : ℕ} (A : RawOpenHypergraph S m n) : InPort A → Fin A.G.V :=
  Sum.elim A.left (fun p => A.G.tgt p.1 p.2)

/-- Vertex incident to an outgoing port. -/
def outPortVertex {m n : ℕ} (A : RawOpenHypergraph S m n) : OutPort A → Fin A.G.V :=
  Sum.elim A.right (fun p => A.G.src p.1 p.2)

private theorem card_filter_sum_eq_one_iff {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → γ) (g : β → γ) (v : γ) :
    (Finset.univ.filter (fun a => f a = v)).card +
      (Finset.univ.filter (fun b => g b = v)).card = 1 ↔
    ∃! x : α ⊕ β, Sum.elim f g x = v := by
  classical
  have hcard :
      (Finset.univ.filter (fun x : α ⊕ β => Sum.elim f g x = v)).card =
      (Finset.univ.filter (fun a => f a = v)).card +
        (Finset.univ.filter (fun b => g b = v)).card := by
    have hdisj : Disjoint
        ((Finset.univ.filter (fun a => f a = v)).map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ.filter (fun b => g b = v)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
      rcases hx₁ with ⟨a, _, rfl⟩
      rcases hx₂ with ⟨b, _, h⟩
      cases h
    have hunion : Finset.univ.filter (fun x : α ⊕ β => Sum.elim f g x = v) =
        ((Finset.univ.filter (fun a => f a = v)).map ⟨Sum.inl, Sum.inl_injective⟩) ∪
        ((Finset.univ.filter (fun b => g b = v)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      ext x
      cases x <;> simp
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  rw [← hcard, Finset.card_eq_one]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, fun y hy => ?_⟩
    · have : x ∈ Finset.univ.filter (fun z : α ⊕ β => Sum.elim f g z = v) := by
        rw [hx]; simp
      exact (Finset.mem_filter.mp this).2
    · have : y ∈ ({x} : Finset (α ⊕ β)) := by
        rw [← hx]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
      exact Finset.mem_singleton.mp this
  · rintro ⟨x, hx, huniq⟩
    refine ⟨x, ?_⟩
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hy => huniq y hy, fun hy => hy ▸ hx⟩

/-- Monogamy is equivalent to bijectivity of both `inPortVertex` and `outPortVertex`. -/
theorem isMonogamous_iff_bijective {m n : ℕ} (A : RawOpenHypergraph S m n) :
    IsMonogamous A ↔
      Function.Bijective (inPortVertex A) ∧ Function.Bijective (outPortVertex A) := by
  have h1 : (∀ v, inDegree A v = 1) ↔ Function.Bijective (inPortVertex A) := by
    simp only [inDegree, card_filter_sum_eq_one_iff]
    exact Function.bijective_iff_existsUnique (inPortVertex A) |>.symm
  have h2 : (∀ v, outDegree A v = 1) ↔ Function.Bijective (outPortVertex A) := by
    simp only [outDegree, card_filter_sum_eq_one_iff]
    exact Function.bijective_iff_existsUnique (outPortVertex A) |>.symm
  rw [IsMonogamous, forall_and, h1, h2]

theorem IsMonogamous.left_injective {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) : Function.Injective A.left := by
  have hinj := ((isMonogamous_iff_bijective A).mp h).1.1
  intro a b hab
  exact Sum.inl.inj (hinj (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)

theorem IsMonogamous.right_injective {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) : Function.Injective A.right := by
  have hinj := ((isMonogamous_iff_bijective A).mp h).2.1
  intro a b hab
  exact Sum.inl.inj (hinj (a₁ := Sum.inl a) (a₂ := Sum.inl b) hab)

theorem IsMonogamous.left_ne_tgt {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) (i : Fin m) (e : Fin A.G.E) (j : Fin (A.G.lbl e).cod) :
    A.left i ≠ A.G.tgt e j := by
  intro heq
  have hinj := ((isMonogamous_iff_bijective A).mp h).1.1
  have := hinj (a₁ := Sum.inl i) (a₂ := Sum.inr ⟨e, j⟩) heq
  cases this

theorem IsMonogamous.right_ne_src {m n : ℕ} {A : RawOpenHypergraph S m n}
    (h : IsMonogamous A) (j : Fin n) (e : Fin A.G.E) (i : Fin (A.G.lbl e).dom) :
    A.right j ≠ A.G.src e i := by
  intro heq
  have hinj := ((isMonogamous_iff_bijective A).mp h).2.1
  have := hinj (a₁ := Sum.inl j) (a₂ := Sum.inr ⟨e, i⟩) heq
  cases this

/-- One-step directed adjacency between hyperedges: `e₁` has an output port feeding an input port
of `e₂`. -/
def EdgeStep (G : FinHypergraph S) (e₁ e₂ : Fin G.E) : Prop :=
  ∃ (i : Fin (G.lbl e₁).cod) (j : Fin (G.lbl e₂).dom), G.tgt e₁ i = G.src e₂ j

/-- Directed reachability (non-empty directed path) between hyperedges. -/
def EdgeReachable (G : FinHypergraph S) : Fin G.E → Fin G.E → Prop :=
  Relation.TransGen (EdgeStep G)

/-- A hypergraph is *acyclic* if no hyperedge can reach itself via a non-empty directed path. -/
def IsAcyclic (G : FinHypergraph S) : Prop :=
  ∀ e : Fin G.E, ¬ EdgeReachable G e e

/-- A hypergraph morphism `m : L → G` is a *convex match* (BGKSZ Part II) if it is injective on
vertices and edges and every directed path in `G` whose start and end vertices lie in the image of
`m` consists solely of hyperedges in the image of `m`. -/
def IsConvexMatch (L G : FinHypergraph S) (m : HypergraphHom L G) : Prop :=
  Function.Injective m.vMap ∧ Function.Injective m.eMap ∧
    ∀ e₁ e e₂ : Fin G.E,
      Relation.ReflTransGen (EdgeStep G) e₁ e →
      Relation.ReflTransGen (EdgeStep G) e e₂ →
      (∃ i v, G.src e₁ i = m.vMap v) →
      (∃ j w, G.tgt e₂ j = m.vMap w) →
      ∃ eL : Fin L.E, m.eMap eL = e

/-- Hypergraph morphisms preserve `EdgeStep`. -/
theorem map_edgeStep {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : EdgeStep G e₁ e₂) :
    EdgeStep H (f.eMap e₁) (f.eMap e₂) := by
  rcases h with ⟨i, j, hij⟩
  refine ⟨Fin.cast (congrArg SigLabel.cod (f.lbl_eq e₁).symm) i,
    Fin.cast (congrArg SigLabel.dom (f.lbl_eq e₂).symm) j, ?_⟩
  rw [f.tgt_eq e₁ i, f.src_eq e₂ j, hij]

/-- Hypergraph morphisms preserve `EdgeReachable`. -/
theorem map_edgeReachable {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : EdgeReachable G e₁ e₂) :
    EdgeReachable H (f.eMap e₁) (f.eMap e₂) := by
  induction h with
  | single hstep => exact Relation.TransGen.single (map_edgeStep f hstep)
  | tail _ hstep ih => exact Relation.TransGen.tail ih (map_edgeStep f hstep)

/-- Hypergraph morphisms preserve `ReflTransGen (EdgeStep _)`. -/
theorem map_edgeReflTrans {G H : FinHypergraph S} (f : HypergraphHom G H)
    {e₁ e₂ : Fin G.E} (h : Relation.ReflTransGen (EdgeStep G) e₁ e₂) :
    Relation.ReflTransGen (EdgeStep H) (f.eMap e₁) (f.eMap e₂) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (map_edgeStep f hstep)

/-- Acyclicity pulls back along any hypergraph morphism. -/
theorem isAcyclic_of_hom {G H : FinHypergraph S} (f : HypergraphHom G H)
    (hH : IsAcyclic H) : IsAcyclic G := fun e he =>
  hH (f.eMap e) (map_edgeReachable f he)

/-- Monogamy is invariant under open hypergraph isomorphism. -/
theorem isMonogamous_of_equiv {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (hEq : RawOpenHypergraph.Equiv A B) (hA : IsMonogamous A) : IsMonogamous B := by
  rcases hEq with ⟨φ, hL, hR⟩
  rw [isMonogamous_iff_bijective] at hA ⊢
  let eIn : InPort A ≃ InPort B :=
    Equiv.sumCongr (Equiv.refl (Fin m))
      (Equiv.sigmaCongr φ.eEquiv (fun e => finCongr (congrArg SigLabel.cod (φ.lbl_eq e).symm)))
  let eOut : OutPort A ≃ OutPort B :=
    Equiv.sumCongr (Equiv.refl (Fin n))
      (Equiv.sigmaCongr φ.eEquiv (fun e => finCongr (congrArg SigLabel.dom (φ.lbl_eq e).symm)))
  have hInComm : inPortVertex B ∘ eIn = φ.vEquiv ∘ inPortVertex A := by
    funext x
    cases x with
    | inl i => exact (hL i).symm
    | inr p =>
      dsimp only [inPortVertex, eIn, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.elim_inr]
      exact φ.tgt_eq p.1 p.2
  have hOutComm : outPortVertex B ∘ eOut = φ.vEquiv ∘ outPortVertex A := by
    funext x
    cases x with
    | inl j => exact (hR j).symm
    | inr p =>
      dsimp only [outPortVertex, eOut, Function.comp_apply, Equiv.sumCongr_apply, Sum.map_inr,
        Sum.elim_inr]
      exact φ.src_eq p.1 p.2
  refine ⟨?_, ?_⟩
  · have hb : Function.Bijective (inPortVertex B ∘ eIn) := by
      rw [hInComm]; exact φ.vEquiv.bijective.comp hA.1
    exact (Function.Bijective.of_comp_iff (inPortVertex B) eIn.bijective).mp hb
  · have hb : Function.Bijective (outPortVertex B ∘ eOut) := by
      rw [hOutComm]; exact φ.vEquiv.bijective.comp hA.2
    exact (Function.Bijective.of_comp_iff (outPortVertex B) eOut.bijective).mp hb

/-- Acyclicity is invariant under open hypergraph isomorphism. -/
theorem isAcyclic_of_equiv {m n : ℕ} {A B : RawOpenHypergraph S m n}
    (hEq : RawOpenHypergraph.Equiv A B) (hA : IsAcyclic A.G) : IsAcyclic B.G := by
  rcases hEq with ⟨φ, _, _⟩
  exact isAcyclic_of_hom φ.invHom hA

/-- Every single generator `RawOpenHypergraph.ofGen g` is monogamous. -/
theorem isMonogamous_ofGen {m n : ℕ} (g : S.Gen m n) :
    IsMonogamous (RawOpenHypergraph.ofGen g) := by
  rw [isMonogamous_iff_bijective]
  constructor
  · refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with i | ⟨e₁, j₁⟩ <;> rcases y with k | ⟨e₂, j₂⟩
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl] at hxy
        exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val hxy))
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i.isLt; omega
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := k.isLt; omega
      · dsimp only [inPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inr] at hxy
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_natAdd] at hv
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_left_cancel hv))))
    · refine Fin.addCases (fun i => ⟨Sum.inl i, rfl⟩)
        (fun j => ⟨Sum.inr ⟨0, j⟩, rfl⟩) v
  · refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with j | ⟨e₁, i₁⟩ <;> rcases y with k | ⟨e₂, i₂⟩
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_natAdd] at hv
        exact congrArg Sum.inl (Fin.ext (by omega))
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i₂.isLt; omega
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inl, Sum.elim_inr] at hxy
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        have := i₁.isLt; omega
      · dsimp only [outPortVertex, RawOpenHypergraph.ofGen, Sum.elim_inr] at hxy
        have he : e₁ = e₂ := Subsingleton.elim e₁ e₂
        subst he
        have hv := congrArg Fin.val hxy
        simp only [Fin.val_castAdd] at hv
        exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hv)))
    · refine Fin.addCases (fun i => ⟨Sum.inr ⟨0, i⟩, rfl⟩)
        (fun j => ⟨Sum.inl j, rfl⟩) v

/-- Every single generator `RawOpenHypergraph.ofGen g` is acyclic. -/
theorem isAcyclic_ofGen {m n : ℕ} (g : S.Gen m n) :
    IsAcyclic (RawOpenHypergraph.ofGen g).G := by
  have hstep : ∀ a b, EdgeStep (RawOpenHypergraph.ofGen g).G a b → False := by
    rintro a b ⟨i, j, hij⟩
    dsimp only [RawOpenHypergraph.ofGen] at hij
    have hv := congrArg Fin.val hij
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have := j.isLt; omega
  have haux : ∀ a b, EdgeReachable (RawOpenHypergraph.ofGen g).G a b → False := by
    intro a b hr
    induction hr with
    | single hs => exact hstep _ _ hs
    | tail _ hs _ => exact hstep _ _ hs
  exact fun e hr => haux e e hr

/-- Any permutation cospan `ofCospan id e` is monogamous. -/
theorem isMonogamous_ofPerm {m n : ℕ} (e : Fin m ≃ Fin n) :
    IsMonogamous (RawOpenHypergraph.ofCospan (S := S)
      (id : Fin m → Fin m) (e.symm : Fin n → Fin m)) := by
  rw [isMonogamous_iff_bijective]
  constructor
  · refine ⟨fun x y hxy => ?_, fun v => ⟨Sum.inl v, rfl⟩⟩
    rcases x with i | ⟨e₁, _⟩ <;> rcases y with k | ⟨e₂, _⟩
    · exact congrArg Sum.inl hxy
    · exact e₂.elim0
    · exact e₁.elim0
    · exact e₁.elim0
  · refine ⟨fun x y hxy => ?_, fun v => ⟨Sum.inl (e v), by
      dsimp only [outPortVertex, RawOpenHypergraph.ofCospan, Sum.elim_inl]
      exact e.symm_apply_apply v⟩⟩
    rcases x with j | ⟨e₁, _⟩ <;> rcases y with k | ⟨e₂, _⟩
    · exact congrArg Sum.inl (e.symm.injective hxy)
    · exact e₂.elim0
    · exact e₁.elim0
    · exact e₁.elim0

/-- Any discrete hypergraph is trivially acyclic. -/
theorem isAcyclic_discrete (n : ℕ) : IsAcyclic (FinHypergraph.discrete S n) :=
  fun e => e.elim0

/-- Every identity open hypergraph `RawOpenHypergraph.id n` is monogamous and acyclic. -/
theorem isMonogamous_id (n : ℕ) : IsMonogamous (RawOpenHypergraph.id (S := S) n) :=
  isMonogamous_ofPerm (Equiv.refl (Fin n))

theorem isAcyclic_id (n : ℕ) : IsAcyclic (RawOpenHypergraph.id (S := S) n).G :=
  isAcyclic_discrete n

/-- Every braiding open hypergraph `RawOpenHypergraph.braid m n` is monogamous and acyclic. -/
theorem isMonogamous_braid (m n : ℕ) : IsMonogamous (RawOpenHypergraph.braid (S := S) m n) := by
  have hEq : RawOpenHypergraph.braid (S := S) m n =
      RawOpenHypergraph.ofCospan id (finEquivBraid m n).symm := rfl
  rw [hEq]
  exact isMonogamous_ofPerm (finEquivBraid m n)

theorem isAcyclic_braid (m n : ℕ) : IsAcyclic (RawOpenHypergraph.braid (S := S) m n).G :=
  isAcyclic_discrete (m + n)

/-- Tensor product preserves monogamy. -/
theorem isMonogamous_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {A : RawOpenHypergraph S m₁ n₁} {B : RawOpenHypergraph S m₂ n₂}
    (hA : IsMonogamous A) (hB : IsMonogamous B) :
    IsMonogamous (A.tensor B) := by
  have hne : ∀ (x : Fin A.G.V) (y : Fin B.G.V),
      Fin.castAdd B.G.V x ≠ Fin.natAdd A.G.V y := fun x y h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := x.isLt; omega
  rw [isMonogamous_iff_bijective] at hA hB ⊢
  constructor
  · rw [Function.bijective_iff_existsUnique]
    intro v
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) v
    · obtain ⟨x₁, hx₁, huniq₁⟩ := (Function.bijective_iff_existsUnique _).mp hA.1 v₁
      cases x₁ with
      | inl i =>
        refine ⟨Sum.inl (Fin.castAdd m₂ i), ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_castAdd]; exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.left a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have hi := Sum.inl.inj (huniq₁ (Sum.inl a₁) hv)
              rw [hi]
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.tgt eA jA) = Fin.castAdd B.G.V v₁ :=
                ht.symm.trans hy
              have hv : A.G.tgt eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have := huniq₁ (Sum.inr ⟨eA, jA⟩) hv; cases this
            · have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              exact (hne _ _ (ht.symm.trans hy).symm).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Sum.elim_inr]
          rw [FinHypergraph.disjUnionTgt_castAdd]
          exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.left a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have := huniq₁ (Sum.inl a₁) hv; cases this
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.tgt eA jA) = Fin.castAdd B.G.V v₁ :=
                ht.symm.trans hy
              have hv : A.G.tgt eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have hp := Sum.inr.inj (huniq₁ (Sum.inr ⟨eA, jA⟩) hv)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              exact (hne _ _ (ht.symm.trans hy).symm).elim
    · obtain ⟨x₂, hx₂, huniq₂⟩ := (Function.bijective_iff_existsUnique _).mp hB.1 v₂
      cases x₂ with
      | inl i =>
        refine ⟨Sum.inl (Fin.natAdd m₁ i), ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_natAdd]; exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.left a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have hi := Sum.inl.inj (huniq₂ (Sum.inl a₂) hv)
              rw [hi]
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              exact (hne _ _ (ht.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.tgt eB jB) = Fin.natAdd A.G.V v₂ :=
                ht.symm.trans hy
              have hv : B.G.tgt eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inr ⟨eB, jB⟩) hv; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion, Sum.elim_inr]
          rw [FinHypergraph.disjUnionTgt_natAdd]
          exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [inPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.left a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inl a₂) hv; cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have ht := FinHypergraph.disjUnionTgt_castAdd A.G B.G eA j
              exact (hne _ _ (ht.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := FinHypergraph.disjUnionTgt_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.tgt eB jB) = Fin.natAdd A.G.V v₂ :=
                ht.symm.trans hy
              have hv : B.G.tgt eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have hp := Sum.inr.inj (huniq₂ (Sum.inr ⟨eB, jB⟩) hv)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2
  · rw [Function.bijective_iff_existsUnique]
    intro v
    refine Fin.addCases (fun v₁ => ?_) (fun v₂ => ?_) v
    · obtain ⟨x₁, hx₁, huniq₁⟩ := (Function.bijective_iff_existsUnique _).mp hA.2 v₁
      cases x₁ with
      | inl i =>
        refine ⟨Sum.inl (Fin.castAdd n₂ i), ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_castAdd]; exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.right a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have hi := Sum.inl.inj (huniq₁ (Sum.inl a₁) hv)
              rw [hi]
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.src eA jA) = Fin.castAdd B.G.V v₁ :=
                hs.symm.trans hy
              have hv : A.G.src eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have := huniq₁ (Sum.inr ⟨eA, jA⟩) hv; cases this
            · have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              exact (hne _ _ (hs.symm.trans hy).symm).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
            Sum.elim_inr]
          rw [FinHypergraph.disjUnionSrc_castAdd]
          exact congrArg (Fin.castAdd B.G.V) hx₁
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              have hv : A.right a₁ = v₁ := Fin.ext (by simpa using congrArg Fin.val hy)
              have := huniq₁ (Sum.inl a₁) hv; cases this
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              exact (hne _ _ hy.symm).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              have hhy : Fin.castAdd B.G.V (A.G.src eA jA) = Fin.castAdd B.G.V v₁ :=
                hs.symm.trans hy
              have hv : A.G.src eA jA = v₁ := Fin.ext (by simpa using congrArg Fin.val hhy)
              have hp := Sum.inr.inj (huniq₁ (Sum.inr ⟨eA, jA⟩) hv)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              exact (hne _ _ (hs.symm.trans hy).symm).elim
    · obtain ⟨x₂, hx₂, huniq₂⟩ := (Function.bijective_iff_existsUnique _).mp hB.2 v₂
      cases x₂ with
      | inl i =>
        refine ⟨Sum.inl (Fin.natAdd n₁ i), ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl]
          rw [finFunTensor_apply_natAdd]; exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.right a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have hi := Sum.inl.inj (huniq₂ (Sum.inl a₂) hv)
              rw [hi]
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              exact (hne _ _ (hs.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.src eB jB) = Fin.natAdd A.G.V v₂ :=
                hs.symm.trans hy
              have hv : B.G.src eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inr ⟨eB, jB⟩) hv; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [outPortVertex, RawOpenHypergraph.tensor, FinHypergraph.disjUnion,
            Sum.elim_inr]
          rw [FinHypergraph.disjUnionSrc_natAdd]
          exact congrArg (Fin.natAdd A.G.V) hx₂
        · rcases y with a | ⟨e, j⟩
          · revert hy
            refine Fin.addCases (fun a₁ hy => ?_) (fun a₂ hy => ?_) a
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_castAdd] at hy
              exact (hne _ _ hy).elim
            · dsimp only [outPortVertex, RawOpenHypergraph.tensor, Sum.elim_inl] at hy
              rw [finFunTensor_apply_natAdd] at hy
              have hv : B.right a₂ = v₂ := Fin.ext (by
                have h := congrArg Fin.val hy; simp only [Fin.val_natAdd] at h; omega)
              have := huniq₂ (Sum.inl a₂) hv; cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · have hs := FinHypergraph.disjUnionSrc_castAdd A.G B.G eA j
              exact (hne _ _ (hs.symm.trans hy)).elim
            · let jB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have hs := FinHypergraph.disjUnionSrc_natAdd A.G B.G eB j
              have hhy : Fin.natAdd A.G.V (B.G.src eB jB) = Fin.natAdd A.G.V v₂ :=
                hs.symm.trans hy
              have hv : B.G.src eB jB = v₂ := Fin.ext (by
                have h := congrArg Fin.val hhy; simp only [Fin.val_natAdd] at h; omega)
              have hp := Sum.inr.inj (huniq₂ (Sum.inr ⟨eB, jB⟩) hv)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2

/-- Tensor product preserves acyclicity. -/
theorem isAcyclic_tensor {m₁ n₁ m₂ n₂ : ℕ}
    {A : RawOpenHypergraph S m₁ n₁} {B : RawOpenHypergraph S m₂ n₂}
    (hA : IsAcyclic A.G) (hB : IsAcyclic B.G) :
    IsAcyclic (A.tensor B).G := by
  have hne : ∀ (x : Fin A.G.V) (y : Fin B.G.V),
      Fin.castAdd B.G.V x ≠ Fin.natAdd A.G.V y := fun x y h => by
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    have := x.isLt; omega
  have hstep : ∀ e₁ e₂ : Fin (A.G.E + B.G.E), EdgeStep (A.G.disjUnion B.G) e₁ e₂ →
      (∃ a₁ a₂, e₁ = Fin.castAdd B.G.E a₁ ∧ e₂ = Fin.castAdd B.G.E a₂ ∧ EdgeStep A.G a₁ a₂) ∨
      (∃ b₁ b₂, e₁ = Fin.natAdd A.G.E b₁ ∧ e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeStep B.G b₁ b₂) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    dsimp only [FinHypergraph.disjUnion, FinHypergraph.disjUnionTgt,
      FinHypergraph.disjUnionSrc] at hij
    by_cases h1 : e₁.val < A.G.E <;> by_cases h2 : e₂.val < A.G.E
    · simp only [h1, h2, ↓reduceDIte] at hij
      refine Or.inl ⟨⟨e₁.val, h1⟩, ⟨e₂.val, h2⟩, Fin.ext rfl, Fin.ext rfl,
        Fin.cast _ i, Fin.cast _ j, Fin.ext (by simpa using congrArg Fin.val hij)⟩
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact (hne _ _ hij).elim
    · simp only [h1, h2, ↓reduceDIte] at hij
      exact (hne _ _ hij.symm).elim
    · simp only [h1, h2, ↓reduceDIte] at hij
      have he1 : e₁ = Fin.natAdd A.G.E ⟨e₁.val - A.G.E, by have := e₁.isLt; omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have he2 : e₂ = Fin.natAdd A.G.E ⟨e₂.val - A.G.E, by have := e₂.isLt; omega⟩ :=
        Fin.ext (by simp only [Fin.val_natAdd]; omega)
      have hv := congrArg Fin.val hij
      simp only [Fin.val_natAdd] at hv
      exact Or.inr ⟨⟨e₁.val - A.G.E, by have := e₁.isLt; omega⟩,
        ⟨e₂.val - A.G.E, by have := e₂.isLt; omega⟩, he1, he2,
        Fin.cast _ i, Fin.cast _ j, Fin.ext (by omega)⟩
  have hreach : ∀ e₁ e₂, EdgeReachable (A.G.disjUnion B.G) e₁ e₂ →
      (∀ a₁, e₁ = Fin.castAdd B.G.E a₁ →
        ∃ a₂, e₂ = Fin.castAdd B.G.E a₂ ∧ EdgeReachable A.G a₁ a₂) ∧
      (∀ b₁, e₁ = Fin.natAdd A.G.E b₁ →
        ∃ b₂, e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeReachable B.G b₁ b₂) := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      rcases hstep _ _ hs with ⟨a₁, a₂, ha₁, ha₂, hAstep⟩ | ⟨b₁, b₂, hb₁, hb₂, hBstep⟩
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · have : a = a₁ := Fin.ext (by simpa [ha₁] using congrArg Fin.val ha.symm)
          subst this
          exact ⟨a₂, ha₂, Relation.TransGen.single hAstep⟩
        · exfalso
          have hv := congrArg Fin.val (hb.symm.trans ha₁)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := a₁.isLt; omega
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · exfalso
          have hv := congrArg Fin.val (ha.symm.trans hb₁)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := a.isLt; omega
        · have : b = b₁ := Fin.ext (by
            have hv := congrArg Fin.val (hb.symm.trans hb₁)
            simp only [Fin.val_natAdd] at hv; omega)
          subst this
          exact ⟨b₂, hb₂, Relation.TransGen.single hBstep⟩
    | tail _ hs ih =>
      rcases hstep _ _ hs with ⟨a₁, a₂, ha₁, ha₂, hAstep⟩ | ⟨b₁, b₂, hb₁, hb₂, hBstep⟩
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨am, ham, hram⟩ := ih.1 a ha
          have : am = a₁ := Fin.ext (by simpa [ha₁] using congrArg Fin.val ham.symm)
          subst this
          exact ⟨a₂, ha₂, Relation.TransGen.tail hram hAstep⟩
        · obtain ⟨bm, hbm, _⟩ := ih.2 b hb
          exfalso
          have hv := congrArg Fin.val (hbm.symm.trans ha₁)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := a₁.isLt; omega
      · refine ⟨fun a ha => ?_, fun b hb => ?_⟩
        · obtain ⟨am, ham, _⟩ := ih.1 a ha
          exfalso
          have hv := congrArg Fin.val (ham.symm.trans hb₁)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := am.isLt; omega
        · obtain ⟨bm, hbm, hrbm⟩ := ih.2 b hb
          have : bm = b₁ := Fin.ext (by
            have hv := congrArg Fin.val (hbm.symm.trans hb₁)
            simp only [Fin.val_natAdd] at hv; omega)
          subst this
          exact ⟨b₂, hb₂, Relation.TransGen.tail hrbm hBstep⟩
  intro e hr
  revert hr
  refine Fin.addCases (fun a hr => ?_) (fun b hr => ?_) e
  · obtain ⟨a₂, ha₂, hra⟩ := (hreach _ _ hr).1 a rfl
    have heq : a₂ = a := Fin.ext (by simpa using congrArg Fin.val ha₂.symm)
    rw [heq] at hra
    exact hA a hra
  · obtain ⟨b₂, hb₂, hrb⟩ := (hreach _ _ hr).2 b rfl
    have heq : b₂ = b := Fin.ext (by
      have hv := congrArg Fin.val hb₂.symm; simp only [Fin.val_natAdd] at hv; omega)
    rw [heq] at hrb
    exact hB b hrb

/-- Sequential composition (`RawOpenHypergraph.comp`) preserves monogamy. -/
theorem isMonogamous_comp {m n k : ℕ}
    {A : RawOpenHypergraph S m n} {B : RawOpenHypergraph S n k}
    (hA : IsMonogamous A) (hB : IsMonogamous B) :
    IsMonogamous (A.comp B) := by
  let g₁ := FinHypergraph.pushoutInlHom A.G B.G A.right B.left
  let g₂ := FinHypergraph.pushoutInrHom A.G B.G A.right B.left
  have hsq := FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
  obtain ⟨hg₁Inj, hcross, hg₂Eq, hsurj⟩ := pushout_vMap_of_injective_right hsq hB.left_injective
  have hA_bij := (isMonogamous_iff_bijective A).mp hA
  have hB_bij := (isMonogamous_iff_bijective B).mp hB
  rw [isMonogamous_iff_bijective]
  constructor
  · rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · -- Vertex `g₁.vMap a`: producer comes uniquely from `A`.
      obtain ⟨xA, hxA, huniqA⟩ := (Function.bijective_iff_existsUnique _).mp hA_bij.1 a
      have hNoB : ∀ (eB : Fin B.G.E) (jB : Fin (B.G.lbl eB).cod),
          g₂.vMap (B.G.tgt eB jB) ≠ g₁.vMap a := by
        intro eB jB h
        obtain ⟨x, hxB, _⟩ := (hcross a (B.G.tgt eB jB)).mp h.symm
        exact hB.left_ne_tgt x eB jB hxB
      cases xA with
      | inl i =>
        refine ⟨Sum.inl i, ?_, fun y hy => ?_⟩
        · exact congrArg g₁.vMap hxA
        · rcases y with i' | ⟨e, j⟩
          · exact congrArg Sum.inl (Sum.inl.inj (huniqA (Sum.inl i') (hg₁Inj hy)))
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have h1 : g₁.vMap (A.G.tgt eA jA) = g₁.vMap a := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact ht.symm.trans hy
              have := huniqA (Sum.inr ⟨eA, jA⟩) (hg₁Inj h1); cases this
            · exfalso
              let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoB eB jB (ht.symm.trans hy)
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₁.tgt_eq p.1 p.2).trans (congrArg g₁.vMap hxA)
        · rcases y with i' | ⟨e, j⟩
          · have := huniqA (Sum.inl i') (hg₁Inj hy); cases this
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have h1 : A.G.tgt eA jA = a := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact hg₁Inj (ht.symm.trans hy)
              have hp := Sum.inr.inj (huniqA (Sum.inr ⟨eA, jA⟩) h1)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jA] using h2
            · exfalso
              let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoB eB jB (ht.symm.trans hy)
    · -- Interior `B`-vertex `g₂.vMap w` with `w ∉ range B.left`: producer comes uniquely from `B`.
      obtain ⟨xB, hxB, huniqB⟩ := (Function.bijective_iff_existsUnique _).mp hB_bij.1 w
      have hNoA : ∀ a : Fin A.G.V, g₁.vMap a ≠ g₂.vMap w := by
        intro a h
        obtain ⟨x, hx, _⟩ := (hcross a w).mp h
        exact hwNot ⟨x, hx⟩
      cases xB with
      | inl i => exact (hwNot ⟨i, hxB⟩).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₂.tgt_eq p.1 p.2).trans (congrArg g₂.vMap hxB)
        · rcases y with i' | ⟨e, j⟩
          · exact (hNoA (A.left i') hy).elim
          · revert j hy
            refine Fin.addCases (fun eA j hy => ?_) (fun eB j hy => ?_) e
            · exfalso
              let jA : Fin (A.G.lbl eA).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
              have ht := g₁.tgt_eq eA jA
              have hcast : Fin.cast (congrArg SigLabel.cod (g₁.lbl_eq eA).symm) jA = j :=
                Fin.ext rfl
              rw [hcast] at ht
              exact hNoA (A.G.tgt eA jA) (ht.symm.trans hy)
            · let jB : Fin (B.G.lbl eB).cod :=
                Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) j
              have ht := g₂.tgt_eq eB jB
              have h1 : g₂.vMap (B.G.tgt eB jB) = g₂.vMap w := by
                have hcast : Fin.cast (congrArg SigLabel.cod (g₂.lbl_eq eB).symm) jB = j :=
                  Fin.ext rfl
                rw [hcast] at ht
                exact ht.symm.trans hy
              have hw1 : B.G.tgt eB jB = w := by
                rcases (hg₂Eq _ _).mp h1 with h | ⟨_, x₂, _, hx₂, _⟩
                · exact h
                · exact (hwNot ⟨x₂, hx₂⟩).elim
              have hp := Sum.inr.inj (huniqB (Sum.inr ⟨eB, jB⟩) hw1)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jB] using h2
  · -- Outgoing ports: symmetric argument (using `hsq.symm` + `hA.right_injective`!).
    obtain ⟨hg₂Inj, hcross', hg₁Eq, hsurj'⟩ :=
      pushout_vMap_of_injective_right hsq.symm hA.right_injective
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj' z with ⟨w, rfl⟩ | ⟨a, haNot, rfl⟩
    · -- Vertex `g₂.vMap w`: consumer comes uniquely from `B`.
      obtain ⟨xB, hxB, huniqB⟩ := (Function.bijective_iff_existsUnique _).mp hB_bij.2 w
      have hNoA : ∀ (eA : Fin A.G.E) (iA : Fin (A.G.lbl eA).dom),
          g₁.vMap (A.G.src eA iA) ≠ g₂.vMap w := by
        intro eA iA h
        obtain ⟨x, hxA, _⟩ := (hcross' w (A.G.src eA iA)).mp h.symm
        exact hA.right_ne_src x eA iA hxA
      cases xB with
      | inl j =>
        refine ⟨Sum.inl j, ?_, fun y hy => ?_⟩
        · exact congrArg g₂.vMap hxB
        · rcases y with j' | ⟨e, i⟩
          · exact congrArg Sum.inl (Sum.inl.inj (huniqB (Sum.inl j') (hg₂Inj hy)))
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · exfalso
              let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoA eA iA (hs.symm.trans hy)
            · let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have h1 : B.G.src eB iB = w := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hg₂Inj (hs.symm.trans hy)
              have := huniqB (Sum.inr ⟨eB, iB⟩) h1; cases this
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.natAdd A.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₂.src_eq p.1 p.2).trans (congrArg g₂.vMap hxB)
        · rcases y with j' | ⟨e, i⟩
          · have := huniqB (Sum.inl j') (hg₂Inj hy); cases this
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · exfalso
              let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoA eA iA (hs.symm.trans hy)
            · let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have h1 : B.G.src eB iB = w := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hg₂Inj (hs.symm.trans hy)
              have hp := Sum.inr.inj (huniqB (Sum.inr ⟨eB, iB⟩) h1)
              have heq : eB = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iB] using h2
    · -- Interior `A`-vertex `g₁.vMap a` with `a ∉ range A.right`: consumer comes uniquely from `A`.
      obtain ⟨xA, hxA, huniqA⟩ := (Function.bijective_iff_existsUnique _).mp hA_bij.2 a
      have hNoB : ∀ w : Fin B.G.V, g₂.vMap w ≠ g₁.vMap a := by
        intro w h
        obtain ⟨x, hx, _⟩ := (hcross' w a).mp h
        exact haNot ⟨x, hx⟩
      cases xA with
      | inl j => exact (haNot ⟨j, hxA⟩).elim
      | inr p =>
        refine ⟨Sum.inr ⟨Fin.castAdd B.G.E p.1,
            Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G p.1).symm)
              p.2⟩, ?_, fun y hy => ?_⟩
        · exact (g₁.src_eq p.1 p.2).trans (congrArg g₁.vMap hxA)
        · rcases y with j' | ⟨e, i⟩
          · exact (hNoB (B.right j') hy).elim
          · revert i hy
            refine Fin.addCases (fun eA i hy => ?_) (fun eB i hy => ?_) e
            · let iA : Fin (A.G.lbl eA).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) i
              have hs := g₁.src_eq eA iA
              have h1 : g₁.vMap (A.G.src eA iA) = g₁.vMap a := by
                have hcast : Fin.cast (congrArg SigLabel.dom (g₁.lbl_eq eA).symm) iA = i :=
                  Fin.ext rfl
                rw [hcast] at hs
                exact hs.symm.trans hy
              have ha1 : A.G.src eA iA = a := by
                rcases (hg₁Eq _ _).mp h1 with h | ⟨_, x₂, _, hx₂, _⟩
                · exact h
                · exact (haNot ⟨x₂, hx₂⟩).elim
              have hp := Sum.inr.inj (huniqA (Sum.inr ⟨eA, iA⟩) ha1)
              have heq : eA = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iA] using h2
            · exfalso
              let iB : Fin (B.G.lbl eB).dom :=
                Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
              have hs := g₂.src_eq eB iB
              have hcast : Fin.cast (congrArg SigLabel.dom (g₂.lbl_eq eB).symm) iB = i :=
                Fin.ext rfl
              rw [hcast] at hs
              exact hNoB (B.G.src eB iB) (hs.symm.trans hy)

/-- Sequential composition of monogamous acyclic open hypergraphs preserves acyclicity:
edges of `B` can never step back into `A`, because `B.left` is disjoint from `B.G.tgt`. -/
theorem isAcyclic_comp {m n k : ℕ}
    {A : RawOpenHypergraph S m n} {B : RawOpenHypergraph S n k}
    (hA_mono : IsMonogamous A) (hB_mono : IsMonogamous B)
    (hA_acyc : IsAcyclic A.G) (hB_acyc : IsAcyclic B.G) :
    IsAcyclic (A.comp B).G := by
  let g₁ := FinHypergraph.pushoutInlHom A.G B.G A.right B.left
  let g₂ := FinHypergraph.pushoutInrHom A.G B.G A.right B.left
  have hsq := FinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
  obtain ⟨hg₁Inj, hcross, _, _⟩ := pushout_vMap_of_injective_right hsq hB_mono.left_injective
  obtain ⟨hg₂Inj, _, _, _⟩ := pushout_vMap_of_injective_right hsq.symm hA_mono.right_injective
  -- No edge in `B` can step to an edge in `A`.
  have hNoBA : ∀ (eB : Fin B.G.E) (eA : Fin A.G.E),
      ¬ EdgeStep (A.comp B).G (Fin.natAdd A.G.E eB) (Fin.castAdd B.G.E eA) := by
    rintro eB eA ⟨i, j, hij⟩
    let i' : Fin (B.G.lbl eB).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G eB)) i
    let j' : Fin (A.G.lbl eA).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G eA)) j
    have ht := g₂.tgt_eq eB i'
    have hs := g₁.src_eq eA j'
    have hEqV : g₁.vMap (A.G.src eA j') = g₂.vMap (B.G.tgt eB i') := by
      simpa [g₁, g₂, RawOpenHypergraph.comp, i', j'] using hs.symm.trans (hij.symm.trans ht)
    obtain ⟨x, hxB, _⟩ := (hcross _ _).mp hEqV
    exact hB_mono.left_ne_tgt x eB i' hxB
  -- Steps within `A` reflect to `A.G`.
  have hAA : ∀ (e₁ e₂ : Fin A.G.E),
      EdgeStep (A.comp B).G (Fin.castAdd B.G.E e₁) (Fin.castAdd B.G.E e₂) →
      EdgeStep A.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (A.G.lbl e₁).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_castAdd A.G B.G e₁)) i
    let j' : Fin (A.G.lbl e₂).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_castAdd A.G B.G e₂)) j
    have ht := g₁.tgt_eq e₁ i'
    have hs := g₁.src_eq e₂ j'
    have hEqV : g₁.vMap (A.G.tgt e₁ i') = g₁.vMap (A.G.src e₂ j') := by
      simpa [g₁, RawOpenHypergraph.comp, i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hg₁Inj hEqV⟩
  -- Steps within `B` reflect to `B.G`.
  have hBB : ∀ (e₁ e₂ : Fin B.G.E),
      EdgeStep (A.comp B).G (Fin.natAdd A.G.E e₁) (Fin.natAdd A.G.E e₂) →
      EdgeStep B.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (B.G.lbl e₁).cod :=
      Fin.cast (congrArg SigLabel.cod (FinHypergraph.disjUnion_lbl_natAdd A.G B.G e₁)) i
    let j' : Fin (B.G.lbl e₂).dom :=
      Fin.cast (congrArg SigLabel.dom (FinHypergraph.disjUnion_lbl_natAdd A.G B.G e₂)) j
    have ht := g₂.tgt_eq e₁ i'
    have hs := g₂.src_eq e₂ j'
    have hEqV : g₂.vMap (B.G.tgt e₁ i') = g₂.vMap (B.G.src e₂ j') := by
      simpa [g₂, RawOpenHypergraph.comp, i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hg₂Inj hEqV⟩
  -- Any path starting in `B` stays in `B` and lifts to `EdgeReachable B.G`.
  have hStayB : ∀ e₁ e₂, EdgeReachable (A.comp B).G e₁ e₂ →
      ∀ b₁, e₁ = Fin.natAdd A.G.E b₁ →
        ∃ b₂, e₂ = Fin.natAdd A.G.E b₂ ∧ EdgeReachable B.G b₁ b₂ := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      rename_i et
      intro b₁ hb₁; subst hb₁
      revert hs
      refine Fin.addCases (fun a₂ hs => ?_) (fun b₂ hs => ?_) et
      · exact (hNoBA b₁ a₂ hs).elim
      · exact ⟨b₂, rfl, Relation.TransGen.single (hBB b₁ b₂ hs)⟩
    | tail _ hs ih =>
      rename_i _ eMid et _
      intro b₁ hb₁
      obtain ⟨bm, hbm, hrb⟩ := ih b₁ hb₁
      subst hbm
      revert hs
      refine Fin.addCases (fun a₂ hs => ?_) (fun b₂ hs => ?_) et
      · exact (hNoBA bm a₂ hs).elim
      · exact ⟨b₂, rfl, Relation.TransGen.tail hrb (hBB bm b₂ hs)⟩
  -- Any path starting AND ending in `A` stays in `A` and lifts to `EdgeReachable A.G`.
  have hStayA : ∀ e₁ e₂, EdgeReachable (A.comp B).G e₁ e₂ →
      ∀ a₁ a₂, e₁ = Fin.castAdd B.G.E a₁ → e₂ = Fin.castAdd B.G.E a₂ →
        EdgeReachable A.G a₁ a₂ := by
    intro e₁ e₂ hr
    induction hr with
    | single hs =>
      intro a₁ a₂ ha₁ ha₂; subst ha₁; subst ha₂
      exact Relation.TransGen.single (hAA a₁ a₂ hs)
    | tail _ hs ih =>
      rename_i _ eMid et _
      intro a₁ a₂ ha₁ ha₂; subst ha₂
      revert hs ih
      refine Fin.addCases (fun am ih hs => ?_) (fun bm _ hs => ?_) eMid
      · exact Relation.TransGen.tail (ih a₁ am ha₁ rfl) (hAA am a₂ hs)
      · exact (hNoBA bm a₂ hs).elim
  intro e hr
  revert hr
  refine Fin.addCases (fun a hr => ?_) (fun b hr => ?_) e
  · exact hA_acyc a (hStayA _ _ hr a a rfl rfl)
  · obtain ⟨b₂, hb₂, hrb⟩ := hStayB _ _ hr b rfl
    have heq : b₂ = b := Fin.ext (by
      have hv := congrArg Fin.val hb₂.symm; simp only [Fin.val_natAdd] at hv; omega)
    rw [heq] at hrb
    exact hB_acyc b hrb

/-- Well-defined monogamous-and-acyclic predicate on quotient morphisms `OpenHypergraph S m n`. -/
def IsMonogamousAcyclic {m n : ℕ} : OpenHypergraph S m n → Prop :=
  OpenHypergraph.lift (fun A => IsMonogamous A ∧ IsAcyclic A.G) fun _ _ hEq =>
    propext ⟨fun ⟨hm, ha⟩ => ⟨isMonogamous_of_equiv hEq hm, isAcyclic_of_equiv hEq ha⟩,
      fun ⟨hm, ha⟩ => ⟨isMonogamous_of_equiv hEq.symm hm, isAcyclic_of_equiv hEq.symm ha⟩⟩

@[simp]
theorem isMonogamousAcyclic_mk {m n : ℕ} (A : RawOpenHypergraph S m n) :
    IsMonogamousAcyclic (OpenHypergraph.mk A) ↔ IsMonogamous A ∧ IsAcyclic A.G :=
  Iff.rfl

theorem isMonogamousAcyclic_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : OpenHypergraph S m₁ n₁} (hf : IsMonogamousAcyclic f) :
    IsMonogamousAcyclic (homCast (Hom := OpenHypergraph S) hm hn f) := by
  subst hm; subst hn; exact hf

/-- The sub-PROP `MonogamousAcyclicPROP S` of monogamous acyclic open hypergraphs. -/
noncomputable def MonogamousAcyclicPROP (S : PROPSignature.{0}) : PROP.{0} where
  Hom m n := { f : OpenHypergraph S m n // IsMonogamousAcyclic f }
  id n := ⟨(OpenHypergraphPROP S).id n, isMonogamous_id n, isAcyclic_id n⟩
  comp f g := ⟨(OpenHypergraphPROP S).comp f.1 g.1, by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    dsimp only
    revert hf hg
    refine OpenHypergraph.inductionOn
      (motive := fun x => IsMonogamousAcyclic x → IsMonogamousAcyclic g →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).comp x g)) f (fun A => ?_)
    refine OpenHypergraph.inductionOn
      (motive := fun y => IsMonogamousAcyclic (OpenHypergraph.mk A) → IsMonogamousAcyclic y →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).comp (OpenHypergraph.mk A) y)) g
      (fun B hA hB => ?_)
    rw [isMonogamousAcyclic_mk] at hA hB
    rw [OpenHypergraphPROP.comp_mk, isMonogamousAcyclic_mk]
    exact ⟨isMonogamous_comp hA.1 hB.1, isAcyclic_comp hA.1 hB.1 hA.2 hB.2⟩⟩
  tensor f g := ⟨(OpenHypergraphPROP S).tensor f.1 g.1, by
    rcases f with ⟨f, hf⟩
    rcases g with ⟨g, hg⟩
    dsimp only
    revert hf hg
    refine OpenHypergraph.inductionOn
      (motive := fun x => IsMonogamousAcyclic x → IsMonogamousAcyclic g →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).tensor x g)) f (fun A => ?_)
    refine OpenHypergraph.inductionOn
      (motive := fun y => IsMonogamousAcyclic (OpenHypergraph.mk A) → IsMonogamousAcyclic y →
        IsMonogamousAcyclic ((OpenHypergraphPROP S).tensor (OpenHypergraph.mk A) y)) g
      (fun B hA hB => ?_)
    rw [isMonogamousAcyclic_mk] at hA hB
    rw [OpenHypergraphPROP.tensor_mk, isMonogamousAcyclic_mk]
    exact ⟨isMonogamous_tensor hA.1 hB.1, isAcyclic_tensor hA.2 hB.2⟩⟩
  braid m n := ⟨(OpenHypergraphPROP S).braid m n, isMonogamous_braid m n, isAcyclic_braid m n⟩
  id_comp f := Subtype.ext ((OpenHypergraphPROP S).id_comp f.1)
  comp_id f := Subtype.ext ((OpenHypergraphPROP S).comp_id f.1)
  assoc f g h := Subtype.ext ((OpenHypergraphPROP S).assoc f.1 g.1 h.1)
  tensor_id m n := Subtype.ext ((OpenHypergraphPROP S).tensor_id m n)
  tensor_comp f₁ g₁ f₂ g₂ := Subtype.ext ((OpenHypergraphPROP S).tensor_comp f₁.1 g₁.1 f₂.1 g₂.1)
  tensor_assoc f₁ f₂ f₃ := by
    apply Subtype.ext
    have h := (OpenHypergraphPROP S).tensor_assoc f₁.1 f₂.1 f₃.1
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact h
  tensor_zero_left f := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact (OpenHypergraphPROP S).tensor_zero_left f.1
  tensor_zero_right f := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    exact (OpenHypergraphPROP S).tensor_zero_right f.1
  braid_natural f g := Subtype.ext ((OpenHypergraphPROP S).braid_natural f.1 g.1)
  braid_symm m n := Subtype.ext ((OpenHypergraphPROP S).braid_symm m n)
  braid_hexagon m n k := by
    apply Subtype.ext
    have hcast : ∀ {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (x : { g : OpenHypergraph S a₁ b₁ // IsMonogamousAcyclic g }),
        (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
          ha hb x).1 = homCast (Hom := OpenHypergraph S) ha hb x.1 := by
      rintro a₁ _ b₁ _ rfl rfl _; rfl
    rw [hcast]
    have hrhs : ∀ (x : { g : OpenHypergraph S (n + (m + k)) (n + (k + m)) //
        IsMonogamousAcyclic g })
        (y : { g : OpenHypergraph S (m + n + k) (n + m + k) // IsMonogamousAcyclic g })
        (hp : IsMonogamousAcyclic ((OpenHypergraphPROP S).comp y.1
          (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
            (Nat.add_assoc n m k).symm rfl x).1)),
        (⟨(OpenHypergraphPROP S).comp y.1
          (homCast (Hom := fun m n => { g : OpenHypergraph S m n // IsMonogamousAcyclic g })
            (Nat.add_assoc n m k).symm rfl x).1,
          hp⟩ : { g : OpenHypergraph S (m + n + k) (n + (k + m)) // IsMonogamousAcyclic g }).1 =
        (OpenHypergraphPROP S).comp y.1
          (homCast (Hom := OpenHypergraph S) (Nat.add_assoc n m k).symm rfl x.1) := by
      intro x y hp
      dsimp only
      rw [hcast]
    rw [hrhs]
    exact (OpenHypergraphPROP S).braid_hexagon m n k

/-- Faithful inclusion `MonogamousAcyclicPROP S ↪ OpenHypergraphPROP S`. -/
noncomputable def MonogamousAcyclicPROP.incl (S : PROPSignature.{0}) :
    PROPFunctor (MonogamousAcyclicPROP S) (OpenHypergraphPROP S) where
  map {m n} f := (f : { g : OpenHypergraph S m n // IsMonogamousAcyclic g }).1
  map_id _ := rfl
  map_comp _ _ := rfl
  map_tensor _ _ := rfl
  map_braid _ _ := rfl

/-- Canonical `PROPFunctor (FreePROP S) (MonogamousAcyclicPROP S)` sending each generator `g`
to the single-hyperedge monogamous acyclic open hypergraph `ofGen g`. -/
noncomputable def MonogamousAcyclicPROP.ofFree (S : PROPSignature.{0}) :
    PROPFunctor (FreePROP S) (MonogamousAcyclicPROP S) :=
  PresentedPROP.lift
    (fun {m n} g => (⟨OpenHypergraphPROP.ofGen g, isMonogamous_ofGen g, isAcyclic_ofGen g⟩ :
      { f : OpenHypergraph S m n // IsMonogamousAcyclic f }))
    (fun h => h.elim)

/-- Canonical `PROPFunctor (FreePROP S) (OpenHypergraphPROP S)` landing inside monogamous acyclic
open hypergraphs. -/
noncomputable def ofFreeToOpenHypergraph (S : PROPSignature.{0}) :
    PROPFunctor (FreePROP S) (OpenHypergraphPROP S) :=
  (MonogamousAcyclicPROP.ofFree S).comp (MonogamousAcyclicPROP.incl S)

/-- Every morphism in the image of `FreePROP S → OpenHypergraphPROP S` is monogamous and acyclic. -/
theorem ofFree_isMonogamousAcyclic {m n : ℕ} (f : (FreePROP S).Hom m n) :
    IsMonogamousAcyclic ((ofFreeToOpenHypergraph S).map f) :=
  ((MonogamousAcyclicPROP.ofFree S).map f :
    { g : OpenHypergraph S m n // IsMonogamousAcyclic g }).2

/-! ### Section 4: Part II — Convexity Preservation under DPOI Rewriting -/

/-- The context hypergraph `step.C` equipped with its BGKSZ Part II boundary-complement open
hypergraph structure: inputs `jC_left ⊕ iC_right`, outputs `jC_right ⊕ iC_left`. -/
def DPOIStep.boundaryContext {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H) :
    RawOpenHypergraph S (p + r.n) (q + r.m) where
  G := step.C
  left := Fin.addCases step.jC_left (step.iC ∘ Fin.natAdd r.m)
  right := Fin.addCases step.jC_right (step.iC ∘ Fin.castAdd r.n)

/-- BGKSZ Part II boundary-complement condition for a DPOI rewrite step: `step.boundaryContext`
is monogamous and the inner interface `step.iC` is injective (mono `I ↣ C`). -/
def DPOIStep.IsMonogamousBoundaryComplement {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H) : Prop :=
  IsMonogamous step.boundaryContext ∧ Function.Injective step.iC

/-- Under a monogamous boundary complement and a monogamous right-hand side `r.rhs`, the result
`H` of a DPOI rewrite step is monogamous. -/
theorem dpoi_preserves_monogamous {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hR_mono : IsMonogamous r.rhs) (hC : step.IsMonogamousBoundaryComplement) :
    IsMonogamous H := by
  have hiC := hC.2
  have hC_bij := (isMonogamous_iff_bijective step.boundaryContext).mp hC.1
  have hR_bij := (isMonogamous_iff_bijective r.rhs).mp hR_mono
  obtain ⟨hmRInj, hcross, hcREq, hsurj⟩ :=
    pushout_vMap_of_injective_right step.rightPushout hiC
  obtain ⟨hE_mR_inj, hE_cR_inj, hE_disj, hE_surj⟩ := pushout_edges_disjoint step.rightPushout
  -- Helpers from monogamy of `step.boundaryContext`:
  -- `jC_left` and `C`-targets never hit `iC (natAdd r.m b)`.
  have hC_noIn_at_right : ∀ (b : Fin r.n),
      (∀ x : Fin p, step.jC_left x ≠ step.iC (Fin.natAdd r.m b)) ∧
      (∀ (eC : Fin step.C.E) (jC : Fin (step.C.lbl eC).cod),
        step.C.tgt eC jC ≠ step.iC (Fin.natAdd r.m b)) := by
    intro b
    constructor
    · intro x h
      have h1 := hC_bij.1.1 (a₁ := Sum.inl (Fin.castAdd r.n x))
        (a₂ := Sum.inl (Fin.natAdd p b))
        (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl]
            rw [Fin.addCases_left, Fin.addCases_right]; exact h)
      have hv := congrArg Fin.val (Sum.inl.inj h1)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := x.isLt; omega
    · intro eC jC h
      exact (hC.1.left_ne_tgt (Fin.natAdd p b) eC jC)
        (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- `jC_right` and `C`-sources never hit `iC (castAdd r.n a)`.
  have hC_noOut_at_left : ∀ (a : Fin r.m),
      (∀ y : Fin q, step.jC_right y ≠ step.iC (Fin.castAdd r.n a)) ∧
      (∀ (eC : Fin step.C.E) (iC_p : Fin (step.C.lbl eC).dom),
        step.C.src eC iC_p ≠ step.iC (Fin.castAdd r.n a)) := by
    intro a
    constructor
    · intro y h
      have h1 := hC_bij.2.1 (a₁ := Sum.inl (Fin.castAdd r.m y))
        (a₂ := Sum.inl (Fin.natAdd q a))
        (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl]
            rw [Fin.addCases_left, Fin.addCases_right]; exact h)
      have hv := congrArg Fin.val (Sum.inl.inj h1)
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := y.isLt; omega
    · intro eC iC_p h
      exact (hC.1.right_ne_src (Fin.natAdd q a) eC iC_p)
        (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- Helper: any `C`-producer hitting `cR.vMap w` where `w` is NOT `iC (natAdd m b)` is unique.
  have hC_in_unique : ∀ (w : Fin step.C.V),
      (∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b)) →
      ∃! x : Fin p ⊕ ((eC : Fin step.C.E) × Fin (step.C.lbl eC).cod),
        Sum.elim step.jC_left (fun t => step.C.tgt t.1 t.2) x = w := by
    intro w hw
    obtain ⟨xC, hxC, huniqC⟩ := (Function.bijective_iff_existsUnique _).mp hC_bij.1 w
    cases xC with
    | inl i =>
      revert hxC huniqC
      refine Fin.addCases (fun x hxC huniqC => ?_) (fun b hxC _ => ?_) i
      · refine ⟨Sum.inl x, by
          dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hxC ⊢
          rw [Fin.addCases_left] at hxC; exact hxC, ?_⟩
        intro y hy
        cases y with
        | inl x' =>
          have h := Sum.inl.inj (huniqC (Sum.inl (Fin.castAdd r.n x'))
            (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hy ⊢
                rw [Fin.addCases_left]; exact hy))
          exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
        | inr t =>
          have := huniqC (Sum.inr t) hy; cases this
      · exfalso
        dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hxC
        rw [Fin.addCases_right] at hxC
        exact hw b hxC.symm
    | inr t =>
      refine ⟨Sum.inr t, hxC, ?_⟩
      intro y hy
      cases y with
      | inl x' =>
        have := huniqC (Sum.inl (Fin.castAdd r.n x'))
          (by dsimp only [inPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hy ⊢
              rw [Fin.addCases_left]; exact hy)
        cases this
      | inr t' => exact congrArg Sum.inr (Sum.inr.inj (huniqC (Sum.inr t') hy))
  -- Dual helper: any `C`-consumer hitting `w` where `w` is NOT `iC (castAdd n a)` is unique.
  have hC_out_unique : ∀ (w : Fin step.C.V),
      (∀ a : Fin r.m, w ≠ step.iC (Fin.castAdd r.n a)) →
      ∃! y : Fin q ⊕ ((eC : Fin step.C.E) × Fin (step.C.lbl eC).dom),
        Sum.elim step.jC_right (fun t => step.C.src t.1 t.2) y = w := by
    intro w hw
    obtain ⟨yC, hyC, huniqC⟩ := (Function.bijective_iff_existsUnique _).mp hC_bij.2 w
    cases yC with
    | inl j =>
      revert hyC huniqC
      refine Fin.addCases (fun y hyC huniqC => ?_) (fun a hyC _ => ?_) j
      · refine ⟨Sum.inl y, by
          dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hyC ⊢
          rw [Fin.addCases_left] at hyC; exact hyC, ?_⟩
        intro z hz
        cases z with
        | inl y' =>
          have h := Sum.inl.inj (huniqC (Sum.inl (Fin.castAdd r.m y'))
            (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hz ⊢
                rw [Fin.addCases_left]; exact hz))
          exact congrArg Sum.inl (Fin.ext (by simpa using congrArg Fin.val h))
        | inr t =>
          have := huniqC (Sum.inr t) hz; cases this
      · exfalso
        dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hyC
        rw [Fin.addCases_right] at hyC
        exact hw a hyC.symm
    | inr t =>
      refine ⟨Sum.inr t, hyC, ?_⟩
      intro z hz
      cases z with
      | inl y' =>
        have := huniqC (Sum.inl (Fin.castAdd r.m y'))
          (by dsimp only [outPortVertex, DPOIStep.boundaryContext, Sum.elim_inl] at hz ⊢
              rw [Fin.addCases_left]; exact hz)
        cases this
      | inr t' => exact congrArg Sum.inr (Sum.inr.inj (huniqC (Sum.inr t') hz))
  rw [isMonogamous_iff_bijective]
  constructor
  · -- Bijectivity of `inPortVertex H`.
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · -- Vertex `step.mR.vMap a`.
      obtain ⟨xR, hxR, huniqR⟩ := (Function.bijective_iff_existsUnique _).mp hR_bij.1 a
      cases xR with
      | inl i =>
        dsimp only [inPortVertex, Sum.elim_inl] at hxR
        -- `a = r.rhs.left i`: producer comes uniquely from `C` at `w₀`.
        let w₀ := step.iC (Fin.castAdd r.n i)
        have hw₀_ne : ∀ b : Fin r.n, w₀ ≠ step.iC (Fin.natAdd r.m b) := by
          intro b h
          have hv := congrArg Fin.val (hiC h)
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          have := i.isLt; omega
        have hw₀_eq : step.cR.vMap w₀ = step.mR.vMap a := by
          have h := congrArg (fun f => f.vMap (Fin.castAdd r.n i)) step.rightPushout.comm
          dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at h
          rw [Fin.addCases_left, hxR] at h
          exact h.symm
        obtain ⟨xC, hxC, huniqC⟩ := hC_in_unique w₀ hw₀_ne
        -- Any `C`-vertex `w` with `cR.vMap w = mR.vMap a` and a `C`-producer must equal `w₀`.
        have hOnlyW₀ : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            (∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b)) → w = w₀ := by
          intro w hw hne
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i' huC huR => ?_) (fun b huC _ => ?_) u
          · rw [Fin.addCases_left] at huR
            have hi' : i' = i := Sum.inl.inj (huniqR (Sum.inl i') huR)
            subst hi'; exact huC.symm
          · exact (hne b huC.symm).elim
        -- No `R`-edge target hits `a` (since `r.rhs.left i = a`).
        have hNoR : ∀ (eR : Fin r.rhs.G.E) (jR : Fin (r.rhs.G.lbl eR).cod),
            step.mR.vMap (r.rhs.G.tgt eR jR) ≠ step.mR.vMap a := by
          intro eR jR h
          have := huniqR (Sum.inr ⟨eR, jR⟩) (hmRInj h); cases this
        cases xC with
        | inl x =>
          dsimp only [Sum.elim_inl] at hxC
          refine ⟨Sum.inl x, by
            dsimp only [inPortVertex, Sum.elim_inl]
            rw [← step.left_outer_R x, hxC, hw₀_eq], fun y hy => ?_⟩
          rcases y with x' | ⟨eH, jH⟩
          · dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            have hw' := hOnlyW₀ (step.jC_left x') hy (fun b => (hC_noIn_at_right b).1 x')
            exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl x') hw'))
          · exfalso
            rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              exact hNoR eR jR (by simpa [inPortVertex, jR] using ht.symm.trans hy)
            · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              have hw' := hOnlyW₀ (step.C.tgt eC jC)
                (by simpa [inPortVertex, jC] using ht.symm.trans hy)
                (fun b => (hC_noIn_at_right b).2 eC jC)
              have := huniqC (Sum.inr ⟨eC, jC⟩) hw'; cases this
        | inr t =>
          dsimp only [Sum.elim_inr] at hxC
          refine ⟨Sum.inr ⟨step.cR.eMap t.1,
              Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun y hy => ?_⟩
          · dsimp only [inPortVertex, Sum.elim_inr]
            rw [step.cR.tgt_eq t.1 t.2, hxC, hw₀_eq]
          · rcases y with x' | ⟨eH, jH⟩
            · exfalso
              dsimp only [inPortVertex, Sum.elim_inl] at hy
              rw [← step.left_outer_R x'] at hy
              have hw' := hOnlyW₀ (step.jC_left x') hy (fun b => (hC_noIn_at_right b).1 x')
              have := huniqC (Sum.inl x') hw'; cases this
            · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
              · exfalso
                let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
                have ht := step.mR.tgt_eq eR jR
                exact hNoR eR jR (by simpa [inPortVertex, jR] using ht.symm.trans hy)
              · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
                have ht := step.cR.tgt_eq eC jC
                have hw' := hOnlyW₀ (step.C.tgt eC jC)
                  (by simpa [inPortVertex, jC] using ht.symm.trans hy)
                  (fun b => (hC_noIn_at_right b).2 eC jC)
                have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, jC⟩) hw')
                have heq : eC = t.1 := congrArg Sigma.fst ht'
                subst heq
                apply congrArg Sum.inr
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                have h2 := congrArg (fun q => q.2.val) ht'
                simpa [jC] using h2
      | inr p =>
        dsimp only [inPortVertex, Sum.elim_inr] at hxR
        -- `a = r.rhs.G.tgt p.1 p.2`: producer comes uniquely from `R`.
        have hNoC : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            ∃ b : Fin r.n, w = step.iC (Fin.natAdd r.m b) := by
          intro w hw
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i _ huR => ?_) (fun b huC _ => ⟨b, huC.symm⟩) u
          rw [Fin.addCases_left] at huR
          have := huniqR (Sum.inl i) huR; cases this
        refine ⟨Sum.inr ⟨step.mR.eMap p.1,
            Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq p.1).symm) p.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, Sum.elim_inr]
          rw [step.mR.tgt_eq p.1 p.2, hxR]
        · rcases y with x' | ⟨eH, jH⟩
          · exfalso
            dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            obtain ⟨b, hb⟩ := hNoC (step.jC_left x') hy
            exact (hC_noIn_at_right b).1 x' hb
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              have h1 : r.rhs.G.tgt eR jR = a :=
                hmRInj (by simpa [inPortVertex, jR] using ht.symm.trans hy)
              have hp := Sum.inr.inj (huniqR (Sum.inr ⟨eR, jR⟩) h1)
              have heq : eR = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [jR] using h2
            · exfalso
              let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              obtain ⟨b, hb⟩ := hNoC (step.C.tgt eC jC)
                (by simpa [inPortVertex, jC] using ht.symm.trans hy)
              exact (hC_noIn_at_right b).2 eC jC hb
    · -- Interior `C`-vertex `step.cR.vMap w` with `w ∉ range step.iC`.
      have hw_ne : ∀ b : Fin r.n, w ≠ step.iC (Fin.natAdd r.m b) :=
        fun b h => hwNot ⟨Fin.natAdd r.m b, h.symm⟩
      obtain ⟨xC, hxC, huniqC⟩ := hC_in_unique w hw_ne
      have hOnlyW : ∀ w' : Fin step.C.V, step.cR.vMap w' = step.cR.vMap w → w' = w := by
        intro w' hw'
        rcases (hcREq w' w).mp hw' with h | ⟨_, u₂, _, hu₂, _⟩
        · exact h
        · exact (hwNot ⟨u₂, hu₂⟩).elim
      have hNoR : ∀ a : Fin r.rhs.G.V, step.mR.vMap a ≠ step.cR.vMap w := by
        intro a h
        obtain ⟨u, huC, _⟩ := (hcross a w).mp h
        exact hwNot ⟨u, huC⟩
      cases xC with
      | inl x =>
        dsimp only [Sum.elim_inl] at hxC
        refine ⟨Sum.inl x, by
          dsimp only [inPortVertex, Sum.elim_inl]
          rw [← step.left_outer_R x, hxC], fun y hy => ?_⟩
        rcases y with x' | ⟨eH, jH⟩
        · dsimp only [inPortVertex, Sum.elim_inl] at hy
          rw [← step.left_outer_R x'] at hy
          exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl x') (hOnlyW _ hy)))
        · exfalso
          rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
          · let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
            have ht := step.mR.tgt_eq eR jR
            exact hNoR _ (by simpa [inPortVertex, jR] using ht.symm.trans hy)
          · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
            have ht := step.cR.tgt_eq eC jC
            have hw' := hOnlyW _ (by simpa [inPortVertex, jC] using ht.symm.trans hy)
            have := huniqC (Sum.inr ⟨eC, jC⟩) hw'; cases this
      | inr t =>
        dsimp only [Sum.elim_inr] at hxC
        refine ⟨Sum.inr ⟨step.cR.eMap t.1,
            Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun y hy => ?_⟩
        · dsimp only [inPortVertex, Sum.elim_inr]
          rw [step.cR.tgt_eq t.1 t.2, hxC]
        · rcases y with x' | ⟨eH, jH⟩
          · exfalso
            dsimp only [inPortVertex, Sum.elim_inl] at hy
            rw [← step.left_outer_R x'] at hy
            have := huniqC (Sum.inl x') (hOnlyW _ hy); cases this
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · exfalso
              let jR := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq eR)) jH
              have ht := step.mR.tgt_eq eR jR
              exact hNoR _ (by simpa [inPortVertex, jR] using ht.symm.trans hy)
            · let jC := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq eC)) jH
              have ht := step.cR.tgt_eq eC jC
              have hw' := hOnlyW _ (by simpa [inPortVertex, jC] using ht.symm.trans hy)
              have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, jC⟩) hw')
              have heq : eC = t.1 := congrArg Sigma.fst ht'
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) ht'
              simpa [jC] using h2
  · -- Bijectivity of `outPortVertex H` (exact dual of `inPortVertex H`).
    rw [Function.bijective_iff_existsUnique]
    intro z
    rcases hsurj z with ⟨a, rfl⟩ | ⟨w, hwNot, rfl⟩
    · obtain ⟨yR, hyR, huniqR⟩ := (Function.bijective_iff_existsUnique _).mp hR_bij.2 a
      cases yR with
      | inl j =>
        dsimp only [outPortVertex, Sum.elim_inl] at hyR
        let w₀ := step.iC (Fin.natAdd r.m j)
        have hw₀_ne : ∀ i : Fin r.m, w₀ ≠ step.iC (Fin.castAdd r.n i) := by
          intro i h
          have hv := congrArg Fin.val (hiC h)
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          have := i.isLt; omega
        have hw₀_eq : step.cR.vMap w₀ = step.mR.vMap a := by
          have h := congrArg (fun f => f.vMap (Fin.natAdd r.m j)) step.rightPushout.comm
          dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at h
          rw [Fin.addCases_right, hyR] at h
          exact h.symm
        obtain ⟨yC, hyC, huniqC⟩ := hC_out_unique w₀ hw₀_ne
        have hOnlyW₀ : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            (∀ i : Fin r.m, w ≠ step.iC (Fin.castAdd r.n i)) → w = w₀ := by
          intro w hw hne
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i huC _ => ?_) (fun j' huC huR => ?_) u
          · exact (hne i huC.symm).elim
          · rw [Fin.addCases_right] at huR
            have hj' : j' = j := Sum.inl.inj (huniqR (Sum.inl j') huR)
            subst hj'; exact huC.symm
        have hNoR : ∀ (eR : Fin r.rhs.G.E) (iR : Fin (r.rhs.G.lbl eR).dom),
            step.mR.vMap (r.rhs.G.src eR iR) ≠ step.mR.vMap a := by
          intro eR iR h
          have := huniqR (Sum.inr ⟨eR, iR⟩) (hmRInj h); cases this
        cases yC with
        | inl y =>
          dsimp only [Sum.elim_inl] at hyC
          refine ⟨Sum.inl y, by
            dsimp only [outPortVertex, Sum.elim_inl]
            rw [← step.right_outer_R y, hyC, hw₀_eq], fun z hz => ?_⟩
          rcases z with y' | ⟨eH, iH⟩
          · dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            have hw' := hOnlyW₀ (step.jC_right y') hz (fun i => (hC_noOut_at_left i).1 y')
            exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl y') hw'))
          · exfalso
            rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              exact hNoR eR iR (by simpa [outPortVertex, iR] using hs.symm.trans hz)
            · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              have hw' := hOnlyW₀ (step.C.src eC iC)
                (by simpa [outPortVertex, iC] using hs.symm.trans hz)
                (fun i => (hC_noOut_at_left i).2 eC iC)
              have := huniqC (Sum.inr ⟨eC, iC⟩) hw'; cases this
        | inr t =>
          dsimp only [Sum.elim_inr] at hyC
          refine ⟨Sum.inr ⟨step.cR.eMap t.1,
              Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun z hz => ?_⟩
          · dsimp only [outPortVertex, Sum.elim_inr]
            rw [step.cR.src_eq t.1 t.2, hyC, hw₀_eq]
          · rcases z with y' | ⟨eH, iH⟩
            · exfalso
              dsimp only [outPortVertex, Sum.elim_inl] at hz
              rw [← step.right_outer_R y'] at hz
              have hw' := hOnlyW₀ (step.jC_right y') hz (fun i => (hC_noOut_at_left i).1 y')
              have := huniqC (Sum.inl y') hw'; cases this
            · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
              · exfalso
                let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
                have hs := step.mR.src_eq eR iR
                exact hNoR eR iR (by simpa [outPortVertex, iR] using hs.symm.trans hz)
              · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
                have hs := step.cR.src_eq eC iC
                have hw' := hOnlyW₀ (step.C.src eC iC)
                  (by simpa [outPortVertex, iC] using hs.symm.trans hz)
                  (fun i => (hC_noOut_at_left i).2 eC iC)
                have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, iC⟩) hw')
                have heq : eC = t.1 := congrArg Sigma.fst ht'
                subst heq
                apply congrArg Sum.inr
                refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
                have h2 := congrArg (fun q => q.2.val) ht'
                simpa [iC] using h2
      | inr p =>
        dsimp only [outPortVertex, Sum.elim_inr] at hyR
        have hNoC : ∀ w : Fin step.C.V, step.cR.vMap w = step.mR.vMap a →
            ∃ i : Fin r.m, w = step.iC (Fin.castAdd r.n i) := by
          intro w hw
          obtain ⟨u, huC, huR⟩ := (hcross a w).mp hw.symm
          revert huC huR
          refine Fin.addCases (fun i huC _ => ⟨i, huC.symm⟩) (fun j _ huR => ?_) u
          rw [Fin.addCases_right] at huR
          have := huniqR (Sum.inl j) huR; cases this
        refine ⟨Sum.inr ⟨step.mR.eMap p.1,
            Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq p.1).symm) p.2⟩, ?_, fun z hz => ?_⟩
        · dsimp only [outPortVertex, Sum.elim_inr]
          rw [step.mR.src_eq p.1 p.2, hyR]
        · rcases z with y' | ⟨eH, iH⟩
          · exfalso
            dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            obtain ⟨i, hi⟩ := hNoC (step.jC_right y') hz
            exact (hC_noOut_at_left i).1 y' hi
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              have h1 : r.rhs.G.src eR iR = a :=
                hmRInj (by simpa [outPortVertex, iR] using hs.symm.trans hz)
              have hp := Sum.inr.inj (huniqR (Sum.inr ⟨eR, iR⟩) h1)
              have heq : eR = p.1 := congrArg Sigma.fst hp
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) hp
              simpa [iR] using h2
            · exfalso
              let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              obtain ⟨i, hi⟩ := hNoC (step.C.src eC iC)
                (by simpa [outPortVertex, iC] using hs.symm.trans hz)
              exact (hC_noOut_at_left i).2 eC iC hi
    · have hw_ne : ∀ i : Fin r.m, w ≠ step.iC (Fin.castAdd r.n i) :=
        fun i h => hwNot ⟨Fin.castAdd r.n i, h.symm⟩
      obtain ⟨yC, hyC, huniqC⟩ := hC_out_unique w hw_ne
      have hOnlyW : ∀ w' : Fin step.C.V, step.cR.vMap w' = step.cR.vMap w → w' = w := by
        intro w' hw'
        rcases (hcREq w' w).mp hw' with h | ⟨_, u₂, _, hu₂, _⟩
        · exact h
        · exact (hwNot ⟨u₂, hu₂⟩).elim
      have hNoR : ∀ a : Fin r.rhs.G.V, step.mR.vMap a ≠ step.cR.vMap w := by
        intro a h
        obtain ⟨u, huC, _⟩ := (hcross a w).mp h
        exact hwNot ⟨u, huC⟩
      cases yC with
      | inl y =>
        dsimp only [Sum.elim_inl] at hyC
        refine ⟨Sum.inl y, by
          dsimp only [outPortVertex, Sum.elim_inl]
          rw [← step.right_outer_R y, hyC], fun z hz => ?_⟩
        rcases z with y' | ⟨eH, iH⟩
        · dsimp only [outPortVertex, Sum.elim_inl] at hz
          rw [← step.right_outer_R y'] at hz
          exact congrArg Sum.inl (Sum.inl.inj (huniqC (Sum.inl y') (hOnlyW _ hz)))
        · exfalso
          rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
          · let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
            have hs := step.mR.src_eq eR iR
            exact hNoR _ (by simpa [outPortVertex, iR] using hs.symm.trans hz)
          · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
            have hs := step.cR.src_eq eC iC
            have hw' := hOnlyW _ (by simpa [outPortVertex, iC] using hs.symm.trans hz)
            have := huniqC (Sum.inr ⟨eC, iC⟩) hw'; cases this
      | inr t =>
        dsimp only [Sum.elim_inr] at hyC
        refine ⟨Sum.inr ⟨step.cR.eMap t.1,
            Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq t.1).symm) t.2⟩, ?_, fun z hz => ?_⟩
        · dsimp only [outPortVertex, Sum.elim_inr]
          rw [step.cR.src_eq t.1 t.2, hyC]
        · rcases z with y' | ⟨eH, iH⟩
          · exfalso
            dsimp only [outPortVertex, Sum.elim_inl] at hz
            rw [← step.right_outer_R y'] at hz
            have := huniqC (Sum.inl y') (hOnlyW _ hz); cases this
          · rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
            · exfalso
              let iR := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq eR)) iH
              have hs := step.mR.src_eq eR iR
              exact hNoR _ (by simpa [outPortVertex, iR] using hs.symm.trans hz)
            · let iC := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq eC)) iH
              have hs := step.cR.src_eq eC iC
              have hw' := hOnlyW _ (by simpa [outPortVertex, iC] using hs.symm.trans hz)
              have ht' := Sum.inr.inj (huniqC (Sum.inr ⟨eC, iC⟩) hw')
              have heq : eC = t.1 := congrArg Sigma.fst ht'
              subst heq
              apply congrArg Sum.inr
              refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
              have h2 := congrArg (fun q => q.2.val) ht'
              simpa [iC] using h2

/-- **No-Return Lemma (BGKSZ Part II)**: if `step.mL` is a convex match, there is no directed path
in the context `step.C` from an output interface vertex `iC (natAdd r.m b)` back to an input
interface vertex `iC (castAdd r.n a)`. -/
theorem no_C_path_right_to_left {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL)
    {e₁ e₂ : Fin step.C.E} (hpath : Relation.ReflTransGen (EdgeStep step.C) e₁ e₂)
    (hsrc : ∃ i b, step.C.src e₁ i = step.iC (Fin.natAdd r.m b))
    (htgt : ∃ j a, step.C.tgt e₂ j = step.iC (Fin.castAdd r.n a)) : False := by
  obtain ⟨_, _, hL_disj, _⟩ := pushout_edges_disjoint step.leftPushout
  rcases hsrc with ⟨i, b, hi⟩
  rcases htgt with ⟨j, a, hj⟩
  have hGpath := map_edgeReflTrans step.cL hpath
  have hGsrc : ∃ i' v, G.G.src (step.cL.eMap e₁) i' = step.mL.vMap v := by
    refine ⟨Fin.cast (congrArg SigLabel.dom (step.cL.lbl_eq e₁).symm) i, r.lhs.right b, ?_⟩
    rw [step.cL.src_eq e₁ i, hi]
    have hc := congrArg (fun f => f.vMap (Fin.natAdd r.m b)) step.leftPushout.comm
    dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at hc
    rw [Fin.addCases_right] at hc
    exact hc.symm
  have hGtgt : ∃ j' w, G.G.tgt (step.cL.eMap e₂) j' = step.mL.vMap w := by
    refine ⟨Fin.cast (congrArg SigLabel.cod (step.cL.lbl_eq e₂).symm) j, r.lhs.left a, ?_⟩
    rw [step.cL.tgt_eq e₂ j, hj]
    have hc := congrArg (fun f => f.vMap (Fin.castAdd r.n a)) step.leftPushout.comm
    dsimp only [HypergraphHom.comp, FinHypergraph.discreteHom, Function.comp_apply] at hc
    rw [Fin.addCases_left] at hc
    exact hc.symm
  obtain ⟨eL, heL⟩ := hconv.2.2 (step.cL.eMap e₁) (step.cL.eMap e₁) (step.cL.eMap e₂)
    Relation.ReflTransGen.refl hGpath hGsrc hGtgt
  exact hL_disj eL e₁ heL

/-- **BGKSZ Part II — Acyclicity Preservation under Convex DPOI Rewriting**: if `G` and `r.rhs`
are acyclic, `step` uses a monogamous boundary complement, and `step.mL` is a convex match, then
the rewritten hypergraph `H` is acyclic. -/
theorem dpoi_convex_preserves_acyclic {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hG_acyc : IsAcyclic G.G) (hR_acyc : IsAcyclic r.rhs.G)
    (hC : step.IsMonogamousBoundaryComplement)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL) :
    IsAcyclic H.G := by
  have hC_acyc : IsAcyclic step.C := isAcyclic_of_hom step.cL hG_acyc
  obtain ⟨hmRInj, hcross, hcREq, _⟩ :=
    pushout_vMap_of_injective_right step.rightPushout hC.2
  obtain ⟨hE_mR_inj, hE_cR_inj, hE_disj, hE_surj⟩ := pushout_edges_disjoint step.rightPushout
  -- `C`-targets never hit `iC (natAdd m b)`; `C`-sources never hit `iC (castAdd n a)`.
  have hC_tgt_ne_right : ∀ (eC : Fin step.C.E) (jC : Fin (step.C.lbl eC).cod) (b : Fin r.n),
      step.C.tgt eC jC ≠ step.iC (Fin.natAdd r.m b) := fun eC jC b h =>
    hC.1.left_ne_tgt (Fin.natAdd p b) eC jC
      (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  have hC_src_ne_left : ∀ (eC : Fin step.C.E) (iC_p : Fin (step.C.lbl eC).dom) (a : Fin r.m),
      step.C.src eC iC_p ≠ step.iC (Fin.castAdd r.n a) := fun eC iC_p a h =>
    hC.1.right_ne_src (Fin.natAdd q a) eC iC_p
      (by dsimp only [DPOIStep.boundaryContext]; rw [Fin.addCases_right]; exact h.symm)
  -- Classify all 4 kinds of `EdgeStep H.G`:
  have hStepRR : ∀ e₁ e₂ : Fin r.rhs.G.E,
      EdgeStep H.G (step.mR.eMap e₁) (step.mR.eMap e₂) → EdgeStep r.rhs.G e₁ e₂ := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (r.rhs.G.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq e₁)) i
    let j' : Fin (r.rhs.G.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq e₂)) j
    have ht := step.mR.tgt_eq e₁ i'
    have hs := step.mR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.tgt e₁ i') = step.mR.vMap (r.rhs.G.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    exact ⟨i', j', hmRInj hV⟩
  have hStepRC : ∀ (e₁ : Fin r.rhs.G.E) (e₂ : Fin step.C.E),
      EdgeStep H.G (step.mR.eMap e₁) (step.cR.eMap e₂) →
      ∃ i b, step.C.src e₂ i = step.iC (Fin.natAdd r.m b) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (r.rhs.G.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.mR.lbl_eq e₁)) i
    let j' : Fin (step.C.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq e₂)) j
    have ht := step.mR.tgt_eq e₁ i'
    have hs := step.cR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.tgt e₁ i') = step.cR.vMap (step.C.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    obtain ⟨u, huC, _⟩ := (hcross _ _).mp hV
    revert huC
    refine Fin.addCases (fun a huC => ?_) (fun b huC => ⟨j', b, huC.symm⟩) u
    exact (hC_src_ne_left e₂ j' a huC.symm).elim
  have hStepCR : ∀ (e₁ : Fin step.C.E) (e₂ : Fin r.rhs.G.E),
      EdgeStep H.G (step.cR.eMap e₁) (step.mR.eMap e₂) →
      ∃ j a, step.C.tgt e₁ j = step.iC (Fin.castAdd r.n a) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (step.C.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq e₁)) i
    let j' : Fin (r.rhs.G.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.mR.lbl_eq e₂)) j
    have ht := step.cR.tgt_eq e₁ i'
    have hs := step.mR.src_eq e₂ j'
    have hV : step.mR.vMap (r.rhs.G.src e₂ j') = step.cR.vMap (step.C.tgt e₁ i') := by
      simpa [i', j'] using hs.symm.trans (hij.symm.trans ht)
    obtain ⟨u, huC, _⟩ := (hcross _ _).mp hV
    revert huC
    refine Fin.addCases (fun a huC => ⟨i', a, huC.symm⟩) (fun b huC => ?_) u
    exact (hC_tgt_ne_right e₁ i' b huC.symm).elim
  have hStepCC : ∀ e₁ e₂ : Fin step.C.E,
      EdgeStep H.G (step.cR.eMap e₁) (step.cR.eMap e₂) →
      EdgeStep step.C e₁ e₂ ∨
      ((∃ j a, step.C.tgt e₁ j = step.iC (Fin.castAdd r.n a)) ∧
       (∃ i b, step.C.src e₂ i = step.iC (Fin.natAdd r.m b))) := by
    rintro e₁ e₂ ⟨i, j, hij⟩
    let i' : Fin (step.C.lbl e₁).cod := Fin.cast (congrArg SigLabel.cod (step.cR.lbl_eq e₁)) i
    let j' : Fin (step.C.lbl e₂).dom := Fin.cast (congrArg SigLabel.dom (step.cR.lbl_eq e₂)) j
    have ht := step.cR.tgt_eq e₁ i'
    have hs := step.cR.src_eq e₂ j'
    have hV : step.cR.vMap (step.C.tgt e₁ i') = step.cR.vMap (step.C.src e₂ j') := by
      simpa [i', j'] using ht.symm.trans (hij.trans hs)
    rcases (hcREq _ _).mp hV with heq | ⟨u₁, u₂, hu₁, hu₂, _⟩
    · exact Or.inl ⟨i', j', heq⟩
    · refine Or.inr ⟨?_, ?_⟩
      · revert hu₁
        refine Fin.addCases (fun a hu₁ => ⟨i', a, hu₁.symm⟩) (fun b hu₁ => ?_) u₁
        exact (hC_tgt_ne_right e₁ i' b hu₁.symm).elim
      · revert hu₂
        refine Fin.addCases (fun a hu₂ => ?_) (fun b hu₂ => ⟨j', b, hu₂.symm⟩) u₂
        exact (hC_src_ne_left e₂ j' a hu₂.symm).elim
  -- Invariant `AfterR`: `C`-edges reachable in `C` from an output interface `iC (natAdd m b)`.
  let AfterR (eC : Fin step.C.E) : Prop :=
    ∃ (e₀ : Fin step.C.E) (i : Fin (step.C.lbl e₀).dom) (b : Fin r.n),
      step.C.src e₀ i = step.iC (Fin.natAdd r.m b) ∧
      Relation.ReflTransGen (EdgeStep step.C) e₀ eC
  -- Any `H`-step out of an `AfterR` edge MUST be a genuine `C`-step to another `AfterR` edge!
  have hAfterStep : ∀ (e₁ : Fin step.C.E) (eH₂ : Fin H.G.E),
      AfterR e₁ → EdgeStep H.G (step.cR.eMap e₁) eH₂ →
      ∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeStep step.C e₁ e₂ ∧ AfterR e₂ := by
    rintro e₁ eH₂ ⟨e₀, i₀, b₀, hsrc₀, hp₀⟩ hsH
    rcases hE_surj eH₂ with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
    · exact (no_C_path_right_to_left step hconv hp₀ ⟨i₀, b₀, hsrc₀⟩ (hStepCR e₁ eR₂ hsH)).elim
    · rcases hStepCC e₁ eC₂ hsH with hsC | ⟨htgt₁, _⟩
      · exact ⟨eC₂, rfl, hsC, ⟨e₀, i₀, b₀, hsrc₀, Relation.ReflTransGen.tail hp₀ hsC⟩⟩
      · exact (no_C_path_right_to_left step hconv hp₀ ⟨i₀, b₀, hsrc₀⟩ htgt₁).elim
  -- Hence any `H`-path starting from an `AfterR` edge stays in `C` via genuine `C`-steps!
  have hAfterReach : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin step.C.E, eH₁ = step.cR.eMap e₁ → AfterR e₁ →
        ∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeReachable step.C e₁ e₂ ∧ AfterR e₂ := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁ ha₁; subst he₁
      obtain ⟨e₂, he₂, hsC, ha₂⟩ := hAfterStep e₁ b ha₁ hs
      exact ⟨e₂, he₂, Relation.TransGen.single hsC, ha₂⟩
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁ ha₁
      obtain ⟨em, hem, hrm, ham⟩ := ih e₁ he₁ ha₁
      subst hem
      obtain ⟨e₂, he₂, hsC, ha₂⟩ := hAfterStep em b ham hs
      exact ⟨e₂, he₂, Relation.TransGen.tail hrm hsC, ha₂⟩
  -- Therefore no `AfterR` edge can lie on a cycle in `H`!
  have hNoAfterCycle : ∀ eC : Fin step.C.E, AfterR eC → ¬ EdgeReachable H.G (step.cR.eMap eC)
      (step.cR.eMap eC) := by
    intro eC ha hr
    obtain ⟨e₂, he₂, hrc, _⟩ := hAfterReach _ _ hr eC rfl ha
    have heq : e₂ = eC := hE_cR_inj he₂.symm
    rw [heq] at hrc
    exact hC_acyc eC hrc
  -- Every `H`-step out of an `R`-edge either stays in `R` (via `EdgeStep r.rhs.G`) or lands
  -- in an `AfterR` `C`-edge.
  have hFromR : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin r.rhs.G.E, eH₁ = step.mR.eMap e₁ →
        (∃ e₂ : Fin r.rhs.G.E, eH₂ = step.mR.eMap e₂ ∧ EdgeReachable r.rhs.G e₁ e₂) ∨
        (∃ eC : Fin step.C.E, eH₂ = step.cR.eMap eC ∧ AfterR eC) := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁; subst he₁
      rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
      · exact Or.inl ⟨eR₂, rfl, Relation.TransGen.single (hStepRR e₁ eR₂ hs)⟩
      · obtain ⟨i, b', hi⟩ := hStepRC e₁ eC₂ hs
        exact Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁
      rcases ih e₁ he₁ with ⟨emR, hemR, hrmR⟩ | ⟨emC, hemC, hamC⟩
      · subst hemR
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inl ⟨eR₂, rfl, Relation.TransGen.tail hrmR (hStepRR emR eR₂ hs)⟩
        · obtain ⟨i, b', hi⟩ := hStepRC emR eC₂ hs
          exact Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩
      · subst hemC
        obtain ⟨eC₂, he₂, _, ha₂⟩ := hAfterStep emC b hamC hs
        exact Or.inr ⟨eC₂, he₂, ha₂⟩
  -- Every `H`-step out of a `C`-edge either stays in `C` via genuine `C`-steps, or reaches
  -- `R` or an `AfterR` `C`-edge.
  have hFromC : ∀ eH₁ eH₂, EdgeReachable H.G eH₁ eH₂ →
      ∀ e₁ : Fin step.C.E, eH₁ = step.cR.eMap e₁ →
        (∃ e₂ : Fin step.C.E, eH₂ = step.cR.eMap e₂ ∧ EdgeReachable step.C e₁ e₂) ∨
        (∃ eR : Fin r.rhs.G.E, eH₂ = step.mR.eMap eR) ∨
        (∃ eC : Fin step.C.E, eH₂ = step.cR.eMap eC ∧ AfterR eC) := by
    intro eH₁ eH₂ hr
    induction hr with
    | single hs =>
      rename_i b
      intro e₁ he₁; subst he₁
      rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
      · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
      · rcases hStepCC e₁ eC₂ hs with hsC | ⟨_, ⟨i, b', hi⟩⟩
        · exact Or.inl ⟨eC₂, rfl, Relation.TransGen.single hsC⟩
        · exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
    | tail _ hs ih =>
      rename_i _ m b _
      intro e₁ he₁
      rcases ih e₁ he₁ with ⟨emC, hemC, hrmC⟩ | ⟨emR, hemR⟩ | ⟨emC, hemC, hamC⟩
      · subst hemC
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
        · rcases hStepCC emC eC₂ hs with hsC | ⟨_, ⟨i, b', hi⟩⟩
          · exact Or.inl ⟨eC₂, rfl, Relation.TransGen.tail hrmC hsC⟩
          · exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
      · subst hemR
        rcases hE_surj b with ⟨eR₂, rfl⟩ | ⟨eC₂, rfl⟩
        · exact Or.inr (Or.inl ⟨eR₂, rfl⟩)
        · obtain ⟨i, b', hi⟩ := hStepRC emR eC₂ hs
          exact Or.inr (Or.inr ⟨eC₂, rfl, ⟨eC₂, i, b', hi, Relation.ReflTransGen.refl⟩⟩)
      · subst hemC
        obtain ⟨eC₂, he₂, _, ha₂⟩ := hAfterStep emC b hamC hs
        exact Or.inr (Or.inr ⟨eC₂, he₂, ha₂⟩)
  -- Close `IsAcyclic H.G`: no edge `eH` can reach itself!
  intro eH hcyc
  rcases hE_surj eH with ⟨eR, rfl⟩ | ⟨eC, rfl⟩
  · rcases hFromR _ _ hcyc eR rfl with ⟨eR₂, he₂, hrR⟩ | ⟨eC, heC, _⟩
    · have heq : eR₂ = eR := hE_mR_inj he₂.symm
      rw [heq] at hrR
      exact hR_acyc eR hrR
    · exact hE_disj eR eC heC
  · rcases hFromC _ _ hcyc eC rfl with ⟨eC₂, he₂, hrC⟩ | ⟨eR, heR⟩ | ⟨eC₂, he₂, ha₂⟩
    · have heq : eC₂ = eC := hE_cR_inj he₂.symm
      rw [heq] at hrC
      exact hC_acyc eC hrC
    · exact hE_disj eR eC heR.symm
    · have heq : eC₂ = eC := hE_cR_inj he₂.symm
      rw [heq] at ha₂
      exact hNoAfterCycle eC ha₂ hcyc

/-- **BGKSZ Part II — Convexity Preservation Theorem**: applying a DPOI rewrite step with a
monogamous boundary complement and a convex match on an acyclic host hypergraph `G`, using a
monogamous acyclic right-hand side `r.rhs`, produces a monogamous acyclic hypergraph `H`. -/
theorem dpoi_convex_preserves_monogamous_acyclic {r : DPORule S} {p q : ℕ}
    {G H : RawOpenHypergraph S p q} (step : DPOIStep r G H)
    (hG_acyc : IsAcyclic G.G) (hR_mono : IsMonogamous r.rhs) (hR_acyc : IsAcyclic r.rhs.G)
    (hC : step.IsMonogamousBoundaryComplement)
    (hconv : IsConvexMatch r.lhs.G G.G step.mL) :
    IsMonogamous H ∧ IsAcyclic H.G :=
  ⟨dpoi_preserves_monogamous step hR_mono hC,
    dpoi_convex_preserves_acyclic step hG_acyc hR_acyc hC hconv⟩

end DPORewriting

end CoherenceTheorems
