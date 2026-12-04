/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Rewriting.ColoredDPO
public import CoherenceTheorems.Tactics.DPO.FlatHypergraph

/-!
# Flat Computable Colored Open Hypergraphs, Witness Verifiers, and `ColoredHypExpr` AST

Pure Lean reflective kernel for colored (thick-wire / symbolic-arity) open hypergraph DPOI
rewriting with zero `Lean` meta imports and zero `native_decide`:

* `ColoredFlatSig`, `WidthEnv`, `ColoredGenEnv`: dynamic `C`-colored PROP signatures mapped to
  `ColoredSig cs.numColors` via `ColoredFlatSig.toColoredSig`.
* `FlatColoredEdge`, `FlatColoredHyp`: proof-free list-backed colored open hypergraphs with
  decidable well-formedness `FlatColoredHyp.wf`, conversion `toRaw` / `toRawAt`, and computable
  colored PROP operations (`idHyp`, `idListHyp`, `braidHyp`, `braidListHyp`, `thickMulHyp`,
  `thickUnitHyp`, `thickComulHyp`, `thickCounitHyp`, `cupHyp`, `capHyp`, `genHyp`, `tensorHyp`,
  `compHyp`) proved sound against `evalColored`.
* Kernel-reducible `Bool` witness verifiers (`checkColoredIso`, `checkColoredHom`,
  `checkColoredDiscretePushout`, `checkColoredDPOIStep`, `checkColoredDPOIChain`) proved sound
  against `ColoredRawOpenHypergraph.Equiv`, `ColoredIsPushoutSquare`, `ColoredDPOIStep`, and
  `ColoredDPOIStar`.
* `ColoredHypExpr`: reified thick-wire colored PROP AST with top-level soundness theorems
  (`sound_iso`, `sound_iso_of_eq`, `sound_dpoiChain`, `sound_dpoiChain_of_eq`), `RawBridge`
  combinators for `P.Hom` goals, and `ObjBridge` combinators for `P.Obj` goals.
-/

@[expose] public section

namespace CoherenceTheorems.Tactics.DPO.ColoredFlat

open CoherenceTheorems

universe u

/-! ### List / `Fin` Helpers -/

/-- Convert a list of natural numbers bounded by `C` to `List (Fin C)`. -/
def toFinList {C : ℕ} (xs : List ℕ) (hx : ∀ c ∈ xs, c < C) : List (Fin C) :=
  xs.attach.map (fun ⟨c, hc⟩ => ⟨c, hx c hc⟩)

@[simp]
theorem toFinList_length {C : ℕ} (xs : List ℕ) (hx : ∀ c ∈ xs, c < C) :
    (toFinList xs hx).length = xs.length := by
  simp [toFinList]

@[simp]
theorem toFinList_map_val {C : ℕ} (xs : List ℕ) (hx : ∀ c ∈ xs, c < C) :
    (toFinList xs hx).map Fin.val = xs := by
  unfold toFinList
  rw [List.map_map]
  simp

theorem toFinList_getElem_val {C : ℕ} (xs : List ℕ) (hx : ∀ c ∈ xs, c < C)
    (i : ℕ) (hi : i < (toFinList xs hx).length) :
    ((toFinList xs hx)[i]).val = xs[i]'(by simpa using hi) := by
  simp [toFinList]

theorem list_fin_eq_of_map_val_eq {C : ℕ} {l₁ l₂ : List (Fin C)}
    (h : l₁.map Fin.val = l₂.map Fin.val) : l₁ = l₂ :=
  List.map_injective_iff.mpr Fin.val_injective h

theorem toFinList_eq_of_map_val {C : ℕ} {xs : List ℕ} (hx : ∀ c ∈ xs, c < C)
    {cols : List (Fin C)} (h : xs = cols.map Fin.val) :
    toFinList xs hx = cols :=
  list_fin_eq_of_map_val_eq ((toFinList_map_val xs hx).trans h)

theorem lookupParallel_eq_of_fn :
    ∀ {keys vals : List ℕ} (hlen : keys.length = vals.length),
      ∀ (f : ℕ → ℕ),
        (∀ i (hi : i < keys.length), vals[i]'(hlen ▸ hi) = f keys[i]) →
        ∀ (k d : ℕ), k ∈ keys → DPOFlat.lookupParallel keys vals k d = f k
  | [], [], _, _, _, _, _, hmem => nomatch hmem
  | _ :: _, [], hlen, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _, _, _ => by simp at hlen
  | a :: ks, b :: vs, hlen, f, hf, k, d, hmem => by
    dsimp only [DPOFlat.lookupParallel]
    by_cases hak : a == k
    · simp only [hak, ↓reduceIte]
      have ha : a = k := beq_iff_eq.mp hak
      subst ha
      exact hf 0 (Nat.zero_lt_succ _)
    · simp only [hak, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ a := fun h => hak (beq_iff_eq.mpr h.symm)
      have hmem' : k ∈ ks := by
        rcases List.mem_cons.mp hmem with rfl | hk
        · exact absurd rfl hne
        · exact hk
      have hlen' : ks.length = vs.length := Nat.succ.inj hlen
      exact lookupParallel_eq_of_fn hlen' f
        (fun i hi => hf (i + 1) (Nat.succ_lt_succ hi)) k d hmem'

theorem isPushout_surjective {k V₁ V₂ W : ℕ}
    {f₁ : Fin k → Fin V₁} {f₂ : Fin k → Fin V₂}
    {v₁ : Fin V₁ → Fin W} {v₂ : Fin V₂ → Fin W}
    (hpo : IsPushout f₁ f₂ v₁ v₂) (w : Fin W) :
    (∃ a : Fin V₁, v₁ a = w) ∨ (∃ b : Fin V₂, v₂ b = w) := by
  by_contra hnot
  have h1 : ∀ a : Fin V₁, v₁ a ≠ w := fun a ha => hnot (Or.inl ⟨a, ha⟩)
  have h2 : ∀ b : Fin V₂, v₂ b ≠ w := fun b hb => hnot (Or.inr ⟨b, hb⟩)
  let u : Fin V₁ → Fin 2 := fun _ => 0
  let v : Fin V₂ → Fin 2 := fun _ => 0
  obtain ⟨h0, _, huniq⟩ := hpo.universal u v (fun _ => rfl)
  let g₁ : Fin W → Fin 2 := fun _ => 0
  let g₂ : Fin W → Fin 2 := fun x => if x = w then 1 else 0
  have hg₁ : g₁ = h0 := huniq g₁ ⟨fun _ => rfl, fun _ => rfl⟩
  have hg₂ : g₂ = h0 := by
    refine huniq g₂ ⟨fun a => ?_, fun b => ?_⟩
    · dsimp only [g₂, u]; simp [h1 a]
    · dsimp only [g₂, v]; simp [h2 b]
  have hEq : g₁ = g₂ := hg₁.trans hg₂.symm
  have hval := congrFun hEq w
  simp [g₁, g₂] at hval

/-! ### Colored Pushout Square Helpers -/

/-- Transport a `ColoredIsPushoutSquare` along a post-composed colored hypergraph isomorphism. -/
theorem coloredIsPushoutSquare_postIso {C : ℕ} {S : ColoredSig C}
    {I G₁ G₂ P P' : ColoredFinHypergraph S}
    {i₁ : ColoredHypergraphHom I G₁} {i₂ : ColoredHypergraphHom I G₂}
    {p₁ : ColoredHypergraphHom G₁ P} {p₂ : ColoredHypergraphHom G₂ P}
    (h : ColoredIsPushoutSquare i₁ i₂ p₁ p₂) (φ : ColoredHypergraphIso P P') :
    ColoredIsPushoutSquare i₁ i₂ (p₁.comp φ.toHom) (p₂.comp φ.toHom) where
  comm := by
    rw [← ColoredHypergraphHom.assoc, ← ColoredHypergraphHom.assoc, h.comm]
  universal H u v huv := by
    obtain ⟨k, ⟨hk₁, hk₂⟩, huniq⟩ := h.universal H u v huv
    refine ⟨φ.invHom.comp k, ⟨?_, ?_⟩, ?_⟩
    · rw [← ColoredHypergraphHom.assoc, ColoredHypergraphHom.assoc p₁, φ.toHom_comp_invHom,
        ColoredHypergraphHom.comp_id, hk₁]
    · rw [← ColoredHypergraphHom.assoc, ColoredHypergraphHom.assoc p₂, φ.toHom_comp_invHom,
        ColoredHypergraphHom.comp_id, hk₂]
    · intro k' ⟨hk'₁, hk'₂⟩
      have hcomp : φ.toHom.comp k' = k := huniq (φ.toHom.comp k')
        ⟨by rw [← ColoredHypergraphHom.assoc]; exact hk'₁,
         by rw [← ColoredHypergraphHom.assoc]; exact hk'₂⟩
      calc k' = (ColoredHypergraphHom.id P').comp k' := (ColoredHypergraphHom.id_comp k').symm
        _ = (φ.invHom.comp φ.toHom).comp k' := by rw [φ.invHom_comp_toHom]
        _ = φ.invHom.comp (φ.toHom.comp k') := ColoredHypergraphHom.assoc ..
        _ = φ.invHom.comp k := by rw [hcomp]

/-- Build a `ColoredIsPushoutSquare` from an underlying vertex pushout `IsPushout` and a compatible
color assignment `qColor` on the pushout vertices. -/
theorem coloredIsPushoutSquare_of_vertex_pushout {C : ℕ} {S : ColoredSig C}
    {cols : List (Fin C)} (G₁ G₂ : ColoredFinHypergraph S)
    (f₁ : Fin cols.length → Fin G₁.V) (f₂ : Fin cols.length → Fin G₂.V)
    (hf₁ : ∀ i, G₁.vColor (f₁ i) = cols[i]) (hf₂ : ∀ i, G₂.vColor (f₂ i) = cols[i])
    {W : ℕ} (v₁ : Fin G₁.V → Fin W) (v₂ : Fin G₂.V → Fin W)
    (qColor : Fin W → Fin C)
    (hv₁c : ∀ a, qColor (v₁ a) = G₁.vColor a) (hv₂c : ∀ b, qColor (v₂ b) = G₂.vColor b)
    (hpo : IsPushout f₁ f₂ v₁ v₂) :
    let hq : ∀ x : Fin (G₁.V + G₂.V),
        qColor (Fin.addCases v₁ v₂ x) = (G₁.disjUnion G₂).vColor x :=
      fun x => Fin.addCases (motive := fun x =>
        qColor (Fin.addCases v₁ v₂ x) = (G₁.disjUnion G₂).vColor x)
        (fun a => by simp [Fin.addCases_left, hv₁c])
        (fun b => by simp [Fin.addCases_right, hv₂c]) x
    let mHom := (G₁.disjUnion G₂).mapVerticesHom (Fin.addCases v₁ v₂) qColor hq
    ColoredIsPushoutSquare
      (ColoredFinHypergraph.discreteHom f₁ hf₁)
      (ColoredFinHypergraph.discreteHom f₂ hf₂)
      ((ColoredFinHypergraph.disjInl G₁ G₂).comp mHom)
      ((ColoredFinHypergraph.disjInr G₁ G₂).comp mHom) := by
  intro hq mHom
  refine ⟨?_, ?_⟩
  · rw [ColoredFinHypergraph.discreteHom_comp, ColoredFinHypergraph.discreteHom_comp,
      ColoredFinHypergraph.discreteHom_eq_iff]
    intro i
    dsimp only [Function.comp_apply, ColoredHypergraphHom.comp, ColoredFinHypergraph.disjInl,
      ColoredFinHypergraph.disjInr, mHom, ColoredFinHypergraph.mapVerticesHom]
    rw [fin_addCases_left_const, fin_addCases_right_const]
    exact hpo.comm i
  · intro H u v huv
    have hcomm : ∀ i : Fin cols.length, u.vMap (f₁ i) = v.vMap (f₂ i) := by
      rw [ColoredFinHypergraph.discreteHom_comp, ColoredFinHypergraph.discreteHom_comp,
        ColoredFinHypergraph.discreteHom_eq_iff] at huv
      exact huv
    obtain ⟨hV, ⟨hhV₁, hhV₂⟩, hhVuniq⟩ := hpo.universal u.vMap v.vMap hcomm
    have hColor : ∀ w : Fin W, H.vColor (hV w) = qColor w := by
      intro w
      rcases isPushout_surjective hpo w with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · rw [hhV₁ a, u.vColor_eq a, hv₁c a]
      · rw [hhV₂ b, v.vColor_eq b, hv₂c b]
    let hHom : ColoredHypergraphHom
        ((G₁.disjUnion G₂).mapVertices (Fin.addCases v₁ v₂) qColor hq) H :=
      { vMap := hV
        vColor_eq := hColor
        eMap := (ColoredFinHypergraph.disjElim u v).eMap
        lbl_eq := (ColoredFinHypergraph.disjElim u v).lbl_eq
        src_eq := fun e i => by
          have hs := (ColoredFinHypergraph.disjElim u v).src_eq e i
          dsimp only [ColoredFinHypergraph.mapVertices]
          rw [hs]
          dsimp only [ColoredFinHypergraph.disjElim]
          generalize ColoredFinHypergraph.disjUnionSrc G₁ G₂ e i = x
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp only [Fin.addCases_left, hhV₁]
          · simp only [Fin.addCases_right, hhV₂]
        tgt_eq := fun e j => by
          have ht := (ColoredFinHypergraph.disjElim u v).tgt_eq e j
          dsimp only [ColoredFinHypergraph.mapVertices]
          rw [ht]
          dsimp only [ColoredFinHypergraph.disjElim]
          generalize ColoredFinHypergraph.disjUnionTgt G₁ G₂ e j = x
          refine Fin.addCases (fun a => ?_) (fun b => ?_) x
          · simp only [Fin.addCases_left, hhV₁]
          · simp only [Fin.addCases_right, hhV₂] }
    refine ⟨hHom, ⟨?_, ?_⟩, ?_⟩
    · apply ColoredHypergraphHom.ext <;> funext x
      · change hV (Fin.addCases v₁ v₂ (Fin.castAdd G₂.V x)) = u.vMap x
        rw [Fin.addCases_left, hhV₁]
      · change Fin.addCases u.eMap v.eMap (Fin.castAdd G₂.E x) = u.eMap x
        exact Fin.addCases_left x
    · apply ColoredHypergraphHom.ext <;> funext x
      · change hV (Fin.addCases v₁ v₂ (Fin.natAdd G₁.V x)) = v.vMap x
        rw [Fin.addCases_right, hhV₂]
      · change Fin.addCases u.eMap v.eMap (Fin.natAdd G₁.E x) = v.eMap x
        exact Fin.addCases_right x
    · intro k ⟨hk₁, hk₂⟩
      apply ColoredHypergraphHom.ext
      · apply hhVuniq k.vMap
        refine ⟨fun a => ?_, fun b => ?_⟩
        · have h := congrFun (congrArg ColoredHypergraphHom.vMap hk₁) a
          simpa [ColoredHypergraphHom.comp, ColoredFinHypergraph.disjInl, mHom,
            ColoredFinHypergraph.mapVerticesHom, Fin.addCases_left] using h
        · have h := congrFun (congrArg ColoredHypergraphHom.vMap hk₂) b
          simpa [ColoredHypergraphHom.comp, ColoredFinHypergraph.disjInr, mHom,
            ColoredFinHypergraph.mapVerticesHom, Fin.addCases_right] using h
      · funext e
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · have h := congrFun (congrArg ColoredHypergraphHom.eMap hk₁) e₁
          simpa [ColoredHypergraphHom.comp, ColoredFinHypergraph.disjInl, mHom,
            ColoredFinHypergraph.mapVerticesHom, hHom, ColoredFinHypergraph.disjElim,
            Fin.addCases_left] using h
        · have h := congrFun (congrArg ColoredHypergraphHom.eMap hk₂) e₂
          simpa [ColoredHypergraphHom.comp, ColoredFinHypergraph.disjInr, mHom,
            ColoredFinHypergraph.mapVerticesHom, hHom, ColoredFinHypergraph.disjElim,
            Fin.addCases_right] using h

/-! ### Dynamic Colored Signatures (`ColoredFlatSig`), `WidthEnv`, and `ColoredGenEnv` -/

/-- A dynamic finite `C`-colored PROP signature: `gens[i]` gives `(domColors, codColors)` as
lists of color indices `< numColors`. -/
structure ColoredFlatSig where
  numColors : ℕ
  gens : List (List ℕ × List ℕ)
  deriving DecidableEq, Repr

instance : Inhabited ColoredFlatSig := ⟨{ numColors := 0, gens := [] }⟩

namespace ColoredFlatSig

/-- Convert a `ColoredFlatSig` into a `ColoredSig cs.numColors` whose generators at `(dom, cod)`
are indices `i : Fin cs.gens.length` matching `(dom.map Fin.val, cod.map Fin.val)`. -/
def toColoredSig (cs : ColoredFlatSig) : ColoredSig cs.numColors where
  Gen dom cod :=
    { i : Fin cs.gens.length //
      (cs.gens.get i).1 = dom.map Fin.val ∧ (cs.gens.get i).2 = cod.map Fin.val }

/-- Construct a `ColoredFlatSig` from a list of `Fin C`-typed generator arities. -/
def ofFinGens (C : ℕ) (gs : List (List (Fin C) × List (Fin C))) : ColoredFlatSig where
  numColors := C
  gens := gs.map fun p => (p.1.map Fin.val, p.2.map Fin.val)

/-- Canonical generator element of `(ofFinGens C gs).toColoredSig` at index `i`. -/
def genOfFin (C : ℕ) (gs : List (List (Fin C) × List (Fin C))) (i : Fin gs.length) :
    (ofFinGens C gs).toColoredSig.Gen (gs.get i).1 (gs.get i).2 :=
  ⟨⟨i.val, by simp [ofFinGens]⟩, by simp [ofFinGens]⟩

end ColoredFlatSig

/-- Vector of `C` symbolic wire widths in `ℕ`. -/
inductive WidthEnv : ℕ → Type
  | nil : WidthEnv 0
  | cons {k : ℕ} (w : ℕ) (rest : WidthEnv k) : WidthEnv (k + 1)

namespace WidthEnv

/-- Look up the `i`-th wire width at `Fin k`. -/
def getFin : {k : ℕ} → WidthEnv k → Fin k → ℕ
  | 0, .nil, i => i.elim0
  | _ + 1, .cons w _, ⟨0, _⟩ => w
  | _ + 1, .cons _ rest, ⟨n + 1, h⟩ => rest.getFin ⟨n, Nat.lt_of_succ_lt_succ h⟩

/-- Look up the `i`-th wire width at `ℕ`, returning `0` if out of bounds. -/
def get : {k : ℕ} → WidthEnv k → ℕ → ℕ
  | 0, .nil, _ => 0
  | _ + 1, .cons w _, 0 => w
  | _ + 1, .cons _ rest, n + 1 => rest.get n

end WidthEnv

/-- Heterogeneously typed list of colored generator morphisms in `P` matching `gs` under widths
`W : Fin C → ℕ`. -/
inductive ColoredGenEnv {C : ℕ} (P : PROP.{u}) (W : Fin C → ℕ) :
    List (List (Fin C) × List (Fin C)) → Type u
  | nil : ColoredGenEnv P W []
  | cons {dom cod : List (Fin C)} {gs : List (List (Fin C) × List (Fin C))}
      (g : P.Hom (sumWidths W dom) (sumWidths W cod))
      (rest : ColoredGenEnv P W gs) :
      ColoredGenEnv P W ((dom, cod) :: gs)

namespace ColoredGenEnv

/-- Look up the `i`-th colored generator morphism in a `ColoredGenEnv`. -/
def get {C : ℕ} {P : PROP.{u}} {W : Fin C → ℕ} :
    {gs : List (List (Fin C) × List (Fin C))} → ColoredGenEnv P W gs →
    (i : Fin gs.length) → P.Hom (sumWidths W (gs.get i).1) (sumWidths W (gs.get i).2)
  | [], .nil, i => i.elim0
  | _ :: _, .cons g _, ⟨0, _⟩ => g
  | _ :: _, .cons _ rest, ⟨k + 1, h⟩ => rest.get ⟨k, Nat.lt_of_succ_lt_succ h⟩

/-- Convert a `ColoredGenEnv` into an interpretation of
`(ColoredFlatSig.ofFinGens C gs).toColoredSig` in `P`. -/
def toInterp {C : ℕ} {P : PROP.{u}} {W : Fin C → ℕ}
    {gs : List (List (Fin C) × List (Fin C))} (env : ColoredGenEnv P W gs)
    {dom cod : List (Fin C)}
    (g : (ColoredFlatSig.ofFinGens C gs).toColoredSig.Gen dom cod) :
    P.Hom (sumWidths W dom) (sumWidths W cod) :=
  let i : Fin gs.length := ⟨g.1.val, by simpa [ColoredFlatSig.ofFinGens] using g.1.isLt⟩
  have h1 : (gs.get i).1.map Fin.val = dom.map Fin.val := by
    simpa [ColoredFlatSig.ofFinGens, i] using g.2.1
  have h2 : (gs.get i).2.map Fin.val = cod.map Fin.val := by
    simpa [ColoredFlatSig.ofFinGens, i] using g.2.2
  homCast (congrArg (sumWidths W) (list_fin_eq_of_map_val_eq h1))
    (congrArg (sumWidths W) (list_fin_eq_of_map_val_eq h2)) (env.get i)

@[simp]
theorem toInterp_genOfFin {C : ℕ} {P : PROP.{u}} {W : Fin C → ℕ}
    {gs : List (List (Fin C) × List (Fin C))} (env : ColoredGenEnv P W gs)
    (i : Fin gs.length) :
    env.toInterp (ColoredFlatSig.genOfFin C gs i) = env.get i := rfl

end ColoredGenEnv

/-! ### Flat Colored Open Hypergraphs (`FlatColoredEdge`, `FlatColoredHyp`) -/

/-- A proof-free list-backed colored hyperedge with generator index `label` and ordered wire
endpoints. -/
structure FlatColoredEdge where
  label : ℕ
  src : List ℕ
  tgt : List ℕ
  deriving DecidableEq, Repr

instance : Inhabited FlatColoredEdge := ⟨{ label := 0, src := [], tgt := [] }⟩

/-- A proof-free list-backed colored open hypergraph with per-vertex color indices `< C`. -/
structure FlatColoredHyp where
  numV : ℕ
  vColor : List ℕ
  edges : List FlatColoredEdge
  inL : List ℕ
  outL : List ℕ
  deriving DecidableEq, Repr

instance : Inhabited FlatColoredHyp := ⟨{
  numV := 0, vColor := [], edges := [], inL := [], outL := []
}⟩

namespace FlatColoredEdge

/-- Well-formedness predicate for a `FlatColoredEdge` over `cs` with vertex colors `vColor`. -/
structure Valid (cs : ColoredFlatSig) (numV : ℕ) (vColor : List ℕ) (e : FlatColoredEdge) : Prop
    where
  label_lt : e.label < cs.gens.length
  src_len : e.src.length = (cs.gens.get ⟨e.label, label_lt⟩).1.length
  tgt_len : e.tgt.length = (cs.gens.get ⟨e.label, label_lt⟩).2.length
  src_lt : ∀ v ∈ e.src, v < numV
  tgt_lt : ∀ v ∈ e.tgt, v < numV
  src_colors : e.src.map (fun v => vColor.getD v 0) = (cs.gens.get ⟨e.label, label_lt⟩).1
  tgt_colors : e.tgt.map (fun v => vColor.getD v 0) = (cs.gens.get ⟨e.label, label_lt⟩).2

/-- Computable `Bool` well-formedness check for a `FlatColoredEdge`. -/
def wf (cs : ColoredFlatSig) (numV : ℕ) (vColor : List ℕ) (e : FlatColoredEdge) : Bool :=
  if h : e.label < cs.gens.length then
    let gen := cs.gens.get ⟨e.label, h⟩
    (e.src.length == gen.1.length) &&
    (e.tgt.length == gen.2.length) &&
    e.src.all (fun v => decide (v < numV)) &&
    e.tgt.all (fun v => decide (v < numV)) &&
    (e.src.map (fun v => vColor.getD v 0) == gen.1) &&
    (e.tgt.map (fun v => vColor.getD v 0) == gen.2)
  else
    false

theorem valid_of_wf {cs : ColoredFlatSig} {numV : ℕ} {vColor : List ℕ} {e : FlatColoredEdge}
    (h : e.wf cs numV vColor = true) : e.Valid cs numV vColor := by
  unfold wf at h
  split_ifs at h with hlt
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨hlt, h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

end FlatColoredEdge

namespace FlatColoredHyp

/-- Input boundary color indices as `List ℕ`. -/
def inColorsNat (G : FlatColoredHyp) : List ℕ :=
  G.inL.map (fun v => G.vColor.getD v 0)

/-- Output boundary color indices as `List ℕ`. -/
def outColorsNat (G : FlatColoredHyp) : List ℕ :=
  G.outL.map (fun v => G.vColor.getD v 0)

/-- Well-formedness predicate for a `FlatColoredHyp` over `cs`. -/
structure Valid (cs : ColoredFlatSig) (G : FlatColoredHyp) : Prop where
  vColor_len : G.vColor.length = G.numV
  vColor_lt : ∀ c ∈ G.vColor, c < cs.numColors
  inL_lt : ∀ v ∈ G.inL, v < G.numV
  outL_lt : ∀ v ∈ G.outL, v < G.numV
  edges_valid : ∀ e ∈ G.edges, e.Valid cs G.numV G.vColor

/-- Computable `Bool` well-formedness check for a `FlatColoredHyp`. -/
def wf (cs : ColoredFlatSig) (G : FlatColoredHyp) : Bool :=
  (G.vColor.length == G.numV) &&
  G.vColor.all (fun c => decide (c < cs.numColors)) &&
  G.inL.all (fun v => decide (v < G.numV)) &&
  G.outL.all (fun v => decide (v < G.numV)) &&
  G.edges.all (FlatColoredEdge.wf cs G.numV G.vColor)

theorem valid_of_wf {cs : ColoredFlatSig} {G : FlatColoredHyp}
    (h : G.wf cs = true) : G.Valid cs := by
  simp only [wf, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2,
    fun e he => FlatColoredEdge.valid_of_wf (h.2 e he)⟩

theorem inColorsNat_lt {cs : ColoredFlatSig} {G : FlatColoredHyp} (hG : G.Valid cs) :
    ∀ c ∈ G.inColorsNat, c < cs.numColors := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvlt : v < G.vColor.length := hG.vColor_len.symm ▸ hG.inL_lt v hv
  rw [DPOFlat.getD_eq_getElem G.vColor v 0 hvlt]
  exact hG.vColor_lt _ (List.getElem_mem _)

theorem outColorsNat_lt {cs : ColoredFlatSig} {G : FlatColoredHyp} (hG : G.Valid cs) :
    ∀ c ∈ G.outColorsNat, c < cs.numColors := by
  intro c hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvlt : v < G.vColor.length := hG.vColor_len.symm ▸ hG.outL_lt v hv
  rw [DPOFlat.getD_eq_getElem G.vColor v 0 hvlt]
  exact hG.vColor_lt _ (List.getElem_mem _)

/-- Input boundary color list `List (Fin cs.numColors)` of a valid `FlatColoredHyp`. -/
@[reducible]
def inColors (cs : ColoredFlatSig) (G : FlatColoredHyp) (hG : G.Valid cs) :
    List (Fin cs.numColors) :=
  toFinList G.inColorsNat (inColorsNat_lt hG)

/-- Output boundary color list `List (Fin cs.numColors)` of a valid `FlatColoredHyp`. -/
@[reducible]
def outColors (cs : ColoredFlatSig) (G : FlatColoredHyp) (hG : G.Valid cs) :
    List (Fin cs.numColors) :=
  toFinList G.outColorsNat (outColorsNat_lt hG)

theorem edge_dom_colors_lt {cs : ColoredFlatSig} {G : FlatColoredHyp} (hG : G.Valid cs)
    {e : FlatColoredEdge} (he : e.Valid cs G.numV G.vColor) :
    ∀ c ∈ (cs.gens.get ⟨e.label, he.label_lt⟩).1, c < cs.numColors := by
  intro c hc
  rw [← he.src_colors] at hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvlt : v < G.vColor.length := hG.vColor_len.symm ▸ he.src_lt v hv
  rw [DPOFlat.getD_eq_getElem G.vColor v 0 hvlt]
  exact hG.vColor_lt _ (List.getElem_mem _)

theorem edge_cod_colors_lt {cs : ColoredFlatSig} {G : FlatColoredHyp} (hG : G.Valid cs)
    {e : FlatColoredEdge} (he : e.Valid cs G.numV G.vColor) :
    ∀ c ∈ (cs.gens.get ⟨e.label, he.label_lt⟩).2, c < cs.numColors := by
  intro c hc
  rw [← he.tgt_colors] at hc
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
  have hvlt : v < G.vColor.length := hG.vColor_len.symm ▸ he.tgt_lt v hv
  rw [DPOFlat.getD_eq_getElem G.vColor v 0 hvlt]
  exact hG.vColor_lt _ (List.getElem_mem _)

theorem coloredSigLabel_eq_of_eq {cs : ColoredFlatSig} {l₁ l₂ : ℕ}
    (h : l₁ = l₂) (h1 : l₁ < cs.gens.length) (h2 : l₂ < cs.gens.length)
    (hd1 : ∀ c ∈ (cs.gens.get ⟨l₁, h1⟩).1, c < cs.numColors)
    (hc1 : ∀ c ∈ (cs.gens.get ⟨l₁, h1⟩).2, c < cs.numColors)
    (hd2 : ∀ c ∈ (cs.gens.get ⟨l₂, h2⟩).1, c < cs.numColors)
    (hc2 : ∀ c ∈ (cs.gens.get ⟨l₂, h2⟩).2, c < cs.numColors) :
    (⟨toFinList (cs.gens.get ⟨l₁, h1⟩).1 hd1, toFinList (cs.gens.get ⟨l₁, h1⟩).2 hc1,
      ⟨⟨l₁, h1⟩, (toFinList_map_val _ _).symm, (toFinList_map_val _ _).symm⟩⟩ :
      ColoredSigLabel cs.toColoredSig) =
    ⟨toFinList (cs.gens.get ⟨l₂, h2⟩).1 hd2, toFinList (cs.gens.get ⟨l₂, h2⟩).2 hc2,
      ⟨⟨l₂, h2⟩, (toFinList_map_val _ _).symm, (toFinList_map_val _ _).symm⟩⟩ := by
  subst h; rfl

/-- Underlying `ColoredFinHypergraph cs.toColoredSig` of a valid `FlatColoredHyp`. -/
def toFinHypergraph {cs : ColoredFlatSig} (G : FlatColoredHyp) (hG : G.Valid cs) :
    ColoredFinHypergraph cs.toColoredSig where
  V := G.numV
  vColor v := ⟨G.vColor[v.val]'(hG.vColor_len.symm ▸ v.isLt), hG.vColor_lt _ (List.getElem_mem _)⟩
  E := G.edges.length
  lbl e :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let dom := toFinList (cs.gens.get ⟨fe.label, he.label_lt⟩).1 (edge_dom_colors_lt hG he)
    let cod := toFinList (cs.gens.get ⟨fe.label, he.label_lt⟩).2 (edge_cod_colors_lt hG he)
    ⟨dom, cod, ⟨⟨fe.label, he.label_lt⟩, (toFinList_map_val _ _).symm,
      (toFinList_map_val _ _).symm⟩⟩
  src e i :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let hi : i.val < fe.src.length := by
      have h0 : i.val < (cs.gens.get ⟨fe.label, he.label_lt⟩).1.length := by
        simpa [toFinList_length] using i.isLt
      exact he.src_len.symm ▸ h0
    ⟨fe.src[i.val]'hi, he.src_lt _ (List.getElem_mem _)⟩
  src_color e i := by
    apply Fin.ext
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    have hi0 : i.val < (cs.gens.get ⟨fe.label, he.label_lt⟩).1.length := by
      simpa [toFinList_length] using i.isLt
    have hi : i.val < fe.src.length := he.src_len.symm ▸ hi0
    have hvlt : fe.src[i.val]'hi < G.vColor.length :=
      hG.vColor_len.symm ▸ he.src_lt _ (List.getElem_mem _)
    have hget : G.vColor[fe.src[i.val]'hi]'hvlt = (cs.gens.get ⟨fe.label, he.label_lt⟩).1[i.val] :=
      by
        have h := congrArg (fun l : List ℕ => l.getD i.val 0) he.src_colors
        rw [DPOFlat.getD_eq_getElem _ i.val 0 (by simpa [List.length_map] using hi),
          List.getElem_map, DPOFlat.getD_eq_getElem G.vColor _ 0 hvlt,
          DPOFlat.getD_eq_getElem _ i.val 0 hi0] at h
        exact h
    change G.vColor[fe.src[i.val]'hi]'hvlt =
      ((toFinList (cs.gens.get ⟨fe.label, he.label_lt⟩).1 (edge_dom_colors_lt hG he))[i.val]'
        (by simpa [toFinList_length] using hi0)).val
    rw [toFinList_getElem_val]
    exact hget
  tgt e j :=
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    let hj : j.val < fe.tgt.length := by
      have h0 : j.val < (cs.gens.get ⟨fe.label, he.label_lt⟩).2.length := by
        simpa [toFinList_length] using j.isLt
      exact he.tgt_len.symm ▸ h0
    ⟨fe.tgt[j.val]'hj, he.tgt_lt _ (List.getElem_mem _)⟩
  tgt_color e j := by
    apply Fin.ext
    let fe := G.edges[e.val]
    let he := hG.edges_valid fe (List.getElem_mem _)
    have hj0 : j.val < (cs.gens.get ⟨fe.label, he.label_lt⟩).2.length := by
      simpa [toFinList_length] using j.isLt
    have hj : j.val < fe.tgt.length := he.tgt_len.symm ▸ hj0
    have hvlt : fe.tgt[j.val]'hj < G.vColor.length :=
      hG.vColor_len.symm ▸ he.tgt_lt _ (List.getElem_mem _)
    have hget : G.vColor[fe.tgt[j.val]'hj]'hvlt = (cs.gens.get ⟨fe.label, he.label_lt⟩).2[j.val] :=
      by
        have h := congrArg (fun l : List ℕ => l.getD j.val 0) he.tgt_colors
        rw [DPOFlat.getD_eq_getElem _ j.val 0 (by simpa [List.length_map] using hj),
          List.getElem_map, DPOFlat.getD_eq_getElem G.vColor _ 0 hvlt,
          DPOFlat.getD_eq_getElem _ j.val 0 hj0] at h
        exact h
    change G.vColor[fe.tgt[j.val]'hj]'hvlt =
      ((toFinList (cs.gens.get ⟨fe.label, he.label_lt⟩).2 (edge_cod_colors_lt hG he))[j.val]'
        (by simpa [toFinList_length] using hj0)).val
    rw [toFinList_getElem_val]
    exact hget

/-- Convert a valid `FlatColoredHyp` to a `ColoredRawOpenHypergraph` at explicit boundary color
lists `(dom, cod)`. -/
def toRawAt {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)} (G : FlatColoredHyp)
    (hdom : G.inColorsNat = dom.map Fin.val) (hcod : G.outColorsNat = cod.map Fin.val)
    (hG : G.Valid cs) : ColoredRawOpenHypergraph cs.toColoredSig dom cod where
  G := G.toFinHypergraph hG
  left i :=
    ⟨G.inL[i.val]'(by
      have hl := congrArg List.length hdom
      simp only [inColorsNat, List.length_map] at hl
      omega),
      hG.inL_lt _ (List.getElem_mem _)⟩
  left_color i := by
    apply Fin.ext
    have hl := congrArg List.length hdom
    simp only [inColorsNat, List.length_map] at hl
    have hi : i.val < G.inL.length := by omega
    have hvlt : G.inL[i.val]'hi < G.vColor.length :=
      hG.vColor_len.symm ▸ hG.inL_lt _ (List.getElem_mem _)
    have h := congrArg (fun l : List ℕ => l.getD i.val 0) hdom
    rw [DPOFlat.getD_eq_getElem _ i.val 0 (by simpa [inColorsNat, List.length_map] using hi),
      DPOFlat.getD_eq_getElem _ i.val 0 (by simp [i.isLt])] at h
    simp only [inColorsNat, List.getElem_map] at h
    rw [DPOFlat.getD_eq_getElem G.vColor _ 0 hvlt] at h
    exact h
  right j :=
    ⟨G.outL[j.val]'(by
      have hl := congrArg List.length hcod
      simp only [outColorsNat, List.length_map] at hl
      omega),
      hG.outL_lt _ (List.getElem_mem _)⟩
  right_color j := by
    apply Fin.ext
    have hl := congrArg List.length hcod
    simp only [outColorsNat, List.length_map] at hl
    have hj : j.val < G.outL.length := by omega
    have hvlt : G.outL[j.val]'hj < G.vColor.length :=
      hG.vColor_len.symm ▸ hG.outL_lt _ (List.getElem_mem _)
    have h := congrArg (fun l : List ℕ => l.getD j.val 0) hcod
    rw [DPOFlat.getD_eq_getElem _ j.val 0 (by simpa [outColorsNat, List.length_map] using hj),
      DPOFlat.getD_eq_getElem _ j.val 0 (by simp [j.isLt])] at h
    simp only [outColorsNat, List.getElem_map] at h
    rw [DPOFlat.getD_eq_getElem G.vColor _ 0 hvlt] at h
    exact h

/-- Convert a valid `FlatColoredHyp` to a `ColoredRawOpenHypergraph` at its own boundary colors. -/
def toRawValid {cs : ColoredFlatSig} (G : FlatColoredHyp) (hG : G.Valid cs) :
    ColoredRawOpenHypergraph cs.toColoredSig (G.inColors cs hG) (G.outColors cs hG) :=
  G.toRawAt (toFinList_map_val G.inColorsNat (inColorsNat_lt hG)).symm
    (toFinList_map_val G.outColorsNat (outColorsNat_lt hG)).symm hG

/-- Convert a `wf`-verified `FlatColoredHyp` to a `ColoredRawOpenHypergraph`. -/
def toRaw (cs : ColoredFlatSig) (G : FlatColoredHyp) (hwf : G.wf cs = true) :
    ColoredRawOpenHypergraph cs.toColoredSig
      (G.inColors cs (valid_of_wf hwf)) (G.outColors cs (valid_of_wf hwf)) :=
  G.toRawValid (valid_of_wf hwf)

theorem evalColored_toRawAt_eq {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} (G : FlatColoredHyp)
    (hdom : G.inColorsNat = dom.map Fin.val) (hcod : G.outColorsNat = cod.map Fin.val)
    (hG : G.Valid cs) :
    evalColored F W interp (G.toRawAt hdom hcod hG) =
      homCast
        (congrArg (sumWidths W) (toFinList_eq_of_map_val (inColorsNat_lt hG) hdom))
        (congrArg (sumWidths W) (toFinList_eq_of_map_val (outColorsNat_lt hG) hcod))
        (evalColored F W interp (G.toRawValid hG)) := by
  have hd : G.inColors cs hG = dom := toFinList_eq_of_map_val (inColorsNat_lt hG) hdom
  have hc : G.outColors cs hG = cod := toFinList_eq_of_map_val (outColorsNat_lt hG) hcod
  revert hdom hcod
  subst hd; subst hc
  intro _ _
  rfl

/-! ### Computable Colored PROP Operations on `FlatColoredHyp` -/

/-- Single thick-wire identity colored open hypergraph on color `c`. -/
def idHyp (c : ℕ) : FlatColoredHyp where
  numV := 1
  vColor := [c]
  edges := []
  inL := [0]
  outL := [0]

/-- Identity colored open hypergraph on a list of wire colors `cols`. -/
def idListHyp (cols : List ℕ) : FlatColoredHyp where
  numV := cols.length
  vColor := cols
  edges := []
  inL := List.range cols.length
  outL := List.range cols.length

/-- Single-wire colored braiding `[c₁, c₂] ⟶ [c₂, c₁]`. -/
def braidHyp (c₁ c₂ : ℕ) : FlatColoredHyp where
  numV := 2
  vColor := [c₁, c₂]
  edges := []
  inL := [0, 1]
  outL := [1, 0]

/-- General colored braiding `cols₁ ++ cols₂ ⟶ cols₂ ++ cols₁`. -/
def braidListHyp (cols₁ cols₂ : List ℕ) : FlatColoredHyp :=
  let m := cols₁.length
  let n := cols₂.length
  { numV := m + n
    vColor := cols₁ ++ cols₂
    edges := []
    inL := List.range (m + n)
    outL := (List.range n).map (· + m) ++ List.range m }

/-- Single-vertex thick-wire spider of color `c` with `m` inputs and `n` outputs. -/
def thickSpiderHyp (c m n : ℕ) : FlatColoredHyp where
  numV := 1
  vColor := [c]
  edges := []
  inL := List.replicate m 0
  outL := List.replicate n 0

/-- Thick-wire multiplication `[c, c] ⟶ [c]`. -/
def thickMulHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 2 1

/-- Thick-wire unit `[] ⟶ [c]`. -/
def thickUnitHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 0 1

/-- Thick-wire comultiplication `[c] ⟶ [c, c]`. -/
def thickComulHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 1 2

/-- Thick-wire counit `[c] ⟶ []`. -/
def thickCounitHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 1 0

/-- Thick-wire cup `[] ⟶ [c, c]`. -/
def cupHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 0 2

/-- Thick-wire cap `[c, c] ⟶ []`. -/
def capHyp (c : ℕ) : FlatColoredHyp := thickSpiderHyp c 2 0

/-- Single-hyperedge colored open hypergraph for generator `idx` in `cs`. -/
def genHyp (cs : ColoredFlatSig) (idx : ℕ) : FlatColoredHyp :=
  let ar := cs.gens.getD idx ([], [])
  let m := ar.1.length
  let n := ar.2.length
  { numV := m + n
    vColor := ar.1 ++ ar.2
    edges := [{ label := idx, src := List.range m, tgt := (List.range n).map (· + m) }]
    inL := List.range m
    outL := (List.range n).map (· + m) }

/-- Shift all vertex indices of a `FlatColoredEdge` by `off`. -/
def shiftEdge (off : ℕ) (e : FlatColoredEdge) : FlatColoredEdge :=
  { label := e.label, src := e.src.map (· + off), tgt := e.tgt.map (· + off) }

/-- Remap all vertex indices of a `FlatColoredEdge` through a flat table `q`. -/
def mapEdgeVerts (q : List ℕ) (e : FlatColoredEdge) : FlatColoredEdge :=
  { label := e.label
    src := e.src.map (fun v => q.getD v 0)
    tgt := e.tgt.map (fun v => q.getD v 0) }

/-- Parallel tensor product `G₁ ⊗ G₂` by disjoint union and vertex-color concatenation. -/
def tensorHyp (G₁ G₂ : FlatColoredHyp) : FlatColoredHyp where
  numV := G₁.numV + G₂.numV
  vColor := G₁.vColor ++ G₂.vColor
  edges := G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)
  inL := G₁.inL ++ G₂.inL.map (· + G₁.numV)
  outL := G₁.outL ++ G₂.outL.map (· + G₁.numV)

/-- Sequential composition `G₁ ≫ G₂` by vertex pushout (`DPOFlat.coeqVerts`) and color lookup
on each monochromatic equivalence class. -/
def compHyp (G₁ G₂ : FlatColoredHyp) : FlatColoredHyp :=
  let pairs := G₁.outL.zip (G₂.inL.map (· + G₁.numV))
  let res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  let W := res.1
  let q := res.2
  let allColors := G₁.vColor ++ G₂.vColor
  let newColors := (List.range W).map (fun w => DPOFlat.lookupParallel q allColors w 0)
  let allEdges := G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)
  { numV := W
    vColor := newColors
    edges := allEdges.map (mapEdgeVerts q)
    inL := G₁.inL.map (fun v => q.getD v 0)
    outL := G₂.outL.map (fun v => q.getD (v + G₁.numV) 0) }

/-! ### Validity & Semantic Soundness of Computable Colored Operations -/

theorem valid_idListHyp (cs : ColoredFlatSig) (cols : List (Fin cs.numColors)) :
    (idListHyp (cols.map Fin.val)).Valid cs where
  vColor_len := by simp [idListHyp]
  vColor_lt c hc := by
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact x.isLt
  inL_lt _ hx := by simpa [idListHyp] using List.mem_range.mp hx
  outL_lt _ hx := by simpa [idListHyp] using List.mem_range.mp hx
  edges_valid _ hx := nomatch hx

theorem inColorsNat_idListHyp {C : ℕ} (cols : List (Fin C)) :
    (idListHyp (cols.map Fin.val)).inColorsNat = cols.map Fin.val := by
  apply List.ext_getElem
  · simp [idListHyp, inColorsNat]
  · intro i h1 h2
    simp only [idListHyp, inColorsNat, List.getElem_map, List.getElem_range]
    rw [DPOFlat.getD_eq_getElem (cols.map Fin.val) i 0 (by simpa [idListHyp, inColorsNat] using h1)]
    simp

theorem outColorsNat_idListHyp {C : ℕ} (cols : List (Fin C)) :
    (idListHyp (cols.map Fin.val)).outColorsNat = cols.map Fin.val :=
  inColorsNat_idListHyp cols

theorem evalColored_idListHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (cols : List (Fin cs.numColors)) :
    evalColored F W interp
      ((idListHyp (cols.map Fin.val)).toRawAt (inColorsNat_idListHyp cols)
        (outColorsNat_idListHyp cols) (valid_idListHyp cs cols)) = P.id (sumWidths W cols) := by
  refine (evalColored_respects_iso F W interp (B := ColoredRawOpenHypergraph.id cols) ?_).trans
    (evalColored_id_list F W interp cols)
  let vE : Fin (cols.map Fin.val).length ≃ Fin cols.length := finCongr (List.length_map Fin.val)
  refine ⟨{
    vEquiv := vE
    vColor_eq := fun v => by
      apply Fin.ext
      have hv : v.val < cols.length := by
        have := v.isLt; simp only [toRawAt, toFinHypergraph, idListHyp, List.length_map] at this
        exact this
      have hv' : v.val < (cols.map Fin.val).length := by simpa [List.length_map] using hv
      change (cols[v.val]'hv).val = ((cols.map Fin.val)[v.val]'hv')
      simp
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 },
    fun i => by apply Fin.ext; simp [toRawAt, idListHyp]; rfl,
    fun j => by apply Fin.ext; simp [toRawAt, idListHyp]; rfl⟩

theorem valid_idHyp (cs : ColoredFlatSig) (c : Fin cs.numColors) :
    (idHyp c.val).Valid cs where
  vColor_len := rfl
  vColor_lt x hx := by
    simp only [idHyp, List.mem_singleton] at hx
    subst hx; exact c.isLt
  inL_lt x hx := by simp only [idHyp, List.mem_singleton] at hx; subst hx; exact Nat.zero_lt_one
  outL_lt x hx := by simp only [idHyp, List.mem_singleton] at hx; subst hx; exact Nat.zero_lt_one
  edges_valid _ hx := nomatch hx

theorem evalColored_idHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((idHyp c.val).toRawAt (dom := [c]) (cod := [c]) rfl rfl (valid_idHyp cs c)) =
      P.id (W c) := by
  refine (evalColored_respects_iso F W interp (B := ColoredRawOpenHypergraph.id [c]) ?_).trans
    (evalColored_id F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _
    vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i; rfl,
    fun j => by fin_cases j; rfl⟩

theorem valid_braidListHyp (cs : ColoredFlatSig) (cols₁ cols₂ : List (Fin cs.numColors)) :
    (braidListHyp (cols₁.map Fin.val) (cols₂.map Fin.val)).Valid cs where
  vColor_len := by simp [braidListHyp]
  vColor_lt c hc := by
    simp only [braidListHyp, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> exact x.isLt
  inL_lt _ hx := List.mem_range.mp hx
  outL_lt x hx := by
    simp only [braidListHyp, List.mem_append, List.mem_map, List.mem_range] at hx
    dsimp only [braidListHyp]
    rcases hx with ⟨y, hy, rfl⟩ | hx <;> omega
  edges_valid _ hx := nomatch hx

theorem inColorsNat_braidListHyp {C : ℕ} (cols₁ cols₂ : List (Fin C)) :
    (braidListHyp (cols₁.map Fin.val) (cols₂.map Fin.val)).inColorsNat =
      (cols₁ ++ cols₂).map Fin.val := by
  apply List.ext_getElem
  · simp [braidListHyp, inColorsNat]
  · intro i h1 h2
    simp only [braidListHyp, inColorsNat, List.getElem_map, List.getElem_range]
    rw [DPOFlat.getD_eq_getElem _ i 0 (by simpa [braidListHyp, inColorsNat] using h1)]
    simp only [← List.map_append, List.getElem_map]

theorem outColorsNat_braidListHyp {C : ℕ} (cols₁ cols₂ : List (Fin C)) :
    (braidListHyp (cols₁.map Fin.val) (cols₂.map Fin.val)).outColorsNat =
      (cols₂ ++ cols₁).map Fin.val := by
  apply List.ext_getElem
  · simp [braidListHyp, outColorsNat]
  · intro i h1 h2
    simp only [braidListHyp, outColorsNat, List.getElem_map] at h1 ⊢
    rw [List.getElem_append]
    simp only [List.length_map, List.length_range]
    by_cases hi : i < cols₂.length
    · simp only [hi, ↓reduceDIte, List.getElem_map, List.getElem_range]
      rw [DPOFlat.getD_eq_getElem _ _ 0 (by simp; omega),
        List.getElem_append_right (by simp), List.getElem_map]
      simp only [List.length_map, Nat.add_sub_cancel, List.getElem_append_left hi]
    · simp only [hi, ↓reduceDIte, List.getElem_range]
      have hi' : i - cols₂.length < cols₁.length := by simp at h2; omega
      rw [DPOFlat.getD_eq_getElem _ _ 0 (by simp; omega),
        List.getElem_append_left (by simp; omega), List.getElem_map,
        List.getElem_append_right (by omega)]

theorem evalColored_braidListHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (cols₁ cols₂ : List (Fin cs.numColors)) :
    evalColored F W interp
      ((braidListHyp (cols₁.map Fin.val) (cols₂.map Fin.val)).toRawAt
        (inColorsNat_braidListHyp cols₁ cols₂)
        (outColorsNat_braidListHyp cols₁ cols₂)
        (valid_braidListHyp cs cols₁ cols₂)) =
      homCast (sumWidths_append W cols₁ cols₂).symm (sumWidths_append W cols₂ cols₁).symm
        (P.braid (sumWidths W cols₁) (sumWidths W cols₂)) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.braid cols₁ cols₂) ?_).trans
    (evalColored_braid_list F W interp cols₁ cols₂)
  have hlen : (cols₁.map Fin.val).length + (cols₂.map Fin.val).length = (cols₁ ++ cols₂).length :=
    by simp
  let vE : Fin ((cols₁.map Fin.val).length + (cols₂.map Fin.val).length) ≃
      Fin (cols₁ ++ cols₂).length := finCongr hlen
  refine ⟨{
    vEquiv := vE
    vColor_eq := fun v => by
      apply Fin.ext
      have hv : v.val < (cols₁ ++ cols₂).length := by
        have := v.isLt
        simp only [toRawAt, toFinHypergraph, braidListHyp, List.length_map, List.length_append]
          at this ⊢
        exact this
      have hv' : v.val < (cols₁.map Fin.val ++ cols₂.map Fin.val).length := by
        simpa [List.length_append, List.length_map] using hv
      change ((cols₁ ++ cols₂)[v.val]'hv).val =
        ((cols₁.map Fin.val ++ cols₂.map Fin.val)[v.val]'hv')
      simp only [← List.map_append, List.getElem_map]
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 },
    fun i => by apply Fin.ext; simp [toRawAt, braidListHyp]; rfl,
    fun j => by
      apply Fin.ext
      have hj' : j.val < ((List.range (cols₂.map Fin.val).length).map
          (· + (cols₁.map Fin.val).length) ++ List.range (cols₁.map Fin.val).length).length := by
        have := j.isLt; simp only [List.length_append, List.length_map, List.length_range] at this ⊢
        exact this
      change ((List.range (cols₂.map Fin.val).length).map (· + (cols₁.map Fin.val).length) ++
          List.range (cols₁.map Fin.val).length)[j.val]'hj' =
        (finEquivBraid cols₂.length cols₁.length (Fin.cast List.length_append j)).val
      rw [finEquivBraid_apply_val, List.getElem_append]
      simp only [List.length_map, List.length_range, Fin.val_cast]
      split_ifs with hlt
      · simp only [List.getElem_map, List.getElem_range]; omega
      · simp only [List.getElem_range]⟩

theorem valid_braidHyp (cs : ColoredFlatSig) (c₁ c₂ : Fin cs.numColors) :
    (braidHyp c₁.val c₂.val).Valid cs where
  vColor_len := rfl
  vColor_lt x hx := by
    simp only [braidHyp, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact c₁.isLt
    · exact c₂.isLt
  inL_lt x hx := by
    simp only [braidHyp, List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [braidHyp]
    rcases hx with rfl | rfl <;> omega
  outL_lt x hx := by
    simp only [braidHyp, List.mem_cons, List.not_mem_nil, or_false] at hx
    dsimp only [braidHyp]
    rcases hx with rfl | rfl <;> omega
  edges_valid _ hx := nomatch hx

theorem evalColored_braidHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c₁ c₂ : Fin cs.numColors) :
    evalColored F W interp
      ((braidHyp c₁.val c₂.val).toRawAt (dom := [c₁, c₂]) (cod := [c₂, c₁])
        rfl rfl (valid_braidHyp cs c₁ c₂)) =
      P.braid (W c₁) (W c₂) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.braid [c₁] [c₂]) ?_).trans
    (evalColored_braid F W interp c₁ c₂)
  refine ⟨{
    vEquiv := Equiv.refl _
    vColor_eq := fun v => by fin_cases v <;> rfl
    eEquiv := Equiv.refl _
    lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0
    tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i <;> rfl,
    fun j => by fin_cases j <;> rfl⟩

theorem valid_thickSpiderHyp (cs : ColoredFlatSig) (c : Fin cs.numColors) (m n : ℕ) :
    (thickSpiderHyp c.val m n).Valid cs where
  vColor_len := rfl
  vColor_lt x hx := by
    simp only [thickSpiderHyp, List.mem_singleton] at hx
    subst hx; exact c.isLt
  inL_lt x hx := by
    simp only [thickSpiderHyp, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.zero_lt_one
  outL_lt x hx := by
    simp only [thickSpiderHyp, List.mem_replicate] at hx
    rw [hx.2]; exact Nat.zero_lt_one
  edges_valid _ hx := nomatch hx

theorem evalColored_thickMulHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((thickMulHyp c.val).toRawAt (dom := [c, c]) (cod := [c])
        rfl rfl (valid_thickSpiderHyp cs c 2 1)) = F.thickMul (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.thickMul c) ?_).trans
    (evalColored_thickMul F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i <;> rfl, fun j => by fin_cases j; rfl⟩

theorem evalColored_thickUnitHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((thickUnitHyp c.val).toRawAt (dom := []) (cod := [c])
        rfl rfl (valid_thickSpiderHyp cs c 0 1)) = F.thickUnit (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.thickUnit c) ?_).trans
    (evalColored_thickUnit F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => i.elim0, fun j => by fin_cases j; rfl⟩

theorem evalColored_thickComulHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((thickComulHyp c.val).toRawAt (dom := [c]) (cod := [c, c])
        rfl rfl (valid_thickSpiderHyp cs c 1 2)) =
      F.thickComul (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.thickComul c) ?_).trans
    (evalColored_thickComul F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i; rfl, fun j => by fin_cases j <;> rfl⟩

theorem evalColored_thickCounitHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((thickCounitHyp c.val).toRawAt (dom := [c]) (cod := [])
        rfl rfl (valid_thickSpiderHyp cs c 1 0)) =
      F.thickCounit (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.thickCounit c) ?_).trans
    (evalColored_thickCounit F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i; rfl, fun j => j.elim0⟩

theorem evalColored_cupHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((cupHyp c.val).toRawAt (dom := []) (cod := [c, c])
        rfl rfl (valid_thickSpiderHyp cs c 0 2)) =
      @SelfDualPROP.cupN P F.toSelfDualPROP (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.cup c) ?_).trans
    (evalColored_cupN F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => i.elim0, fun j => by fin_cases j <;> rfl⟩

theorem evalColored_capHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (c : Fin cs.numColors) :
    evalColored F W interp
      ((capHyp c.val).toRawAt (dom := [c, c]) (cod := [])
        rfl rfl (valid_thickSpiderHyp cs c 2 0)) =
      @SelfDualPROP.capN P F.toSelfDualPROP (W c) := by
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.cap c) ?_).trans
    (evalColored_capN F W interp c)
  refine ⟨{
    vEquiv := Equiv.refl _, vColor_eq := fun v => by fin_cases v; rfl
    eEquiv := Equiv.refl _, lbl_eq := fun e => e.elim0
    src_eq := fun e => e.elim0, tgt_eq := fun e => e.elim0 },
    fun i => by fin_cases i <;> rfl, fun j => j.elim0⟩

theorem valid_genHyp {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    (g : cs.toColoredSig.Gen dom cod) : (genHyp cs g.1.val).Valid cs := by
  have har : cs.gens.getD g.1.val ([], []) = cs.gens[g.1.val]'(g.1.isLt) :=
    DPOFlat.getD_eq_getElem cs.gens g.1.val ([], []) g.1.isLt
  have h1 : (cs.gens[g.1.val]'(g.1.isLt)).1 = dom.map Fin.val := g.2.1
  have h2 : (cs.gens[g.1.val]'(g.1.isLt)).2 = cod.map Fin.val := g.2.2
  refine ⟨by simp [genHyp], ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [genHyp, har, h1, h2, List.mem_append, List.mem_map] at hc
    rcases hc with ⟨x, _, rfl⟩ | ⟨x, _, rfl⟩ <;> exact x.isLt
  · intro v hv
    simp only [genHyp, List.mem_range] at hv
    dsimp only [genHyp]; omega
  · intro v hv
    simp only [genHyp, List.mem_map, List.mem_range] at hv
    obtain ⟨y, hy, rfl⟩ := hv
    dsimp only [genHyp]; omega
  · intro e he
    simp only [genHyp, List.mem_singleton] at he
    subst he
    refine ⟨g.1.isLt, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · intro v hv; simp only [List.mem_range] at hv; dsimp only [genHyp]; omega
    · intro v hv
      simp only [List.mem_map, List.mem_range] at hv
      obtain ⟨y, hy, rfl⟩ := hv; dsimp only [genHyp]; omega
    · apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [genHyp, har, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range] at hi1 ⊢
        rw [DPOFlat.getD_eq_getElem _ i 0 (by simp only [List.length_append]; omega),
          List.getElem_append_left (by omega)]
        rfl
    · apply List.ext_getElem
      · simp
      · intro j hj1 hj2
        simp only [genHyp, har, List.length_map, List.length_range,
          List.getElem_map, List.getElem_range] at hj1 ⊢
        rw [DPOFlat.getD_eq_getElem _ _ 0 (by simp only [List.length_append]; omega),
          List.getElem_append_right (by omega)]
        simp only [Nat.add_sub_cancel_right]; rfl

theorem inColorsNat_genHyp {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    (g : cs.toColoredSig.Gen dom cod) :
    (genHyp cs g.1.val).inColorsNat = dom.map Fin.val := by
  have har : cs.gens.getD g.1.val ([], []) = cs.gens[g.1.val]'(g.1.isLt) :=
    DPOFlat.getD_eq_getElem cs.gens g.1.val ([], []) g.1.isLt
  have h1 : (cs.gens[g.1.val]'(g.1.isLt)).1 = dom.map Fin.val := g.2.1
  apply List.ext_getElem
  · simp [genHyp, inColorsNat, h1]
  · intro i hi1 hi2
    simp only [genHyp, inColorsNat, har, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range] at hi1 ⊢
    rw [DPOFlat.getD_eq_getElem _ i 0 (by simp only [List.length_append]; omega),
      List.getElem_append_left (by omega)]
    have h := congrArg (fun l : List ℕ => l.getD i 0) h1
    rw [DPOFlat.getD_eq_getElem _ i 0 (by omega),
      DPOFlat.getD_eq_getElem _ i 0 (by simpa using hi2)] at h
    simpa [List.getElem_map] using h

theorem outColorsNat_genHyp {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    (g : cs.toColoredSig.Gen dom cod) :
    (genHyp cs g.1.val).outColorsNat = cod.map Fin.val := by
  have har : cs.gens.getD g.1.val ([], []) = cs.gens[g.1.val]'(g.1.isLt) :=
    DPOFlat.getD_eq_getElem cs.gens g.1.val ([], []) g.1.isLt
  have h2 : (cs.gens[g.1.val]'(g.1.isLt)).2 = cod.map Fin.val := g.2.2
  apply List.ext_getElem
  · simp [genHyp, outColorsNat, h2]
  · intro j hj1 hj2
    simp only [genHyp, outColorsNat, har, List.length_map, List.length_range,
      List.getElem_map, List.getElem_range] at hj1 ⊢
    rw [DPOFlat.getD_eq_getElem _ _ 0 (by simp only [List.length_append]; omega),
      List.getElem_append_right (by omega)]
    simp only [Nat.add_sub_cancel_right]
    have h := congrArg (fun l : List ℕ => l.getD j 0) h2
    rw [DPOFlat.getD_eq_getElem _ j 0 (by omega),
      DPOFlat.getD_eq_getElem _ j 0 (by simpa using hj2)] at h
    simpa [List.getElem_map] using h

private theorem coloredSigLabel_mk_eq {cs : ColoredFlatSig}
    {d₁ c₁ d₂ c₂ : List (Fin cs.numColors)}
    {g₁ : cs.toColoredSig.Gen d₁ c₁} {g₂ : cs.toColoredSig.Gen d₂ c₂}
    (hd : d₁ = d₂) (hc : c₁ = c₂) (hg : g₁.1 = g₂.1) :
    (⟨d₁, c₁, g₁⟩ : ColoredSigLabel cs.toColoredSig) = ⟨d₂, c₂, g₂⟩ := by
  subst hd; subst hc
  congr 1; exact Subtype.ext hg

theorem evalColored_genHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} (g : cs.toColoredSig.Gen dom cod) :
    evalColored F W interp
      ((genHyp cs g.1.val).toRawAt (inColorsNat_genHyp g) (outColorsNat_genHyp g)
        (valid_genHyp g)) = interp g := by
  have har : cs.gens.getD g.1.val ([], []) = cs.gens[g.1.val]'(g.1.isLt) :=
    DPOFlat.getD_eq_getElem cs.gens g.1.val ([], []) g.1.isLt
  have h1 : (cs.gens[g.1.val]'(g.1.isLt)).1 = dom.map Fin.val := g.2.1
  have h2 : (cs.gens[g.1.val]'(g.1.isLt)).2 = cod.map Fin.val := g.2.2
  have hlenV : (genHyp cs g.1.val).numV = dom.length + cod.length := by
    simp [genHyp, h1, h2]
  refine (evalColored_respects_iso F W interp
    (B := ColoredRawOpenHypergraph.ofGen g) ?_).trans
    (evalColored_gen F W interp g)
  let vE : Fin (genHyp cs g.1.val).numV ≃ Fin (dom.length + cod.length) := finCongr hlenV
  have hdomLt : ∀ c ∈ (cs.gens.get g.1).1, c < cs.numColors := by
    intro c hc
    have h1' : (cs.gens.get g.1).1 = dom.map Fin.val := g.2.1
    rw [h1'] at hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact x.isLt
  have hcodLt : ∀ c ∈ (cs.gens.get g.1).2, c < cs.numColors := by
    intro c hc
    have h2' : (cs.gens.get g.1).2 = cod.map Fin.val := g.2.2
    rw [h2'] at hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    exact x.isLt
  have hdomEq : toFinList (cs.gens.get g.1).1 hdomLt = dom := toFinList_eq_of_map_val _ g.2.1
  have hcodEq : toFinList (cs.gens.get g.1).2 hcodLt = cod := toFinList_eq_of_map_val _ g.2.2
  refine ⟨{
    vEquiv := vE
    vColor_eq := fun v => by
      apply Fin.ext
      dsimp only [ColoredRawOpenHypergraph.ofGen, toRawAt, toFinHypergraph]
      have hv : v.val < dom.length + cod.length := by rw [← hlenV]; exact v.isLt
      have hv' : v.val < ((cs.gens.getD g.1.val ([], [])).1 ++
          (cs.gens.getD g.1.val ([], [])).2).length := by
        simp only [har, h1, h2, List.length_append, List.length_map]; exact hv
      change (Fin.addCases (motive := fun _ => Fin cs.numColors)
          (fun i => dom[i]) (fun j => cod[j]) ⟨v.val, hv⟩).val =
        ((cs.gens.getD g.1.val ([], [])).1 ++ (cs.gens.getD g.1.val ([], [])).2)[v.val]'hv'
      simp only [har, h1, h2]
      by_cases hlt : v.val < dom.length
      · have hcast : (⟨v.val, hv⟩ : Fin (dom.length + cod.length)) =
            Fin.castAdd cod.length ⟨v.val, hlt⟩ := rfl
        rw [hcast, Fin.addCases_left, List.getElem_append_left (by simp [hlt]), List.getElem_map]
        rfl
      · have hge : dom.length ≤ v.val := by omega
        have hcast : (⟨v.val, hv⟩ : Fin (dom.length + cod.length)) =
            Fin.natAdd dom.length ⟨v.val - dom.length, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [hcast, Fin.addCases_right, List.getElem_append_right (by simp [hge]), List.getElem_map]
        simp
    eEquiv := Equiv.refl _
    lbl_eq := fun e => by
      fin_cases e
      change (⟨dom, cod, g⟩ : ColoredSigLabel cs.toColoredSig) = _
      exact coloredSigLabel_mk_eq hdomEq.symm hcodEq.symm rfl
    src_eq := fun e i => by
      fin_cases e
      apply Fin.ext
      change i.val = (List.range (cs.gens.getD g.1.val ([], [])).1.length)[i.val]'_
      simp
    tgt_eq := fun e j => by
      fin_cases e
      apply Fin.ext
      change dom.length + j.val =
        ((List.range (cs.gens.getD g.1.val ([], [])).2.length).map
          (· + (cs.gens.getD g.1.val ([], [])).1.length))[j.val]'_
      simp [h1]; omega },
    fun i => by apply Fin.ext; simp [toRawAt, genHyp]; rfl,
    fun j => by
      apply Fin.ext
      simp only [toRawAt, genHyp, har, h1, ColoredRawOpenHypergraph.ofGen, List.getElem_map,
        List.getElem_range, List.length_map, Fin.val_natAdd]
      exact Nat.add_comm j.val dom.length⟩

theorem valid_tensorHyp {cs : ColoredFlatSig} {G₁ G₂ : FlatColoredHyp}
    (h₁ : G₁.Valid cs) (h₂ : G₂.Valid cs) : (tensorHyp G₁ G₂).Valid cs where
  vColor_len := by simp [tensorHyp, h₁.vColor_len, h₂.vColor_len]
  vColor_lt c hc := by
    simp only [tensorHyp, List.mem_append] at hc
    rcases hc with hc1 | hc2
    · exact h₁.vColor_lt c hc1
    · exact h₂.vColor_lt c hc2
  inL_lt v hv := by
    simp only [tensorHyp, List.mem_append, List.mem_map] at hv
    dsimp only [tensorHyp]
    rcases hv with hv1 | ⟨x, hx, rfl⟩
    · have := h₁.inL_lt v hv1; omega
    · have := h₂.inL_lt x hx; omega
  outL_lt v hv := by
    simp only [tensorHyp, List.mem_append, List.mem_map] at hv
    dsimp only [tensorHyp]
    rcases hv with hv1 | ⟨x, hx, rfl⟩
    · have := h₁.outL_lt v hv1; omega
    · have := h₂.outL_lt x hx; omega
  edges_valid e he := by
    simp only [tensorHyp, List.mem_append, List.mem_map] at he
    rcases he with he1 | ⟨e₂, he2, rfl⟩
    · have hv := h₁.edges_valid e he1
      refine ⟨hv.label_lt, hv.src_len, hv.tgt_len,
        fun v hvs => by have := hv.src_lt v hvs; dsimp only [tensorHyp]; omega,
        fun v hvt => by have := hv.tgt_lt v hvt; dsimp only [tensorHyp]; omega, ?_, ?_⟩
      · rw [← hv.src_colors]
        apply List.map_congr_left
        intro v hvs
        have hlt : v < G₁.vColor.length := h₁.vColor_len.symm ▸ hv.src_lt v hvs
        dsimp only [tensorHyp]
        rw [DPOFlat.getD_eq_getElem _ v 0 (by simp; omega), List.getElem_append_left hlt,
          DPOFlat.getD_eq_getElem _ v 0 hlt]
      · rw [← hv.tgt_colors]
        apply List.map_congr_left
        intro v hvt
        have hlt : v < G₁.vColor.length := h₁.vColor_len.symm ▸ hv.tgt_lt v hvt
        dsimp only [tensorHyp]
        rw [DPOFlat.getD_eq_getElem _ v 0 (by simp; omega), List.getElem_append_left hlt,
          DPOFlat.getD_eq_getElem _ v 0 hlt]
    · have hv := h₂.edges_valid e₂ he2
      refine ⟨hv.label_lt, by simp [shiftEdge, hv.src_len], by simp [shiftEdge, hv.tgt_len],
        fun v hvs => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvs
          have := hv.src_lt x hx; dsimp only [tensorHyp]; omega,
        fun v hvt => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvt
          have := hv.tgt_lt x hx; dsimp only [tensorHyp]; omega, ?_, ?_⟩
      · dsimp only [shiftEdge]
        rw [← hv.src_colors, List.map_map]
        apply List.map_congr_left
        intro x hxs
        have hlt : x < G₂.vColor.length := h₂.vColor_len.symm ▸ hv.src_lt x hxs
        dsimp only [tensorHyp, Function.comp_apply]
        rw [DPOFlat.getD_eq_getElem _ (x + G₁.numV) 0 (by simp [h₁.vColor_len]; omega),
          List.getElem_append_right (by have := h₁.vColor_len; omega),
          DPOFlat.getD_eq_getElem _ x 0 hlt]
        simp [h₁.vColor_len]
      · dsimp only [shiftEdge]
        rw [← hv.tgt_colors, List.map_map]
        apply List.map_congr_left
        intro x hxt
        have hlt : x < G₂.vColor.length := h₂.vColor_len.symm ▸ hv.tgt_lt x hxt
        dsimp only [tensorHyp, Function.comp_apply]
        rw [DPOFlat.getD_eq_getElem _ (x + G₁.numV) 0 (by simp [h₁.vColor_len]; omega),
          List.getElem_append_right (by have := h₁.vColor_len; omega),
          DPOFlat.getD_eq_getElem _ x 0 hlt]
        simp [h₁.vColor_len]

theorem inColorsNat_tensorHyp {cs : ColoredFlatSig} {G₁ G₂ : FlatColoredHyp}
    (h₁ : G₁.Valid cs) (h₂ : G₂.Valid cs) :
    (tensorHyp G₁ G₂).inColorsNat = G₁.inColorsNat ++ G₂.inColorsNat := by
  simp only [tensorHyp, inColorsNat, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro v hv
    have hlt : v < G₁.vColor.length := h₁.vColor_len.symm ▸ h₁.inL_lt v hv
    rw [DPOFlat.getD_eq_getElem _ v 0 (by simp; omega), List.getElem_append_left hlt,
      DPOFlat.getD_eq_getElem _ v 0 hlt]
  · apply List.map_congr_left
    intro v hv
    have hlt : v < G₂.vColor.length := h₂.vColor_len.symm ▸ h₂.inL_lt v hv
    dsimp only [Function.comp_apply]
    rw [DPOFlat.getD_eq_getElem _ (v + G₁.numV) 0 (by simp [h₁.vColor_len]; omega),
      List.getElem_append_right (by have := h₁.vColor_len; omega),
      DPOFlat.getD_eq_getElem _ v 0 hlt]
    simp [h₁.vColor_len]

theorem outColorsNat_tensorHyp {cs : ColoredFlatSig} {G₁ G₂ : FlatColoredHyp}
    (h₁ : G₁.Valid cs) (h₂ : G₂.Valid cs) :
    (tensorHyp G₁ G₂).outColorsNat = G₁.outColorsNat ++ G₂.outColorsNat := by
  simp only [tensorHyp, outColorsNat, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro v hv
    have hlt : v < G₁.vColor.length := h₁.vColor_len.symm ▸ h₁.outL_lt v hv
    rw [DPOFlat.getD_eq_getElem _ v 0 (by simp; omega), List.getElem_append_left hlt,
      DPOFlat.getD_eq_getElem _ v 0 hlt]
  · apply List.map_congr_left
    intro v hv
    have hlt : v < G₂.vColor.length := h₂.vColor_len.symm ▸ h₂.outL_lt v hv
    dsimp only [Function.comp_apply]
    rw [DPOFlat.getD_eq_getElem _ (v + G₁.numV) 0 (by simp [h₁.vColor_len]; omega),
      List.getElem_append_right (by have := h₁.vColor_len; omega),
      DPOFlat.getD_eq_getElem _ v 0 hlt]
    simp [h₁.vColor_len]

theorem evalColored_tensorHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)} {G₁ G₂ : FlatColoredHyp}
    (hdom₁ : G₁.inColorsNat = dom₁.map Fin.val) (hcod₁ : G₁.outColorsNat = cod₁.map Fin.val)
    (h₁ : G₁.Valid cs)
    (hdom₂ : G₂.inColorsNat = dom₂.map Fin.val) (hcod₂ : G₂.outColorsNat = cod₂.map Fin.val)
    (h₂ : G₂.Valid cs) :
    let hdomT : (tensorHyp G₁ G₂).inColorsNat = (dom₁ ++ dom₂).map Fin.val := by
      rw [inColorsNat_tensorHyp h₁ h₂, hdom₁, hdom₂, List.map_append]
    let hcodT : (tensorHyp G₁ G₂).outColorsNat = (cod₁ ++ cod₂).map Fin.val := by
      rw [outColorsNat_tensorHyp h₁ h₂, hcod₁, hcod₂, List.map_append]
    evalColored F W interp
      ((tensorHyp G₁ G₂).toRawAt hdomT hcodT (valid_tensorHyp h₁ h₂)) =
      homCast (sumWidths_append W dom₁ dom₂).symm (sumWidths_append W cod₁ cod₂).symm
        (P.tensor
          (evalColored F W interp (G₁.toRawAt hdom₁ hcod₁ h₁))
          (evalColored F W interp (G₂.toRawAt hdom₂ hcod₂ h₂))) := by
  intro hdomT hcodT
  let A := G₁.toRawAt hdom₁ hcod₁ h₁
  let B := G₂.toRawAt hdom₂ hcod₂ h₂
  refine (evalColored_respects_iso F W interp (B := A.tensor B) ?_).trans
    (evalColored_tensor F W interp A B)
  have ht := valid_tensorHyp h₁ h₂
  have heEq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length =
      G₁.edges.length + G₂.edges.length := by simp
  let eE : Fin ((tensorHyp G₁ G₂).toRawAt hdomT hcodT ht).G.E ≃ Fin (A.tensor B).G.E :=
    finCongr heEq
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  have h1inLen : G₁.inL.length = dom₁.length := by
    have := congrArg List.length hdom₁; simpa [inColorsNat] using this
  have h1outLen : G₁.outL.length = cod₁.length := by
    have := congrArg List.length hcod₁; simpa [outColorsNat] using this
  refine ⟨{
    vEquiv := Equiv.refl _
    vColor_eq := fun v => by
      apply Fin.ext
      refine Fin.addCases (m := A.G.V) (n := B.G.V) (fun a => ?_) (fun b => ?_) v
      · have ha : a.val < G₁.numV := a.isLt
        change (Fin.addCases (motive := fun _ => Fin cs.numColors)
            A.G.vColor B.G.vColor (Fin.castAdd B.G.V a)).val =
          (G₁.vColor ++ G₂.vColor)[a.val]'(by have := h₁.vColor_len; simp; omega)
        rw [fin_addCases_left_const, List.getElem_append_left (h₁.vColor_len.symm ▸ ha)]
        rfl
      · have hb : b.val < G₂.numV := b.isLt
        change (Fin.addCases (motive := fun _ => Fin cs.numColors)
            A.G.vColor B.G.vColor (Fin.natAdd A.G.V b)).val =
          (G₁.vColor ++ G₂.vColor)[G₁.numV + b.val]'(by
            have := h₁.vColor_len; have := h₂.vColor_len; simp; omega)
        rw [fin_addCases_right_const, List.getElem_append_right (by have := h₁.vColor_len; omega)]
        have : G₁.numV + b.val - G₁.vColor.length = b.val := by have := h₁.vColor_len; omega
        simp [B, toRawAt, toFinHypergraph, this]
    eEquiv := eE
    lbl_eq := fun e => by
      dsimp only [ColoredRawOpenHypergraph.tensor, ColoredFinHypergraph.disjUnion,
        ColoredFinHypergraph.disjUnionLbl]
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      split_ifs with hlt
      · apply coloredSigLabel_eq_of_eq
        have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        exact (congrArg FlatColoredEdge.label (List.getElem_append_left hlt')).symm
      · apply coloredSigLabel_eq_of_eq
        have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          simp only [List.length_append, List.length_map] at heLt; omega
        have hget : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
            shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e) := by
          rw [List.getElem_append_right hge, List.getElem_map]
        exact (congrArg FlatColoredEdge.label hget).symm
    src_eq := fun e i => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      dsimp only [ColoredRawOpenHypergraph.tensor, ColoredFinHypergraph.disjUnion,
        ColoredFinHypergraph.disjUnionSrc]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
            G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
        have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hi0 : i.val < (cs.gens.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).1.length := by
            simpa [toRawAt, toFinHypergraph, tensorHyp, toFinList_length] using i.isLt
          rw [hv.src_len]; simpa [heq] using hi0
        change (G₁.edges[e.val]'hlt').src[i.val]'hi =
          ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).src[i.val]'_
        simp only [heq]
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          simp only [List.length_append, List.length_map] at heLt; omega
        have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
            shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e) := by
          rw [List.getElem_append_right hge, List.getElem_map]
        have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2e).src.length := by
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hi0 : i.val < (cs.gens.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).1.length := by
            simpa [toRawAt, toFinHypergraph, tensorHyp, toFinList_length] using i.isLt
          rw [hv.src_len]; simpa [heq, shiftEdge] using hi0
        change G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi =
          ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).src[i.val]'_
        simp only [heq, shiftEdge, List.getElem_map]; omega
    tgt_eq := fun e j => by
      apply Fin.ext
      have heLt : e.val < (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).length := e.isLt
      dsimp only [ColoredRawOpenHypergraph.tensor, ColoredFinHypergraph.disjUnion,
        ColoredFinHypergraph.disjUnionTgt]
      split_ifs with hlt
      · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
        have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
            G₁.edges[e.val]'hlt' := List.getElem_append_left hlt'
        have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hj0 : j.val < (cs.gens.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).2.length := by
            simpa [toRawAt, toFinHypergraph, tensorHyp, toFinList_length] using j.isLt
          rw [hv.tgt_len]; simpa [heq] using hj0
        change (G₁.edges[e.val]'hlt').tgt[j.val]'hj =
          ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).tgt[j.val]'_
        simp only [heq]
      · have hge : G₁.edges.length ≤ e.val := by
          have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          omega
        have h2e : e.val - G₁.edges.length < G₂.edges.length := by
          simp only [List.length_append, List.length_map] at heLt; omega
        have heq : (G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt =
            shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e) := by
          rw [List.getElem_append_right hge, List.getElem_map]
        have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2e).tgt.length := by
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hj0 : j.val < (cs.gens.get ⟨((G₁.edges ++
              G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).label,
              (ht.edges_valid _ (List.getElem_mem _)).label_lt⟩).2.length := by
            simpa [toRawAt, toFinHypergraph, tensorHyp, toFinList_length] using j.isLt
          rw [hv.tgt_len]; simpa [heq, shiftEdge] using hj0
        change G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj =
          ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV))[e.val]'heLt).tgt[j.val]'_
        simp only [heq, shiftEdge, List.getElem_map]; omega },
    fun i => by
      apply Fin.ext
      have hi : i.val < (G₁.inL ++ G₂.inL.map (· + G₁.numV)).length := by
        have := congrArg List.length hdomT; simp only [tensorHyp, inColorsNat, List.length_map]
          at this; omega
      change (G₁.inL ++ G₂.inL.map (· + G₁.numV))[i.val]'hi =
        (finFunTensor A.left B.left (Fin.cast List.length_append i)).val
      rw [finFunTensor_apply_val, List.getElem_append]
      simp only [Fin.val_cast]
      split_ifs with hlt hlt'
      · rfl
      · omega
      · omega
      · simp only [List.getElem_map, A, B, toRawAt, toFinHypergraph, h1inLen]; omega,
    fun j => by
      apply Fin.ext
      have hj : j.val < (G₁.outL ++ G₂.outL.map (· + G₁.numV)).length := by
        have := congrArg List.length hcodT; simp only [tensorHyp, outColorsNat, List.length_map]
          at this; omega
      change (G₁.outL ++ G₂.outL.map (· + G₁.numV))[j.val]'hj =
        (finFunTensor A.right B.right (Fin.cast List.length_append j)).val
      rw [finFunTensor_apply_val, List.getElem_append]
      simp only [Fin.val_cast]
      split_ifs with hlt hlt'
      · rfl
      · omega
      · omega
      · simp only [List.getElem_map, A, B, toRawAt, toFinHypergraph, h1outLen]; omega⟩

theorem valid_and_evalColored_compHyp {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom mid cod : List (Fin cs.numColors)} {G₁ G₂ : FlatColoredHyp}
    (hdom₁ : G₁.inColorsNat = dom.map Fin.val) (hmid₁ : G₁.outColorsNat = mid.map Fin.val)
    (h₁ : G₁.Valid cs)
    (hmid₂ : G₂.inColorsNat = mid.map Fin.val) (hcod₂ : G₂.outColorsNat = cod.map Fin.val)
    (h₂ : G₂.Valid cs) :
    ∃ (hdomC : (compHyp G₁ G₂).inColorsNat = dom.map Fin.val)
      (hcodC : (compHyp G₁ G₂).outColorsNat = cod.map Fin.val)
      (hcomp : (compHyp G₁ G₂).Valid cs),
      evalColored F W interp ((compHyp G₁ G₂).toRawAt hdomC hcodC hcomp) =
        P.comp
          (evalColored F W interp (G₁.toRawAt hdom₁ hmid₁ h₁))
          (evalColored F W interp (G₂.toRawAt hmid₂ hcod₂ h₂)) := by
  have h1outLen : G₁.outL.length = mid.length := by
    have := congrArg List.length hmid₁; simpa [outColorsNat] using this
  have h2inLen : G₂.inL.length = mid.length := by
    have := congrArg List.length hmid₂; simpa [inColorsNat] using this
  obtain ⟨hqlen, hqlt, hpoV⟩ := DPOFlat.coeqVerts_isPushout
    G₁.outL G₂.inL h1outLen h2inLen h₁.outL_lt h₂.inL_lt
  set pairs := G₁.outL.zip (G₂.inL.map (· + G₁.numV))
  set res := DPOFlat.coeqVerts (G₁.numV + G₂.numV) pairs
  set Wc := res.1
  set q := res.2
  set allColors := G₁.vColor ++ G₂.vColor
  set newColors := (List.range Wc).map (fun w => DPOFlat.lookupParallel q allColors w 0)
  have hqget : ∀ x (hx : x < G₁.numV + G₂.numV), q.getD x 0 = q[x]'(by omega) :=
    fun x hx => DPOFlat.getD_eq_getElem q x 0 (by omega)
  let A := G₁.toRawAt hdom₁ hmid₁ h₁
  let B := G₂.toRawAt hmid₂ hcod₂ h₂
  let q₁ : Fin A.G.V → Fin Wc :=
    fun a => ⟨q[a.val]'(by have := a.isLt; dsimp only [A, toRawAt, toFinHypergraph] at this; omega),
      hqlt _ (List.getElem_mem _)⟩
  let q₂ : Fin B.G.V → Fin Wc :=
    fun b => ⟨q[G₁.numV + b.val]'(by
      have := b.isLt; dsimp only [B, toRawAt, toFinHypergraph] at this; omega),
      hqlt _ (List.getElem_mem _)⟩
  have hpoV' : IsPushout A.right B.left q₁ q₂ := hpoV
  have hColorComm : ∀ i : Fin mid.length, A.G.vColor (A.right i) = B.G.vColor (B.left i) :=
    fun i => (A.right_color i).trans (B.left_color i).symm
  obtain ⟨cFn, ⟨hcFn₁, hcFn₂⟩, _⟩ := hpoV'.universal A.G.vColor B.G.vColor hColorComm
  have hallLen : q.length = allColors.length := by
    simp [allColors, hqlen, h₁.vColor_len, h₂.vColor_len]
  have hnewColorAt : ∀ w : Fin Wc,
      newColors[w.val]'(by simp [newColors]) = (cFn w).val := by
    intro w
    simp only [newColors, List.getElem_map, List.getElem_range]
    have hwMem : w.val ∈ q := by
      rcases isPushout_surjective hpoV' w with ⟨a, ha⟩ | ⟨b, hb⟩
      · have haLt : a.val < q.length := by
          have := a.isLt; dsimp only [A, toRawAt, toFinHypergraph] at this; omega
        have hval : q[a.val]'haLt = w.val := congrArg Fin.val ha
        rw [← hval]; exact List.getElem_mem _
      · have hbLt : G₁.numV + b.val < q.length := by
          have := b.isLt; dsimp only [B, toRawAt, toFinHypergraph] at this; omega
        have hval : q[G₁.numV + b.val]'hbLt = w.val := congrArg Fin.val hb
        rw [← hval]; exact List.getElem_mem _
    let f : ℕ → ℕ := fun x => if hx : x < Wc then (cFn ⟨x, hx⟩).val else 0
    have hf : ∀ i (hi : i < q.length), allColors[i]'(hallLen ▸ hi) = f q[i] := by
      intro i hi
      have hqiLt : q[i] < Wc := hqlt _ (List.getElem_mem hi)
      dsimp only [f]
      simp only [hqiLt, ↓reduceDIte]
      by_cases h1i : i < G₁.numV
      · have ha : A.G.vColor ⟨i, h1i⟩ = cFn (q₁ ⟨i, h1i⟩) := (hcFn₁ ⟨i, h1i⟩).symm
        have hget : allColors[i]'(hallLen ▸ hi) = G₁.vColor[i]'(h₁.vColor_len.symm ▸ h1i) :=
          List.getElem_append_left (h₁.vColor_len.symm ▸ h1i)
        rw [hget]
        exact congrArg Fin.val ha
      · have h2i : i - G₁.numV < G₂.numV := by omega
        have hb : B.G.vColor ⟨i - G₁.numV, h2i⟩ = cFn (q₂ ⟨i - G₁.numV, h2i⟩) :=
          (hcFn₂ ⟨i - G₁.numV, h2i⟩).symm
        have hget : allColors[i]'(hallLen ▸ hi) =
            G₂.vColor[i - G₁.numV]'(by have := h₂.vColor_len; omega) := by
          rw [List.getElem_append_right (by have := h₁.vColor_len; omega)]
          simp [h₁.vColor_len]
        rw [hget]
        have hqEq : (q₂ ⟨i - G₁.numV, h2i⟩ : Fin Wc) = ⟨q[i], hqiLt⟩ := by
          apply Fin.ext; dsimp only [q₂]; congr 1; omega
        rw [hqEq] at hb
        exact congrArg Fin.val hb
    have hres := lookupParallel_eq_of_fn hallLen f hf w.val 0 hwMem
    simpa [f, w.isLt] using hres
  have hqColor₁ : ∀ v (hv : v < G₁.numV),
      newColors.getD (q.getD v 0) 0 = G₁.vColor.getD v 0 := by
    intro v hv
    rw [hqget v (by omega)]
    have hqLt : q[v]'(by omega) < Wc := hqlt _ (List.getElem_mem _)
    rw [DPOFlat.getD_eq_getElem newColors _ 0 (by simp [newColors, hqLt]),
      hnewColorAt ⟨q[v]'(by omega), hqLt⟩]
    have hc := congrArg Fin.val (hcFn₁ ⟨v, hv⟩)
    rw [DPOFlat.getD_eq_getElem G₁.vColor v 0 (h₁.vColor_len.symm ▸ hv)]
    exact hc
  have hqColor₂ : ∀ v (hv : v < G₂.numV),
      newColors.getD (q.getD (v + G₁.numV) 0) 0 = G₂.vColor.getD v 0 := by
    intro v hv
    rw [hqget (v + G₁.numV) (by omega)]
    have hqLt : q[v + G₁.numV]'(by omega) < Wc := hqlt _ (List.getElem_mem _)
    rw [DPOFlat.getD_eq_getElem newColors _ 0 (by simp [newColors, hqLt]),
      hnewColorAt ⟨q[v + G₁.numV]'(by omega), hqLt⟩]
    have hqEq : (⟨q[v + G₁.numV]'(by omega), hqLt⟩ : Fin Wc) = q₂ ⟨v, hv⟩ := by
      apply Fin.ext; dsimp only [q₂]; congr 1; omega
    rw [hqEq]
    have hc := congrArg Fin.val (hcFn₂ ⟨v, hv⟩)
    rw [DPOFlat.getD_eq_getElem G₂.vColor v 0 (h₂.vColor_len.symm ▸ hv)]
    exact hc
  have hcomp : (compHyp G₁ G₂).Valid cs := by
    refine ⟨by simp [compHyp], ?_, ?_, ?_, ?_⟩
    · intro c hc
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hc
      have hwLt : w < Wc := List.mem_range.mp hw
      have := hnewColorAt ⟨w, hwLt⟩
      simp only [newColors, List.getElem_map, List.getElem_range] at this
      rw [this]; exact (cFn ⟨w, hwLt⟩).isLt
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have hxlt := h₁.inL_lt x hx
      rw [hqget x (by omega)]; exact hqlt _ (List.getElem_mem _)
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have hxlt := h₂.outL_lt x hx
      rw [hqget (x + G₁.numV) (by omega)]; exact hqlt _ (List.getElem_mem _)
    · intro e he
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
      rcases List.mem_append.mp he' with he1 | he2
      · have hv := h₁.edges_valid e' he1
        refine ⟨hv.label_lt, by simp [mapEdgeVerts, hv.src_len],
          by simp [mapEdgeVerts, hv.tgt_len], ?_, ?_, ?_, ?_⟩
        · intro v hvs
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvs
          have hxlt := hv.src_lt x hx
          rw [hqget x (by omega)]; exact hqlt _ (List.getElem_mem _)
        · intro v hvt
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hvt
          have hxlt := hv.tgt_lt x hx
          rw [hqget x (by omega)]; exact hqlt _ (List.getElem_mem _)
        · simp only [mapEdgeVerts, List.map_map]
          rw [← hv.src_colors]
          apply List.map_congr_left
          intro x hx; exact hqColor₁ x (hv.src_lt x hx)
        · simp only [mapEdgeVerts, List.map_map]
          rw [← hv.tgt_colors]
          apply List.map_congr_left
          intro x hx; exact hqColor₁ x (hv.tgt_lt x hx)
      · obtain ⟨e₂, he2', rfl⟩ := List.mem_map.mp he2
        have hv := h₂.edges_valid e₂ he2'
        refine ⟨hv.label_lt, by simp [mapEdgeVerts, shiftEdge, hv.src_len],
          by simp [mapEdgeVerts, shiftEdge, hv.tgt_len], ?_, ?_, ?_, ?_⟩
        · intro v hvs
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvs
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hxlt := hv.src_lt x hx
          rw [hqget (x + G₁.numV) (by omega)]; exact hqlt _ (List.getElem_mem _)
        · intro v hvt
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hvt
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have hxlt := hv.tgt_lt x hx
          rw [hqget (x + G₁.numV) (by omega)]; exact hqlt _ (List.getElem_mem _)
        · simp only [mapEdgeVerts, shiftEdge, List.map_map]
          rw [← hv.src_colors]
          apply List.map_congr_left
          intro x hx; exact hqColor₂ x (hv.src_lt x hx)
        · simp only [mapEdgeVerts, shiftEdge, List.map_map]
          rw [← hv.tgt_colors]
          apply List.map_congr_left
          intro x hx; exact hqColor₂ x (hv.tgt_lt x hx)
  have hdomC : (compHyp G₁ G₂).inColorsNat = dom.map Fin.val := by
    rw [← hdom₁]
    simp only [compHyp, inColorsNat, List.map_map]
    apply List.map_congr_left
    intro x hx; exact hqColor₁ x (h₁.inL_lt x hx)
  have hcodC : (compHyp G₁ G₂).outColorsNat = cod.map Fin.val := by
    rw [← hcod₂]
    simp only [compHyp, outColorsNat, List.map_map]
    apply List.map_congr_left
    intro x hx; exact hqColor₂ x (h₂.outL_lt x hx)
  refine ⟨hdomC, hcodC, hcomp, ?_⟩
  rw [← evalColored_comp F W interp A B]
  apply evalColored_respects_iso F W interp
  have hsq := coloredIsPushoutSquare_of_vertex_pushout A.G B.G A.right B.left
    A.right_color B.left_color q₁ q₂ cFn hcFn₁ hcFn₂ hpoV'
  have hcan := ColoredFinHypergraph.isPushoutSquare_pushoutDiscrete A.G B.G A.right B.left
    A.right_color B.left_color
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hsq.iso hcan
  have hqColorAll : ∀ x : Fin (A.G.V + B.G.V),
      cFn (Fin.addCases q₁ q₂ x) = (A.G.disjUnion B.G).vColor x :=
    fun x => Fin.addCases (motive := fun x =>
      cFn (Fin.addCases q₁ q₂ x) = (A.G.disjUnion B.G).vColor x)
      (fun a => by simp [Fin.addCases_left, hcFn₁])
      (fun b => by simp [Fin.addCases_right, hcFn₂]) x
  let P0 := (A.G.disjUnion B.G).mapVertices (Fin.addCases q₁ q₂) cFn hqColorAll
  have heLen : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map (mapEdgeVerts q)).length =
      A.G.E + B.G.E := by
    simp [A, B, toRawAt, toFinHypergraph]
  let eE : Fin ((compHyp G₁ G₂).toRawAt hdomC hcodC hcomp).G.E ≃ Fin P0.E := finCongr heLen
  have heEVal : ∀ e, (eE e).val = e.val := fun _ => rfl
  let iso₁ : ColoredHypergraphIso ((compHyp G₁ G₂).toRawAt hdomC hcodC hcomp).G P0 :=
    { vEquiv := Equiv.refl _
      vColor_eq := fun v => by
        apply Fin.ext
        exact (hnewColorAt v).symm
      eEquiv := eE
      lbl_eq := fun e => by
        dsimp only [P0, ColoredFinHypergraph.mapVertices, ColoredFinHypergraph.disjUnion,
          ColoredFinHypergraph.disjUnionLbl]
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
            (mapEdgeVerts q)).length := e.isLt
        split_ifs with hlt
        · apply coloredSigLabel_eq_of_eq
          have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt = mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
            rw [List.getElem_map, List.getElem_append_left hlt']
          exact (congrArg FlatColoredEdge.label hget).symm
        · apply coloredSigLabel_eq_of_eq
          have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            simp only [List.length_map, List.length_append] at heLt; omega
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt =
              mapEdgeVerts q (shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e)) := by
            rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
          exact (congrArg FlatColoredEdge.label hget).symm
      src_eq := fun e i => by
        apply Fin.ext
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
            (mapEdgeVerts q)).length := e.isLt
        dsimp only [P0, ColoredFinHypergraph.mapVertices, ColoredFinHypergraph.disjUnion,
          ColoredFinHypergraph.disjUnionSrc]
        split_ifs with hlt
        · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt = mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
            rw [List.getElem_map, List.getElem_append_left hlt']
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hi : i.val < (G₁.edges[e.val]'hlt').src.length := by
            have hi0 : i.val < (cs.gens[((compHyp G₁ G₂).edges[e.val]'heLt).label]'(
                (hcomp.edges_valid _ (List.getElem_mem _)).label_lt)).1.length := by
              have := i.isLt
              simp only [toRawAt, toFinHypergraph, toFinList_length, List.get_eq_getElem] at this
              exact this
            have hlbl : ((compHyp G₁ G₂).edges[e.val]'heLt).label = (G₁.edges[e.val]'hlt').label :=
              by simpa [compHyp, mapEdgeVerts] using congrArg FlatColoredEdge.label hget
            have hsl := hv.src_len; simp only [List.get_eq_getElem] at hsl
            rw [hsl]; simpa only [hlbl] using hi0
          have hylt : (G₁.edges[e.val]'hlt').src[i.val]'hi < G₁.numV + G₂.numV := by
            have := hv.src_lt _ (List.getElem_mem hi); omega
          rw [fin_addCases_left_const]
          have hiC : i.val < (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).src.length := by
            rw [hget]; simp [mapEdgeVerts, hi]
          change q[(G₁.edges[e.val]'hlt').src[i.val]'hi]'(by omega) =
            (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).src[i.val]'hiC
          rw [← hqget _ hylt]
          simp only [hget, mapEdgeVerts, List.getElem_map]
        · have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            simp only [List.length_map, List.length_append] at heLt; omega
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt =
              mapEdgeVerts q (shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e)) := by
            rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hi : i.val < (G₂.edges[e.val - G₁.edges.length]'h2e).src.length := by
            have hi0 : i.val < (cs.gens[((compHyp G₁ G₂).edges[e.val]'heLt).label]'(
                (hcomp.edges_valid _ (List.getElem_mem _)).label_lt)).1.length := by
              have := i.isLt
              simp only [toRawAt, toFinHypergraph, toFinList_length, List.get_eq_getElem] at this
              exact this
            have hlbl : ((compHyp G₁ G₂).edges[e.val]'heLt).label =
                (G₂.edges[e.val - G₁.edges.length]'h2e).label := by
              simpa [compHyp, mapEdgeVerts, shiftEdge] using congrArg FlatColoredEdge.label hget
            have hsl := hv.src_len; simp only [List.get_eq_getElem] at hsl
            rw [hsl]; simpa only [hlbl] using hi0
          have hylt : (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV <
              G₁.numV + G₂.numV := by
            have := hv.src_lt _ (List.getElem_mem hi); omega
          rw [fin_addCases_right_const]
          have hiC : i.val < (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).src.length := by
            rw [hget]; simp [mapEdgeVerts, shiftEdge, hi]
          change q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi]'(by omega) =
            (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).src[i.val]'hiC
          have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi =
              (G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV := Nat.add_comm ..
          trans q[(G₂.edges[e.val - G₁.edges.length]'h2e).src[i.val]'hi + G₁.numV]'(by omega)
          · congr 1
          · rw [← hqget _ hylt]
            simp only [hget, mapEdgeVerts, shiftEdge, List.getElem_map]
      tgt_eq := fun e j => by
        apply Fin.ext
        have heLt : e.val < ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
            (mapEdgeVerts q)).length := e.isLt
        dsimp only [P0, ColoredFinHypergraph.mapVertices, ColoredFinHypergraph.disjUnion,
          ColoredFinHypergraph.disjUnionTgt]
        split_ifs with hlt
        · have hlt' : e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt = mapEdgeVerts q (G₁.edges[e.val]'hlt') := by
            rw [List.getElem_map, List.getElem_append_left hlt']
          have hv := h₁.edges_valid (G₁.edges[e.val]'hlt') (List.getElem_mem _)
          have hj : j.val < (G₁.edges[e.val]'hlt').tgt.length := by
            have hj0 : j.val < (cs.gens[((compHyp G₁ G₂).edges[e.val]'heLt).label]'(
                (hcomp.edges_valid _ (List.getElem_mem _)).label_lt)).2.length := by
              have := j.isLt
              simp only [toRawAt, toFinHypergraph, toFinList_length, List.get_eq_getElem] at this
              exact this
            have hlbl : ((compHyp G₁ G₂).edges[e.val]'heLt).label = (G₁.edges[e.val]'hlt').label :=
              by simpa [compHyp, mapEdgeVerts] using congrArg FlatColoredEdge.label hget
            have htl := hv.tgt_len; simp only [List.get_eq_getElem] at htl
            rw [htl]; simpa only [hlbl] using hj0
          have hylt : (G₁.edges[e.val]'hlt').tgt[j.val]'hj < G₁.numV + G₂.numV := by
            have := hv.tgt_lt _ (List.getElem_mem hj); omega
          rw [fin_addCases_left_const]
          have hjC : j.val < (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).tgt.length := by
            rw [hget]; simp [mapEdgeVerts, hj]
          change q[(G₁.edges[e.val]'hlt').tgt[j.val]'hj]'(by omega) =
            (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).tgt[j.val]'hjC
          rw [← hqget _ hylt]
          simp only [hget, mapEdgeVerts, List.getElem_map]
        · have hge : G₁.edges.length ≤ e.val := by
            have : ¬ e.val < G₁.edges.length := by rw [← heEVal e]; exact hlt
            omega
          have h2e : e.val - G₁.edges.length < G₂.edges.length := by
            simp only [List.length_map, List.length_append] at heLt; omega
          have hget : ((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt =
              mapEdgeVerts q (shiftEdge G₁.numV (G₂.edges[e.val - G₁.edges.length]'h2e)) := by
            rw [List.getElem_map, List.getElem_append_right hge, List.getElem_map]
          have hv := h₂.edges_valid (G₂.edges[e.val - G₁.edges.length]'h2e) (List.getElem_mem _)
          have hj : j.val < (G₂.edges[e.val - G₁.edges.length]'h2e).tgt.length := by
            have hj0 : j.val < (cs.gens[((compHyp G₁ G₂).edges[e.val]'heLt).label]'(
                (hcomp.edges_valid _ (List.getElem_mem _)).label_lt)).2.length := by
              have := j.isLt
              simp only [toRawAt, toFinHypergraph, toFinList_length, List.get_eq_getElem] at this
              exact this
            have hlbl : ((compHyp G₁ G₂).edges[e.val]'heLt).label =
                (G₂.edges[e.val - G₁.edges.length]'h2e).label := by
              simpa [compHyp, mapEdgeVerts, shiftEdge] using congrArg FlatColoredEdge.label hget
            have htl := hv.tgt_len; simp only [List.get_eq_getElem] at htl
            rw [htl]; simpa only [hlbl] using hj0
          have hylt : (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV <
              G₁.numV + G₂.numV := by
            have := hv.tgt_lt _ (List.getElem_mem hj); omega
          rw [fin_addCases_right_const]
          have hjC : j.val < (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).tgt.length := by
            rw [hget]; simp [mapEdgeVerts, shiftEdge, hj]
          change q[G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj]'(by omega) =
            (((G₁.edges ++ G₂.edges.map (shiftEdge G₁.numV)).map
              (mapEdgeVerts q))[e.val]'heLt).tgt[j.val]'hjC
          have hcomm : G₁.numV + (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj =
              (G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV := Nat.add_comm ..
          trans q[(G₂.edges[e.val - G₁.edges.length]'h2e).tgt[j.val]'hj + G₁.numV]'(by omega)
          · congr 1
          · rw [← hqget _ hylt]
            simp only [hget, mapEdgeVerts, shiftEdge, List.getElem_map] }
  have hψ₁v : ∀ a : Fin A.G.V,
      ψ.vEquiv (q₁ a) = (ColoredFinHypergraph.pushoutInlHom A.G B.G A.right B.left
        A.right_color B.left_color).vMap a := by
    intro a
    have h := congrFun (congrArg ColoredHypergraphHom.vMap hψ₁) a
    simpa [ColoredHypergraphHom.comp, ColoredHypergraphIso.toHom, ColoredFinHypergraph.disjInl,
      ColoredFinHypergraph.mapVerticesHom, Fin.addCases_left] using h
  have hψ₂v : ∀ b : Fin B.G.V,
      ψ.vEquiv (q₂ b) = (ColoredFinHypergraph.pushoutInrHom A.G B.G A.right B.left
        A.right_color B.left_color).vMap b := by
    intro b
    have h := congrFun (congrArg ColoredHypergraphHom.vMap hψ₂) b
    simpa [ColoredHypergraphHom.comp, ColoredHypergraphIso.toHom, ColoredFinHypergraph.disjInr,
      ColoredFinHypergraph.mapVerticesHom, Fin.addCases_right] using h
  refine ⟨iso₁.trans ψ, fun i => ?_, fun j => ?_⟩
  · change ψ.vEquiv (((compHyp G₁ G₂).toRawAt hdomC hcodC hcomp).left i) =
      (ColoredFinHypergraph.pushoutInlHom A.G B.G A.right B.left
        A.right_color B.left_color).vMap (A.left i)
    rw [← hψ₁v (A.left i)]
    congr 1
    apply Fin.ext
    have hi : i.val < G₁.inL.length := by
      have := congrArg List.length hdom₁; simp only [inColorsNat, List.length_map] at this; omega
    have hylt : G₁.inL[i.val]'hi < G₁.numV + G₂.numV := by
      have := h₁.inL_lt _ (List.getElem_mem hi); omega
    change (G₁.inL.map (fun v => q.getD v 0))[i.val]'(by simp [hi]) = q[G₁.inL[i.val]'hi]'(by omega)
    rw [List.getElem_map, hqget _ hylt]
  · change ψ.vEquiv (((compHyp G₁ G₂).toRawAt hdomC hcodC hcomp).right j) =
      (ColoredFinHypergraph.pushoutInrHom A.G B.G A.right B.left
        A.right_color B.left_color).vMap (B.right j)
    rw [← hψ₂v (B.right j)]
    congr 1
    apply Fin.ext
    have hj : j.val < G₂.outL.length := by
      have := congrArg List.length hcod₂; simp only [outColorsNat, List.length_map] at this; omega
    have hylt : G₂.outL[j.val]'hj + G₁.numV < G₁.numV + G₂.numV := by
      have := h₂.outL_lt _ (List.getElem_mem hj); omega
    change (G₂.outL.map (fun v => q.getD (v + G₁.numV) 0))[j.val]'(by simp [hj]) =
      q[G₁.numV + G₂.outL[j.val]'hj]'(by omega)
    rw [List.getElem_map, hqget _ hylt]
    congr 1; omega

end FlatColoredHyp

/-! ### Kernel-Reducible Colored Witness Verifiers (`Bool`) -/

/-- Witness for a boundary- and color-preserving isomorphism `G₁ ≅ G₂`. -/
structure FlatColoredIsoWitness where
  vFwd : List ℕ
  vInv : List ℕ
  eFwd : List ℕ
  eInv : List ℕ
  deriving DecidableEq, Repr

/-- Witness for a color-preserving hypergraph homomorphism `A → B`. -/
structure FlatColoredHomWitness where
  vMap : List ℕ
  eMap : List ℕ
  deriving DecidableEq, Repr

/-- Witness for a single colored DPOI rewrite step `G ⇒ next` using rule `ruleIdx`
(oriented by `rev`). -/
structure FlatColoredDPOIStepWitness where
  ruleIdx : ℕ
  rev : Bool
  C : FlatColoredHyp
  iC : List ℕ
  m : FlatColoredHomWitness
  cG : FlatColoredHomWitness
  n : FlatColoredHomWitness
  cH : FlatColoredHomWitness
  next : FlatColoredHyp
  deriving DecidableEq, Repr

/-- Kernel-reducible `Bool` check that `w` is a boundary- and color-preserving isomorphism
`G₁ ≅ G₂` of well-formed `FlatColoredHyp`s over `cs`. -/
def checkColoredIso (cs : ColoredFlatSig) (G₁ G₂ : FlatColoredHyp)
    (w : FlatColoredIsoWitness) : Bool :=
  G₁.wf cs &&
  G₂.wf cs &&
  (G₁.inColorsNat == G₂.inColorsNat) &&
  (G₁.outColorsNat == G₂.outColorsNat) &&
  (G₁.numV == G₂.numV) &&
  (w.vFwd.length == G₁.numV) &&
  (w.vInv.length == G₂.numV) &&
  (List.range G₁.numV).all (fun x =>
    let y := w.vFwd.getD x G₂.numV
    decide (y < G₂.numV) && (w.vInv.getD y G₁.numV == x)) &&
  (List.range G₂.numV).all (fun y =>
    let x := w.vInv.getD y G₁.numV
    decide (x < G₁.numV) && (w.vFwd.getD x G₂.numV == y)) &&
  (List.range G₁.numV).all (fun x =>
    G₂.vColor.getD (w.vFwd.getD x G₂.numV) 0 == G₁.vColor.getD x 0) &&
  (G₁.edges.length == G₂.edges.length) &&
  (w.eFwd.length == G₁.edges.length) &&
  (w.eInv.length == G₂.edges.length) &&
  (List.range G₁.edges.length).all (fun i =>
    let j := w.eFwd.getD i G₂.edges.length
    decide (j < G₂.edges.length) && (w.eInv.getD j G₁.edges.length == i)) &&
  (List.range G₂.edges.length).all (fun j =>
    let i := w.eInv.getD j G₁.edges.length
    decide (i < G₁.edges.length) && (w.eFwd.getD i G₂.edges.length == j)) &&
  (G₁.inL.length == G₂.inL.length) &&
  (G₁.outL.length == G₂.outL.length) &&
  (G₁.inL.zip G₂.inL).all (fun p => w.vFwd.getD p.1 G₂.numV == p.2) &&
  (G₁.outL.zip G₂.outL).all (fun p => w.vFwd.getD p.1 G₂.numV == p.2) &&
  (List.range G₁.edges.length).all (fun i =>
    let j := w.eFwd.getD i G₂.edges.length
    let e₁ := G₁.edges.getD i default
    let e₂ := G₂.edges.getD j default
    (e₂.label == e₁.label) &&
    (e₁.src.map (fun v => w.vFwd.getD v G₂.numV) == e₂.src) &&
    (e₁.tgt.map (fun v => w.vFwd.getD v G₂.numV) == e₂.tgt))

theorem checkColoredIso_inColorsNat {cs : ColoredFlatSig} {G₁ G₂ : FlatColoredHyp}
    {w : FlatColoredIsoWitness} (h : checkColoredIso cs G₁ G₂ w = true) :
    G₁.inColorsNat = G₂.inColorsNat := by
  simp only [checkColoredIso, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

theorem checkColoredIso_outColorsNat {cs : ColoredFlatSig} {G₁ G₂ : FlatColoredHyp}
    {w : FlatColoredIsoWitness} (h : checkColoredIso cs G₁ G₂ w = true) :
    G₁.outColorsNat = G₂.outColorsNat := by
  simp only [checkColoredIso, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2

/-- Soundness of `checkColoredIso`: produces a `ColoredRawOpenHypergraph.Equiv` witness. -/
theorem equiv_of_checkColoredIso {cs : ColoredFlatSig}
    {dom cod : List (Fin cs.numColors)} {G₁ G₂ : FlatColoredHyp} {w : FlatColoredIsoWitness}
    (hdom₁ : G₁.inColorsNat = dom.map Fin.val) (hcod₁ : G₁.outColorsNat = cod.map Fin.val)
    (h₁ : G₁.Valid cs)
    (hdom₂ : G₂.inColorsNat = dom.map Fin.val) (hcod₂ : G₂.outColorsNat = cod.map Fin.val)
    (h₂ : G₂.Valid cs)
    (hiso : checkColoredIso cs G₁ G₂ w = true) :
    ColoredRawOpenHypergraph.Equiv
      (G₁.toRawAt hdom₁ hcod₁ h₁) (G₂.toRawAt hdom₂ hcod₂ h₂) := by
  simp only [checkColoredIso, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hiso
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    hvFwd⟩, hvInv⟩, hvCol⟩, _⟩, _⟩, _⟩, heFwd⟩, heInv⟩, hinLen⟩, houtLen⟩,
    hinOk⟩, houtOk⟩, hedgeOk⟩ := hiso
  let vEquiv : Fin G₁.numV ≃ Fin G₂.numV :=
    { toFun := fun x => ⟨w.vFwd.getD x.val G₂.numV, (hvFwd x.val (List.mem_range.mpr x.isLt)).1⟩
      invFun := fun y => ⟨w.vInv.getD y.val G₁.numV, (hvInv y.val (List.mem_range.mpr y.isLt)).1⟩
      left_inv := fun x => Fin.ext (hvFwd x.val (List.mem_range.mpr x.isLt)).2
      right_inv := fun y => Fin.ext (hvInv y.val (List.mem_range.mpr y.isLt)).2 }
  let eEquiv : Fin G₁.edges.length ≃ Fin G₂.edges.length :=
    { toFun := fun i => ⟨w.eFwd.getD i.val G₂.edges.length,
        (heFwd i.val (List.mem_range.mpr i.isLt)).1⟩
      invFun := fun j => ⟨w.eInv.getD j.val G₁.edges.length,
        (heInv j.val (List.mem_range.mpr j.isLt)).1⟩
      left_inv := fun i => Fin.ext (heFwd i.val (List.mem_range.mpr i.isLt)).2
      right_inv := fun j => Fin.ext (heInv j.val (List.mem_range.mpr j.isLt)).2 }
  have hEdgeSpec : ∀ e : Fin G₁.edges.length,
      (G₂.edges[(eEquiv e).val]).label = (G₁.edges[e.val]).label ∧
      (G₁.edges[e.val]).src.map (fun v => w.vFwd.getD v G₂.numV) =
        (G₂.edges[(eEquiv e).val]).src ∧
      (G₁.edges[e.val]).tgt.map (fun v => w.vFwd.getD v G₂.numV) =
        (G₂.edges[(eEquiv e).val]).tgt := by
    intro e
    have hspec := hedgeOk e.val (List.mem_range.mpr e.isLt)
    have h1 := DPOFlat.getD_eq_getElem G₁.edges e.val default e.isLt
    have h2 := DPOFlat.getD_eq_getElem G₂.edges (eEquiv e).val default (eEquiv e).isLt
    dsimp only [eEquiv, Equiv.coe_fn_mk] at h2 ⊢
    rw [h1, h2] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  refine ⟨{
    vEquiv := vEquiv
    vColor_eq := fun v => by
      apply Fin.ext
      have hc := hvCol v.val (List.mem_range.mpr v.isLt)
      have hv1 : G₁.vColor.getD v.val 0 = G₁.vColor[v.val]'(h₁.vColor_len.symm ▸ v.isLt) :=
        DPOFlat.getD_eq_getElem G₁.vColor v.val 0 (h₁.vColor_len.symm ▸ v.isLt)
      have hv2 : G₂.vColor.getD (vEquiv v).val 0 =
          G₂.vColor[(vEquiv v).val]'(h₂.vColor_len.symm ▸ (vEquiv v).isLt) :=
        DPOFlat.getD_eq_getElem G₂.vColor (vEquiv v).val 0 (h₂.vColor_len.symm ▸ (vEquiv v).isLt)
      dsimp only [vEquiv, Equiv.coe_fn_mk] at hv2
      rw [hv1, hv2] at hc
      exact hc
    eEquiv := eEquiv
    lbl_eq := fun e => FlatColoredHyp.coloredSigLabel_eq_of_eq (hEdgeSpec e).1 _ _ _ _ _ _
    src_eq := fun e i => by
      have hsrc := (hEdgeSpec ⟨e.val, e.isLt⟩).2.1
      apply Fin.ext
      dsimp only [FlatColoredHyp.toRawAt, FlatColoredHyp.toFinHypergraph, vEquiv,
        Equiv.coe_fn_mk, Fin.val_cast]
      have hi : i.val < (G₁.edges[e.val]'(e.isLt)).src.length := by
        have hev := h₁.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)
        have h0 :
            i.val < (cs.gens[(G₁.edges[e.val]'(e.isLt)).label]'hev.label_lt).1.length := by
          have := i.isLt
          simp only [FlatColoredHyp.toRawAt, FlatColoredHyp.toFinHypergraph, toFinList_length,
            List.get_eq_getElem] at this
          exact this
        have := hev.src_len
        simp only [List.get_eq_getElem] at this
        omega
      have hget := congrArg (fun l : List ℕ => l.getD i.val G₂.numV) hsrc
      rw [DPOFlat.getD_eq_getElem _ i.val G₂.numV (by simp only [List.length_map]; exact hi),
        List.getElem_map,
        DPOFlat.getD_eq_getElem _ i.val G₂.numV (by rw [← hsrc, List.length_map]; exact hi)]
        at hget
      exact hget.symm
    tgt_eq := fun e j => by
      have htgt := (hEdgeSpec ⟨e.val, e.isLt⟩).2.2
      apply Fin.ext
      dsimp only [FlatColoredHyp.toRawAt, FlatColoredHyp.toFinHypergraph, vEquiv,
        Equiv.coe_fn_mk, Fin.val_cast]
      have hj : j.val < (G₁.edges[e.val]'(e.isLt)).tgt.length := by
        have hev := h₁.edges_valid (G₁.edges[e.val]'(e.isLt)) (List.getElem_mem _)
        have h0 :
            j.val < (cs.gens[(G₁.edges[e.val]'(e.isLt)).label]'hev.label_lt).2.length := by
          have := j.isLt
          simp only [FlatColoredHyp.toRawAt, FlatColoredHyp.toFinHypergraph, toFinList_length,
            List.get_eq_getElem] at this
          exact this
        have := hev.tgt_len
        simp only [List.get_eq_getElem] at this
        omega
      have hget := congrArg (fun l : List ℕ => l.getD j.val G₂.numV) htgt
      rw [DPOFlat.getD_eq_getElem _ j.val G₂.numV (by simp only [List.length_map]; exact hj),
        List.getElem_map,
        DPOFlat.getD_eq_getElem _ j.val G₂.numV (by rw [← htgt, List.length_map]; exact hj)]
        at hget
      exact hget.symm },
    fun i => by
      apply Fin.ext
      have hi : i.val < (G₁.inL.zip G₂.inL).length := by
        have hl := congrArg List.length hdom₁
        simp only [FlatColoredHyp.inColorsNat, List.length_map] at hl
        simp only [List.length_zip, hinLen]; omega
      have hmem := List.getElem_mem hi
      rw [List.getElem_zip] at hmem
      exact hinOk _ hmem,
    fun j => by
      apply Fin.ext
      have hj : j.val < (G₁.outL.zip G₂.outL).length := by
        have hl := congrArg List.length hcod₁
        simp only [FlatColoredHyp.outColorsNat, List.length_map] at hl
        simp only [List.length_zip, houtLen]; omega
      have hmem := List.getElem_mem hj
      rw [List.getElem_zip] at hmem
      exact houtOk _ hmem⟩

/-- Semantic soundness of `checkColoredIso` under `evalColored`. -/
theorem evalColored_eq_of_checkColoredIso {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} {G₁ G₂ : FlatColoredHyp} {w : FlatColoredIsoWitness}
    (hdom₁ : G₁.inColorsNat = dom.map Fin.val) (hcod₁ : G₁.outColorsNat = cod.map Fin.val)
    (h₁ : G₁.Valid cs)
    (hdom₂ : G₂.inColorsNat = dom.map Fin.val) (hcod₂ : G₂.outColorsNat = cod.map Fin.val)
    (h₂ : G₂.Valid cs)
    (hiso : checkColoredIso cs G₁ G₂ w = true) :
    evalColored F W interp (G₁.toRawAt hdom₁ hcod₁ h₁) =
      evalColored F W interp (G₂.toRawAt hdom₂ hcod₂ h₂) :=
  evalColored_respects_iso F W interp
    (equiv_of_checkColoredIso hdom₁ hcod₁ h₁ hdom₂ hcod₂ h₂ hiso)

/-- Kernel-reducible `Bool` check that `f` is a valid color-preserving hypergraph homomorphism
`A → B`. -/
def checkColoredHom (A B : FlatColoredHyp) (f : FlatColoredHomWitness) : Bool :=
  (f.vMap.length == A.numV) &&
  f.vMap.all (fun y => decide (y < B.numV)) &&
  (List.range A.numV).all (fun x =>
    B.vColor.getD (f.vMap.getD x B.numV) 0 == A.vColor.getD x 0) &&
  (f.eMap.length == A.edges.length) &&
  f.eMap.all (fun j => decide (j < B.edges.length)) &&
  (List.range A.edges.length).all (fun i =>
    let j := f.eMap.getD i B.edges.length
    let e₁ := A.edges.getD i default
    let e₂ := B.edges.getD j default
    (e₂.label == e₁.label) &&
    (e₁.src.map (fun v => f.vMap.getD v B.numV) == e₂.src) &&
    (e₁.tgt.map (fun v => f.vMap.getD v B.numV) == e₂.tgt))

/-- Construct a `ColoredHypergraphHom` from a verified `FlatColoredHomWitness`. -/
def toColoredHypergraphHom_of_checkColoredHom {cs : ColoredFlatSig} {A B : FlatColoredHyp}
    {f : FlatColoredHomWitness} (hf : checkColoredHom A B f = true)
    (hA : A.Valid cs) (hB : B.Valid cs) :
    ColoredHypergraphHom (A.toFinHypergraph hA) (B.toFinHypergraph hB) := by
  simp only [checkColoredHom, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨hvLen, hvLt⟩, hvCol⟩, heLen⟩, heLt⟩, hedgeOk⟩ := hf
  have hV : ∀ x : Fin A.numV, f.vMap[x.val]'(by omega) < B.numV :=
    fun x => hvLt _ (List.getElem_mem _)
  have hE : ∀ i : Fin A.edges.length, f.eMap[i.val]'(by omega) < B.edges.length :=
    fun i => heLt _ (List.getElem_mem _)
  have hEdgeSpec : ∀ e : Fin A.edges.length,
      let j := f.eMap[e.val]'(by omega)
      (B.edges[j]'(hE e)).label = (A.edges[e.val]).label ∧
      (A.edges[e.val]).src.map (fun v => f.vMap.getD v B.numV) = (B.edges[j]'(hE e)).src ∧
      (A.edges[e.val]).tgt.map (fun v => f.vMap.getD v B.numV) = (B.edges[j]'(hE e)).tgt := by
    intro e
    have hspec := hedgeOk e.val (List.mem_range.mpr e.isLt)
    have hj : f.eMap.getD e.val B.edges.length = f.eMap[e.val]'(by omega) :=
      DPOFlat.getD_eq_getElem f.eMap e.val B.edges.length (by omega)
    have h1 : A.edges.getD e.val default = A.edges[e.val] :=
      DPOFlat.getD_eq_getElem A.edges e.val default e.isLt
    have h2 : B.edges.getD (f.eMap[e.val]'(by omega)) default =
        B.edges[f.eMap[e.val]'(by omega)]'(hE e) :=
      DPOFlat.getD_eq_getElem B.edges _ default (hE e)
    rw [hj, h1, h2] at hspec
    exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩
  exact
    { vMap := fun x =>
        ⟨f.vMap[x.val]'(by have : x.val < A.numV := x.isLt; omega), hV ⟨x.val, x.isLt⟩⟩
      vColor_eq := fun x => by
        apply Fin.ext
        have hxLt : x.val < A.numV := x.isLt
        have hc := hvCol x.val (List.mem_range.mpr hxLt)
        have hfx : f.vMap.getD x.val B.numV = f.vMap[x.val]'(by omega) :=
          DPOFlat.getD_eq_getElem f.vMap x.val B.numV (by omega)
        have hxA : A.vColor.getD x.val 0 = A.vColor[x.val]'(hA.vColor_len.symm ▸ hxLt) :=
          DPOFlat.getD_eq_getElem A.vColor x.val 0 (hA.vColor_len.symm ▸ hxLt)
        have hxB : B.vColor.getD (f.vMap[x.val]'(by omega)) 0 =
            B.vColor[f.vMap[x.val]'(by omega)]'(hB.vColor_len.symm ▸ hV ⟨x.val, hxLt⟩) :=
          DPOFlat.getD_eq_getElem B.vColor _ 0 (hB.vColor_len.symm ▸ hV ⟨x.val, hxLt⟩)
        rw [hfx, hxA, hxB] at hc
        exact hc
      eMap := fun e =>
        ⟨f.eMap[e.val]'(by have : e.val < A.edges.length := e.isLt; omega), hE ⟨e.val, e.isLt⟩⟩
      lbl_eq := fun e =>
        FlatColoredHyp.coloredSigLabel_eq_of_eq (hEdgeSpec ⟨e.val, e.isLt⟩).1 _ _ _ _ _ _
      src_eq := fun e i => by
        have hsrc := (hEdgeSpec ⟨e.val, e.isLt⟩).2.1
        dsimp only at hsrc
        apply Fin.ext
        dsimp only [FlatColoredHyp.toFinHypergraph, Fin.val_cast]
        have hi : i.val < (A.edges[e.val]'(e.isLt)).src.length := by
          have hev := hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)
          have h0 :
              i.val < (cs.gens[(A.edges[e.val]'(e.isLt)).label]'hev.label_lt).1.length := by
            have := i.isLt
            simp only [FlatColoredHyp.toFinHypergraph, toFinList_length,
              List.get_eq_getElem] at this
            exact this
          have := hev.src_len
          simp only [List.get_eq_getElem] at this
          omega
        have hget := congrArg (fun l : List ℕ => l.getD i.val B.numV) hsrc
        rw [DPOFlat.getD_eq_getElem _ i.val B.numV (by simp only [List.length_map]; exact hi),
          List.getElem_map,
          DPOFlat.getD_eq_getElem _ i.val B.numV (by rw [← hsrc, List.length_map]; exact hi)]
          at hget
        have hvt : (A.edges[e.val]'(e.isLt)).src[i.val] < A.numV :=
          (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).src_lt _
            (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem f.vMap _ B.numV (by omega)] at hget
        exact hget.symm
      tgt_eq := fun e j => by
        have htgt := (hEdgeSpec ⟨e.val, e.isLt⟩).2.2
        dsimp only at htgt
        apply Fin.ext
        dsimp only [FlatColoredHyp.toFinHypergraph, Fin.val_cast]
        have hj : j.val < (A.edges[e.val]'(e.isLt)).tgt.length := by
          have hev := hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)
          have h0 :
              j.val < (cs.gens[(A.edges[e.val]'(e.isLt)).label]'hev.label_lt).2.length := by
            have := j.isLt
            simp only [FlatColoredHyp.toFinHypergraph, toFinList_length,
              List.get_eq_getElem] at this
            exact this
          have := hev.tgt_len
          simp only [List.get_eq_getElem] at this
          omega
        have hget := congrArg (fun l : List ℕ => l.getD j.val B.numV) htgt
        rw [DPOFlat.getD_eq_getElem _ j.val B.numV (by simp only [List.length_map]; exact hj),
          List.getElem_map,
          DPOFlat.getD_eq_getElem _ j.val B.numV (by rw [← htgt, List.length_map]; exact hj)]
          at hget
        have hvt : (A.edges[e.val]'(e.isLt)).tgt[j.val] < A.numV :=
          (hA.edges_valid (A.edges[e.val]'(e.isLt)) (List.getElem_mem _)).tgt_lt _
            (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem f.vMap _ B.numV (by omega)] at hget
        exact hget.symm }

/-- Kernel-reducible `Bool` check that `L ← discrete(I) → C ⇒ G` via `(m, cG)` is a valid colored
categorical pushout square `ColoredIsPushoutSquare`. -/
def checkColoredDiscretePushout (I_n : ℕ) (L C G : FlatColoredHyp) (iL iC : List ℕ)
    (m cG : FlatColoredHomWitness) : Bool :=
  checkColoredHom L G m &&
  checkColoredHom C G cG &&
  (iL.length == I_n) &&
  (iC.length == I_n) &&
  iL.all (fun v => decide (v < L.numV)) &&
  iC.all (fun v => decide (v < C.numV)) &&
  (iL.zip iC).all (fun p => L.vColor.getD p.1 0 == C.vColor.getD p.2 0) &&
  let pairs := iL.zip (iC.map (· + L.numV))
  let res := DPOFlat.coeqVerts (L.numV + C.numV) pairs
  let W := res.1
  let q := res.2
  let allV := m.vMap ++ cG.vMap
  let phiV := (List.range W).map (fun w => DPOFlat.lookupParallel q allV w G.numV)
  let phiVInv := (List.range G.numV).map (fun v => DPOFlat.lookupParallel allV q v W)
  let allE := m.eMap ++ cG.eMap
  let invE :=
    (List.range G.edges.length).map (fun j => (DPOFlat.listIdxOf? allE j).getD allE.length)
  (W == G.numV) &&
  (List.range W).all (fun w =>
    let v := phiV.getD w G.numV
    decide (v < G.numV) && (phiVInv.getD v W == w)) &&
  (List.range G.numV).all (fun v =>
    let w := phiVInv.getD v W
    decide (w < W) && (phiV.getD w G.numV == v)) &&
  (q.zip allV).all (fun p => phiV.getD p.1 G.numV == p.2) &&
  (L.edges.length + C.edges.length == G.edges.length) &&
  (List.range allE.length).all (fun i =>
    let j := allE.getD i G.edges.length
    decide (j < G.edges.length) && (invE.getD j allE.length == i)) &&
  (List.range G.edges.length).all (fun j =>
    let i := invE.getD j allE.length
    decide (i < allE.length) && (allE.getD i G.edges.length == j))

/-- Soundness of `checkColoredDiscretePushout`: a verified square is a categorical
`ColoredIsPushoutSquare`. -/
theorem coloredIsPushoutSquare_of_checkColoredDiscretePushout {cs : ColoredFlatSig}
    {cols : List (Fin cs.numColors)} {L C G : FlatColoredHyp} {iL iC : List ℕ}
    {m cG : FlatColoredHomWitness}
    (hL : L.Valid cs) (hC : C.Valid cs) (hG : G.Valid cs)
    (hpo : checkColoredDiscretePushout cols.length L C G iL iC m cG = true)
    (hiLlen : iL.length = cols.length) (hiClen : iC.length = cols.length)
    (hiLlt : ∀ v ∈ iL, v < L.numV) (hiClt : ∀ v ∈ iC, v < C.numV)
    (hfLcol : ∀ x : Fin cols.length,
      (L.toFinHypergraph hL).vColor ⟨iL[x.val]'(by omega), hiLlt _ (List.getElem_mem _)⟩ =
        cols[x])
    (hfCcol : ∀ x : Fin cols.length,
      (C.toFinHypergraph hC).vColor ⟨iC[x.val]'(by omega), hiClt _ (List.getElem_mem _)⟩ =
        cols[x])
    (hm : checkColoredHom L G m = true) (hcG : checkColoredHom C G cG = true) :
    let fL : Fin cols.length → Fin L.numV :=
      fun x => ⟨iL[x.val]'(by omega), hiLlt _ (List.getElem_mem _)⟩
    let fC : Fin cols.length → Fin C.numV :=
      fun x => ⟨iC[x.val]'(by omega), hiClt _ (List.getElem_mem _)⟩
    ColoredIsPushoutSquare
      (ColoredFinHypergraph.discreteHom fL hfLcol)
      (ColoredFinHypergraph.discreteHom fC hfCcol)
      (toColoredHypergraphHom_of_checkColoredHom hm hL hG)
      (toColoredHypergraphHom_of_checkColoredHom hcG hC hG) := by
  intro fL fC
  have hmVlen : m.vMap.length = L.numV := by
    simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.1.1.1.1
  have hmElen : m.eMap.length = L.edges.length := by
    simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hm; exact hm.1.1.2
  have hcVlen : cG.vMap.length = C.numV := by
    simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hcG; exact hcG.1.1.1.1.1
  have hcElen : cG.eMap.length = C.edges.length := by
    simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hcG; exact hcG.1.1.2
  unfold checkColoredDiscretePushout at hpo
  dsimp only at hpo
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hpo
  obtain ⟨_, ⟨⟨⟨⟨⟨⟨_, hphiFwd⟩, hphiInv⟩, hqZip⟩, heSum⟩, heFwd⟩, heInv⟩⟩ := hpo
  obtain ⟨hqlen, hqlt, hpoCoeq⟩ := DPOFlat.coeqVerts_isPushout
    iL iC hiLlen hiClen hiLlt hiClt
  set pairs := iL.zip (iC.map (· + L.numV))
  set res := DPOFlat.coeqVerts (L.numV + C.numV) pairs
  set W := res.1
  set q := res.2
  set allV := m.vMap ++ cG.vMap
  set phiV := (List.range W).map (fun w => DPOFlat.lookupParallel q allV w G.numV)
  set phiVInv := (List.range G.numV).map (fun v => DPOFlat.lookupParallel allV q v W)
  set allE := m.eMap ++ cG.eMap
  set invE := (List.range G.edges.length).map
    (fun j => (DPOFlat.listIdxOf? allE j).getD allE.length)
  let eV : Fin W ≃ Fin G.numV :=
    { toFun := fun w => ⟨phiV.getD w.val G.numV, (hphiFwd w.val (List.mem_range.mpr w.isLt)).1⟩
      invFun := fun v => ⟨phiVInv.getD v.val W, (hphiInv v.val (List.mem_range.mpr v.isLt)).1⟩
      left_inv := fun w => Fin.ext (hphiFwd w.val (List.mem_range.mpr w.isLt)).2
      right_inv := fun v => Fin.ext (hphiInv v.val (List.mem_range.mpr v.isLt)).2 }
  let mH := toColoredHypergraphHom_of_checkColoredHom hm hL hG
  let cH := toColoredHypergraphHom_of_checkColoredHom hcG hC hG
  have hpoV0 := DPOFlat.isPushout_postEquiv hpoCoeq eV
  have hv₁eq : (eV ∘ fun a : Fin L.numV =>
      (⟨q[a.val]'(by omega), hqlt _ (List.getElem_mem _)⟩ : Fin W)) = mH.vMap := by
    funext a
    apply Fin.ext
    have ha : a.val < (q.zip allV).length := by simp [allV, hqlen, hmVlen, hcVlen]; omega
    have hmem := List.getElem_mem ha
    rw [List.getElem_zip] at hmem
    have h1 := hqZip _ hmem
    have h2 : allV[a.val]'(by simp [allV, hmVlen, hcVlen]; omega) = m.vMap[a.val]'(by omega) :=
      List.getElem_append_left (by omega)
    simpa [eV, mH, toColoredHypergraphHom_of_checkColoredHom, h2] using h1
  have hv₂eq : (eV ∘ fun b : Fin C.numV =>
      (⟨q[L.numV + b.val]'(by omega), hqlt _ (List.getElem_mem _)⟩ : Fin W)) = cH.vMap := by
    funext b
    apply Fin.ext
    have hb : L.numV + b.val < (q.zip allV).length := by simp [allV, hqlen, hmVlen, hcVlen]
    have hmem := List.getElem_mem hb
    rw [List.getElem_zip] at hmem
    have h1 := hqZip _ hmem
    have h2 : allV[L.numV + b.val]'(by simp [allV, hmVlen, hcVlen]) =
        cG.vMap[b.val]'(by omega) := by
      rw [List.getElem_append_right (by omega)]
      simp [hmVlen]
    simpa [eV, cH, toColoredHypergraphHom_of_checkColoredHom, h2] using h1
  have hpoV : IsPushout fL fC mH.vMap cH.vMap := by
    rw [← hv₁eq, ← hv₂eq]; exact hpoV0
  have hsqP := coloredIsPushoutSquare_of_vertex_pushout
    (L.toFinHypergraph hL) (C.toFinHypergraph hC) fL fC hfLcol hfCcol
    mH.vMap cH.vMap (G.toFinHypergraph hG).vColor mH.vColor_eq cH.vColor_eq hpoV
  have hallELen : allE.length = L.edges.length + C.edges.length := by
    simp [allE, hmElen, hcElen]
  let eAdd : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E) →
      Fin (G.toFinHypergraph hG).E :=
    Fin.addCases mH.eMap cH.eMap
  have hallEAdd : ∀ x : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E),
      (eAdd x).val = allE.getD x.val G.edges.length := by
    intro x
    refine Fin.addCases (fun a => ?_) (fun b => ?_) x
    · have ha : a.val < L.edges.length := a.isLt
      dsimp only [eAdd]
      rw [Fin.addCases_left, Fin.val_castAdd,
        DPOFlat.getD_eq_getElem allE a.val G.edges.length (by omega),
        List.getElem_append_left (by omega)]
      rfl
    · have hb : b.val < C.edges.length := b.isLt
      dsimp only [eAdd]
      rw [Fin.addCases_right, Fin.val_natAdd,
        DPOFlat.getD_eq_getElem allE ((L.toFinHypergraph hL).E + b.val) G.edges.length
          (by change L.edges.length + b.val < allE.length; omega)]
      have hge : m.eMap.length ≤ (L.toFinHypergraph hL).E + b.val := by
        change m.eMap.length ≤ L.edges.length + b.val; omega
      rw [List.getElem_append_right hge]
      simp [hmElen, cH, toColoredHypergraphHom_of_checkColoredHom, FlatColoredHyp.toFinHypergraph]
  let eEquiv : Fin ((L.toFinHypergraph hL).E + (C.toFinHypergraph hC).E) ≃
      Fin (G.toFinHypergraph hG).E :=
    { toFun := eAdd
      invFun := fun j => ⟨invE.getD j.val allE.length, by
        have hj : j.val < G.edges.length := j.isLt
        have := (heInv j.val (List.mem_range.mpr hj)).1
        change invE.getD j.val allE.length < L.edges.length + C.edges.length; omega⟩
      left_inv := fun x => by
        apply Fin.ext
        change invE.getD (eAdd x).val allE.length = x.val
        rw [hallEAdd x]
        have hx : x.val < allE.length := by
          have : x.val < L.edges.length + C.edges.length := x.isLt; omega
        exact (heFwd x.val (List.mem_range.mpr hx)).2
      right_inv := fun j => by
        apply Fin.ext
        rw [hallEAdd]
        have hj : j.val < G.edges.length := j.isLt
        exact (heInv j.val (List.mem_range.mpr hj)).2 }
  have hqColor : ∀ x : Fin ((L.toFinHypergraph hL).V + (C.toFinHypergraph hC).V),
      (G.toFinHypergraph hG).vColor (Fin.addCases mH.vMap cH.vMap x) =
        ((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).vColor x :=
    fun x => Fin.addCases (motive := fun x =>
      (G.toFinHypergraph hG).vColor (Fin.addCases mH.vMap cH.vMap x) =
        ((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).vColor x)
      (fun a => by simp [Fin.addCases_left, mH.vColor_eq])
      (fun b => by simp [Fin.addCases_right, cH.vColor_eq]) x
  let P := ((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVertices
    (Fin.addCases mH.vMap cH.vMap) (G.toFinHypergraph hG).vColor hqColor
  let iso : ColoredHypergraphIso P (G.toFinHypergraph hG) :=
    { vEquiv := Equiv.refl _
      vColor_eq := fun _ => rfl
      eEquiv := eEquiv
      lbl_eq := fun e => by
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · change (G.toFinHypergraph hG).lbl (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) =
            ColoredFinHypergraph.disjUnionLbl (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁)
          dsimp only [eAdd]
          rw [Fin.addCases_left, ColoredFinHypergraph.disjUnion_lbl_castAdd, mH.lbl_eq]
        · change (G.toFinHypergraph hG).lbl (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) =
            ColoredFinHypergraph.disjUnionLbl (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂)
          dsimp only [eAdd]
          rw [Fin.addCases_right, ColoredFinHypergraph.disjUnion_lbl_natAdd, cH.lbl_eq]
      src_eq := fun e i => by
        revert i
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro i
          change (G.toFinHypergraph hG).src (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) _ =
            Fin.addCases mH.vMap cH.vMap (ColoredFinHypergraph.disjUnionSrc
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁) i)
          conv_rhs => rw [ColoredFinHypergraph.disjUnionSrc_castAdd, Fin.addCases_left,
            ← mH.src_eq, Fin.cast_cast]
          exact ColoredFinHypergraph.src_congr (Fin.addCases_left e₁) _ _ i
        · intro i
          change (G.toFinHypergraph hG).src (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) _ =
            Fin.addCases mH.vMap cH.vMap (ColoredFinHypergraph.disjUnionSrc
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂) i)
          conv_rhs => rw [ColoredFinHypergraph.disjUnionSrc_natAdd, Fin.addCases_right,
            ← cH.src_eq, Fin.cast_cast]
          exact ColoredFinHypergraph.src_congr (Fin.addCases_right e₂) _ _ i
      tgt_eq := fun e j => by
        revert j
        refine Fin.addCases (fun e₁ => ?_) (fun e₂ => ?_) e
        · intro j
          change (G.toFinHypergraph hG).tgt (eAdd (Fin.castAdd (C.toFinHypergraph hC).E e₁)) _ =
            Fin.addCases mH.vMap cH.vMap (ColoredFinHypergraph.disjUnionTgt
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.castAdd (C.toFinHypergraph hC).E e₁) j)
          conv_rhs => rw [ColoredFinHypergraph.disjUnionTgt_castAdd, Fin.addCases_left,
            ← mH.tgt_eq, Fin.cast_cast]
          exact ColoredFinHypergraph.tgt_congr (Fin.addCases_left e₁) _ _ j
        · intro j
          change (G.toFinHypergraph hG).tgt (eAdd (Fin.natAdd (L.toFinHypergraph hL).E e₂)) _ =
            Fin.addCases mH.vMap cH.vMap (ColoredFinHypergraph.disjUnionTgt
              (L.toFinHypergraph hL) (C.toFinHypergraph hC)
              (Fin.natAdd (L.toFinHypergraph hL).E e₂) j)
          conv_rhs => rw [ColoredFinHypergraph.disjUnionTgt_natAdd, Fin.addCases_right,
            ← cH.tgt_eq, Fin.cast_cast]
          exact ColoredFinHypergraph.tgt_congr (Fin.addCases_right e₂) _ _ j }
  have hsqG := coloredIsPushoutSquare_postIso hsqP iso
  have hlEq : ((ColoredFinHypergraph.disjInl (L.toFinHypergraph hL) (C.toFinHypergraph hC)).comp
      (((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVerticesHom
        (Fin.addCases mH.vMap cH.vMap) (G.toFinHypergraph hG).vColor hqColor)).comp
      iso.toHom = mH := by
    apply ColoredHypergraphHom.ext <;> funext x
    · change Fin.addCases mH.vMap cH.vMap (Fin.castAdd (C.toFinHypergraph hC).V x) = mH.vMap x
      exact Fin.addCases_left x
    · change eAdd (Fin.castAdd (C.toFinHypergraph hC).E x) = mH.eMap x
      exact Fin.addCases_left x
  have hrEq : ((ColoredFinHypergraph.disjInr (L.toFinHypergraph hL) (C.toFinHypergraph hC)).comp
      (((L.toFinHypergraph hL).disjUnion (C.toFinHypergraph hC)).mapVerticesHom
        (Fin.addCases mH.vMap cH.vMap) (G.toFinHypergraph hG).vColor hqColor)).comp
      iso.toHom = cH := by
    apply ColoredHypergraphHom.ext <;> funext x
    · change Fin.addCases mH.vMap cH.vMap (Fin.natAdd (L.toFinHypergraph hL).V x) = cH.vMap x
      exact Fin.addCases_right x
    · change eAdd (Fin.natAdd (L.toFinHypergraph hL).E x) = cH.eMap x
      exact Fin.addCases_right x
  rwa [hlEq, hrEq] at hsqG

/-- Kernel-reducible `Bool` check that `step` is a valid colored DPOI rewrite step `G ⇒ H` using
one of `rules` (forward if `step.rev = false`, backward if `step.rev = true`). -/
def checkColoredDPOIStep (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp))
    (G H : FlatColoredHyp) (step : FlatColoredDPOIStepWitness) : Bool :=
  if hidx : step.ruleIdx < rules.length then
    let pair := rules[step.ruleIdx]
    let L := if step.rev then pair.2 else pair.1
    let R := if step.rev then pair.1 else pair.2
    let I_n := L.inL.length + L.outL.length
    (L.inColorsNat == R.inColorsNat) &&
    (L.outColorsNat == R.outColorsNat) &&
    (G.inColorsNat == H.inColorsNat) &&
    (G.outColorsNat == H.outColorsNat) &&
    (step.C.inColorsNat == G.inColorsNat) &&
    (step.C.outColorsNat == G.outColorsNat) &&
    step.C.wf cs &&
    H.wf cs &&
    (step.iC.length == I_n) &&
    step.iC.all (fun v => decide (v < step.C.numV)) &&
    checkColoredDiscretePushout I_n L step.C G (L.inL ++ L.outL) step.iC step.m step.cG &&
    checkColoredDiscretePushout I_n R step.C H (R.inL ++ R.outL) step.iC step.n step.cH &&
    (step.C.inL.zip G.inL).all (fun p => step.cG.vMap.getD p.1 G.numV == p.2) &&
    (step.C.outL.zip G.outL).all (fun p => step.cG.vMap.getD p.1 G.numV == p.2) &&
    (step.C.inL.zip H.inL).all (fun p => step.cH.vMap.getD p.1 H.numV == p.2) &&
    (step.C.outL.zip H.outL).all (fun p => step.cH.vMap.getD p.1 H.numV == p.2)
  else
    false

/-- Kernel-reducible `Bool` check for a multi-step colored DPOI chain `G ⇒* H`. -/
def checkColoredDPOIChain (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp)) :
    FlatColoredHyp → FlatColoredHyp → List FlatColoredDPOIStepWitness → Bool
  | G, H, [] => G == H
  | G, H, [s] => checkColoredDPOIStep cs rules G H s
  | G, H, s :: s' :: rest =>
    checkColoredDPOIStep cs rules G s.next s &&
      checkColoredDPOIChain cs rules s.next H (s' :: rest)

theorem checkColoredDPOIStep_inColorsNat {cs : ColoredFlatSig}
    {rules : List (FlatColoredHyp × FlatColoredHyp)} {G H : FlatColoredHyp}
    {step : FlatColoredDPOIStepWitness} (h : checkColoredDPOIStep cs rules G H step = true) :
    G.inColorsNat = H.inColorsNat := by
  unfold checkColoredDPOIStep at h
  by_cases hidx : step.ruleIdx < rules.length
  · simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  · simp only [hidx, ↓reduceDIte, Bool.false_eq_true] at h

theorem checkColoredDPOIStep_outColorsNat {cs : ColoredFlatSig}
    {rules : List (FlatColoredHyp × FlatColoredHyp)} {G H : FlatColoredHyp}
    {step : FlatColoredDPOIStepWitness} (h : checkColoredDPOIStep cs rules G H step = true) :
    G.outColorsNat = H.outColorsNat := by
  unfold checkColoredDPOIStep at h
  by_cases hidx : step.ruleIdx < rules.length
  · simp only [hidx, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
  · simp only [hidx, ↓reduceDIte, Bool.false_eq_true] at h

theorem checkColoredDPOIChain_inColorsNat {cs : ColoredFlatSig}
    {rules : List (FlatColoredHyp × FlatColoredHyp)} :
    ∀ (steps : List FlatColoredDPOIStepWitness) {G H : FlatColoredHyp},
      checkColoredDPOIChain cs rules G H steps = true → G.inColorsNat = H.inColorsNat
  | [], _, _, h => by simp only [checkColoredDPOIChain, beq_iff_eq] at h; subst h; rfl
  | [_], _, _, h => checkColoredDPOIStep_inColorsNat h
  | _ :: _ :: _, _, _, h => by
    simp only [checkColoredDPOIChain, Bool.and_eq_true] at h
    exact (checkColoredDPOIStep_inColorsNat h.1).trans (checkColoredDPOIChain_inColorsNat _ h.2)

theorem checkColoredDPOIChain_outColorsNat {cs : ColoredFlatSig}
    {rules : List (FlatColoredHyp × FlatColoredHyp)} :
    ∀ (steps : List FlatColoredDPOIStepWitness) {G H : FlatColoredHyp},
      checkColoredDPOIChain cs rules G H steps = true → G.outColorsNat = H.outColorsNat
  | [], _, _, h => by simp only [checkColoredDPOIChain, beq_iff_eq] at h; subst h; rfl
  | [_], _, _, h => checkColoredDPOIStep_outColorsNat h
  | _ :: _ :: _, _, _, h => by
    simp only [checkColoredDPOIChain, Bool.and_eq_true] at h
    exact (checkColoredDPOIStep_outColorsNat h.1).trans (checkColoredDPOIChain_outColorsNat _ h.2)

/-- Build the bidirectional `Set (ColoredDPORule cs.toColoredSig)` associated with a validated
list of flat colored rule pairs. -/
def flatColoredRuleSet {cs : ColoredFlatSig} (rules : List (FlatColoredHyp × FlatColoredHyp))
    (hrules : ∀ p ∈ rules,
      p.1.Valid cs ∧ p.2.Valid cs ∧
      p.1.inColorsNat = p.2.inColorsNat ∧ p.1.outColorsNat = p.2.outColorsNat) :
    Set (ColoredDPORule cs.toColoredSig) :=
  { r | ∃ (i : Fin rules.length) (rev : Bool),
      let p := rules[i.val]
      let hp := hrules p (List.getElem_mem _)
      if rev then
        r = { dom := p.2.inColors cs hp.2.1
              cod := p.2.outColors cs hp.2.1
              lhs := p.2.toRawValid hp.2.1
              rhs := p.1.toRawAt
                (hp.2.2.1.trans (toFinList_map_val _ _).symm)
                (hp.2.2.2.trans (toFinList_map_val _ _).symm) hp.1 }
      else
        r = { dom := p.1.inColors cs hp.1
              cod := p.1.outColors cs hp.1
              lhs := p.1.toRawValid hp.1
              rhs := p.2.toRawAt
                (hp.2.2.1.symm.trans (toFinList_map_val _ _).symm)
                (hp.2.2.2.symm.trans (toFinList_map_val _ _).symm) hp.2.1 } }

private theorem coloredBoundary_eq_append {cs : ColoredFlatSig}
    {dom cod : List (Fin cs.numColors)} (X : FlatColoredHyp)
    (hdom : X.inColorsNat = dom.map Fin.val) (hcod : X.outColorsNat = cod.map Fin.val)
    (hX : X.Valid cs) :
    (X.toRawAt hdom hcod hX).boundary =
      fun x : Fin (dom ++ cod).length =>
        have hx' : x.val < (X.inL ++ X.outL).length := by
          have h1 := congrArg List.length hdom
          have h2 := congrArg List.length hcod
          simp only [FlatColoredHyp.inColorsNat, FlatColoredHyp.outColorsNat, List.length_map]
            at h1 h2
          have hx := x.isLt
          simp only [List.length_append] at hx ⊢; omega
        ⟨(X.inL ++ X.outL)[x.val]'hx',
         by
          have hmem : (X.inL ++ X.outL)[x.val]'hx' ∈ X.inL ++ X.outL := List.getElem_mem hx'
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hX.inL_lt _ h1
          · exact hX.outL_lt _ h2⟩ := by
  funext x
  apply Fin.ext
  have hin : X.inL.length = dom.length := by
    have := congrArg List.length hdom
    simpa [FlatColoredHyp.inColorsNat] using this
  unfold ColoredRawOpenHypergraph.boundary
  dsimp only [Function.comp_apply]
  generalize hy : Fin.cast List.length_append x = y
  have hxy : x.val = y.val := by rw [← hy]; rfl
  revert hxy
  refine Fin.addCases (fun a => ?_) (fun b => ?_) y
  · intro hxy
    rw [Fin.addCases_left]
    simp only [Fin.val_castAdd] at hxy
    simp only [FlatColoredHyp.toRawAt, hxy]
    rw [List.getElem_append_left (by omega)]
  · intro hxy
    rw [Fin.addCases_right]
    simp only [Fin.val_natAdd] at hxy
    simp only [FlatColoredHyp.toRawAt, hxy]
    rw [List.getElem_append_right (by omega)]
    simp [hin]

private theorem mem_flatColoredRuleSet {cs : ColoredFlatSig}
    {rules : List (FlatColoredHyp × FlatColoredHyp)}
    (hrules : ∀ p ∈ rules,
      p.1.Valid cs ∧ p.2.Valid cs ∧
      p.1.inColorsNat = p.2.inColorsNat ∧ p.1.outColorsNat = p.2.outColorsNat)
    (i : Fin rules.length) (rev : Bool)
    (hL : (if rev then rules[i.val].2 else rules[i.val].1).Valid cs)
    (hR : (if rev then rules[i.val].1 else rules[i.val].2).Valid cs)
    (hIn : (if rev then rules[i.val].1 else rules[i.val].2).inColorsNat =
      ((if rev then rules[i.val].2 else rules[i.val].1).inColors cs hL).map Fin.val)
    (hOut : (if rev then rules[i.val].1 else rules[i.val].2).outColorsNat =
      ((if rev then rules[i.val].2 else rules[i.val].1).outColors cs hL).map Fin.val) :
    ({ dom := (if rev then rules[i.val].2 else rules[i.val].1).inColors cs hL
       cod := (if rev then rules[i.val].2 else rules[i.val].1).outColors cs hL
       lhs := (if rev then rules[i.val].2 else rules[i.val].1).toRawValid hL
       rhs := (if rev then rules[i.val].1 else rules[i.val].2).toRawAt hIn hOut hR } :
      ColoredDPORule cs.toColoredSig) ∈ flatColoredRuleSet rules hrules := by
  refine ⟨i, rev, ?_⟩
  cases rev <;> rfl

/-- Soundness of `checkColoredDPOIStep`: produces a `ColoredDPOIStepOnSet` witness. -/
theorem checkColoredDPOIStep_sound {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    {rules : List (FlatColoredHyp × FlatColoredHyp)}
    (hrules : ∀ p ∈ rules,
      p.1.Valid cs ∧ p.2.Valid cs ∧
      p.1.inColorsNat = p.2.inColorsNat ∧ p.1.outColorsNat = p.2.outColorsNat)
    {G H : FlatColoredHyp} {step : FlatColoredDPOIStepWitness}
    (hdomG : G.inColorsNat = dom.map Fin.val) (hcodG : G.outColorsNat = cod.map Fin.val)
    (hG : G.Valid cs)
    (hstep : checkColoredDPOIStep cs rules G H step = true) :
    ∃ (hdomH : H.inColorsNat = dom.map Fin.val) (hcodH : H.outColorsNat = cod.map Fin.val)
      (hH : H.Valid cs),
      ColoredDPOIStepOnSet (flatColoredRuleSet rules hrules)
        (G.toRawAt hdomG hcodG hG) (H.toRawAt hdomH hcodH hH) := by
  unfold checkColoredDPOIStep at hstep
  by_cases hidx : step.ruleIdx < rules.length
  · simp only [hidx, ↓reduceDIte] at hstep
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hstep
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLRin, hLRout⟩, hGHin⟩, hGHout⟩, hCin⟩, hCout⟩,
      hCwf⟩, hHwf⟩, hiClen⟩, hiClt⟩, hpoL⟩, hpoR⟩,
      hCGL⟩, hCGR⟩, hCHL⟩, hCHR⟩ := hstep
    have hC := FlatColoredHyp.valid_of_wf hCwf
    have hH := FlatColoredHyp.valid_of_wf hHwf
    have hdomH : H.inColorsNat = dom.map Fin.val := hGHin.symm.trans hdomG
    have hcodH : H.outColorsNat = cod.map Fin.val := hGHout.symm.trans hcodG
    have hdomC : step.C.inColorsNat = dom.map Fin.val := hCin.trans hdomG
    have hcodC : step.C.outColorsNat = cod.map Fin.val := hCout.trans hcodG
    refine ⟨hdomH, hcodH, hH, ?_⟩
    set pair := rules[step.ruleIdx]
    have hpair := hrules pair (List.getElem_mem _)
    set L := if step.rev then pair.2 else pair.1
    set R := if step.rev then pair.1 else pair.2
    have hLvalid : L.Valid cs := by
      dsimp only [L]; split_ifs
      · exact hpair.2.1
      · exact hpair.1
    have hRvalid : R.Valid cs := by
      dsimp only [R]; split_ifs
      · exact hpair.1
      · exact hpair.2.1
    have hLdom : L.inColorsNat = (L.inColors cs hLvalid).map Fin.val :=
      (toFinList_map_val _ _).symm
    have hLcod : L.outColorsNat = (L.outColors cs hLvalid).map Fin.val :=
      (toFinList_map_val _ _).symm
    have hRdom : R.inColorsNat = (L.inColors cs hLvalid).map Fin.val :=
      hLRin.symm.trans hLdom
    have hRcod : R.outColorsNat = (L.outColors cs hLvalid).map Fin.val :=
      hLRout.symm.trans hLcod
    let rule : ColoredDPORule cs.toColoredSig :=
      { dom := L.inColors cs hLvalid
        cod := L.outColors cs hLvalid
        lhs := L.toRawValid hLvalid
        rhs := R.toRawAt hRdom hRcod hRvalid }
    have hruleMem : rule ∈ flatColoredRuleSet rules hrules :=
      mem_flatColoredRuleSet hrules ⟨step.ruleIdx, hidx⟩ step.rev hLvalid hRvalid hRdom hRcod
    have hmL_chk : checkColoredHom L G step.m = true := by
      unfold checkColoredDiscretePushout at hpoL; simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.1.1
    have hcL_chk : checkColoredHom step.C G step.cG = true := by
      unfold checkColoredDiscretePushout at hpoL; simp only [Bool.and_eq_true] at hpoL
      exact hpoL.1.1.1.1.1.1.2
    have hmR_chk : checkColoredHom R H step.n = true := by
      unfold checkColoredDiscretePushout at hpoR; simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.1.1
    have hcR_chk : checkColoredHom step.C H step.cH = true := by
      unfold checkColoredDiscretePushout at hpoR; simp only [Bool.and_eq_true] at hpoR
      exact hpoR.1.1.1.1.1.1.2
    have hpoL_col : ∀ p ∈ (L.inL ++ L.outL).zip step.iC,
        L.vColor.getD p.1 0 = step.C.vColor.getD p.2 0 := by
      unfold checkColoredDiscretePushout at hpoL
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hpoL
      exact hpoL.1.2
    have hInLlen : L.inL.length = rule.dom.length := by
      simp [rule, FlatColoredHyp.inColors, FlatColoredHyp.inColorsNat, toFinList_length]
    have hOutLlen : L.outL.length = rule.cod.length := by
      simp [rule, FlatColoredHyp.outColors, FlatColoredHyp.outColorsNat, toFinList_length]
    have hInRlen : R.inL.length = rule.dom.length := by
      have := congrArg List.length hRdom
      simp only [FlatColoredHyp.inColorsNat, List.length_map] at this
      exact this
    have hOutRlen : R.outL.length = rule.cod.length := by
      have := congrArg List.length hRcod
      simp only [FlatColoredHyp.outColorsNat, List.length_map] at this
      exact this
    have hIlen : L.inL.length + L.outL.length = (rule.dom ++ rule.cod).length := by
      simp [hInLlen, hOutLlen]
    have hiLlt : ∀ v ∈ L.inL ++ L.outL, v < L.numV := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hLvalid.inL_lt v h1
      · exact hLvalid.outL_lt v h2
    have hiRlt : ∀ v ∈ R.inL ++ R.outL, v < R.numV := fun v hv => by
      rcases List.mem_append.mp hv with h1 | h2
      · exact hRvalid.inL_lt v h1
      · exact hRvalid.outL_lt v h2
    have hbdryL := coloredBoundary_eq_append L hLdom hLcod hLvalid
    have hbdryR := coloredBoundary_eq_append R hRdom hRcod hRvalid
    have hxL : ∀ x : Fin (rule.dom ++ rule.cod).length, x.val < (L.inL ++ L.outL).length := by
      intro x; have hx := x.isLt; simp only [List.length_append] at hx ⊢; omega
    have hxR : ∀ x : Fin (rule.dom ++ rule.cod).length, x.val < (R.inL ++ R.outL).length := by
      intro x; have hx := x.isLt; simp only [List.length_append] at hx ⊢; omega
    have hxC : ∀ x : Fin (rule.dom ++ rule.cod).length, x.val < step.iC.length := by
      intro x; have hx := x.isLt; simp only [List.length_append] at hx; omega
    have hfLcol : ∀ x : Fin (rule.dom ++ rule.cod).length,
        (L.toFinHypergraph hLvalid).vColor
          ⟨(L.inL ++ L.outL)[x.val]'(hxL x), hiLlt _ (List.getElem_mem _)⟩ =
          (rule.dom ++ rule.cod)[x] := by
      intro x
      have h := (L.toRawAt hLdom hLcod hLvalid).boundary_color x
      rw [hbdryL] at h
      exact h
    have hfRcol : ∀ x : Fin (rule.dom ++ rule.cod).length,
        (R.toFinHypergraph hRvalid).vColor
          ⟨(R.inL ++ R.outL)[x.val]'(hxR x), hiRlt _ (List.getElem_mem _)⟩ =
          (rule.dom ++ rule.cod)[x] := by
      intro x
      have h := (R.toRawAt hRdom hRcod hRvalid).boundary_color x
      rw [hbdryR] at h
      exact h
    have hfCcol : ∀ x : Fin (rule.dom ++ rule.cod).length,
        (step.C.toFinHypergraph hC).vColor
          ⟨step.iC[x.val]'(hxC x), hiClt _ (List.getElem_mem _)⟩ =
          (rule.dom ++ rule.cod)[x] := by
      intro x
      have hx : x.val < ((L.inL ++ L.outL).zip step.iC).length := by
        have := hxL x; have := hxC x; simp [List.length_zip]; omega
      have hmem := List.getElem_mem hx
      rw [List.getElem_zip] at hmem
      have hcol := hpoL_col _ hmem
      have hvLlt : (L.inL ++ L.outL)[x.val]'(hxL x) < L.vColor.length :=
        hLvalid.vColor_len.symm ▸ hiLlt _ (List.getElem_mem _)
      have hvClt : step.iC[x.val]'(hxC x) < step.C.vColor.length :=
        hC.vColor_len.symm ▸ hiClt _ (List.getElem_mem _)
      rw [DPOFlat.getD_eq_getElem L.vColor _ 0 hvLlt,
        DPOFlat.getD_eq_getElem step.C.vColor _ 0 hvClt] at hcol
      apply Fin.ext
      exact hcol.symm.trans (congrArg Fin.val (hfLcol x))
    have hpoL' : checkColoredDiscretePushout (rule.dom ++ rule.cod).length
        L step.C G (L.inL ++ L.outL) step.iC step.m step.cG = true := by
      rwa [← hIlen]
    have hpoR' : checkColoredDiscretePushout (rule.dom ++ rule.cod).length
        R step.C H (R.inL ++ R.outL) step.iC step.n step.cH = true := by
      rwa [← hIlen]
    have hpoL_sq := coloredIsPushoutSquare_of_checkColoredDiscretePushout hLvalid hC hG hpoL'
      (by simp [hInLlen, hOutLlen]) (by omega) hiLlt hiClt hfLcol hfCcol hmL_chk hcL_chk
    have hpoR_sq := coloredIsPushoutSquare_of_checkColoredDiscretePushout hRvalid hC hH hpoR'
      (by simp [hInRlen, hOutRlen]) (by omega) hiRlt hiClt hfRcol hfCcol hmR_chk hcR_chk
    have hcGvLen : step.cG.vMap.length = step.C.numV := by
      simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hcL_chk; exact hcL_chk.1.1.1.1.1
    have hcHvLen : step.cH.vMap.length = step.C.numV := by
      simp only [checkColoredHom, Bool.and_eq_true, beq_iff_eq] at hcR_chk; exact hcR_chk.1.1.1.1.1
    have hCinLen : step.C.inL.length = dom.length := by
      have := congrArg List.length hdomC; simpa [FlatColoredHyp.inColorsNat] using this
    have hCoutLen : step.C.outL.length = cod.length := by
      have := congrArg List.length hcodC; simpa [FlatColoredHyp.outColorsNat] using this
    have hGinLen : G.inL.length = dom.length := by
      have := congrArg List.length hdomG; simpa [FlatColoredHyp.inColorsNat] using this
    have hGoutLen : G.outL.length = cod.length := by
      have := congrArg List.length hcodG; simpa [FlatColoredHyp.outColorsNat] using this
    have hHinLen : H.inL.length = dom.length := by
      have := congrArg List.length hdomH; simpa [FlatColoredHyp.inColorsNat] using this
    have hHoutLen : H.outL.length = cod.length := by
      have := congrArg List.length hcodH; simpa [FlatColoredHyp.outColorsNat] using this
    refine ⟨rule, hruleMem, ⟨{
      C_ctx := step.C.toFinHypergraph hC
      iC := fun x => ⟨step.iC[x.val]'(hxC x), hiClt _ (List.getElem_mem _)⟩
      iC_color := hfCcol
      jC_left := (step.C.toRawAt hdomC hcodC hC).left
      jC_left_color := (step.C.toRawAt hdomC hcodC hC).left_color
      jC_right := (step.C.toRawAt hdomC hcodC hC).right
      jC_right_color := (step.C.toRawAt hdomC hcodC hC).right_color
      mL := toColoredHypergraphHom_of_checkColoredHom hmL_chk hLvalid hG
      cL := toColoredHypergraphHom_of_checkColoredHom hcL_chk hC hG
      mR := toColoredHypergraphHom_of_checkColoredHom hmR_chk hRvalid hH
      cR := toColoredHypergraphHom_of_checkColoredHom hcR_chk hC hH
      leftPushout := by
        have hdh : ColoredFinHypergraph.discreteHom rule.lhs.boundary rule.lhs.boundary_color =
            ColoredFinHypergraph.discreteHom
              (fun x : Fin (rule.dom ++ rule.cod).length =>
                (⟨(L.inL ++ L.outL)[x.val]'(hxL x),
                  hiLlt _ (List.getElem_mem _)⟩ : Fin (L.toFinHypergraph hLvalid).V)) hfLcol := by
          apply ColoredHypergraphHom.ext
          · exact hbdryL
          · funext e; exact e.elim0
        exact hdh.symm ▸ hpoL_sq
      rightPushout := by
        have hdh : ColoredFinHypergraph.discreteHom rule.rhs.boundary rule.rhs.boundary_color =
            ColoredFinHypergraph.discreteHom
              (fun x : Fin (rule.dom ++ rule.cod).length =>
                (⟨(R.inL ++ R.outL)[x.val]'(hxR x),
                  hiRlt _ (List.getElem_mem _)⟩ : Fin (R.toFinHypergraph hRvalid).V)) hfRcol := by
          apply ColoredHypergraphHom.ext
          · exact hbdryR
          · funext e; exact e.elim0
        exact hdh.symm ▸ hpoR_sq
      left_outer_L := fun x => by
        apply Fin.ext
        have hx : x.val < (step.C.inL.zip G.inL).length := by
          simp [hCinLen, hGinLen]
        have hmem := List.getElem_mem hx
        rw [List.getElem_zip] at hmem
        have h1 := hCGL _ hmem
        have hv : step.C.inL[x.val]'(by omega) < step.C.numV :=
          hC.inL_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cG.vMap _ G.numV (by omega)] at h1
        exact h1
      right_outer_L := fun y => by
        apply Fin.ext
        have hy : y.val < (step.C.outL.zip G.outL).length := by
          simp [hCoutLen, hGoutLen]
        have hmem := List.getElem_mem hy
        rw [List.getElem_zip] at hmem
        have h1 := hCGR _ hmem
        have hv : step.C.outL[y.val]'(by omega) < step.C.numV :=
          hC.outL_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cG.vMap _ G.numV (by omega)] at h1
        exact h1
      left_outer_R := fun x => by
        apply Fin.ext
        have hx : x.val < (step.C.inL.zip H.inL).length := by
          simp [hCinLen, hHinLen]
        have hmem := List.getElem_mem hx
        rw [List.getElem_zip] at hmem
        have h1 := hCHL _ hmem
        have hv : step.C.inL[x.val]'(by omega) < step.C.numV :=
          hC.inL_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cH.vMap _ H.numV (by omega)] at h1
        exact h1
      right_outer_R := fun y => by
        apply Fin.ext
        have hy : y.val < (step.C.outL.zip H.outL).length := by
          simp [hCoutLen, hHoutLen]
        have hmem := List.getElem_mem hy
        rw [List.getElem_zip] at hmem
        have h1 := hCHR _ hmem
        have hv : step.C.outL[y.val]'(by omega) < step.C.numV :=
          hC.outL_lt _ (List.getElem_mem _)
        rw [DPOFlat.getD_eq_getElem step.cH.vMap _ H.numV (by omega)] at h1
        exact h1 }⟩⟩
  · simp only [hidx, ↓reduceDIte, Bool.false_eq_true] at hstep

/-- Soundness of `checkColoredDPOIChain`: connects a verified witness chain directly to
`ColoredDPOIStar`. -/
theorem checkColoredDPOIChain_sound {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    {rules : List (FlatColoredHyp × FlatColoredHyp)}
    (hrules : ∀ p ∈ rules,
      p.1.Valid cs ∧ p.2.Valid cs ∧
      p.1.inColorsNat = p.2.inColorsNat ∧ p.1.outColorsNat = p.2.outColorsNat) :
    ∀ (steps : List FlatColoredDPOIStepWitness) {G H : FlatColoredHyp}
      (hdomG : G.inColorsNat = dom.map Fin.val) (hcodG : G.outColorsNat = cod.map Fin.val)
      (hG : G.Valid cs)
      (hdomH : H.inColorsNat = dom.map Fin.val) (hcodH : H.outColorsNat = cod.map Fin.val)
      (hH : H.Valid cs),
      checkColoredDPOIChain cs rules G H steps = true →
      ColoredDPOIStar (flatColoredRuleSet rules hrules)
        (G.toRawAt hdomG hcodG hG) (H.toRawAt hdomH hcodH hH)
  | [], G, H, hdomG, hcodG, hG, hdomH, hcodH, hH, hchk => by
    simp only [checkColoredDPOIChain, beq_iff_eq] at hchk
    subst hchk
    exact Relation.ReflTransGen.refl
  | [s], G, H, hdomG, hcodG, hG, hdomH, hcodH, hH, hchk => by
    obtain ⟨_, _, _, hstep⟩ := checkColoredDPOIStep_sound hrules hdomG hcodG hG hchk
    exact Relation.ReflTransGen.single hstep
  | s :: s' :: rest, G, H, hdomG, hcodG, hG, hdomH, hcodH, hH, hchk => by
    simp only [checkColoredDPOIChain, Bool.and_eq_true] at hchk
    obtain ⟨hdomN, hcodN, hN, hstep⟩ := checkColoredDPOIStep_sound hrules hdomG hcodG hG hchk.1
    have hrest :=
      checkColoredDPOIChain_sound hrules (s' :: rest) hdomN hcodN hN hdomH hcodH hH hchk.2
    exact Relation.ReflTransGen.head hstep hrest

/-! ### Reified `ColoredHypExpr` AST and Top-Level Soundness Theorems -/

/-- Reified syntax tree for colored (thick-wire) PROP + Frobenius + generator diagrams. -/
inductive ColoredHypExpr (cs : ColoredFlatSig) :
    List (Fin cs.numColors) → List (Fin cs.numColors) → Type
  | id (c : Fin cs.numColors) : ColoredHypExpr cs [c] [c]
  | idList (cols : List (Fin cs.numColors)) : ColoredHypExpr cs cols cols
  | braid (c₁ c₂ : Fin cs.numColors) : ColoredHypExpr cs [c₁, c₂] [c₂, c₁]
  | braidList (cols₁ cols₂ : List (Fin cs.numColors)) :
      ColoredHypExpr cs (cols₁ ++ cols₂) (cols₂ ++ cols₁)
  | thickMul (c : Fin cs.numColors) : ColoredHypExpr cs [c, c] [c]
  | thickUnit (c : Fin cs.numColors) : ColoredHypExpr cs [] [c]
  | thickComul (c : Fin cs.numColors) : ColoredHypExpr cs [c] [c, c]
  | thickCounit (c : Fin cs.numColors) : ColoredHypExpr cs [c] []
  | cup (c : Fin cs.numColors) : ColoredHypExpr cs [] [c, c]
  | cap (c : Fin cs.numColors) : ColoredHypExpr cs [c, c] []
  | gen {dom cod : List (Fin cs.numColors)} (g : cs.toColoredSig.Gen dom cod) :
      ColoredHypExpr cs dom cod
  | tensor {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
      (f : ColoredHypExpr cs dom₁ cod₁) (g : ColoredHypExpr cs dom₂ cod₂) :
      ColoredHypExpr cs (dom₁ ++ dom₂) (cod₁ ++ cod₂)
  | comp {dom mid cod : List (Fin cs.numColors)}
      (f : ColoredHypExpr cs dom mid) (g : ColoredHypExpr cs mid cod) :
      ColoredHypExpr cs dom cod
  | cast {dom₁ dom₂ cod₁ cod₂ : List (Fin cs.numColors)}
      (hd : dom₁ = dom₂) (hc : cod₁ = cod₂) (f : ColoredHypExpr cs dom₁ cod₁) :
      ColoredHypExpr cs dom₂ cod₂

/-- A reified colored rewrite rule `(lhs, rhs)` of common colored boundaries `(dom, cod)`. -/
structure ReifiedColoredRule (cs : ColoredFlatSig) where
  dom : List (Fin cs.numColors)
  cod : List (Fin cs.numColors)
  lhs : ColoredHypExpr cs dom cod
  rhs : ColoredHypExpr cs dom cod

namespace ColoredHypExpr

/-- Interpret a `ColoredHypExpr cs dom cod` in any PROP `P` equipped with
`F : SpecialCommFrobInPROP P`, wire-width map `W : Fin cs.numColors → ℕ`, and colored generator
interpretation `interp`. -/
def denote {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod)) :
    {dom cod : List (Fin cs.numColors)} → ColoredHypExpr cs dom cod →
      P.Hom (sumWidths W dom) (sumWidths W cod)
  | _, _, .id c => P.id (W c)
  | _, _, .idList cols => P.id (sumWidths W cols)
  | _, _, .braid c₁ c₂ => P.braid (W c₁) (W c₂)
  | _, _, .braidList cols₁ cols₂ =>
    homCast (sumWidths_append W cols₁ cols₂).symm (sumWidths_append W cols₂ cols₁).symm
      (P.braid (sumWidths W cols₁) (sumWidths W cols₂))
  | _, _, .thickMul c => F.thickMul (W c)
  | _, _, .thickUnit c => F.thickUnit (W c)
  | _, _, .thickComul c => F.thickComul (W c)
  | _, _, .thickCounit c => F.thickCounit (W c)
  | _, _, .cup c => @SelfDualPROP.cupN P F.toSelfDualPROP (W c)
  | _, _, .cap c => @SelfDualPROP.capN P F.toSelfDualPROP (W c)
  | _, _, .gen g => interp g
  | _, _, .tensor (dom₁ := dom₁) (cod₁ := cod₁) (dom₂ := dom₂) (cod₂ := cod₂) f g =>
    homCast (sumWidths_append W dom₁ dom₂).symm (sumWidths_append W cod₁ cod₂).symm
      (P.tensor (f.denote F W interp) (g.denote F W interp))
  | _, _, .comp f g => P.comp (f.denote F W interp) (g.denote F W interp)
  | _, _, .cast hd hc f =>
    homCast (congrArg (sumWidths W) hd) (congrArg (sumWidths W) hc) (f.denote F W interp)

/-- Fast computable evaluator `ColoredHypExpr cs dom cod → FlatColoredHyp`. -/
def toFlat {cs : ColoredFlatSig} :
    {dom cod : List (Fin cs.numColors)} → ColoredHypExpr cs dom cod → FlatColoredHyp
  | _, _, .id c => FlatColoredHyp.idHyp c.val
  | _, _, .idList cols => FlatColoredHyp.idListHyp (cols.map Fin.val)
  | _, _, .braid c₁ c₂ => FlatColoredHyp.braidHyp c₁.val c₂.val
  | _, _, .braidList cols₁ cols₂ =>
    FlatColoredHyp.braidListHyp (cols₁.map Fin.val) (cols₂.map Fin.val)
  | _, _, .thickMul c => FlatColoredHyp.thickMulHyp c.val
  | _, _, .thickUnit c => FlatColoredHyp.thickUnitHyp c.val
  | _, _, .thickComul c => FlatColoredHyp.thickComulHyp c.val
  | _, _, .thickCounit c => FlatColoredHyp.thickCounitHyp c.val
  | _, _, .cup c => FlatColoredHyp.cupHyp c.val
  | _, _, .cap c => FlatColoredHyp.capHyp c.val
  | _, _, .gen g => FlatColoredHyp.genHyp cs g.1.val
  | _, _, .tensor f g => FlatColoredHyp.tensorHyp f.toFlat g.toFlat
  | _, _, .comp f g => FlatColoredHyp.compHyp f.toFlat g.toFlat
  | _, _, .cast _ _ f => f.toFlat

/-- Alias matching `HypExpr.eval` / `PhaseHypExpr.eval`. -/
abbrev eval {cs : ColoredFlatSig} {dom cod : List (Fin cs.numColors)}
    (e : ColoredHypExpr cs dom cod) : FlatColoredHyp :=
  e.toFlat

/-- Every `ColoredHypExpr.toFlat` is well-formed and denotes the same morphism via
`evalColored F W interp`. -/
theorem toFlat_valid_and_denote {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod)) :
    ∀ {dom cod : List (Fin cs.numColors)} (e : ColoredHypExpr cs dom cod),
      ∃ (hdom : e.toFlat.inColorsNat = dom.map Fin.val)
        (hcod : e.toFlat.outColorsNat = cod.map Fin.val)
        (h : e.toFlat.Valid cs),
        e.denote F W interp = evalColored F W interp (e.toFlat.toRawAt hdom hcod h)
  | _, _, .id c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_idHyp cs c,
      (FlatColoredHyp.evalColored_idHyp F W interp c).symm⟩
  | _, _, .idList cols =>
    ⟨FlatColoredHyp.inColorsNat_idListHyp cols, FlatColoredHyp.outColorsNat_idListHyp cols,
      FlatColoredHyp.valid_idListHyp cs cols,
      (FlatColoredHyp.evalColored_idListHyp F W interp cols).symm⟩
  | _, _, .braid c₁ c₂ =>
    ⟨rfl, rfl, FlatColoredHyp.valid_braidHyp cs c₁ c₂,
      (FlatColoredHyp.evalColored_braidHyp F W interp c₁ c₂).symm⟩
  | _, _, .braidList cols₁ cols₂ =>
    ⟨FlatColoredHyp.inColorsNat_braidListHyp cols₁ cols₂,
      FlatColoredHyp.outColorsNat_braidListHyp cols₁ cols₂,
      FlatColoredHyp.valid_braidListHyp cs cols₁ cols₂,
      (FlatColoredHyp.evalColored_braidListHyp F W interp cols₁ cols₂).symm⟩
  | _, _, .thickMul c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 2 1,
      (FlatColoredHyp.evalColored_thickMulHyp F W interp c).symm⟩
  | _, _, .thickUnit c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 0 1,
      (FlatColoredHyp.evalColored_thickUnitHyp F W interp c).symm⟩
  | _, _, .thickComul c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 1 2,
      (FlatColoredHyp.evalColored_thickComulHyp F W interp c).symm⟩
  | _, _, .thickCounit c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 1 0,
      (FlatColoredHyp.evalColored_thickCounitHyp F W interp c).symm⟩
  | _, _, .cup c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 0 2,
      (FlatColoredHyp.evalColored_cupHyp F W interp c).symm⟩
  | _, _, .cap c =>
    ⟨rfl, rfl, FlatColoredHyp.valid_thickSpiderHyp cs c 2 0,
      (FlatColoredHyp.evalColored_capHyp F W interp c).symm⟩
  | _, _, .gen g =>
    ⟨FlatColoredHyp.inColorsNat_genHyp g, FlatColoredHyp.outColorsNat_genHyp g,
      FlatColoredHyp.valid_genHyp g,
      (FlatColoredHyp.evalColored_genHyp F W interp g).symm⟩
  | _, _, .tensor (dom₁ := dom₁) (cod₁ := cod₁) (dom₂ := dom₂) (cod₂ := cod₂) f g => by
    dsimp only [denote, toFlat]
    obtain ⟨hdom₁, hcod₁, hf, hdf⟩ := toFlat_valid_and_denote F W interp f
    obtain ⟨hdom₂, hcod₂, hg, hdg⟩ := toFlat_valid_and_denote F W interp g
    refine ⟨by rw [FlatColoredHyp.inColorsNat_tensorHyp hf hg, hdom₁, hdom₂, List.map_append],
      by rw [FlatColoredHyp.outColorsNat_tensorHyp hf hg, hcod₁, hcod₂, List.map_append],
      FlatColoredHyp.valid_tensorHyp hf hg, ?_⟩
    rw [hdf, hdg]
    exact (FlatColoredHyp.evalColored_tensorHyp F W interp hdom₁ hcod₁ hf hdom₂ hcod₂ hg).symm
  | _, _, .comp f g => by
    dsimp only [denote, toFlat]
    obtain ⟨hdom₁, hmid₁, hf, hdf⟩ := toFlat_valid_and_denote F W interp f
    obtain ⟨hmid₂, hcod₂, hg, hdg⟩ := toFlat_valid_and_denote F W interp g
    obtain ⟨hdomC, hcodC, hcomp, hev⟩ :=
      FlatColoredHyp.valid_and_evalColored_compHyp F W interp hdom₁ hmid₁ hf hmid₂ hcod₂ hg
    exact ⟨hdomC, hcodC, hcomp, by rw [hdf, hdg, ← hev]⟩
  | _, _, .cast hd hc f => by
    subst hd; subst hc
    exact toFlat_valid_and_denote F W interp f

/-- **Colored Hypergraph Isomorphism Soundness** (zero `native_decide`): if
`checkColoredIso cs e₁.toFlat e₂.toFlat w` reduces to `true` in the kernel, then
`e₁.denote F W interp = e₂.denote F W interp`. -/
theorem sound_iso {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} (e₁ e₂ : ColoredHypExpr cs dom cod)
    (w : FlatColoredIsoWitness) (hiso : checkColoredIso cs e₁.toFlat e₂.toFlat w = true) :
    e₁.denote F W interp = e₂.denote F W interp := by
  obtain ⟨hdom₁, hcod₁, h₁, hd₁⟩ := toFlat_valid_and_denote F W interp e₁
  obtain ⟨hdom₂, hcod₂, h₂, hd₂⟩ := toFlat_valid_and_denote F W interp e₂
  rw [hd₁, hd₂]
  exact evalColored_eq_of_checkColoredIso F W interp hdom₁ hcod₁ h₁ hdom₂ hcod₂ h₂ hiso

/-- Inductive witness that every reified colored rule in a list holds in `(P, F, W, interp)`. -/
inductive ColoredRulesHold {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod)) :
    List (ReifiedColoredRule cs) → Prop
  | nil : ColoredRulesHold F W (@interp) []
  | cons {r : ReifiedColoredRule cs} {rs : List (ReifiedColoredRule cs)}
      (h : r.lhs.denote F W (@interp) = r.rhs.denote F W (@interp))
      (rest : ColoredRulesHold F W (@interp) rs) :
      ColoredRulesHold F W (@interp) (r :: rs)

theorem ColoredRulesHold.forall_mem {cs : ColoredFlatSig} {P : PROP.{u}}
    {F : SpecialCommFrobInPROP P} {W : Fin cs.numColors → ℕ}
    {interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod)}
    {rules : List (ReifiedColoredRule cs)} (h : ColoredRulesHold F W (@interp) rules) :
    ∀ r ∈ rules, r.lhs.denote F W interp = r.rhs.denote F W interp := by
  induction h with
  | nil => intro _ hr; cases hr
  | cons hr _ ih =>
    intro r' hr'
    rcases List.mem_cons.mp hr' with rfl | hmem
    · exact hr
    · exact ih r' hmem

private theorem evalColored_rule_eq {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} {A B : FlatColoredHyp}
    (hdomA : A.inColorsNat = dom.map Fin.val) (hcodA : A.outColorsNat = cod.map Fin.val)
    (hA : A.Valid cs)
    (hdomB : B.inColorsNat = dom.map Fin.val) (hcodB : B.outColorsNat = cod.map Fin.val)
    (hB : B.Valid cs)
    (hIn : B.inColorsNat = (A.inColors cs hA).map Fin.val)
    (hOut : B.outColorsNat = (A.outColors cs hA).map Fin.val)
    (heq : evalColored F W interp (A.toRawAt hdomA hcodA hA) =
           evalColored F W interp (B.toRawAt hdomB hcodB hB)) :
    evalColored F W interp (A.toRawValid hA) =
      evalColored F W interp (B.toRawAt hIn hOut hB) := by
  rw [FlatColoredHyp.evalColored_toRawAt_eq, FlatColoredHyp.evalColored_toRawAt_eq] at heq
  rw [FlatColoredHyp.evalColored_toRawAt_eq]
  have hdA : A.inColors cs hA = dom :=
    toFinList_eq_of_map_val (FlatColoredHyp.inColorsNat_lt hA) hdomA
  have hcA : A.outColors cs hA = cod :=
    toFinList_eq_of_map_val (FlatColoredHyp.outColorsNat_lt hA) hcodA
  have h1 := congrArg
    (homCast (congrArg (sumWidths W) hdA).symm (congrArg (sumWidths W) hcA).symm) heq
  simp only [homCast_trans, homCast_rfl] at h1
  exact h1

/-- **Colored DPOI Chain Soundness** (zero `native_decide`): if every rule in `rules` holds in
`(P, F, W, interp)` and `checkColoredDPOIChain` reduces to `true` in the kernel, then
`e₁.denote F W interp = e₂.denote F W interp`. -/
theorem sound_dpoiChain {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {dom cod : List (Fin cs.numColors)} (rules : List (ReifiedColoredRule cs))
    (hrules : ∀ r ∈ rules, r.lhs.denote F W interp = r.rhs.denote F W interp)
    (e₁ e₂ : ColoredHypExpr cs dom cod) (steps : List FlatColoredDPOIStepWitness)
    (hchk : checkColoredDPOIChain cs (rules.map fun r => (r.lhs.toFlat, r.rhs.toFlat))
      e₁.toFlat e₂.toFlat steps = true) :
    e₁.denote F W interp = e₂.denote F W interp := by
  obtain ⟨hdom₁, hcod₁, h₁, hd₁⟩ := toFlat_valid_and_denote F W interp e₁
  obtain ⟨hdom₂, hcod₂, h₂, hd₂⟩ := toFlat_valid_and_denote F W interp e₂
  let ruleHyps := rules.map fun r => (r.lhs.toFlat, r.rhs.toFlat)
  have hvalidRules : ∀ p ∈ ruleHyps,
      p.1.Valid cs ∧ p.2.Valid cs ∧
      p.1.inColorsNat = p.2.inColorsNat ∧ p.1.outColorsNat = p.2.outColorsNat := by
    intro p hp
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hdomL, hcodL, hL, _⟩ := toFlat_valid_and_denote F W interp r.lhs
    obtain ⟨hdomR, hcodR, hR, _⟩ := toFlat_valid_and_denote F W interp r.rhs
    exact ⟨hL, hR, hdomL.trans hdomR.symm, hcodL.trans hcodR.symm⟩
  have hstar :=
    checkColoredDPOIChain_sound hvalidRules steps hdom₁ hcod₁ h₁ hdom₂ hcod₂ h₂ hchk
  have hsoundRules : ∀ r ∈ flatColoredRuleSet ruleHyps hvalidRules,
      evalColored F W interp r.lhs = evalColored F W interp r.rhs := by
    rintro r ⟨i, rev, hr⟩
    have hi : i.val < rules.length := by simpa [ruleHyps] using i.isLt
    set rr := rules[i.val]
    have hrrHold : rr.lhs.denote F W interp = rr.rhs.denote F W interp :=
      hrules rr (List.getElem_mem _)
    obtain ⟨hdomL, hcodL, hL, hdL⟩ := toFlat_valid_and_denote F W interp rr.lhs
    obtain ⟨hdomR, hcodR, hR, hdR⟩ := toFlat_valid_and_denote F W interp rr.rhs
    have hrawEq : evalColored F W interp (rr.lhs.toFlat.toRawAt hdomL hcodL hL) =
        evalColored F W interp (rr.rhs.toFlat.toRawAt hdomR hcodR hR) := by
      rw [← hdL, ← hdR]; exact hrrHold
    have hpElem : ruleHyps[i.val] = (rr.lhs.toFlat, rr.rhs.toFlat) := by
      simp [ruleHyps, rr]
    have hpair : ∀ (p : FlatColoredHyp × FlatColoredHyp), p = (rr.lhs.toFlat, rr.rhs.toFlat) →
        ∀ (h1 : p.1.Valid cs) (h2 : p.2.Valid cs)
          (hIn : p.1.inColorsNat = p.2.inColorsNat) (hOut : p.1.outColorsNat = p.2.outColorsNat),
        evalColored F W interp (p.1.toRawValid h1) =
          evalColored F W interp (p.2.toRawAt
            (hIn.symm.trans (toFinList_map_val _ _).symm)
            (hOut.symm.trans (toFinList_map_val _ _).symm) h2) ∧
        evalColored F W interp (p.2.toRawValid h2) =
          evalColored F W interp (p.1.toRawAt
            (hIn.trans (toFinList_map_val _ _).symm)
            (hOut.trans (toFinList_map_val _ _).symm) h1) := by
      rintro _ rfl h1 h2 hIn hOut
      exact ⟨evalColored_rule_eq F W interp hdomL hcodL h1 hdomR hcodR h2 _ _ hrawEq,
             evalColored_rule_eq F W interp hdomR hcodR h2 hdomL hcodL h1 _ _ hrawEq.symm⟩
    let hp := hvalidRules ruleHyps[i.val] (List.getElem_mem _)
    cases rev
    · simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).1
    · simp only [↓reduceIte] at hr; subst hr
      exact (hpair ruleHyps[i.val] hpElem hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
  rw [hd₁, hd₂]
  exact colored_dpoiStar_sound F W interp _ hsoundRules hstar

/-! ### Top-Level `homCast`-Friendly Soundness Bridges -/

/-- `homCast`-friendly isomorphism soundness: automatically reconciles `dom₁ = dom₂` and
`cod₁ = cod₂` from `checkColoredIso`. -/
theorem sound_iso_of_eq {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {m n : ℕ} {lhs rhs : P.Hom m n}
    {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    (e₁ : ColoredHypExpr cs dom₁ cod₁) (e₂ : ColoredHypExpr cs dom₂ cod₂)
    (hm₁ : sumWidths W dom₁ = m) (hn₁ : sumWidths W cod₁ = n)
    (hm₂ : sumWidths W dom₂ = m) (hn₂ : sumWidths W cod₂ = n)
    (h₁ : lhs = homCast hm₁ hn₁ (e₁.denote F W interp))
    (h₂ : rhs = homCast hm₂ hn₂ (e₂.denote F W interp))
    (w : FlatColoredIsoWitness) (hiso : checkColoredIso cs e₁.toFlat e₂.toFlat w = true) :
    lhs = rhs := by
  obtain ⟨hdom₁, hcod₁, h₁v, hd₁⟩ := toFlat_valid_and_denote F W interp e₁
  obtain ⟨hdom₂, hcod₂, h₂v, hd₂⟩ := toFlat_valid_and_denote F W interp e₂
  have hdEq : dom₁ = dom₂ := list_fin_eq_of_map_val_eq
    (hdom₁.symm.trans ((checkColoredIso_inColorsNat hiso).trans hdom₂))
  have hcEq : cod₁ = cod₂ := list_fin_eq_of_map_val_eq
    (hcod₁.symm.trans ((checkColoredIso_outColorsNat hiso).trans hcod₂))
  subst hdEq; subst hcEq
  rw [h₁, h₂]
  congr 1
  exact sound_iso F W interp e₁ e₂ w hiso

/-- `homCast`-friendly DPOI chain soundness: automatically reconciles `dom₁ = dom₂` and
`cod₁ = cod₂` from `checkColoredDPOIChain`. -/
theorem sound_dpoiChain_of_eq {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {m n : ℕ} {lhs rhs : P.Hom m n}
    (rules : List (ReifiedColoredRule cs)) (hrules : ColoredRulesHold F W interp rules)
    {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    (e₁ : ColoredHypExpr cs dom₁ cod₁) (e₂ : ColoredHypExpr cs dom₂ cod₂)
    (hm₁ : sumWidths W dom₁ = m) (hn₁ : sumWidths W cod₁ = n)
    (hm₂ : sumWidths W dom₂ = m) (hn₂ : sumWidths W cod₂ = n)
    (h₁ : lhs = homCast hm₁ hn₁ (e₁.denote F W interp))
    (h₂ : rhs = homCast hm₂ hn₂ (e₂.denote F W interp))
    (steps : List FlatColoredDPOIStepWitness)
    (hchk : checkColoredDPOIChain cs (rules.map fun r => (r.lhs.toFlat, r.rhs.toFlat))
      e₁.toFlat e₂.toFlat steps = true) :
    lhs = rhs := by
  obtain ⟨hdom₁, hcod₁, _, _⟩ := toFlat_valid_and_denote F W interp e₁
  obtain ⟨hdom₂, hcod₂, _, _⟩ := toFlat_valid_and_denote F W interp e₂
  have hdEq : dom₁ = dom₂ := list_fin_eq_of_map_val_eq
    (hdom₁.symm.trans ((checkColoredDPOIChain_inColorsNat steps hchk).trans hdom₂))
  have hcEq : cod₁ = cod₂ := list_fin_eq_of_map_val_eq
    (hcod₁.symm.trans ((checkColoredDPOIChain_outColorsNat steps hchk).trans hcod₂))
  subst hdEq; subst hcEq
  rw [h₁, h₂]
  congr 1
  exact sound_dpoiChain F W interp rules hrules.forall_mem e₁ e₂ steps hchk

/-- Extract a rule equality `el.denote = er.denote` from reified LHS/RHS proofs and `lhs = rhs`. -/
theorem rule_eq_of_reify {cs : ColoredFlatSig} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
    (interp : ∀ {dom cod : List (Fin cs.numColors)},
      cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {m n : ℕ} {lhs rhs : P.Hom m n} {dom cod : List (Fin cs.numColors)}
    {el er : ColoredHypExpr cs dom cod}
    {hm : sumWidths W dom = m} {hn : sumWidths W cod = n}
    (hl : lhs = homCast hm hn (el.denote F W interp))
    (hr : rhs = homCast hm hn (er.denote F W interp))
    (h : lhs = rhs) :
    el.denote F W interp = er.denote F W interp := by
  subst hm; subst hn
  simp only [homCast_rfl] at hl hr
  rw [← hl, ← hr]; exact h

/-! ### `RawBridge` Combinators (`P.Hom m n` Goals) -/

section RawBridge

variable {cs : ColoredFlatSig} {P : PROP.{u}}
  (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
  (interp : ∀ {dom cod : List (Fin cs.numColors)},
    cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))

theorem raw_id (c : Fin cs.numColors) {m : ℕ} (hm : W c = m) :
    P.id m = homCast hm hm ((ColoredHypExpr.id (cs := cs) c).denote F W interp) := by
  subst hm; rfl

theorem raw_idList (cols : List (Fin cs.numColors)) {m : ℕ} (hm : sumWidths W cols = m) :
    P.id m = homCast hm hm ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  subst hm; rfl

theorem raw_braid (c₁ c₂ : Fin cs.numColors) {m n : ℕ} (hm : W c₁ = m) (hn : W c₂ = n) :
    P.braid m n = homCast (congrArg₂ (· + ·) hm hn) (congrArg₂ (· + ·) hn hm)
      ((ColoredHypExpr.braid (cs := cs) c₁ c₂).denote F W interp) := by
  subst hm; subst hn; rfl

theorem raw_braidList (cols₁ cols₂ : List (Fin cs.numColors)) {m n : ℕ}
    (hm : sumWidths W cols₁ = m) (hn : sumWidths W cols₂ = n) :
    P.braid m n = homCast
      ((sumWidths_append W cols₁ cols₂).trans (congrArg₂ (· + ·) hm hn))
      ((sumWidths_append W cols₂ cols₁).trans (congrArg₂ (· + ·) hn hm))
      ((ColoredHypExpr.braidList (cs := cs) cols₁ cols₂).denote F W interp) := by
  subst hm; subst hn
  dsimp only [denote]
  rw [homCast_trans, homCast_rfl]

theorem raw_thickMul (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    F.thickMul w = homCast (congrArg₂ (· + ·) hw hw) hw
      ((ColoredHypExpr.thickMul (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_thickUnit (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    F.thickUnit w = homCast rfl hw
      ((ColoredHypExpr.thickUnit (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_thickComul (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    F.thickComul w = homCast hw (congrArg₂ (· + ·) hw hw)
      ((ColoredHypExpr.thickComul (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_thickCounit (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    F.thickCounit w = homCast hw rfl
      ((ColoredHypExpr.thickCounit (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_cup (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    @SelfDualPROP.cupN P F.toSelfDualPROP w = homCast rfl (congrArg₂ (· + ·) hw hw)
      ((ColoredHypExpr.cup (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_cap (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    @SelfDualPROP.capN P F.toSelfDualPROP w = homCast (congrArg₂ (· + ·) hw hw) rfl
      ((ColoredHypExpr.cap (cs := cs) c).denote F W interp) := by
  subst hw; rfl

theorem raw_μ (c : Fin cs.numColors) (hw : W c = 1) :
    F.μ = homCast (congrArg₂ (· + ·) hw hw) hw
      ((ColoredHypExpr.thickMul (cs := cs) c).denote F W interp) := by
  have h := raw_thickMul F W interp c hw
  rwa [SpecialCommFrobInPROP.thickMul_one] at h

theorem raw_η (c : Fin cs.numColors) (hw : W c = 1) :
    F.η = homCast rfl hw
      ((ColoredHypExpr.thickUnit (cs := cs) c).denote F W interp) := by
  have h := raw_thickUnit F W interp c hw
  rwa [SpecialCommFrobInPROP.thickUnit_one] at h

theorem raw_δ (c : Fin cs.numColors) (hw : W c = 1) :
    F.δ = homCast hw (congrArg₂ (· + ·) hw hw)
      ((ColoredHypExpr.thickComul (cs := cs) c).denote F W interp) := by
  have h := raw_thickComul F W interp c hw
  rwa [SpecialCommFrobInPROP.thickComul_one] at h

theorem raw_ε (c : Fin cs.numColors) (hw : W c = 1) :
    F.ε = homCast hw rfl
      ((ColoredHypExpr.thickCounit (cs := cs) c).denote F W interp) := by
  have h := raw_thickCounit F W interp c hw
  rwa [SpecialCommFrobInPROP.thickCounit_one] at h

theorem raw_gen {dom cod : List (Fin cs.numColors)} (g : cs.toColoredSig.Gen dom cod) :
    interp g = homCast rfl rfl ((ColoredHypExpr.gen g).denote F W interp) := rfl

theorem raw_gen_cast {dom cod : List (Fin cs.numColors)} {m n : ℕ}
    (g : cs.toColoredSig.Gen dom cod)
    (hm : sumWidths W dom = m) (hn : sumWidths W cod = n)
    {f : P.Hom m n} (hf : f = homCast hm hn (interp g)) :
    f = homCast hm hn ((ColoredHypExpr.gen g).denote F W interp) := hf

theorem raw_comp {m k n : ℕ} {dom mid cod : List (Fin cs.numColors)}
    {hm : sumWidths W dom = m} {hk : sumWidths W mid = k} {hn : sumWidths W cod = n}
    {f : P.Hom m k} {g : P.Hom k n}
    {ef : ColoredHypExpr cs dom mid} {eg : ColoredHypExpr cs mid cod}
    (hf : f = homCast hm hk (ef.denote F W interp))
    (hg : g = homCast hk hn (eg.denote F W interp)) :
    P.comp f g = homCast hm hn ((ColoredHypExpr.comp ef eg).denote F W interp) := by
  subst hm; subst hk; subst hn; rw [hf, hg]; rfl

theorem raw_comp_cast {m k n : ℕ} {dom mid₁ mid₂ cod : List (Fin cs.numColors)}
    {hm : sumWidths W dom = m} {hk₁ : sumWidths W mid₁ = k}
    {hk₂ : sumWidths W mid₂ = k} {hn : sumWidths W cod = n}
    (hmid : mid₁ = mid₂)
    {f : P.Hom m k} {g : P.Hom k n}
    {ef : ColoredHypExpr cs dom mid₁} {eg : ColoredHypExpr cs mid₂ cod}
    (hf : f = homCast hm hk₁ (ef.denote F W interp))
    (hg : g = homCast hk₂ hn (eg.denote F W interp)) :
    P.comp f g = homCast hm hn
      ((ColoredHypExpr.comp ef (ColoredHypExpr.cast hmid.symm rfl eg)).denote F W interp) := by
  subst hmid; subst hm; subst hk₁; subst hn; rw [hf, hg]; rfl

theorem raw_tensor {m₁ n₁ m₂ n₂ : ℕ} {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    {hm₁ : sumWidths W dom₁ = m₁} {hn₁ : sumWidths W cod₁ = n₁}
    {hm₂ : sumWidths W dom₂ = m₂} {hn₂ : sumWidths W cod₂ = n₂}
    {f : P.Hom m₁ n₁} {g : P.Hom m₂ n₂}
    {ef : ColoredHypExpr cs dom₁ cod₁} {eg : ColoredHypExpr cs dom₂ cod₂}
    (hf : f = homCast hm₁ hn₁ (ef.denote F W interp))
    (hg : g = homCast hm₂ hn₂ (eg.denote F W interp)) :
    P.tensor f g = homCast
      ((sumWidths_append W dom₁ dom₂).trans (congrArg₂ (· + ·) hm₁ hm₂))
      ((sumWidths_append W cod₁ cod₂).trans (congrArg₂ (· + ·) hn₁ hn₂))
      ((ColoredHypExpr.tensor ef eg).denote F W interp) := by
  subst hm₁; subst hn₁; subst hm₂; subst hn₂
  rw [hf, hg]
  dsimp only [denote]
  rw [homCast_trans, homCast_rfl, homCast_rfl, homCast_rfl]

theorem raw_homCast {m₁ m₂ n₁ n₂ : ℕ} {dom cod : List (Fin cs.numColors)}
    {hm₁ : sumWidths W dom = m₁} {hn₁ : sumWidths W cod = n₁}
    (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : P.Hom m₁ n₁} {ef : ColoredHypExpr cs dom cod}
    (hf : f = homCast hm₁ hn₁ (ef.denote F W interp)) :
    homCast hm hn f = homCast (hm₁.trans hm) (hn₁.trans hn) (ef.denote F W interp) := by
  subst hm; subst hn; exact hf

end RawBridge

/-! ### `ObjBridge` Combinators (`P.Obj` Categorical Goals) -/

section ObjBridge

open CategoryTheory MonoidalCategory BraidedCategory

variable {cs : ColoredFlatSig} {P : PROP.{u}}
  (F : SpecialCommFrobInPROP P) (W : Fin cs.numColors → ℕ)
  (interp : ∀ {dom cod : List (Fin cs.numColors)},
    cs.toColoredSig.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))

theorem obj_id (X : P.Obj) (cols : List (Fin cs.numColors)) (hm : sumWidths W cols = X.val) :
    (𝟙 X : P.Hom X.val X.val) =
      homCast hm hm ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) :=
  raw_idList F W interp cols hm

theorem obj_id_single (X : P.Obj) (c : Fin cs.numColors) (hm : W c = X.val) :
    (𝟙 X : P.Hom X.val X.val) =
      homCast hm hm ((ColoredHypExpr.id (cs := cs) c).denote F W interp) :=
  raw_id F W interp c hm

theorem obj_comp {X Y Z : P.Obj} {dom mid cod : List (Fin cs.numColors)}
    {hm : sumWidths W dom = X.val} {hk : sumWidths W mid = Y.val} {hn : sumWidths W cod = Z.val}
    {f : X ⟶ Y} {g : Y ⟶ Z}
    {ef : ColoredHypExpr cs dom mid} {eg : ColoredHypExpr cs mid cod}
    (hf : (f : P.Hom X.val Y.val) = homCast hm hk (ef.denote F W interp))
    (hg : (g : P.Hom Y.val Z.val) = homCast hk hn (eg.denote F W interp)) :
    (f ≫ g : P.Hom X.val Z.val) =
      homCast hm hn ((ColoredHypExpr.comp ef eg).denote F W interp) :=
  raw_comp F W interp hf hg

theorem obj_comp_cast {X Y Z : P.Obj} {dom mid₁ mid₂ cod : List (Fin cs.numColors)}
    {hm : sumWidths W dom = X.val} {hk₁ : sumWidths W mid₁ = Y.val}
    {hk₂ : sumWidths W mid₂ = Y.val} {hn : sumWidths W cod = Z.val}
    (hmid : mid₁ = mid₂)
    {f : X ⟶ Y} {g : Y ⟶ Z}
    {ef : ColoredHypExpr cs dom mid₁} {eg : ColoredHypExpr cs mid₂ cod}
    (hf : (f : P.Hom X.val Y.val) = homCast hm hk₁ (ef.denote F W interp))
    (hg : (g : P.Hom Y.val Z.val) = homCast hk₂ hn (eg.denote F W interp)) :
    (f ≫ g : P.Hom X.val Z.val) = homCast hm hn
      ((ColoredHypExpr.comp ef (ColoredHypExpr.cast hmid.symm rfl eg)).denote F W interp) :=
  raw_comp_cast F W interp hmid hf hg

theorem obj_tensor {X₁ Y₁ X₂ Y₂ : P.Obj} {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    {hm₁ : sumWidths W dom₁ = X₁.val} {hn₁ : sumWidths W cod₁ = Y₁.val}
    {hm₂ : sumWidths W dom₂ = X₂.val} {hn₂ : sumWidths W cod₂ = Y₂.val}
    {f : X₁ ⟶ Y₁} {g : X₂ ⟶ Y₂}
    {ef : ColoredHypExpr cs dom₁ cod₁} {eg : ColoredHypExpr cs dom₂ cod₂}
    (hf : (f : P.Hom X₁.val Y₁.val) = homCast hm₁ hn₁ (ef.denote F W interp))
    (hg : (g : P.Hom X₂.val Y₂.val) = homCast hm₂ hn₂ (eg.denote F W interp)) :
    (f ⊗ₘ g : P.Hom (X₁.val + X₂.val) (Y₁.val + Y₂.val)) = homCast
      ((sumWidths_append W dom₁ dom₂).trans (congrArg₂ (· + ·) hm₁ hm₂))
      ((sumWidths_append W cod₁ cod₂).trans (congrArg₂ (· + ·) hn₁ hn₂))
      ((ColoredHypExpr.tensor ef eg).denote F W interp) :=
  raw_tensor F W interp hf hg

theorem obj_braid (X Y : P.Obj) (cols₁ cols₂ : List (Fin cs.numColors))
    (hm : sumWidths W cols₁ = X.val) (hn : sumWidths W cols₂ = Y.val) :
    ((β_ X Y).hom : P.Hom (X.val + Y.val) (Y.val + X.val)) = homCast
      ((sumWidths_append W cols₁ cols₂).trans (congrArg₂ (· + ·) hm hn))
      ((sumWidths_append W cols₂ cols₁).trans (congrArg₂ (· + ·) hn hm))
      ((ColoredHypExpr.braidList (cs := cs) cols₁ cols₂).denote F W interp) :=
  raw_braidList F W interp cols₁ cols₂ hm hn

theorem obj_braid_inv (X Y : P.Obj) (cols₁ cols₂ : List (Fin cs.numColors))
    (hm : sumWidths W cols₁ = X.val) (hn : sumWidths W cols₂ = Y.val) :
    ((β_ X Y).inv : P.Hom (Y.val + X.val) (X.val + Y.val)) = homCast
      ((sumWidths_append W cols₂ cols₁).trans (congrArg₂ (· + ·) hn hm))
      ((sumWidths_append W cols₁ cols₂).trans (congrArg₂ (· + ·) hm hn))
      ((ColoredHypExpr.braidList (cs := cs) cols₂ cols₁).denote F W interp) :=
  raw_braidList F W interp cols₂ cols₁ hn hm

theorem obj_thickMul (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (F.thickMul w : (⟨w + w⟩ : P.Obj) ⟶ ⟨w⟩) = homCast (congrArg₂ (· + ·) hw hw) hw
      ((ColoredHypExpr.thickMul (cs := cs) c).denote F W interp) :=
  raw_thickMul F W interp c hw

theorem obj_thickUnit (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (F.thickUnit w : (⟨0⟩ : P.Obj) ⟶ ⟨w⟩) = homCast rfl hw
      ((ColoredHypExpr.thickUnit (cs := cs) c).denote F W interp) :=
  raw_thickUnit F W interp c hw

theorem obj_thickComul (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (F.thickComul w : (⟨w⟩ : P.Obj) ⟶ ⟨w + w⟩) = homCast hw (congrArg₂ (· + ·) hw hw)
      ((ColoredHypExpr.thickComul (cs := cs) c).denote F W interp) :=
  raw_thickComul F W interp c hw

theorem obj_thickCounit (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (F.thickCounit w : (⟨w⟩ : P.Obj) ⟶ ⟨0⟩) = homCast hw rfl
      ((ColoredHypExpr.thickCounit (cs := cs) c).denote F W interp) :=
  raw_thickCounit F W interp c hw

theorem obj_cup (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (@SelfDualPROP.cupN P F.toSelfDualPROP w : (⟨0⟩ : P.Obj) ⟶ ⟨w + w⟩) =
      homCast rfl (congrArg₂ (· + ·) hw hw)
        ((ColoredHypExpr.cup (cs := cs) c).denote F W interp) :=
  raw_cup F W interp c hw

theorem obj_cap (c : Fin cs.numColors) {w : ℕ} (hw : W c = w) :
    (@SelfDualPROP.capN P F.toSelfDualPROP w : (⟨w + w⟩ : P.Obj) ⟶ ⟨0⟩) =
      homCast (congrArg₂ (· + ·) hw hw) rfl
        ((ColoredHypExpr.cap (cs := cs) c).denote F W interp) :=
  raw_cap F W interp c hw

theorem obj_gen {X Y : P.Obj} {dom cod : List (Fin cs.numColors)}
    (g : cs.toColoredSig.Gen dom cod)
    (hm : sumWidths W dom = X.val) (hn : sumWidths W cod = Y.val)
    {f : X ⟶ Y} (hf : (f : P.Hom X.val Y.val) = homCast hm hn (interp g)) :
    (f : P.Hom X.val Y.val) = homCast hm hn ((ColoredHypExpr.gen g).denote F W interp) := hf

theorem obj_homCast {X₁ X₂ Y₁ Y₂ : P.Obj} {dom cod : List (Fin cs.numColors)}
    {hm₁ : sumWidths W dom = X₁.val} {hn₁ : sumWidths W cod = Y₁.val}
    (hm : X₁.val = X₂.val) (hn : Y₁.val = Y₂.val)
    {f : X₁ ⟶ Y₁} {ef : ColoredHypExpr cs dom cod}
    (hf : (f : P.Hom X₁.val Y₁.val) = homCast hm₁ hn₁ (ef.denote F W interp)) :
    homCast hm hn (f : P.Hom X₁.val Y₁.val) =
      homCast (hm₁.trans hm) (hn₁.trans hn) (ef.denote F W interp) :=
  raw_homCast F W interp hm hn hf

theorem obj_eqToHom {X Y : P.Obj} (h : X = Y) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val) :
    (eqToHom h : P.Hom X.val Y.val) = homCast hm (hm.trans (congrArg PROP.Obj.val h))
      ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  subst h
  exact raw_idList F W interp cols hm

theorem obj_associator_hom (X Y Z : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val + Y.val + Z.val) :
    ((α_ X Y Z).hom : P.Hom (X.val + Y.val + Z.val) (X.val + (Y.val + Z.val))) =
      homCast hm (hm.trans (Nat.add_assoc X.val Y.val Z.val))
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.associator_eqToIso]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)) cols hm

theorem obj_associator_inv (X Y Z : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val + (Y.val + Z.val)) :
    ((α_ X Y Z).inv : P.Hom (X.val + (Y.val + Z.val)) (X.val + Y.val + Z.val)) =
      homCast hm (hm.trans (Nat.add_assoc X.val Y.val Z.val).symm)
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.associator_eqToIso, eqToIso.inv]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.add_assoc X.val Y.val Z.val)).symm cols hm

theorem obj_leftUnitor_hom (X : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = 0 + X.val) :
    ((λ_ X).hom : P.Hom (0 + X.val) X.val) =
      homCast hm (hm.trans (Nat.zero_add X.val))
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.leftUnitor_eqToIso]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.zero_add X.val)) cols hm

theorem obj_leftUnitor_inv (X : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val) :
    ((λ_ X).inv : P.Hom X.val (0 + X.val)) =
      homCast hm (hm.trans (Nat.zero_add X.val).symm)
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.leftUnitor_eqToIso, eqToIso.inv]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.zero_add X.val)).symm cols hm

theorem obj_rightUnitor_hom (X : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val + 0) :
    ((ρ_ X).hom : P.Hom (X.val + 0) X.val) =
      homCast hm (hm.trans (Nat.add_zero X.val))
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.rightUnitor_eqToIso]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.add_zero X.val)) cols hm

theorem obj_rightUnitor_inv (X : P.Obj) (cols : List (Fin cs.numColors))
    (hm : sumWidths W cols = X.val) :
    ((ρ_ X).inv : P.Hom X.val (X.val + 0)) =
      homCast hm (hm.trans (Nat.add_zero X.val).symm)
        ((ColoredHypExpr.idList (cs := cs) cols).denote F W interp) := by
  rw [PROP.rightUnitor_eqToIso, eqToIso.inv]
  exact obj_eqToHom F W interp (PROP.obj_ext P (Nat.add_zero X.val)).symm cols hm

theorem obj_whiskerLeft (X : P.Obj) {Y Z : P.Obj} (colsX : List (Fin cs.numColors))
    {dom cod : List (Fin cs.numColors)}
    (hx : sumWidths W colsX = X.val)
    {hy : sumWidths W dom = Y.val} {hz : sumWidths W cod = Z.val}
    {f : Y ⟶ Z} {ef : ColoredHypExpr cs dom cod}
    (hf : (f : P.Hom Y.val Z.val) = homCast hy hz (ef.denote F W interp)) :
    (X ◁ f : P.Hom (X.val + Y.val) (X.val + Z.val)) = homCast
      ((sumWidths_append W colsX dom).trans (congrArg₂ (· + ·) hx hy))
      ((sumWidths_append W colsX cod).trans (congrArg₂ (· + ·) hx hz))
      ((ColoredHypExpr.tensor (ColoredHypExpr.idList colsX) ef).denote F W interp) :=
  raw_tensor F W interp (raw_idList F W interp colsX hx) hf

theorem obj_whiskerRight {X Y : P.Obj} (Z : P.Obj) (colsZ : List (Fin cs.numColors))
    {dom cod : List (Fin cs.numColors)}
    {hx : sumWidths W dom = X.val} {hy : sumWidths W cod = Y.val}
    (hz : sumWidths W colsZ = Z.val)
    {f : X ⟶ Y} {ef : ColoredHypExpr cs dom cod}
    (hf : (f : P.Hom X.val Y.val) = homCast hx hy (ef.denote F W interp)) :
    (f ▷ Z : P.Hom (X.val + Z.val) (Y.val + Z.val)) = homCast
      ((sumWidths_append W dom colsZ).trans (congrArg₂ (· + ·) hx hz))
      ((sumWidths_append W cod colsZ).trans (congrArg₂ (· + ·) hy hz))
      ((ColoredHypExpr.tensor ef (ColoredHypExpr.idList colsZ)).denote F W interp) :=
  raw_tensor F W interp hf (raw_idList F W interp colsZ hz)

theorem obj_eq_of_eval {X Y : P.Obj} {lhs rhs : X ⟶ Y}
    {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    (e₁ : ColoredHypExpr cs dom₁ cod₁) (e₂ : ColoredHypExpr cs dom₂ cod₂)
    (hm₁ : sumWidths W dom₁ = X.val) (hn₁ : sumWidths W cod₁ = Y.val)
    (hm₂ : sumWidths W dom₂ = X.val) (hn₂ : sumWidths W cod₂ = Y.val)
    (h₁ : (lhs : P.Hom X.val Y.val) = homCast hm₁ hn₁ (e₁.denote F W interp))
    (h₂ : (rhs : P.Hom X.val Y.val) = homCast hm₂ hn₂ (e₂.denote F W interp))
    (w : FlatColoredIsoWitness) (hiso : checkColoredIso cs e₁.toFlat e₂.toFlat w = true) :
    lhs = rhs :=
  sound_iso_of_eq F W interp e₁ e₂ hm₁ hn₁ hm₂ hn₂ h₁ h₂ w hiso

theorem obj_eq_of_dpoiChain {X Y : P.Obj} {lhs rhs : X ⟶ Y}
    (rules : List (ReifiedColoredRule cs)) (hrules : ColoredRulesHold F W interp rules)
    {dom₁ cod₁ dom₂ cod₂ : List (Fin cs.numColors)}
    (e₁ : ColoredHypExpr cs dom₁ cod₁) (e₂ : ColoredHypExpr cs dom₂ cod₂)
    (hm₁ : sumWidths W dom₁ = X.val) (hn₁ : sumWidths W cod₁ = Y.val)
    (hm₂ : sumWidths W dom₂ = X.val) (hn₂ : sumWidths W cod₂ = Y.val)
    (h₁ : (lhs : P.Hom X.val Y.val) = homCast hm₁ hn₁ (e₁.denote F W interp))
    (h₂ : (rhs : P.Hom X.val Y.val) = homCast hm₂ hn₂ (e₂.denote F W interp))
    (steps : List FlatColoredDPOIStepWitness)
    (hchk : checkColoredDPOIChain cs (rules.map fun r => (r.lhs.toFlat, r.rhs.toFlat))
      e₁.toFlat e₂.toFlat steps = true) :
    lhs = rhs :=
  sound_dpoiChain_of_eq F W interp rules hrules e₁ e₂ hm₁ hn₁ hm₂ hn₂ h₁ h₂ steps hchk

end ObjBridge

end ColoredHypExpr

end CoherenceTheorems.Tactics.DPO.ColoredFlat
