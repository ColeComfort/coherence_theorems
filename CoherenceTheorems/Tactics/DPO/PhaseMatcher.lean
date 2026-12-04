/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.PhaseFlat
public import CoherenceTheorems.Tactics.DPO.Matcher

/-!
# Computable Phase-Decorated Hypergraph Isomorphism, DPOI Matching, and Bidirectional Search

Pure computable search algorithms operating on `FlatPhaseHyp` to produce kernel-verifiable
witnesses (`FlatIsoWitness`, `FlatHomWitness`, `FlatPhaseDPOIStepWitness`):

* `findPhaseIso`: boundary-anchored, phase-bag-checked backtracking isomorphism search `G₁ ≅ G₂`,
  including phase-aware matching of isolated vertices, verified by `checkPhaseIso`.
* `findPhaseMatches`: edge-injective hypergraph homomorphism search `L → G` with phase-bag
  sub-multiset pruning via `bagSub?`.
* `buildPhasePushoutComplement`: builds the underlying unphased pushout complement via
  `DPOMatcher.buildPushoutComplement`, checks exact phase preservation on deleted interior vertices,
  and computes context vertex phase bags `phasesC` by `bagSub?` (automatically splitting spider
  phases so a rule with phase `α` matches a spider of phase `α + β`, leaving `β` in context `C`).
* `applyPhaseDPOIStep`: full single-step phase-decorated DPOI witness builder verified by
  `checkPhaseDPOIStep`.
* `phaseGraphFingerprint`: isomorphism-invariant structural + phase-bag fingerprint.
* `findAllPhaseMatchesDirected`: enumerates valid phase-decorated DPOI matches respecting per-rule
  orientations.
* `searchPhaseDPOIChainDirected`: tiered bidirectional best-first search producing a
  `checkPhaseDPOIChain`-verified witness sequence `G₁ ⇒* G₂`.
-/

@[expose] public section

namespace CoherenceTheorems.DPOMatcher

open CoherenceTheorems

/-! ### Phase-Aware Partial Assignment Helpers -/

/-- Assign `u ↦ v` in a partial function `m`, failing if `L`'s phase bag at `u` is not a
sub-multiset of `G`'s phase bag at `v`, or on vertex assignment conflict. -/
def assignPhaseFun (L G : FlatPhaseHyp) (m : Array (Option ℕ)) (u v : ℕ) :
    Option (Array (Option ℕ)) :=
  if (bagSub? (G.phases.getD v []) (L.phases.getD u [])).isSome then
    assignFun m u v
  else
    none

/-- Assign a list of `(u, v)` pairs in a partial function `m` with phase-bag sub-multiset checks. -/
def assignPhaseFunPairs (L G : FlatPhaseHyp) (m : Array (Option ℕ)) :
    List (ℕ × ℕ) → Option (Array (Option ℕ))
  | [] => some m
  | (u, v) :: rest =>
    match assignPhaseFun L G m u v with
    | none => none
    | some m' => assignPhaseFunPairs L G m' rest

/-- Assign `u ↔ v` in a partial bijection `(fwd, inv)`, failing if `G₁.phases[u] ≠ G₂.phases[v]`
or on bijection conflict. -/
def assignPhaseBij (G₁ G₂ : FlatPhaseHyp) (fwd inv : Array (Option ℕ)) (u v : ℕ) :
    Option (Array (Option ℕ) × Array (Option ℕ)) :=
  if G₁.phases.getD u [] == G₂.phases.getD v [] then
    assignBij fwd inv u v
  else
    none

/-- Assign a list of `(u, v)` pairs in a partial bijection `(fwd, inv)` with exact phase checks. -/
def assignPhaseBijPairs (G₁ G₂ : FlatPhaseHyp) (fwd inv : Array (Option ℕ)) :
    List (ℕ × ℕ) → Option (Array (Option ℕ) × Array (Option ℕ))
  | [] => some (fwd, inv)
  | (u, v) :: rest =>
    match assignPhaseBij G₁ G₂ fwd inv u v with
    | none => none
    | some (fwd', inv') => assignPhaseBijPairs G₁ G₂ fwd' inv' rest

/-- Extract the first vertex `y` from `free` whose phase bag in `G₂` equals `target`, returning
`(y, remainingFree)`. -/
def takeMatchingPhase (G₂ : FlatPhaseHyp) (target : PhaseBag) :
    List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | y :: rest =>
    if G₂.phases.getD y [] == target then
      some (y, rest)
    else
      match takeMatchingPhase G₂ target rest with
      | none => none
      | some (found, rest') => some (found, y :: rest')

/-- Complete any unassigned isolated vertices in a partial bijection by pairing vertices with
identical `PhaseBag`s. -/
def completePhaseBij (G₁ G₂ : FlatPhaseHyp) (fwd inv : Array (Option ℕ)) :
    Option (List ℕ × List ℕ) :=
  let freeInv := (List.range inv.size).filter (fun y => (inv.getD y none).isNone)
  let rec go (i : ℕ) (f iv : Array (Option ℕ)) (free : List ℕ) :
      Option (Array (Option ℕ) × Array (Option ℕ)) :=
    if h : i < f.size then
      match f[i] with
      | some _ => go (i + 1) f iv free
      | none =>
        match takeMatchingPhase G₂ (G₁.phases.getD i []) free with
        | none => none
        | some (y, rest) =>
          if hy : y < iv.size then
            go (i + 1) (f.set i (some y)) (iv.set y (some i)) rest
          else none
    else
      some (f, iv)
  match go 0 fwd inv freeInv with
  | none => none
  | some (f', iv') =>
    some (f'.toList.map (·.getD 0), iv'.toList.map (·.getD 0))

/-! ### Phase-Preserving Hypergraph Isomorphism Finder -/

/-- Quick structural + phase-multiset compatibility check before backtracking iso search. -/
def quickPhaseIsoCompat (G₁ G₂ : FlatPhaseHyp) : Bool :=
  quickIsoCompat G₁.toFlat G₂.toFlat &&
  (G₁.phases.length == G₁.numV) &&
  (G₂.phases.length == G₂.numV) &&
  (sortNats G₁.phases.flatten == sortNats G₂.phases.flatten)

/-- Backtracking boundary- and phase-preserving hypergraph isomorphism finder `G₁ ≅ G₂`.
Always double-checks the returned witness with `checkPhaseIso`. -/
def findPhaseIso (G₁ G₂ : FlatPhaseHyp) : Option FlatIsoWitness :=
  if !quickPhaseIsoCompat G₁ G₂ then none
  else
    let nV := G₁.numV
    let nE := G₁.edges.length
    let vFwd0 : Array (Option ℕ) := Array.replicate nV none
    let vInv0 : Array (Option ℕ) := Array.replicate nV none
    let eFwd0 : Array (Option ℕ) := Array.replicate nE none
    let eInv0 : Array (Option ℕ) := Array.replicate nE none
    let bdryPairs := G₁.inMap.zip G₂.inMap ++ G₁.outMap.zip G₂.outMap
    match assignPhaseBijPairs G₁ G₂ vFwd0 vInv0 bdryPairs with
    | none => none
    | some (vFwd1, vInv1) =>
      let e₁Arr := G₁.edges.toArray
      let e₂Arr := G₂.edges.toArray
      let rec searchEdge (i : ℕ) (vF vI eF eI : Array (Option ℕ)) :
          Option FlatIsoWitness :=
        if hi : i < e₁Arr.size then
          let e₁ := e₁Arr[i]
          let rec tryJ (j : ℕ) (hi : i < e₁Arr.size) : Option FlatIsoWitness :=
            if hj : j < e₂Arr.size then
              if (eI.getD j none).isSome then
                tryJ (j + 1) hi
              else
                let e₂ := e₂Arr[j]
                if e₂.label == e₁.label &&
                   e₂.src.length == e₁.src.length &&
                   e₂.tgt.length == e₁.tgt.length then
                  let vPairs := e₁.src.zip e₂.src ++ e₁.tgt.zip e₂.tgt
                  match assignPhaseBijPairs G₁ G₂ vF vI vPairs with
                  | none => tryJ (j + 1) hi
                  | some (vF', vI') =>
                    match assignBij eF eI i j with
                    | none => tryJ (j + 1) hi
                    | some (eF', eI') =>
                      match searchEdge (i + 1) vF' vI' eF' eI' with
                      | some w => some w
                      | none => tryJ (j + 1) hi
                else
                  tryJ (j + 1) hi
            else none
            termination_by (e₁Arr.size - i, e₂Arr.size - j)
          tryJ 0 hi
        else
          match completePhaseBij G₁ G₂ vF vI with
          | none => none
          | some (vfList, viList) =>
            let efList := eF.toList.map (·.getD 0)
            let eiList := eI.toList.map (·.getD 0)
            let w : FlatIsoWitness :=
              { vFwd := vfList, vInv := viList, eFwd := efList, eInv := eiList }
            if checkPhaseIso G₁ G₂ w then some w else none
        termination_by (e₁Arr.size - i, e₂Arr.size + 1)
      searchEdge 0 vFwd1 vInv1 eFwd0 eInv0

/-! ### Phase-Aware Edge-Injective Homomorphism Matcher -/

/-- Enumerate edge-injective hypergraph homomorphisms `L → G` (up to `maxMatches` results)
pruned by the necessary phase-bag sub-multiset condition `L.phases[u] ⊆ G.phases[m(u)]`. -/
def findPhaseMatches (L G : FlatPhaseHyp) (maxMatches : ℕ := 64) : List FlatHomWitness :=
  if L.edges.length > G.edges.length then []
  else if L.numV > 0 && G.numV == 0 then []
  else
    let eLArr := L.edges.toArray
    let eGArr := G.edges.toArray
    let vMap0 : Array (Option ℕ) := Array.replicate L.numV none
    let eMap0 : Array (Option ℕ) := Array.replicate L.edges.length none
    let usedE0 : Array Bool := Array.replicate G.edges.length false
    let rec fillVerts (u : ℕ) (vM : Array (Option ℕ)) (eList : List ℕ)
        (acc : List FlatHomWitness) : List FlatHomWitness :=
      if acc.length >= maxMatches then acc
      else if hu : u < vM.size then
        match vM[u] with
        | some _ => fillVerts (u + 1) vM eList acc
        | none =>
          let uBag := L.phases.getD u []
          let rec tryV (v : ℕ) (acc' : List FlatHomWitness) : List FlatHomWitness :=
            if acc'.length >= maxMatches then acc'
            else if v < G.numV then
              let acc'' :=
                if (bagSub? (G.phases.getD v []) uBag).isSome then
                  fillVerts (u + 1) (vM.set u (some v)) eList acc'
                else acc'
              tryV (v + 1) acc''
            else acc'
            termination_by (vM.size - u, G.numV - v)
          tryV 0 acc
      else
        let w : FlatHomWitness := { vMap := vM.toList.map (·.getD 0), eMap := eList }
        if checkHom L.toFlat G.toFlat w then w :: acc else acc
      termination_by (vM.size - u, G.numV + 1)
    let rec matchEdges (i : ℕ) (vM eM : Array (Option ℕ)) (usedE : Array Bool)
        (acc : List FlatHomWitness) : List FlatHomWitness :=
      if acc.length >= maxMatches then acc
      else if hi : i < eLArr.size then
        let eL := eLArr[i]
        let rec tryJ (j : ℕ) (hi : i < eLArr.size)
            (acc' : List FlatHomWitness) : List FlatHomWitness :=
          if acc'.length >= maxMatches then acc'
          else if hj : j < eGArr.size then
            if usedE.getD j false then
              tryJ (j + 1) hi acc'
            else
              let eG := eGArr[j]
              if eG.label == eL.label &&
                 eG.src.length == eL.src.length &&
                 eG.tgt.length == eL.tgt.length then
                let vPairs := eL.src.zip eG.src ++ eL.tgt.zip eG.tgt
                match assignPhaseFunPairs L G vM vPairs with
                | none => tryJ (j + 1) hi acc'
                | some vM' =>
                  let eM' := if hi' : i < eM.size then eM.set i (some j) else eM
                  let usedE' := if hj' : j < usedE.size then usedE.set j true else usedE
                  let acc'' := matchEdges (i + 1) vM' eM' usedE' acc'
                  tryJ (j + 1) hi acc''
              else
                tryJ (j + 1) hi acc'
          else acc'
          termination_by (eLArr.size - i, eGArr.size - j)
        tryJ 0 hi acc
      else
        fillVerts 0 vM (eM.toList.map (·.getD 0)) acc
      termination_by (eLArr.size - i, eGArr.size + 1)
    (matchEdges 0 vMap0 eMap0 usedE0 []).reverse

/-! ### Phase Pushout-Complement Builder & Single-Step Realization -/

/-- Build the phase-decorated DPOI pushout complement `(C, iC, cG)` for a match `m : L → G`:
1. Constructs the underlying unphased pushout complement via `buildPushoutComplement`.
2. Checks that every deleted interior vertex `v` of `G` has exact phase equality
   `G.phases[v] == fiberBag m.vMap L.phases v`.
3. Computes context vertex phases `phasesC` by `bagSub? (G.phases[v]) (fiberBag m.vMap L.phases v)`
   for each kept vertex `v`, automatically splitting spider phases (matching phase `α` inside a
   spider of phase `α + β` and leaving `β` in context `C`). -/
def buildPhasePushoutComplement (L G : FlatPhaseHyp) (m : FlatHomWitness) :
    Option (FlatPhaseHyp × List ℕ × FlatHomWitness) :=
  match buildPushoutComplement L.toFlat G.toFlat m with
  | none => none
  | some (C, iC, cG) =>
    let keptFlag : Array Bool := cG.vMap.foldl (fun a v =>
      if h : v < a.size then a.set v true else a) (Array.replicate G.numV false)
    let delOk := (List.range G.numV).all (fun v =>
      if keptFlag.getD v false then true
      else G.phases.getD v [] == fiberBag m.vMap L.phases v)
    if !delOk then none
    else
      let rec buildPhasesC : List ℕ → Option (List PhaseBag)
        | [] => some []
        | v :: rest =>
          let lBag := fiberBag m.vMap L.phases v
          match bagSub? (G.phases.getD v []) lBag with
          | none => none
          | some rem =>
            match buildPhasesC rest with
            | none => none
            | some rems => some (rem :: rems)
      match buildPhasesC cG.vMap with
      | none => none
      | some phasesC =>
        some ({ toFlatOpenHyp := C, phases := phasesC }, iC, cG)

/-- Apply phase rule `ruleIdx` (oriented by `rev`) at match `m : L → G`, constructing the full
right pushout `H = R +_I C` with additively merged phase bags and certifying the witness via
`checkPhaseDPOIStep`. -/
def applyPhaseDPOIStep (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (ruleIdx : ℕ) (rev : Bool) (G : FlatPhaseHyp) (m : FlatHomWitness) :
    Option FlatPhaseDPOIStepWitness :=
  if hidx : ruleIdx < rules.length then
    let pair := rules[ruleIdx]
    let L := if rev then pair.2 else pair.1
    let R := if rev then pair.1 else pair.2
    if L.inArity != R.inArity || L.outArity != R.outArity then none
    else
      match buildPhasePushoutComplement L G m with
      | none => none
      | some (C, iC, cG) =>
        let iR := R.inMap ++ R.outMap
        let pairs := iR.zip (iC.map (· + R.numV))
        let res := DPOFlat.coeqVerts (R.numV + C.numV) pairs
        let W := res.1
        let q := res.2
        let nVMap := (List.range R.numV).map (fun x => q.getD x W)
        let cHVMap := (List.range C.numV).map (fun y => q.getD (R.numV + y) W)
        let nEMap := List.range R.edges.length
        let cHEMap := (List.range C.edges.length).map (· + R.edges.length)
        let hEdges :=
          R.edges.map (FlatOpenHyp.mapEdgeVerts nVMap) ++
          C.edges.map (FlatOpenHyp.mapEdgeVerts cHVMap)
        let hPhases := (List.range W).map (fun v =>
          mergeSorted (fiberBag nVMap R.phases v) (fiberBag cHVMap C.phases v))
        let HFlat : FlatOpenHyp :=
          { inArity := G.inArity
            outArity := G.outArity
            numV := W
            inMap := C.inMap.map (fun y => cHVMap.getD y W)
            outMap := C.outMap.map (fun y => cHVMap.getD y W)
            edges := hEdges }
        let H : FlatPhaseHyp := { toFlatOpenHyp := HFlat, phases := hPhases }
        let flatStep : FlatDPOIStepWitness :=
          { ruleIdx := ruleIdx
            rev := rev
            C := C.toFlat
            iC := iC
            m := m
            cG := cG
            n := { vMap := nVMap, eMap := nEMap }
            cH := { vMap := cHVMap, eMap := cHEMap }
            next := HFlat }
        let w : FlatPhaseDPOIStepWitness :=
          { step := flatStep, phasesC := C.phases, phasesNext := hPhases }
        if checkPhaseDPOIStep sig rules G H w then some w else none
  else
    none

/-! ### Phase Structural Fingerprinting, Tiers, and Match Enumeration -/

/-- Total number of symbolic phase atoms across all vertices of `G`. -/
def totalPhaseAtoms (G : FlatPhaseHyp) : ℕ :=
  G.phases.foldl (fun acc b => acc + b.length) 0

/-- Deterministic collision-resistant hash of a canonical sorted `PhaseBag`. -/
def hashPhaseBag (b : PhaseBag) : ℕ :=
  b.foldl (fun acc x => acc * 131 + (x + 1)) b.length

/-- Isomorphism-invariant structural + phase fingerprint of `G : FlatPhaseHyp`:
`[inArity, outArity, numV, numEdges, totalPhaseAtoms]`, followed by sorted edge labels, sorted
global phase atoms, and sorted per-vertex `(inDeg, outDeg, bdryInDeg, bdryOutDeg, phaseHash)`
codes. Two phase-isomorphic graphs always share identical fingerprints. -/
def phaseGraphFingerprint (G : FlatPhaseHyp) : List ℕ :=
  let lbls := sortNats (G.edges.map (·.label))
  let allAtoms := sortNats G.phases.flatten
  let inD := G.edges.foldl (fun a e => e.src.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let outD := G.edges.foldl (fun a e => e.tgt.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let bIn := G.inMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let bOut := G.outMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let vCodes := sortNats ((List.range G.numV).map fun v =>
    let deg := (((inD.getD v 0) * 32 + outD.getD v 0) * 32 + bIn.getD v 0) * 32 + bOut.getD v 0
    deg * 1009 + hashPhaseBag (G.phases.getD v []))
  [G.inArity, G.outArity, G.numV, G.edges.length, allAtoms.length] ++ lbls ++ allAtoms ++ vCodes

/-- Priority tier for a phase-decorated DPOI rewrite step `L ⇒ R`:
* `0`: edge-reducing (`|R.edges| < |L.edges|`), or equal edges and phase-atom-reducing
* `1`: equal edges and equal phase-atom count
* `2`: edge- or phase-expanding from a non-trivial pattern (`|L.edges| > 0 ∨ atoms(L) > 0`)
* `3`: pure zero-phase wire insertion (`|L.edges| = 0 ∧ atoms(L) = 0`) -/
def phaseMoveTier (L R : FlatPhaseHyp) : ℕ :=
  let eL := L.edges.length
  let eR := R.edges.length
  let pL := totalPhaseAtoms L
  let pR := totalPhaseAtoms R
  if eR < eL then 0
  else if eR == eL then
    if pR < pL then 0
    else if pR == pL then 1
    else if eL == 0 && pL == 0 then 3
    else 2
  else
    if eL == 0 && pL == 0 then 3 else 2

/-- Summary of a valid phase-decorated DPOI match for diagnostics and search. -/
structure FoundPhaseMatch where
  ruleIdx : ℕ
  rev : Bool
  step : FlatPhaseDPOIStepWitness
  isConvex : Bool
  tier : ℕ := 1
  deriving Repr

/-- Vertices of `G` that are incident to at least one edge or carry a non-empty phase bag. -/
def activePhaseVertices (G : FlatPhaseHyp) : Array Bool :=
  let inc := incidentVertices G.toFlat
  (List.range G.numV).foldl (fun a v =>
    if (G.phases.getD v []).isEmpty then a
    else if h : v < a.size then a.set v true else a) inc

/-- Enumerate valid phase-decorated DPOI matches of `rules` on `G` respecting per-rule orientations
`dirs`. When `pruneWireInsert = true` and `G` has edges or phases, pure zero-phase wire insertions
are restricted to active vertices (incident to an edge or carrying a non-empty phase). -/
def findAllPhaseMatchesDirected (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (dirs : List RuleDir) (G : FlatPhaseHyp) (maxPerRule : ℕ := 16)
    (pruneWireInsert : Bool := false) : List FoundPhaseMatch :=
  let hasActive := !G.edges.isEmpty || totalPhaseAtoms G > 0
  let actV := if pruneWireInsert && hasActive then activePhaseVertices G else #[]
  let rec goRules (idx : ℕ) (rs : List (FlatPhaseHyp × FlatPhaseHyp)) (ds : List RuleDir)
      (acc : List FoundPhaseMatch) : List FoundPhaseMatch :=
    match rs with
    | [] => acc.reverse
    | (L, R) :: rest =>
      let dir := ds.headD .both
      let ds' := ds.tail
      let tryDir (rev : Bool) (pat rhs : FlatPhaseHyp) (acc' : List FoundPhaseMatch) :
          List FoundPhaseMatch :=
        let tier := phaseMoveTier pat rhs
        let ms := findPhaseMatches pat G maxPerRule
        let isPureInsert :=
          pat.edges.isEmpty && totalPhaseAtoms pat == 0 &&
          (!rhs.edges.isEmpty || totalPhaseAtoms rhs > 0)
        ms.foldl (fun a m =>
          let okWire :=
            if pruneWireInsert && hasActive && isPureInsert then
              m.vMap.all (fun v => actV.getD v false)
            else true
          if !okWire then a
          else
            match applyPhaseDPOIStep sig rules idx rev G m with
            | none => a
            | some step =>
              let cvx := checkConvexMatch pat.toFlat G.toFlat m
              { ruleIdx := idx, rev := rev, step := step,
                isConvex := cvx, tier := tier } :: a) acc'
      let acc1 :=
        if dir == .both || dir == .fwd then tryDir false L R acc else acc
      let acc2 :=
        if (dir == .both || dir == .bwd) && !(dir == .both && L == R) then
          tryDir true R L acc1
        else acc1
      goRules (idx + 1) rest ds' acc2
  goRules 0 rules dirs []

/-- Enumerate all valid phase-decorated DPOI matches of `rules` (in both orientations) on `G`. -/
def findAllPhaseMatches (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (G : FlatPhaseHyp) (maxPerRule : ℕ := 16) : List FoundPhaseMatch :=
  findAllPhaseMatchesDirected sig rules (rules.map fun _ => .both) G maxPerRule false

/-! ### Step Reversal, Iso Post-Composition, and Tiered Bidirectional Search -/

/-- Reverse a single phase-decorated DPOI step `prev ⇒ w.nextHyp` into `w.nextHyp ⇒ prev`. -/
def reversePhaseStep (prev : FlatPhaseHyp) (w : FlatPhaseDPOIStepWitness) :
    FlatPhaseDPOIStepWitness where
  step := reverseStep prev.toFlat w.step
  phasesC := w.phasesC
  phasesNext := prev.phases

/-- Post-compose the right leg of a phase DPOI step `G ⇒ w.nextHyp` with an isomorphism
`iso : w.nextHyp ≅ target`, yielding a valid phase DPOI step `G ⇒ target`. -/
def postCompPhaseStepIso (w : FlatPhaseDPOIStepWitness) (target : FlatPhaseHyp)
    (iso : FlatIsoWitness) : FlatPhaseDPOIStepWitness where
  step := postCompStepIso w.step target.toFlat iso
  phasesC := w.phasesC
  phasesNext := target.phases

/-- Reverse a path `(G₀, steps)` ending at `G_end` into a chain from `G_end` back to `G₀`. -/
def reversePhasePath (G₀ : FlatPhaseHyp) (steps : List FlatPhaseDPOIStepWitness) :
    List FlatPhaseDPOIStepWitness :=
  let rec go (prev : FlatPhaseHyp) (ss acc : List FlatPhaseDPOIStepWitness) :
      List FlatPhaseDPOIStepWitness :=
    match ss with
    | [] => acc
    | s :: rest => go s.nextHyp rest (reversePhaseStep prev s :: acc)
  go G₀ steps []

/-- Glue a forward path `G₁ ⇒* M₁`, an isomorphism `w : M₁ ≅ M₂`, and a backward path
`G₂ ⇒* M₂` into a single verified chain `G₁ ⇒* G₂`. -/
def gluePhasePaths (_G₁ G₂ : FlatPhaseHyp)
    (fwdSteps bwdSteps : List FlatPhaseDPOIStepWitness)
    (M₁ M₂ : FlatPhaseHyp) (w : FlatIsoWitness) : Option (List FlatPhaseDPOIStepWitness) :=
  let bwdRev := reversePhasePath G₂ bwdSteps
  match fwdSteps.reverse, bwdRev with
  | [], [] => none
  | lastFwd :: initFwdRev, _ =>
    let lastFwd' := postCompPhaseStepIso lastFwd M₂ w
    some (initFwdRev.reverse ++ [lastFwd'] ++ bwdRev)
  | [], _ =>
    match bwdSteps.reverse with
    | [] => none
    | lastBwd :: initBwdRev =>
      let bwdAdjusted := initBwdRev.reverse ++ [postCompPhaseStepIso lastBwd M₁ (invertIso w)]
      some (reversePhasePath G₂ bwdAdjusted)

/-- A phase search state with cached structural + phase fingerprint and cumulative priority cost. -/
structure PhaseSearchState where
  hyp : FlatPhaseHyp
  fp : List ℕ
  path : List FlatPhaseDPOIStepWitness
  cost : ℕ

/-- Check if `(H, fp)` is phase-isomorphic to any state stored in `states`, using `fp` for fast
rejection before running `findPhaseIso`. -/
def findPhaseIsoInStates (H : FlatPhaseHyp) (fp : List ℕ) (states : Array PhaseSearchState) :
    Option (PhaseSearchState × FlatIsoWitness) :=
  states.findSome? fun st =>
    if st.fp != fp then none
    else
      match findPhaseIso H st.hyp with
      | some w => some (st, w)
      | none => none

/-- Pop the lowest-cost (tie-broken by fewest edges + phase atoms, then shortest path) state from
an open array, returning `(best, remaining)`. -/
def popBestPhaseState (openArr : Array PhaseSearchState) :
    Option (PhaseSearchState × Array PhaseSearchState) :=
  if h0 : 0 < openArr.size then
    let score (st : PhaseSearchState) : ℕ × ℕ × ℕ :=
      (st.cost, st.hyp.edges.length + totalPhaseAtoms st.hyp, st.path.length)
    let rec findBest (i bestIdx : ℕ) (bestScore : ℕ × ℕ × ℕ) : ℕ :=
      if hi : i < openArr.size then
        let sc := score openArr[i]
        let better :=
          sc.1 < bestScore.1 ||
          (sc.1 == bestScore.1 && sc.2.1 < bestScore.2.1) ||
          (sc.1 == bestScore.1 && sc.2.1 == bestScore.2.1 && sc.2.2 < bestScore.2.2)
        if better then findBest (i + 1) i sc else findBest (i + 1) bestIdx bestScore
      else bestIdx
      termination_by openArr.size - i
    let bi := findBest 1 0 (score openArr[0])
    if hbi : bi < openArr.size then
      let best := openArr[bi]
      let rest := openArr.eraseIdx bi hbi
      some (best, rest)
    else none
  else none

/-- Expand a single phase state `cur` against `rules`/`dirs`, updating `(visited, openArr)` and
immediately returning a meeting pair if any successor is phase-isomorphic to a state in `other`. -/
def expandOnePhaseState (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (dirs : List RuleDir) (cur : PhaseSearchState)
    (visited openArr other : Array PhaseSearchState)
    (maxEdges maxVerts maxAtoms maxVisited maxDepth : ℕ) :
    Sum (PhaseSearchState × PhaseSearchState × FlatIsoWitness)
        (Array PhaseSearchState × Array PhaseSearchState) :=
  if cur.path.length >= maxDepth then Sum.inr (visited, openArr)
  else
    let foundMatches := findAllPhaseMatchesDirected sig rules dirs cur.hyp 16 true
    let rec go (ms : List FoundPhaseMatch) (vis op : Array PhaseSearchState) :
        Sum (PhaseSearchState × PhaseSearchState × FlatIsoWitness)
            (Array PhaseSearchState × Array PhaseSearchState) :=
      match ms with
      | [] => Sum.inr (vis, op)
      | fm :: rest =>
        if vis.size >= maxVisited then Sum.inr (vis, op)
        else
          let H := fm.step.nextHyp
          if H.edges.length > maxEdges || H.numV > maxVerts || totalPhaseAtoms H > maxAtoms then
            go rest vis op
          else
            let fpH := phaseGraphFingerprint H
            let newState : PhaseSearchState :=
              { hyp := H
                fp := fpH
                path := cur.path ++ [fm.step]
                cost := cur.cost + tierCost fm.tier }
            match findPhaseIsoInStates H fpH other with
            | some (oSt, w) => Sum.inl (newState, oSt, w)
            | none =>
              if (findPhaseIsoInStates H fpH vis).isSome then
                go rest vis op
              else
                go rest (vis.push newState) (op.push newState)
    go foundMatches visited openArr

/-- **Tiered Bidirectional Best-First Phase DPOI Search**: searches for a phase-decorated DPOI
rewrite chain `G₁ ⇒* G₂` respecting per-rule orientations `dirs`, using `phaseGraphFingerprint`
for fast iso-deduplication and certifying the result via `checkPhaseDPOIChain`. -/
def searchPhaseDPOIChainDirected (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (dirs : List RuleDir) (G₁ G₂ : FlatPhaseHyp)
    (maxHalfDepth : ℕ := 5) (maxExpansions : ℕ := 180) (maxVisited : ℕ := 260) :
    Option (Sum FlatIsoWitness (List FlatPhaseDPOIStepWitness)) :=
  match findPhaseIso G₁ G₂ with
  | some w => some (Sum.inl w)
  | none =>
    let bwdDirs := dirs.map RuleDir.flip
    let maxE := max G₁.edges.length G₂.edges.length + 6
    let maxV := max G₁.numV G₂.numV + 8
    let maxA := max (totalPhaseAtoms G₁) (totalPhaseAtoms G₂) + 8
    let s1 : PhaseSearchState :=
      { hyp := G₁, fp := phaseGraphFingerprint G₁, path := [], cost := 0 }
    let s2 : PhaseSearchState :=
      { hyp := G₂, fp := phaseGraphFingerprint G₂, path := [], cost := 0 }
    let rec loop (rem : ℕ) (turnFwd : Bool)
        (fwdVis fwdOpen bwdVis bwdOpen : Array PhaseSearchState) :
        Option (Sum FlatIsoWitness (List FlatPhaseDPOIStepWitness)) :=
      match rem with
      | 0 => none
      | rem' + 1 =>
        if fwdOpen.isEmpty && bwdOpen.isEmpty then none
        else
          let doFwd :=
            if fwdOpen.isEmpty then false
            else if bwdOpen.isEmpty then true
            else turnFwd
          if doFwd then
            match popBestPhaseState fwdOpen with
            | none => none
            | some (cur, fwdOpen') =>
              match expandOnePhaseState sig rules dirs cur fwdVis fwdOpen' bwdVis
                  maxE maxV maxA maxVisited maxHalfDepth with
              | Sum.inl (st1, st2, w) =>
                match gluePhasePaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp w with
                | some chain =>
                  if checkPhaseDPOIChain sig rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (fwdVis', fwdOpen'') =>
                loop rem' false fwdVis' fwdOpen'' bwdVis bwdOpen
          else
            match popBestPhaseState bwdOpen with
            | none => none
            | some (cur, bwdOpen') =>
              match expandOnePhaseState sig rules bwdDirs cur bwdVis bwdOpen' fwdVis
                  maxE maxV maxA maxVisited maxHalfDepth with
              | Sum.inl (st2, st1, w) =>
                match gluePhasePaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp (invertIso w) with
                | some chain =>
                  if checkPhaseDPOIChain sig rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (bwdVis', bwdOpen'') =>
                loop rem' true fwdVis fwdOpen bwdVis' bwdOpen''
    loop maxExpansions true #[s1] #[s1] #[s2] #[s2]

/-- Bidirectional phase DPOI search with all rules bidirectional. -/
def searchPhaseDPOIChain (sig : FlatSig) (rules : List (FlatPhaseHyp × FlatPhaseHyp))
    (G₁ G₂ : FlatPhaseHyp) (maxHalfDepth : ℕ := 5) (maxVisited : ℕ := 260) :
    Option (Sum FlatIsoWitness (List FlatPhaseDPOIStepWitness)) :=
  searchPhaseDPOIChainDirected sig rules (rules.map fun _ => .both) G₁ G₂
    maxHalfDepth 180 maxVisited

end CoherenceTheorems.DPOMatcher
