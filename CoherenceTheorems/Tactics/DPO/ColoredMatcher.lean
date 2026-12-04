/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.ColoredFlat
public import CoherenceTheorems.Tactics.DPO.Matcher

/-!
# Computable Colored Hypergraph Isomorphism, DPOI Matching, and Bidirectional Search

Pure computable search algorithms operating on `FlatColoredHyp` with zero `Lean` meta imports,
producing kernel-verifiable witnesses (`FlatColoredIsoWitness`, `FlatColoredHomWitness`,
`FlatColoredDPOIStepWitness`):

* `findColoredIso`: boundary-anchored, color-preserving backtracking isomorphism search `G₁ ≅ G₂`,
  including color-aware matching of isolated vertices, verified by `checkColoredIso`.
* `findColoredMatches`: color-preserving, edge-injective hypergraph homomorphism search `L → G`.
* `buildColoredPushoutComplement`: colored BGKSZ DPOI pushout-complement construction checking
  interior-identification, outer-boundary, and dangling conditions, verified by
  `checkColoredDiscretePushout`.
* `applyColoredDPOIStep`: full single-step colored DPOI witness builder verified by
  `checkColoredDPOIStep`.
* `coloredGraphFingerprint`: canonical color-aware isomorphism invariant for fast deduplication
  and bidirectional lookup.
* `findAllColoredMatchesDirected`: enumerates valid colored DPOI matches respecting per-rule
  orientations (`RuleDir`).
* `searchColoredDPOIChainDirected`: tiered bidirectional best-first search producing a
  `checkColoredDPOIChain`-verified witness sequence `G₁ ⇒* G₂`.
-/

@[expose] public section

namespace CoherenceTheorems.Tactics.DPO.ColoredMatcher

open CoherenceTheorems
open CoherenceTheorems.DPOMatcher
open CoherenceTheorems.Tactics.DPO.ColoredFlat

/-! ### Color-Aware Partial Assignment Helpers -/

/-- Assign `u ↦ v` in a partial function `m`, failing if vertex colors disagree or on conflict. -/
def assignColorFun (L G : FlatColoredHyp) (m : Array (Option ℕ)) (u v : ℕ) :
    Option (Array (Option ℕ)) :=
  if L.vColor.getD u 0 == G.vColor.getD v 0 then
    assignFun m u v
  else
    none

/-- Assign a list of `(u, v)` pairs in a partial function `m` with vertex-color checks. -/
def assignColorFunPairs (L G : FlatColoredHyp) (m : Array (Option ℕ)) :
    List (ℕ × ℕ) → Option (Array (Option ℕ))
  | [] => some m
  | (u, v) :: rest =>
    match assignColorFun L G m u v with
    | none => none
    | some m' => assignColorFunPairs L G m' rest

/-- Assign `u ↔ v` in a partial bijection `(fwd, inv)`, failing if vertex colors disagree or on
bijection conflict. -/
def assignColorBij (G₁ G₂ : FlatColoredHyp) (fwd inv : Array (Option ℕ)) (u v : ℕ) :
    Option (Array (Option ℕ) × Array (Option ℕ)) :=
  if G₁.vColor.getD u 0 == G₂.vColor.getD v 0 then
    assignBij fwd inv u v
  else
    none

/-- Assign a list of `(u, v)` pairs in a partial bijection `(fwd, inv)` with exact color checks. -/
def assignColorBijPairs (G₁ G₂ : FlatColoredHyp) (fwd inv : Array (Option ℕ)) :
    List (ℕ × ℕ) → Option (Array (Option ℕ) × Array (Option ℕ))
  | [] => some (fwd, inv)
  | (u, v) :: rest =>
    match assignColorBij G₁ G₂ fwd inv u v with
    | none => none
    | some (fwd', inv') => assignColorBijPairs G₁ G₂ fwd' inv' rest

/-- Extract the first vertex `y` from `free` whose color in `G₂` equals `targetColor`, returning
`(y, remainingFree)`. -/
def takeMatchingColor (G₂ : FlatColoredHyp) (targetColor : ℕ) :
    List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | y :: rest =>
    if G₂.vColor.getD y 0 == targetColor then
      some (y, rest)
    else
      match takeMatchingColor G₂ targetColor rest with
      | none => none
      | some (found, rest') => some (found, y :: rest')

/-- Complete any unassigned isolated vertices in a partial bijection by pairing vertices of equal
color. -/
def completeColorBij (G₁ G₂ : FlatColoredHyp) (fwd inv : Array (Option ℕ)) :
    Option (List ℕ × List ℕ) :=
  let freeInv := (List.range inv.size).filter (fun y => (inv.getD y none).isNone)
  let rec go (i : ℕ) (f iv : Array (Option ℕ)) (free : List ℕ) :
      Option (Array (Option ℕ) × Array (Option ℕ)) :=
    if h : i < f.size then
      match f[i] with
      | some _ => go (i + 1) f iv free
      | none =>
        match takeMatchingColor G₂ (G₁.vColor.getD i 0) free with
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

/-! ### Color-Preserving Hypergraph Isomorphism Finder -/

/-- Quick structural + color-multiset compatibility check before backtracking iso search. -/
def quickColoredIsoCompat (G₁ G₂ : FlatColoredHyp) : Bool :=
  (G₁.inL.length == G₂.inL.length) &&
  (G₁.outL.length == G₂.outL.length) &&
  (G₁.inColorsNat == G₂.inColorsNat) &&
  (G₁.outColorsNat == G₂.outColorsNat) &&
  (G₁.numV == G₂.numV) &&
  (G₁.vColor.length == G₁.numV) &&
  (G₂.vColor.length == G₂.numV) &&
  (G₁.edges.length == G₂.edges.length) &&
  (sortNats G₁.vColor == sortNats G₂.vColor)

/-- Backtracking boundary- and color-preserving hypergraph isomorphism finder `G₁ ≅ G₂`.
Always double-checks the returned witness with `checkColoredIso`. -/
def findColoredIso (cs : ColoredFlatSig) (G₁ G₂ : FlatColoredHyp) :
    Option FlatColoredIsoWitness :=
  if !quickColoredIsoCompat G₁ G₂ then none
  else
    let nV := G₁.numV
    let nE := G₁.edges.length
    let vFwd0 : Array (Option ℕ) := Array.replicate nV none
    let vInv0 : Array (Option ℕ) := Array.replicate nV none
    let eFwd0 : Array (Option ℕ) := Array.replicate nE none
    let eInv0 : Array (Option ℕ) := Array.replicate nE none
    let bdryPairs := G₁.inL.zip G₂.inL ++ G₁.outL.zip G₂.outL
    match assignColorBijPairs G₁ G₂ vFwd0 vInv0 bdryPairs with
    | none => none
    | some (vFwd1, vInv1) =>
      let e₁Arr := G₁.edges.toArray
      let e₂Arr := G₂.edges.toArray
      let rec searchEdge (i : ℕ) (vF vI eF eI : Array (Option ℕ)) :
          Option FlatColoredIsoWitness :=
        if hi : i < e₁Arr.size then
          let e₁ := e₁Arr[i]
          let rec tryJ (j : ℕ) (hi : i < e₁Arr.size) : Option FlatColoredIsoWitness :=
            if hj : j < e₂Arr.size then
              if (eI.getD j none).isSome then
                tryJ (j + 1) hi
              else
                let e₂ := e₂Arr[j]
                if e₂.label == e₁.label &&
                   e₂.src.length == e₁.src.length &&
                   e₂.tgt.length == e₁.tgt.length then
                  let vPairs := e₁.src.zip e₂.src ++ e₁.tgt.zip e₂.tgt
                  match assignColorBijPairs G₁ G₂ vF vI vPairs with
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
          match completeColorBij G₁ G₂ vF vI with
          | none => none
          | some (vfList, viList) =>
            let efList := eF.toList.map (·.getD 0)
            let eiList := eI.toList.map (·.getD 0)
            let w : FlatColoredIsoWitness :=
              { vFwd := vfList, vInv := viList, eFwd := efList, eInv := eiList }
            if checkColoredIso cs G₁ G₂ w then some w else none
        termination_by (e₁Arr.size - i, e₂Arr.size + 1)
      searchEdge 0 vFwd1 vInv1 eFwd0 eInv0

/-! ### Color-Preserving Edge-Injective Homomorphism Matcher -/

/-- Enumerate color-preserving, edge-injective hypergraph homomorphisms `L → G` (up to `maxMatches`
results). Non-injective vertex mappings are permitted on vertices of equal color, as required by
thick-wire Frobenius DPOI rewriting. -/
def findColoredMatches (_cs : ColoredFlatSig) (L G : FlatColoredHyp)
    (maxMatches : ℕ := 64) : List FlatColoredHomWitness :=
  if L.edges.length > G.edges.length then []
  else if L.numV > 0 && G.numV == 0 then []
  else
    let eLArr := L.edges.toArray
    let eGArr := G.edges.toArray
    let vMap0 : Array (Option ℕ) := Array.replicate L.numV none
    let eMap0 : Array (Option ℕ) := Array.replicate L.edges.length none
    let usedE0 : Array Bool := Array.replicate G.edges.length false
    let rec fillVerts (u : ℕ) (vM : Array (Option ℕ)) (eList : List ℕ)
        (acc : List FlatColoredHomWitness) : List FlatColoredHomWitness :=
      if acc.length >= maxMatches then acc
      else if hu : u < vM.size then
        match vM[u] with
        | some _ => fillVerts (u + 1) vM eList acc
        | none =>
          let uCol := L.vColor.getD u 0
          let rec tryV (v : ℕ) (acc' : List FlatColoredHomWitness) :
              List FlatColoredHomWitness :=
            if acc'.length >= maxMatches then acc'
            else if v < G.numV then
              let acc'' :=
                if G.vColor.getD v 0 == uCol then
                  fillVerts (u + 1) (vM.set u (some v)) eList acc'
                else acc'
              tryV (v + 1) acc''
            else acc'
            termination_by (vM.size - u, G.numV - v)
          tryV 0 acc
      else
        let w : FlatColoredHomWitness := { vMap := vM.toList.map (·.getD 0), eMap := eList }
        if checkColoredHom L G w then w :: acc else acc
      termination_by (vM.size - u, G.numV + 1)
    let rec matchEdges (i : ℕ) (vM eM : Array (Option ℕ)) (usedE : Array Bool)
        (acc : List FlatColoredHomWitness) : List FlatColoredHomWitness :=
      if acc.length >= maxMatches then acc
      else if hi : i < eLArr.size then
        let eL := eLArr[i]
        let rec tryJ (j : ℕ) (hi : i < eLArr.size)
            (acc' : List FlatColoredHomWitness) : List FlatColoredHomWitness :=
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
                match assignColorFunPairs L G vM vPairs with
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

/-! ### Colored Pushout-Complement Builder & Single-Step DPOI Realization -/

/-- Build the colored BGKSZ DPOI pushout complement `(C, iC, cG)` for a match `m : L → G`,
checking interior-identification, outer-boundary, and dangling conditions, preserving vertex
colors, and certifying the square with `checkColoredDiscretePushout`. -/
def buildColoredPushoutComplement (L G : FlatColoredHyp) (m : FlatColoredHomWitness) :
    Option (FlatColoredHyp × List ℕ × FlatColoredHomWitness) :=
  let iL := L.inL ++ L.outL
  let I_n := iL.length
  let isBdryL : Array Bool := iL.foldl (fun a x =>
    if h : x < a.size then a.set x true else a) (Array.replicate L.numV false)
  let hitCountG : Array ℕ := (List.range L.numV).foldl (fun a x =>
    let v := m.vMap.getD x G.numV
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let identOk := (List.range L.numV).all (fun x =>
    if isBdryL.getD x false then true
    else
      let v := m.vMap.getD x G.numV
      hitCountG.getD v 0 == 1)
  if !identOk then none
  else
    let delV : Array Bool := (List.range L.numV).foldl (fun a x =>
      if isBdryL.getD x false then a
      else
        let v := m.vMap.getD x G.numV
        if h : v < a.size then a.set v true else a) (Array.replicate G.numV false)
    let bdryGOk := (G.inL ++ G.outL).all (fun v => !(delV.getD v false))
    if !bdryGOk then none
    else
      let matchedE : Array Bool := m.eMap.foldl (fun a j =>
        if h : j < a.size then a.set j true else a) (Array.replicate G.edges.length false)
      let danglingOk := (List.range G.edges.length).all (fun j =>
        if matchedE.getD j false then true
        else
          let e := G.edges.getD j default
          (e.src ++ e.tgt).all (fun v => !(delV.getD v false)))
      if !danglingOk then none
      else
        let keptV := (List.range G.numV).filter (fun v => !(delV.getD v false))
        let gToC : Array ℕ :=
          (keptV.zip (List.range keptV.length)).foldl (fun a p =>
            if h : p.1 < a.size then a.set p.1 p.2 else a)
            (Array.replicate G.numV keptV.length)
        let keptEIdx := (List.range G.edges.length).filter (fun j => !(matchedE.getD j false))
        let cEdges : List FlatColoredEdge := keptEIdx.map (fun j =>
          let e := G.edges.getD j default
          { label := e.label
            src := e.src.map (fun v => gToC.getD v keptV.length)
            tgt := e.tgt.map (fun v => gToC.getD v keptV.length) })
        let C : FlatColoredHyp :=
          { numV := keptV.length
            vColor := keptV.map (fun v => G.vColor.getD v 0)
            edges := cEdges
            inL := G.inL.map (fun v => gToC.getD v keptV.length)
            outL := G.outL.map (fun v => gToC.getD v keptV.length) }
        let iC := iL.map (fun x => gToC.getD (m.vMap.getD x G.numV) keptV.length)
        let cG : FlatColoredHomWitness := { vMap := keptV, eMap := keptEIdx }
        if checkColoredDiscretePushout I_n L C G iL iC m cG then
          some (C, iC, cG)
        else
          none

/-- Apply colored rule `ruleIdx` (oriented by `rev`) at match `m : L → G`, constructing the full
right pushout `H = R +_I C` with monochromatic vertex colors and certifying the witness via
`checkColoredDPOIStep`. -/
def applyColoredDPOIStep (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp))
    (ruleIdx : ℕ) (rev : Bool) (G : FlatColoredHyp) (m : FlatColoredHomWitness) :
    Option FlatColoredDPOIStepWitness :=
  if hidx : ruleIdx < rules.length then
    let pair := rules[ruleIdx]
    let L := if rev then pair.2 else pair.1
    let R := if rev then pair.1 else pair.2
    if L.inColorsNat != R.inColorsNat || L.outColorsNat != R.outColorsNat then none
    else
      match buildColoredPushoutComplement L G m with
      | none => none
      | some (C, iC, cG) =>
        let iR := R.inL ++ R.outL
        let pairs := iR.zip (iC.map (· + R.numV))
        let res := DPOFlat.coeqVerts (R.numV + C.numV) pairs
        let W := res.1
        let q := res.2
        let allColors := R.vColor ++ C.vColor
        let hVColor := (List.range W).map (fun w => DPOFlat.lookupParallel q allColors w 0)
        let nVMap := (List.range R.numV).map (fun x => q.getD x W)
        let cHVMap := (List.range C.numV).map (fun y => q.getD (R.numV + y) W)
        let nEMap := List.range R.edges.length
        let cHEMap := (List.range C.edges.length).map (· + R.edges.length)
        let hEdges :=
          R.edges.map (FlatColoredHyp.mapEdgeVerts nVMap) ++
          C.edges.map (FlatColoredHyp.mapEdgeVerts cHVMap)
        let H : FlatColoredHyp :=
          { numV := W
            vColor := hVColor
            edges := hEdges
            inL := C.inL.map (fun y => cHVMap.getD y W)
            outL := C.outL.map (fun y => cHVMap.getD y W) }
        let step : FlatColoredDPOIStepWitness :=
          { ruleIdx := ruleIdx
            rev := rev
            C := C
            iC := iC
            m := m
            cG := cG
            n := { vMap := nVMap, eMap := nEMap }
            cH := { vMap := cHVMap, eMap := cHEMap }
            next := H }
        if checkColoredDPOIStep cs rules G H step then some step else none
  else
    none

/-! ### Convexity Diagnostic -/

/-- Check whether a colored match `m : L → G` is convex in `G` (no directed path in `G` leaves
`m(L)` via an unmatched edge and returns to a vertex in `m(L)`). -/
def checkColoredConvexMatch (_L G : FlatColoredHyp) (m : FlatColoredHomWitness) : Bool :=
  let inImg : Array Bool := m.vMap.foldl (fun a v =>
    if h : v < a.size then a.set v true else a) (Array.replicate G.numV false)
  let matchedE : Array Bool := m.eMap.foldl (fun a j =>
    if h : j < a.size then a.set j true else a) (Array.replicate G.edges.length false)
  let adj : Array (List ℕ) := G.edges.foldl (fun a e =>
    e.src.foldl (fun a' u =>
      if h : u < a'.size then a'.set u (e.tgt ++ a'[u]) else a') a)
    (Array.replicate G.numV [])
  let startOut : List ℕ :=
    (List.range G.edges.length).foldl (fun acc j =>
      if matchedE.getD j false then acc
      else
        let e := G.edges.getD j default
        if e.src.any (fun u => inImg.getD u false) then e.tgt ++ acc else acc) []
  let rec bfs (fuel : ℕ) (queue : List ℕ) (vis : Array Bool) : Bool :=
    match fuel, queue with
    | 0, _ => true
    | _, [] => true
    | fuel' + 1, v :: rest =>
      if inImg.getD v false then false
      else if vis.getD v false then bfs fuel' rest vis
      else
        let vis' := if h : v < vis.size then vis.set v true else vis
        bfs fuel' (rest ++ adj.getD v []) vis'
  bfs (G.numV * (G.edges.length + 1) + 1) startOut (Array.replicate G.numV false)

/-! ### Color-Aware Structural Fingerprinting, Tiers, and Match Enumeration -/

/-- Isomorphism-invariant color-aware structural fingerprint of `G : FlatColoredHyp`:
`[inL.length, outL.length, numV, numEdges]` followed by ordered boundary colors, sorted edge
labels, sorted vertex colors, and sorted per-vertex `(inDeg, outDeg, bdryInDeg, bdryOutDeg, color)`
codes. Two color-isomorphic graphs always have identical fingerprints. -/
def coloredGraphFingerprint (G : FlatColoredHyp) : List ℕ :=
  let lbls := sortNats (G.edges.map (·.label))
  let cols := sortNats G.vColor
  let inD := G.edges.foldl (fun a e => e.src.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let outD := G.edges.foldl (fun a e => e.tgt.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let bIn := G.inL.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let bOut := G.outL.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let vCodes := sortNats ((List.range G.numV).map fun v =>
    let deg := (((inD.getD v 0) * 32 + outD.getD v 0) * 32 + bIn.getD v 0) * 32 + bOut.getD v 0
    deg * 1009 + G.vColor.getD v 0)
  [G.inL.length, G.outL.length, G.numV, G.edges.length] ++
    G.inColorsNat ++ G.outColorsNat ++ lbls ++ cols ++ vCodes

/-- Priority tier for a colored DPOI rewrite step `L ⇒ R`:
* `0`: edge-reducing (`|R.edges| < |L.edges|`)
* `1`: edge-preserving with edges (`|L.edges| = |R.edges| > 0`)
* `2`: edge-expanding with edges (`0 < |L.edges| < |R.edges|`)
* `3`: pure-wire insertion (`|L.edges| = 0 < |R.edges|`) -/
def coloredMoveTier (L R : FlatColoredHyp) : ℕ :=
  if L.edges.isEmpty then
    if R.edges.isEmpty then 1 else 3
  else if R.edges.length < L.edges.length then 0
  else if R.edges.length == L.edges.length then 1
  else 2

/-- Summary of a valid colored DPOI match for diagnostic display and search. -/
structure FoundColoredMatch where
  ruleIdx : ℕ
  rev : Bool
  step : FlatColoredDPOIStepWitness
  isConvex : Bool
  tier : ℕ := 1
  deriving Repr

/-- Vertices of `G` incident to at least one hyperedge. -/
def coloredIncidentVertices (G : FlatColoredHyp) : Array Bool :=
  G.edges.foldl (fun a e =>
    (e.src ++ e.tgt).foldl (fun a' v =>
      if h : v < a'.size then a'.set v true else a') a)
    (Array.replicate G.numV false)

/-- Enumerate valid colored DPOI matches of `rules` on `G` respecting per-rule orientations
`dirs`. When `pruneWireInsert = true` and `G` has edges, pure-wire insertions (`|L.edges| = 0`)
are restricted to vertices incident to at least one edge of `G`. -/
def findAllColoredMatchesDirected (cs : ColoredFlatSig)
    (rules : List (FlatColoredHyp × FlatColoredHyp))
    (dirs : List RuleDir) (G : FlatColoredHyp) (maxPerRule : ℕ := 16)
    (pruneWireInsert : Bool := false) : List FoundColoredMatch :=
  let incV := if pruneWireInsert && !G.edges.isEmpty then coloredIncidentVertices G else #[]
  let rec goRules (idx : ℕ) (rs : List (FlatColoredHyp × FlatColoredHyp)) (ds : List RuleDir)
      (acc : List FoundColoredMatch) : List FoundColoredMatch :=
    match rs with
    | [] => acc.reverse
    | (L, R) :: rest =>
      let dir := ds.headD .both
      let ds' := ds.tail
      let tryDir (rev : Bool) (pat rhs : FlatColoredHyp) (acc' : List FoundColoredMatch) :
          List FoundColoredMatch :=
        let tier := coloredMoveTier pat rhs
        let ms := findColoredMatches cs pat G maxPerRule
        ms.foldl (fun a m =>
          let okWire :=
            if pruneWireInsert && !G.edges.isEmpty && pat.edges.isEmpty && !rhs.edges.isEmpty then
              m.vMap.all (fun v => incV.getD v false)
            else true
          if !okWire then a
          else
            match applyColoredDPOIStep cs rules idx rev G m with
            | none => a
            | some step =>
              let cvx := checkColoredConvexMatch pat G m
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

/-- Enumerate all valid colored DPOI matches of `rules` (in both orientations) on `G`. -/
def findAllColoredMatches (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp))
    (G : FlatColoredHyp) (maxPerRule : ℕ := 16) : List FoundColoredMatch :=
  findAllColoredMatchesDirected cs rules (rules.map fun _ => .both) G maxPerRule false

/-! ### Step Reversal, Iso Post-Composition, and Tiered Bidirectional Search -/

/-- Reverse a single colored DPOI step `prev ⇒ s.next` into `s.next ⇒ prev`. -/
def reverseColoredStep (prev : FlatColoredHyp) (s : FlatColoredDPOIStepWitness) :
    FlatColoredDPOIStepWitness where
  ruleIdx := s.ruleIdx
  rev := !s.rev
  C := s.C
  iC := s.iC
  m := s.n
  cG := s.cH
  n := s.m
  cH := s.cG
  next := prev

/-- Post-compose the right leg of a colored DPOI step `G ⇒ s.next` with a color-preserving
isomorphism `w : s.next ≅ target`, yielding a valid colored DPOI step `G ⇒ target`. -/
def postCompColoredStepIso (s : FlatColoredDPOIStepWitness) (target : FlatColoredHyp)
    (w : FlatColoredIsoWitness) : FlatColoredDPOIStepWitness :=
  let mapHom (f : FlatColoredHomWitness) : FlatColoredHomWitness :=
    { vMap := f.vMap.map (fun v => w.vFwd.getD v target.numV)
      eMap := f.eMap.map (fun e => w.eFwd.getD e target.edges.length) }
  { s with
    n := mapHom s.n
    cH := mapHom s.cH
    next := target }

/-- Invert a `FlatColoredIsoWitness`. -/
def invertColoredIso (w : FlatColoredIsoWitness) : FlatColoredIsoWitness where
  vFwd := w.vInv
  vInv := w.vFwd
  eFwd := w.eInv
  eInv := w.eFwd

/-- Reverse a path `(G₀, steps)` ending at `G_end` into a chain from `G_end` back to `G₀`. -/
def reverseColoredPath (G₀ : FlatColoredHyp) (steps : List FlatColoredDPOIStepWitness) :
    List FlatColoredDPOIStepWitness :=
  let rec go (prev : FlatColoredHyp) (ss acc : List FlatColoredDPOIStepWitness) :
      List FlatColoredDPOIStepWitness :=
    match ss with
    | [] => acc
    | s :: rest => go s.next rest (reverseColoredStep prev s :: acc)
  go G₀ steps []

/-- Glue a forward path `G₁ ⇒* M₁`, a color-preserving isomorphism `w : M₁ ≅ M₂`, and a backward
path `G₂ ⇒* M₂` into a single verified chain `G₁ ⇒* G₂`. -/
def glueColoredPaths (_G₁ G₂ : FlatColoredHyp)
    (fwdSteps bwdSteps : List FlatColoredDPOIStepWitness)
    (M₁ M₂ : FlatColoredHyp) (w : FlatColoredIsoWitness) :
    Option (List FlatColoredDPOIStepWitness) :=
  let bwdRev := reverseColoredPath G₂ bwdSteps
  match fwdSteps.reverse, bwdRev with
  | [], [] => none
  | lastFwd :: initFwdRev, _ =>
    let lastFwd' := postCompColoredStepIso lastFwd M₂ w
    some (initFwdRev.reverse ++ [lastFwd'] ++ bwdRev)
  | [], _ =>
    match bwdSteps.reverse with
    | [] => none
    | lastBwd :: initBwdRev =>
      let bwdAdjusted :=
        initBwdRev.reverse ++ [postCompColoredStepIso lastBwd M₁ (invertColoredIso w)]
      some (reverseColoredPath G₂ bwdAdjusted)

/-- A colored search state with cached color-aware structural fingerprint and priority cost. -/
structure ColoredSearchState where
  hyp : FlatColoredHyp
  fp : List ℕ
  path : List FlatColoredDPOIStepWitness
  cost : ℕ

/-- Check if `(H, fp)` is color-isomorphic to any state stored in `states`, using `fp` for fast
rejection before running `findColoredIso`. -/
def findColoredIsoInStates (cs : ColoredFlatSig) (H : FlatColoredHyp) (fp : List ℕ)
    (states : Array ColoredSearchState) :
    Option (ColoredSearchState × FlatColoredIsoWitness) :=
  states.findSome? fun st =>
    if st.fp != fp then none
    else
      match findColoredIso cs H st.hyp with
      | some w => some (st, w)
      | none => none

/-- Pop the lowest-cost (tie-broken by fewest edges, then shortest path) state from an open array,
returning `(best, remaining)`. -/
def popBestColoredState (openArr : Array ColoredSearchState) :
    Option (ColoredSearchState × Array ColoredSearchState) :=
  if h0 : 0 < openArr.size then
    let score (st : ColoredSearchState) : ℕ × ℕ × ℕ :=
      (st.cost, st.hyp.edges.length, st.path.length)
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

/-- Expand a single colored state `cur` against `rules`/`dirs`, updating `(visited, openArr)` and
immediately returning a meeting pair if any successor is color-isomorphic to a state in `other`. -/
def expandOneColoredState (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp))
    (dirs : List RuleDir) (cur : ColoredSearchState)
    (visited openArr other : Array ColoredSearchState)
    (maxEdges maxVerts maxVisited maxDepth : ℕ) :
    Sum (ColoredSearchState × ColoredSearchState × FlatColoredIsoWitness)
        (Array ColoredSearchState × Array ColoredSearchState) :=
  if cur.path.length >= maxDepth then Sum.inr (visited, openArr)
  else
    let foundMatches := findAllColoredMatchesDirected cs rules dirs cur.hyp 16 true
    let rec go (ms : List FoundColoredMatch) (vis op : Array ColoredSearchState) :
        Sum (ColoredSearchState × ColoredSearchState × FlatColoredIsoWitness)
            (Array ColoredSearchState × Array ColoredSearchState) :=
      match ms with
      | [] => Sum.inr (vis, op)
      | fm :: rest =>
        if vis.size >= maxVisited then Sum.inr (vis, op)
        else
          let H := fm.step.next
          if H.edges.length > maxEdges || H.numV > maxVerts then
            go rest vis op
          else
            let fpH := coloredGraphFingerprint H
            let newState : ColoredSearchState :=
              { hyp := H
                fp := fpH
                path := cur.path ++ [fm.step]
                cost := cur.cost + tierCost fm.tier }
            match findColoredIsoInStates cs H fpH other with
            | some (oSt, w) => Sum.inl (newState, oSt, w)
            | none =>
              if (findColoredIsoInStates cs H fpH vis).isSome then
                go rest vis op
              else
                go rest (vis.push newState) (op.push newState)
    go foundMatches visited openArr

/-- **Tiered Bidirectional Best-First Colored DPOI Search**: searches for a colored DPOI rewrite
chain `G₁ ⇒* G₂` respecting per-rule orientations `dirs`, using `coloredGraphFingerprint` for fast
iso-deduplication and certifying the result via `checkColoredDPOIChain`. -/
def searchColoredDPOIChainDirected (cs : ColoredFlatSig)
    (rules : List (FlatColoredHyp × FlatColoredHyp))
    (dirs : List RuleDir) (G₁ G₂ : FlatColoredHyp)
    (maxHalfDepth : ℕ := 5) (maxExpansions : ℕ := 180) (maxVisited : ℕ := 260) :
    Option (Sum FlatColoredIsoWitness (List FlatColoredDPOIStepWitness)) :=
  match findColoredIso cs G₁ G₂ with
  | some w => some (Sum.inl w)
  | none =>
    let bwdDirs := dirs.map RuleDir.flip
    let maxE := max G₁.edges.length G₂.edges.length + 6
    let maxV := max G₁.numV G₂.numV + 8
    let s1 : ColoredSearchState :=
      { hyp := G₁, fp := coloredGraphFingerprint G₁, path := [], cost := 0 }
    let s2 : ColoredSearchState :=
      { hyp := G₂, fp := coloredGraphFingerprint G₂, path := [], cost := 0 }
    let rec loop (rem : ℕ) (turnFwd : Bool)
        (fwdVis fwdOpen bwdVis bwdOpen : Array ColoredSearchState) :
        Option (Sum FlatColoredIsoWitness (List FlatColoredDPOIStepWitness)) :=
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
            match popBestColoredState fwdOpen with
            | none => none
            | some (cur, fwdOpen') =>
              match expandOneColoredState cs rules dirs cur fwdVis fwdOpen' bwdVis
                  maxE maxV maxVisited maxHalfDepth with
              | Sum.inl (st1, st2, w) =>
                match glueColoredPaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp w with
                | some chain =>
                  if checkColoredDPOIChain cs rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (fwdVis', fwdOpen'') =>
                loop rem' false fwdVis' fwdOpen'' bwdVis bwdOpen
          else
            match popBestColoredState bwdOpen with
            | none => none
            | some (cur, bwdOpen') =>
              match expandOneColoredState cs rules bwdDirs cur bwdVis bwdOpen' fwdVis
                  maxE maxV maxVisited maxHalfDepth with
              | Sum.inl (st2, st1, w) =>
                match glueColoredPaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp
                    (invertColoredIso w) with
                | some chain =>
                  if checkColoredDPOIChain cs rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (bwdVis', bwdOpen'') =>
                loop rem' true fwdVis fwdOpen bwdVis' bwdOpen''
    loop maxExpansions true #[s1] #[s1] #[s2] #[s2]

/-- Bidirectional colored DPOI search with all rules bidirectional. -/
def searchColoredDPOIChain (cs : ColoredFlatSig) (rules : List (FlatColoredHyp × FlatColoredHyp))
    (G₁ G₂ : FlatColoredHyp) (maxHalfDepth : ℕ := 5) (maxVisited : ℕ := 260) :
    Option (Sum FlatColoredIsoWitness (List FlatColoredDPOIStepWitness)) :=
  searchColoredDPOIChainDirected cs rules (rules.map fun _ => .both) G₁ G₂
    maxHalfDepth 180 maxVisited

end CoherenceTheorems.Tactics.DPO.ColoredMatcher
