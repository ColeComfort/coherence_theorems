/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.FlatHypergraph

/-!
# Computable Hypergraph Isomorphism, DPOI Matching, and Bidirectional Search

Pure computable search algorithms operating on `FlatOpenHyp` to produce kernel-verifiable
witnesses (`FlatIsoWitness`, `FlatHomWitness`, `FlatDPOIStepWitness`):

* `findIso`: boundary-anchored backtracking isomorphism search `G₁ ≅ G₂`.
* `findMatches`: edge-injective hypergraph homomorphism search `L → G`.
* `buildPushoutComplement`: BGKSZ DPOI pushout-complement construction with dangling and
  interior-identification checks.
* `applyDPOIStep`: full single-step DPOI witness builder verified by `checkDPOIStep`.
* `checkConvexMatch`: convexity check for non-Frobenius SMC rewriting diagnostics.
* `findAllRuleMatches`: enumerates all valid DPOI matches across a rule list (used by
  `dpo_matches`).
* `searchDPOIChain`: bidirectional BFS search producing a `checkDPOIChain`-verified witness
  sequence `G₁ ⇒* G₂` (used by `dpo_prove`).
-/

@[expose] public section

namespace CoherenceTheorems.DPOMatcher

open CoherenceTheorems

/-! ### Partial Assignment Helpers -/

/-- Assign `u ↦ v` in a partial function `vMap`, failing on conflict. -/
def assignFun (m : Array (Option ℕ)) (u v : ℕ) : Option (Array (Option ℕ)) :=
  if h : u < m.size then
    match m[u] with
    | none => some (m.set u (some v))
    | some v' => if v' == v then some m else none
  else
    none

/-- Assign a list of `(u, v)` pairs in a partial function `m`. -/
def assignFunPairs (m : Array (Option ℕ)) : List (ℕ × ℕ) → Option (Array (Option ℕ))
  | [] => some m
  | (u, v) :: rest =>
    match assignFun m u v with
    | none => none
    | some m' => assignFunPairs m' rest

/-- Assign `u ↔ v` in a partial bijection `(fwd, inv)`, failing on conflict. -/
def assignBij (fwd inv : Array (Option ℕ)) (u v : ℕ) :
    Option (Array (Option ℕ) × Array (Option ℕ)) :=
  if hu : u < fwd.size then
    if hv : v < inv.size then
      match fwd[u], inv[v] with
      | none, none => some (fwd.set u (some v), inv.set v (some u))
      | some v', some u' => if v' == v && u' == u then some (fwd, inv) else none
      | _, _ => none
    else none
  else none

/-- Assign a list of `(u, v)` pairs in a partial bijection `(fwd, inv)`. -/
def assignBijPairs (fwd inv : Array (Option ℕ)) :
    List (ℕ × ℕ) → Option (Array (Option ℕ) × Array (Option ℕ))
  | [] => some (fwd, inv)
  | (u, v) :: rest =>
    match assignBij fwd inv u v with
    | none => none
    | some (fwd', inv') => assignBijPairs fwd' inv' rest

/-- Complete any unassigned isolated vertices in a partial bijection greedily. -/
def completeBij (fwd inv : Array (Option ℕ)) : Option (List ℕ × List ℕ) :=
  let freeInv := (List.range inv.size).filter (fun y => (inv.getD y none).isNone)
  let rec go (i : ℕ) (f iv : Array (Option ℕ)) (free : List ℕ) :
      Option (Array (Option ℕ) × Array (Option ℕ)) :=
    if h : i < f.size then
      match f[i] with
      | some _ => go (i + 1) f iv free
      | none =>
        match free with
        | [] => none
        | y :: rest =>
          if hy : y < iv.size then
            go (i + 1) (f.set i (some y)) (iv.set y (some i)) rest
          else none
    else
      some (f, iv)
  match go 0 fwd inv freeInv with
  | none => none
  | some (f', iv') =>
    some (f'.toList.map (·.getD 0), iv'.toList.map (·.getD 0))

/-! ### Hypergraph Isomorphism Finder -/

/-- Quick structural invariant check before backtracking isomorphism search. -/
def quickIsoCompat (G₁ G₂ : FlatOpenHyp) : Bool :=
  (G₁.inArity == G₂.inArity) &&
  (G₁.outArity == G₂.outArity) &&
  (G₁.numV == G₂.numV) &&
  (G₁.edges.length == G₂.edges.length)

/-- Backtracking boundary-preserving hypergraph isomorphism finder `G₁ ≅ G₂`.
Always double-checks the returned witness with `checkIso`. -/
def findIso (G₁ G₂ : FlatOpenHyp) : Option FlatIsoWitness :=
  if !quickIsoCompat G₁ G₂ then none
  else
    let nV := G₁.numV
    let nE := G₁.edges.length
    let vFwd0 : Array (Option ℕ) := Array.replicate nV none
    let vInv0 : Array (Option ℕ) := Array.replicate nV none
    let eFwd0 : Array (Option ℕ) := Array.replicate nE none
    let eInv0 : Array (Option ℕ) := Array.replicate nE none
    let bdryPairs := G₁.inMap.zip G₂.inMap ++ G₁.outMap.zip G₂.outMap
    match assignBijPairs vFwd0 vInv0 bdryPairs with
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
                  match assignBijPairs vF vI vPairs with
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
          match completeBij vF vI with
          | none => none
          | some (vfList, viList) =>
            let efList := eF.toList.map (·.getD 0)
            let eiList := eI.toList.map (·.getD 0)
            let w : FlatIsoWitness :=
              { vFwd := vfList, vInv := viList, eFwd := efList, eInv := eiList }
            if checkIso G₁ G₂ w then some w else none
        termination_by (e₁Arr.size - i, e₂Arr.size + 1)
      searchEdge 0 vFwd1 vInv1 eFwd0 eInv0

/-! ### Edge-Injective Hypergraph Homomorphism Matcher -/

/-- Enumerate edge-injective hypergraph homomorphisms `L → G` (up to `maxMatches` results).
Non-injective vertex mappings are permitted, as required by Frobenius DPOI rewriting. -/
def findMatches (L G : FlatOpenHyp) (maxMatches : ℕ := 64) : List FlatHomWitness :=
  if L.edges.length > G.edges.length then []
  else if L.numV > 0 && G.numV == 0 then []
  else
    let eLArr := L.edges.toArray
    let eGArr := G.edges.toArray
    let vMap0 : Array (Option ℕ) := Array.replicate L.numV none
    let eMap0 : Array (Option ℕ) := Array.replicate L.edges.length none
    let usedE0 : Array Bool := Array.replicate G.edges.length false
    -- After matching all edges, assign any remaining isolated vertices of `L`.
    let rec fillVerts (u : ℕ) (vM : Array (Option ℕ)) (eList : List ℕ)
        (acc : List FlatHomWitness) : List FlatHomWitness :=
      if acc.length >= maxMatches then acc
      else if hu : u < vM.size then
        match vM[u] with
        | some _ => fillVerts (u + 1) vM eList acc
        | none =>
          let rec tryV (v : ℕ) (acc' : List FlatHomWitness) : List FlatHomWitness :=
            if acc'.length >= maxMatches then acc'
            else if v < G.numV then
              let acc'' := fillVerts (u + 1) (vM.set u (some v)) eList acc'
              tryV (v + 1) acc''
            else acc'
            termination_by (vM.size - u, G.numV - v)
          tryV 0 acc
      else
        let w : FlatHomWitness := { vMap := vM.toList.map (·.getD 0), eMap := eList }
        if checkHom L G w then w :: acc else acc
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
                match assignFunPairs vM vPairs with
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

/-! ### Pushout-Complement Builder & Single-Step DPOI Realization -/

/-- Build the BGKSZ DPOI pushout complement `(C, iC, cG)` for a match `m : L → G`,
checking the dangling and interior-identification conditions and verifying the resulting
square with `checkDiscretePushout`. -/
def buildPushoutComplement (L G : FlatOpenHyp) (m : FlatHomWitness) :
    Option (FlatOpenHyp × List ℕ × FlatHomWitness) :=
  let iL := L.inMap ++ L.outMap
  let I_n := iL.length
  -- Mark boundary vertices of `L`.
  let isBdryL : Array Bool := iL.foldl (fun a x =>
    if h : x < a.size then a.set x true else a) (Array.replicate L.numV false)
  -- Identify interior vertices of `L` and count how many times each vertex of `G` is hit by `m`.
  let hitCountG : Array ℕ := (List.range L.numV).foldl (fun a x =>
    let v := m.vMap.getD x G.numV
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  -- Interior-identification condition: no interior vertex of `L` shares its image with any other
  -- vertex of `L`.
  let identOk := (List.range L.numV).all (fun x =>
    if isBdryL.getD x false then true
    else
      let v := m.vMap.getD x G.numV
      hitCountG.getD v 0 == 1)
  if !identOk then none
  else
    -- Deleted vertices of `G` are images of interior vertices of `L`.
    let delV : Array Bool := (List.range L.numV).foldl (fun a x =>
      if isBdryL.getD x false then a
      else
        let v := m.vMap.getD x G.numV
        if h : v < a.size then a.set v true else a) (Array.replicate G.numV false)
    -- No deleted vertex may lie on the outer boundary of `G`.
    let bdryGOk := (G.inMap ++ G.outMap).all (fun v => !(delV.getD v false))
    if !bdryGOk then none
    else
      -- Mark matched edges of `G`.
      let matchedE : Array Bool := m.eMap.foldl (fun a j =>
        if h : j < a.size then a.set j true else a) (Array.replicate G.edges.length false)
      -- Dangling condition: no unmatched edge of `G` may touch a deleted vertex.
      let danglingOk := (List.range G.edges.length).all (fun j =>
        if matchedE.getD j false then true
        else
          let e := G.edges.getD j default
          (e.src ++ e.tgt).all (fun v => !(delV.getD v false)))
      if !danglingOk then none
      else
        -- Kept vertices and renumbering `gToC : G.V → Option C.V`.
        let keptV := (List.range G.numV).filter (fun v => !(delV.getD v false))
        let gToC : Array ℕ :=
          (keptV.zip (List.range keptV.length)).foldl (fun a p =>
            if h : p.1 < a.size then a.set p.1 p.2 else a)
            (Array.replicate G.numV keptV.length)
        let keptEIdx := (List.range G.edges.length).filter (fun j => !(matchedE.getD j false))
        let cEdges : List FlatEdge := keptEIdx.map (fun j =>
          let e := G.edges.getD j default
          { label := e.label
            src := e.src.map (fun v => gToC.getD v keptV.length)
            tgt := e.tgt.map (fun v => gToC.getD v keptV.length) })
        let C : FlatOpenHyp :=
          { inArity := G.inArity
            outArity := G.outArity
            numV := keptV.length
            inMap := G.inMap.map (fun v => gToC.getD v keptV.length)
            outMap := G.outMap.map (fun v => gToC.getD v keptV.length)
            edges := cEdges }
        let iC := iL.map (fun x => gToC.getD (m.vMap.getD x G.numV) keptV.length)
        let cG : FlatHomWitness := { vMap := keptV, eMap := keptEIdx }
        if checkDiscretePushout I_n L C G iL iC m cG then
          some (C, iC, cG)
        else
          none

/-- Apply rule `ruleIdx` (oriented by `rev`) at match `m : L → G`, constructing the full
right pushout `H = R +_I C` and certifying the witness via `checkDPOIStep`. -/
def applyDPOIStep (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (ruleIdx : ℕ) (rev : Bool) (G : FlatOpenHyp) (m : FlatHomWitness) :
    Option FlatDPOIStepWitness :=
  if hidx : ruleIdx < rules.length then
    let pair := rules[ruleIdx]
    let L := if rev then pair.2 else pair.1
    let R := if rev then pair.1 else pair.2
    if L.inArity != R.inArity || L.outArity != R.outArity then none
    else
      match buildPushoutComplement L G m with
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
        let H : FlatOpenHyp :=
          { inArity := G.inArity
            outArity := G.outArity
            numV := W
            inMap := C.inMap.map (fun y => cHVMap.getD y W)
            outMap := C.outMap.map (fun y => cHVMap.getD y W)
            edges := hEdges }
        let step : FlatDPOIStepWitness :=
          { ruleIdx := ruleIdx
            rev := rev
            C := C
            iC := iC
            m := m
            cG := cG
            n := { vMap := nVMap, eMap := nEMap }
            cH := { vMap := cHVMap, eMap := cHEMap }
            next := H }
        if checkDPOIStep sig rules G H step then some step else none
  else
    none

/-! ### Convexity Diagnostic (for Non-Frobenius SMC Matching) -/

/-- Check whether a match `m : L → G` is convex in `G` (no directed path in `G` leaves `m(L)`
via an unmatched edge and returns to a vertex in `m(L)`). -/
def checkConvexMatch (_L G : FlatOpenHyp) (m : FlatHomWitness) : Bool :=
  let inImg : Array Bool := m.vMap.foldl (fun a v =>
    if h : v < a.size then a.set v true else a) (Array.replicate G.numV false)
  let matchedE : Array Bool := m.eMap.foldl (fun a j =>
    if h : j < a.size then a.set j true else a) (Array.replicate G.edges.length false)
  -- Build directed adjacency list of all edges in `G`.
  let adj : Array (List ℕ) := G.edges.foldl (fun a e =>
    e.src.foldl (fun a' u =>
      if h : u < a'.size then a'.set u (e.tgt ++ a'[u]) else a') a)
    (Array.replicate G.numV [])
  -- Starting vertices reached immediately outside `m(L)` via an unmatched edge from `m(L)`.
  let startOut : List ℕ :=
    (List.range G.edges.length).foldl (fun acc j =>
      if matchedE.getD j false then acc
      else
        let e := G.edges.getD j default
        if e.src.any (fun u => inImg.getD u false) then e.tgt ++ acc else acc) []
  -- BFS from `startOut` checking if any vertex in `m(L)` is reached.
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

/-! ### Rule Orientation, Structural Fingerprinting, and Match Enumeration -/

/-- Allowed firing direction for an equational DPOI rule `L = R`. -/
inductive RuleDir where
  | both
  | fwd
  | bwd
  deriving DecidableEq, Repr

/-- Flip a `RuleDir` when searching backwards from `G₂`. -/
def RuleDir.flip : RuleDir → RuleDir
  | .both => .both
  | .fwd => .bwd
  | .bwd => .fwd

/-- Simple insertion sort on `List ℕ` for canonical structural fingerprinting. -/
def sortNats (xs : List ℕ) : List ℕ :=
  let rec insert (x : ℕ) : List ℕ → List ℕ
    | [] => [x]
    | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
  xs.foldl (fun acc x => insert x acc) []

/-- Isomorphism-invariant structural fingerprint of `G : FlatOpenHyp`:
`[inArity, outArity, numV, numEdges]` followed by sorted edge labels and sorted vertex
`(inDeg, outDeg, bdryInDeg, bdryOutDeg)` codes. Two isomorphic graphs always have identical
fingerprints, allowing `O(1)` rejection of non-isomorphic states before `findIso`. -/
def graphFingerprint (G : FlatOpenHyp) : List ℕ :=
  let lbls := sortNats (G.edges.map (·.label))
  let inD := G.edges.foldl (fun a e => e.src.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let outD := G.edges.foldl (fun a e => e.tgt.foldl (fun a' v =>
    if h : v < a'.size then a'.set v (a'[v] + 1) else a') a) (Array.replicate G.numV 0)
  let bIn := G.inMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let bOut := G.outMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate G.numV 0)
  let vCodes := sortNats ((List.range G.numV).map fun v =>
    (((inD.getD v 0) * 32 + outD.getD v 0) * 32 + bIn.getD v 0) * 32 + bOut.getD v 0)
  [G.inArity, G.outArity, G.numV, G.edges.length] ++ lbls ++ vCodes

/-- Priority tier for a DPOI rewrite step `L ⇒ R`:
* `0`: edge-reducing (`|R| < |L|`)
* `1`: edge-preserving with edges (`|L| = |R| > 0`)
* `2`: edge-expanding with edges (`0 < |L| < |R|`)
* `3`: pure-wire insertion (`|L| = 0 < |R|`) -/
def moveTier (L R : FlatOpenHyp) : ℕ :=
  if L.edges.isEmpty then
    if R.edges.isEmpty then 1 else 3
  else if R.edges.length < L.edges.length then 0
  else if R.edges.length == L.edges.length then 1
  else 2

/-- Summary of a valid DPOI match for diagnostic display (`dpo_matches`) and search. -/
structure FoundMatch where
  ruleIdx : ℕ
  rev : Bool
  step : FlatDPOIStepWitness
  isConvex : Bool
  tier : ℕ := 1
  deriving Repr

/-- Compute the set of vertices of `G` incident to at least one hyperedge. -/
def incidentVertices (G : FlatOpenHyp) : Array Bool :=
  G.edges.foldl (fun a e =>
    (e.src ++ e.tgt).foldl (fun a' v =>
      if h : v < a'.size then a'.set v true else a') a)
    (Array.replicate G.numV false)

/-- Enumerate valid DPOI matches of `rules` on `G` respecting per-rule orientations `dirs`.
When `pruneWireInsert = true` and `G` has edges, pure-wire insertions (`|L.edges| = 0`) are
restricted to vertices incident to at least one edge of `G` (preventing disconnected bubble
spawning while preserving all critical-pair insertions). -/
def findAllRuleMatchesDirected (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (dirs : List RuleDir) (G : FlatOpenHyp) (maxPerRule : ℕ := 16)
    (pruneWireInsert : Bool := false) : List FoundMatch :=
  let incV := if pruneWireInsert && !G.edges.isEmpty then incidentVertices G else #[]
  let rec goRules (idx : ℕ) (rs : List (FlatOpenHyp × FlatOpenHyp)) (ds : List RuleDir)
      (acc : List FoundMatch) : List FoundMatch :=
    match rs with
    | [] => acc.reverse
    | (L, R) :: rest =>
      let dir := ds.headD .both
      let ds' := ds.tail
      let tryDir (rev : Bool) (pat rhs : FlatOpenHyp) (acc' : List FoundMatch) :
          List FoundMatch :=
        let tier := moveTier pat rhs
        let ms := findMatches pat G maxPerRule
        ms.foldl (fun a m =>
          let okWire :=
            if pruneWireInsert && !G.edges.isEmpty && pat.edges.isEmpty && !rhs.edges.isEmpty then
              m.vMap.all (fun v => incV.getD v false)
            else true
          if !okWire then a
          else
            match applyDPOIStep sig rules idx rev G m with
            | none => a
            | some step =>
              let cvx := checkConvexMatch pat G m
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

/-- Enumerate all valid DPOI matches of `rules` (in both orientations) on `G`. -/
def findAllRuleMatches (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (G : FlatOpenHyp) (maxPerRule : ℕ := 16) : List FoundMatch :=
  findAllRuleMatchesDirected sig rules (rules.map fun _ => .both) G maxPerRule false

/-! ### Step Reversal, Iso Post-Composition, and Tiered Bidirectional Search -/

/-- Reverse a single DPOI step `prev ⇒ s.next` into `s.next ⇒ prev`. -/
def reverseStep (prev : FlatOpenHyp) (s : FlatDPOIStepWitness) : FlatDPOIStepWitness :=
  { ruleIdx := s.ruleIdx
    rev := !s.rev
    C := s.C
    iC := s.iC
    m := s.n
    cG := s.cH
    n := s.m
    cH := s.cG
    next := prev }

/-- Post-compose the right leg of a DPOI step `G ⇒ s.next` with an isomorphism
`w : s.next ≅ target`, yielding a valid DPOI step `G ⇒ target`. -/
def postCompStepIso (s : FlatDPOIStepWitness) (target : FlatOpenHyp)
    (w : FlatIsoWitness) : FlatDPOIStepWitness :=
  let mapHom (f : FlatHomWitness) : FlatHomWitness :=
    { vMap := f.vMap.map (fun v => w.vFwd.getD v target.numV)
      eMap := f.eMap.map (fun e => w.eFwd.getD e target.edges.length) }
  { s with
    n := mapHom s.n
    cH := mapHom s.cH
    next := target }

/-- Invert a `FlatIsoWitness`. -/
def invertIso (w : FlatIsoWitness) : FlatIsoWitness :=
  { vFwd := w.vInv, vInv := w.vFwd, eFwd := w.eInv, eInv := w.eFwd }

/-- Reverse a path `(G₀, steps)` ending at `G_end` into a chain from `G_end` back to `G₀`. -/
def reversePath (G₀ : FlatOpenHyp) (steps : List FlatDPOIStepWitness) :
    List FlatDPOIStepWitness :=
  let rec go (prev : FlatOpenHyp) (ss acc : List FlatDPOIStepWitness) :
      List FlatDPOIStepWitness :=
    match ss with
    | [] => acc
    | s :: rest => go s.next rest (reverseStep prev s :: acc)
  go G₀ steps []

/-- Glue a forward path `G₁ ⇒* M₁`, an isomorphism `w : M₁ ≅ M₂`, and a backward path
`G₂ ⇒* M₂` into a single verified chain `G₁ ⇒* G₂`. -/
def gluePaths (_G₁ G₂ : FlatOpenHyp)
    (fwdSteps bwdSteps : List FlatDPOIStepWitness)
    (M₁ M₂ : FlatOpenHyp) (w : FlatIsoWitness) : Option (List FlatDPOIStepWitness) :=
  let bwdRev := reversePath G₂ bwdSteps
  match fwdSteps.reverse, bwdRev with
  | [], [] => none -- 0-step iso handled directly by `findIso`
  | lastFwd :: initFwdRev, _ =>
    let lastFwd' := postCompStepIso lastFwd M₂ w
    some (initFwdRev.reverse ++ [lastFwd'] ++ bwdRev)
  | [], _ =>
    -- `M₁ = G₁`, `M₂` reached from `G₂` via `bwdSteps` (nonempty).
    match bwdSteps.reverse with
    | [] => none
    | lastBwd :: initBwdRev =>
      let bwdAdjusted := initBwdRev.reverse ++ [postCompStepIso lastBwd M₁ (invertIso w)]
      some (reversePath G₂ bwdAdjusted)

/-- A search state with cached structural fingerprint and cumulative priority cost. -/
structure SearchState where
  hyp : FlatOpenHyp
  fp : List ℕ
  path : List FlatDPOIStepWitness
  cost : ℕ

/-- Check if `(H, fp)` is isomorphic to any state stored in `states`, using `fp` for fast
rejection before running `findIso`. -/
def findIsoInStates (H : FlatOpenHyp) (fp : List ℕ) (states : Array SearchState) :
    Option (SearchState × FlatIsoWitness) :=
  states.findSome? fun st =>
    if st.fp != fp then none
    else
      match findIso H st.hyp with
      | some w => some (st, w)
      | none => none

/-- Pop the lowest-cost (tie-broken by fewest edges, then shortest path) state from an open
array, returning `(best, remaining)`. -/
def popBestState (openArr : Array SearchState) : Option (SearchState × Array SearchState) :=
  if h0 : 0 < openArr.size then
    let score (st : SearchState) : ℕ × ℕ × ℕ :=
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

/-- Priority increment for a single step of tier `t` (`0 → +1`, `1 → +2`, `2 → +4`, `3 → +7`). -/
def tierCost : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 7

/-- Expand a single state `cur` against `rules`/`dirs`, updating `(visited, openArr)` and
immediately returning a meeting pair if any successor is isomorphic to a state in `other`. -/
def expandOneState (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (dirs : List RuleDir) (cur : SearchState)
    (visited openArr other : Array SearchState)
    (maxEdges maxVerts maxVisited maxDepth : ℕ) :
    Sum (SearchState × SearchState × FlatIsoWitness)
        (Array SearchState × Array SearchState) :=
  if cur.path.length >= maxDepth then Sum.inr (visited, openArr)
  else
    let foundMatches := findAllRuleMatchesDirected sig rules dirs cur.hyp 16 true
    let rec go (ms : List FoundMatch) (vis op : Array SearchState) :
        Sum (SearchState × SearchState × FlatIsoWitness)
            (Array SearchState × Array SearchState) :=
      match ms with
      | [] => Sum.inr (vis, op)
      | fm :: rest =>
        if vis.size >= maxVisited then Sum.inr (vis, op)
        else
          let H := fm.step.next
          if H.edges.length > maxEdges || H.numV > maxVerts then
            go rest vis op
          else
            let fpH := graphFingerprint H
            let newState : SearchState :=
              { hyp := H
                fp := fpH
                path := cur.path ++ [fm.step]
                cost := cur.cost + tierCost fm.tier }
            match findIsoInStates H fpH other with
            | some (oSt, w) => Sum.inl (newState, oSt, w)
            | none =>
              if (findIsoInStates H fpH vis).isSome then
                go rest vis op
              else
                go rest (vis.push newState) (op.push newState)
    go foundMatches visited openArr

/-- **Tiered Bidirectional Best-First DPOI Search**: searches for a DPOI rewrite chain
`G₁ ⇒* G₂` respecting per-rule orientations `dirs` (preferring shrinking and edge-matching moves
over pure-wire insertions, using structural fingerprinting for fast iso-deduplication), and
certifies the result via `checkDPOIChain`. -/
def searchDPOIChainDirected (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (dirs : List RuleDir) (G₁ G₂ : FlatOpenHyp)
    (maxHalfDepth : ℕ := 5) (maxExpansions : ℕ := 180) (maxVisited : ℕ := 260) :
    Option (Sum FlatIsoWitness (List FlatDPOIStepWitness)) :=
  match findIso G₁ G₂ with
  | some w => some (Sum.inl w)
  | none =>
    let bwdDirs := dirs.map RuleDir.flip
    let maxE := max G₁.edges.length G₂.edges.length + 6
    let maxV := max G₁.numV G₂.numV + 8
    let s1 : SearchState := { hyp := G₁, fp := graphFingerprint G₁, path := [], cost := 0 }
    let s2 : SearchState := { hyp := G₂, fp := graphFingerprint G₂, path := [], cost := 0 }
    let rec loop (rem : ℕ) (turnFwd : Bool)
        (fwdVis fwdOpen bwdVis bwdOpen : Array SearchState) :
        Option (Sum FlatIsoWitness (List FlatDPOIStepWitness)) :=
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
            match popBestState fwdOpen with
            | none => none
            | some (cur, fwdOpen') =>
              match expandOneState sig rules dirs cur fwdVis fwdOpen' bwdVis
                  maxE maxV maxVisited maxHalfDepth with
              | Sum.inl (st1, st2, w) =>
                match gluePaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp w with
                | some chain =>
                  if checkDPOIChain sig rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (fwdVis', fwdOpen'') =>
                loop rem' false fwdVis' fwdOpen'' bwdVis bwdOpen
          else
            match popBestState bwdOpen with
            | none => none
            | some (cur, bwdOpen') =>
              match expandOneState sig rules bwdDirs cur bwdVis bwdOpen' fwdVis
                  maxE maxV maxVisited maxHalfDepth with
              | Sum.inl (st2, st1, w) =>
                match gluePaths G₁ G₂ st1.path st2.path st1.hyp st2.hyp (invertIso w) with
                | some chain =>
                  if checkDPOIChain sig rules G₁ G₂ chain then some (Sum.inr chain) else none
                | none => none
              | Sum.inr (bwdVis', bwdOpen'') =>
                loop rem' true fwdVis fwdOpen bwdVis' bwdOpen''
    loop maxExpansions true #[s1] #[s1] #[s2] #[s2]

/-- Backward-compatible bidirectional DPOI search with all rules bidirectional. -/
def searchDPOIChain (sig : FlatSig) (rules : List (FlatOpenHyp × FlatOpenHyp))
    (G₁ G₂ : FlatOpenHyp) (maxHalfDepth : ℕ := 5) (maxVisited : ℕ := 260) :
    Option (Sum FlatIsoWitness (List FlatDPOIStepWitness)) :=
  searchDPOIChainDirected sig rules (rules.map fun _ => .both) G₁ G₂ maxHalfDepth 180 maxVisited

end CoherenceTheorems.DPOMatcher
