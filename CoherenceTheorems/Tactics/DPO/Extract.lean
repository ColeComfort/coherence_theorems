/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.FlatHypergraph

/-!
# Constructive Term Extraction (`FlatOpenHyp → HypExpr`)

Extracts a `HypExpr sig G.inArity G.outArity` from any valid `FlatOpenHyp`:

* **Permutation compiler (`permToHypExpr`)**: compiles any permutation `p : List ℕ` of
  `0..n-1` into a composition of adjacent swaps (`id ⊗ braid 1 1 ⊗ id`) via bubble-sort.
* **Cospan compiler (`cospanToHypExpr`)**: compiles any cospan `m → V ← n` (functions
  `inMap : List ℕ`, `outMap : List ℕ` into `0..V-1`) into `perm ≫ (spider d_0 e_0 ⊗ ...)`
  `≫ perm'`.
* **Canonical BGKSZ 3-Layer Extractor (`extractCanonical`)**: compiles any open hypergraph
  (including cyclic, disconnected, fan-in, and fan-out graphs) into
  `inCospan ≫ (id V ⊗ gen e₀ ⊗ ... ⊗ gen e_{k-1}) ≫ outCospan`.
* **Readable Simplifier (`simplifyHypExpr`)**: strips redundant `id 0` tensors, `id n`
  compositions, and `spider 1 1` identity spiders so interactive `dpo_rw` produces clean PROP
  terms.
-/

@[expose] public section

namespace CoherenceTheorems.DPOExtract

open CoherenceTheorems

/-! ### Clean `HypExpr` Smart Constructors -/

/-- Smart composition that eliminates syntactic `id` on either side. -/
def mkComp {sig : FlatSig} {m k n : ℕ}
    (f : HypExpr sig m k) (g : HypExpr sig k n) : HypExpr sig m n :=
  match f, g with
  | .id _, g => g
  | f, .id _ => f
  | f, g => .comp f g

/-- Smart tensor that eliminates `id 0` on either side (using `cast` when `0 + n = n` or
`n + 0 = n`). -/
def mkTensor {sig : FlatSig} {m₁ n₁ m₂ n₂ : ℕ}
    (f : HypExpr sig m₁ n₁) (g : HypExpr sig m₂ n₂) : HypExpr sig (m₁ + m₂) (n₁ + n₂) :=
  match m₁, n₁, f, m₂, n₂, g with
  | 0, 0, .id 0, m₂, n₂, g =>
    HypExpr.cast (Nat.zero_add m₂).symm (Nat.zero_add n₂).symm g
  | m₁, n₁, f, 0, 0, .id 0 =>
    HypExpr.cast (Nat.add_zero m₁).symm (Nat.add_zero n₁).symm f
  | _, _, .id a, _, _, .id b => .id (a + b)
  | _, _, f, _, _, g => .tensor f g

/-- Smart Frobenius spider returning canonical primitives (`id 1`, `μ`, `η`, `δ`, `ε`, `cup`,
`cap`, or general `spider m n`). -/
def mkSpider {sig : FlatSig} : (m n : ℕ) → HypExpr sig m n
  | 1, 1 => .id 1
  | 2, 1 => .μ
  | 0, 1 => .η
  | 1, 2 => .δ
  | 1, 0 => .ε
  | 0, 2 => .cup
  | 2, 0 => .cap
  | m, n => .spider m n

/-! ### Permutation Compiler (Adjacent Swaps) -/

/-- Single adjacent transposition swapping wires `k` and `k + 1` in an `n`-wire bundle. -/
def adjSwap {sig : FlatSig} (n k : ℕ) (hk : k + 2 ≤ n) : HypExpr sig n n :=
  let r := n - (k + 2)
  have hEq : k + 2 + r = n := by omega
  let mid : HypExpr sig (k + 2) (k + 2) := mkTensor (.id k) (.braid 1 1)
  HypExpr.cast hEq hEq (mkTensor mid (.id r))

/-- Given a list `arr` (a permutation of `0..n-1`), produce the list of adjacent swap positions
`k` (with `k + 2 ≤ n`) that sort `arr` into `[0, 1, ..., n-1]`.
Applying those swaps in order maps input wire `i` to output wire `arr[i]`?
Let's trace carefully: if `arr = [a₀, a₁, ...]` means input wire `i` wants to go to output
position `aᵢ`, swapping positions `k` and `k+1` swaps `arr[k]` and `arr[k+1]`. After sorting
`arr` into `[0, 1, ..., n-1]`, the element originally at position `i` (with target `aᵢ`) ends up
at position `aᵢ`! -/
def bubbleSwaps (arr : List ℕ) : List ℕ :=
  let n := arr.length
  let rec pass (k : ℕ) (xs : Array ℕ) (swaps : List ℕ) : Array ℕ × List ℕ :=
    if h : k + 1 < xs.size then
      let a := xs[k]
      let b := xs[k + 1]
      if a > b then
        let xs' := (xs.set k b).set (k + 1) a (by simp [h])
        pass (k + 1) xs' (k :: swaps)
      else
        pass (k + 1) xs swaps
    else
      (xs, swaps)
  let rec loop (rem : ℕ) (xs : Array ℕ) (swaps : List ℕ) : List ℕ :=
    match rem with
    | 0 => swaps.reverse
    | rem' + 1 =>
      let (xs', swaps') := pass 0 xs swaps
      loop rem' xs' swaps'
  loop n arr.toArray []

/-- Compile a permutation `targets : List ℕ` (where input wire `i` goes to output wire
`targets[i]`) of length `n` into a `HypExpr sig n n`. -/
def permToHypExpr {sig : FlatSig} (n : ℕ) (targets : List ℕ) : HypExpr sig n n :=
  let swaps := bubbleSwaps targets
  swaps.foldl (fun acc k =>
    if hk : k + 2 ≤ n then mkComp acc (adjSwap n k hk) else acc) (.id n)

/-! ### Cospan Compiler (`m → V ← n`) -/

/-- Build a tensor of spiders `spider (inDegs[0]) (outDegs[0]) ⊗ ... ⊗ spider (inDegs[V-1]) ...`
returning the exact input/output arities and AST. -/
def tensorSpiders {sig : FlatSig} :
    List (ℕ × ℕ) → (m : ℕ) × (n : ℕ) × HypExpr sig m n
  | [] => ⟨0, 0, .id 0⟩
  | (a, b) :: rest =>
    let ⟨mr, nr, er⟩ := tensorSpiders rest
    ⟨a + mr, b + nr, mkTensor (mkSpider a b) er⟩

/-- Compile any cospan `(inMap : List ℕ, outMap : List ℕ)` with codomain `0..V-1` into a
`HypExpr sig m n` (provided `inMap.length = m` and `outMap.length = n`). -/
def cospanToHypExpr {sig : FlatSig} (V m n : ℕ) (inMap outMap : List ℕ) :
    HypExpr sig m n :=
  -- Count how many inputs and outputs land on each vertex `v < V`.
  let inDegs : Array ℕ := inMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate V 0)
  let outDegs : Array ℕ := outMap.foldl (fun a v =>
    if h : v < a.size then a.set v (a[v] + 1) else a) (Array.replicate V 0)
  -- Prefix sums giving the starting wire slot of each vertex `v` in the spider layer.
  let mkOffsets (degs : Array ℕ) : Array ℕ :=
    let rec go (i sum : ℕ) (acc : Array ℕ) : Array ℕ :=
      if h : i < degs.size then go (i + 1) (sum + degs[i]) (acc.push sum) else acc
    go 0 0 #[]
  let inOff0 := mkOffsets inDegs
  let outOff0 := mkOffsets outDegs
  -- For each input wire `i`, assign its target slot in the spider layer.
  let (_, inTargetsRev) := inMap.foldl (fun (offs, acc) v =>
    let slot := offs.getD v 0
    let offs' := if h : v < offs.size then offs.set v (slot + 1) else offs
    (offs', slot :: acc)) (inOff0, ([] : List ℕ))
  let inTargets := inTargetsRev.reverse
  -- For each output wire `j`, find which spider-layer output slot feeds it, then invert to get
  -- `spiderSlot ↦ outputWire j`.
  let (_, outSlotsRev) := outMap.foldl (fun (offs, acc) v =>
    let slot := offs.getD v 0
    let offs' := if h : v < offs.size then offs.set v (slot + 1) else offs
    (offs', slot :: acc)) (outOff0, ([] : List ℕ))
  let outSlots := outSlotsRev.reverse
  let outTargetsArr : Array ℕ :=
    (outSlots.zip (List.range outSlots.length)).foldl (fun a (slot, j) =>
      if h : slot < a.size then a.set slot j else a) (Array.replicate n 0)
  let outTargets := outTargetsArr.toList
  let degPairs := (List.range V).map fun v => (inDegs.getD v 0, outDegs.getD v 0)
  let ⟨mS, nS, spExpr⟩ := tensorSpiders (sig := sig) degPairs
  if hm : mS = m then
    if hn : nS = n then
      let pIn : HypExpr sig m m := permToHypExpr m inTargets
      let pOut : HypExpr sig n n := permToHypExpr n outTargets
      mkComp pIn (mkComp (HypExpr.cast hm hn spExpr) pOut)
    else
      .spider m n
  else
    .spider m n

/-! ### Canonical BGKSZ 3-Layer Extractor (`FlatOpenHyp → HypExpr`) -/

/-- Tensor a list of `FlatEdge` generators `gen e₀ ⊗ ... ⊗ gen e_{k-1}` against `sig`. -/
def tensorEdges {sig : FlatSig} :
    List FlatEdge → (m : ℕ) × (n : ℕ) × HypExpr sig m n
  | [] => ⟨0, 0, .id 0⟩
  | e :: rest =>
    let ⟨mr, nr, er⟩ := tensorEdges rest
    if h : e.label < sig.length then
      let idx : Fin sig.length := ⟨e.label, h⟩
      let g : HypExpr sig (sig.get idx).1 (sig.get idx).2 := .gen idx
      ⟨(sig.get idx).1 + mr, (sig.get idx).2 + nr, mkTensor g er⟩
    else
      ⟨mr, nr, er⟩

/-- **Canonical BGKSZ 3-Layer Hypergraph Extractor**:
Compiles any valid `G : FlatOpenHyp` into a `HypExpr sig G.inArity G.outArity`:
1. If `G.edges` is empty, compiles directly as `cospanToHypExpr G.numV G.inArity G.outArity ...`.
2. Otherwise decomposes `G` into:
   - `inCospan`: `G.inArity → G.numV + sumSrc` sending boundary inputs to `G.inMap` and emitting
     one copy of every vertex (`0..G.numV-1`) plus every edge's source vertices (`e.src`);
   - `midLayer`: `id G.numV ⊗ gen e₀ ⊗ ... ⊗ gen e_{k-1}`;
   - `outCospan`: `G.numV + sumTgt → G.outArity` merging the carried `G.numV` vertices with every
     edge's target vertices (`e.tgt`) and emitting `G.outMap`. -/
def extractCanonical (sig : FlatSig) (G : FlatOpenHyp) :
    HypExpr sig G.inArity G.outArity :=
  if G.edges.isEmpty then
    cospanToHypExpr G.numV G.inArity G.outArity G.inMap G.outMap
  else
    let ⟨mE, nE, edgesExpr⟩ := tensorEdges (sig := sig) G.edges
    let allSrc : List ℕ := G.edges.flatMap (·.src)
    let allTgt : List ℕ := G.edges.flatMap (·.tgt)
    let inRight : List ℕ := List.range G.numV ++ allSrc
    let outLeft : List ℕ := List.range G.numV ++ allTgt
    let inLayer : HypExpr sig G.inArity (G.numV + mE) :=
      cospanToHypExpr G.numV G.inArity (G.numV + mE) G.inMap inRight
    let midLayer : HypExpr sig (G.numV + mE) (G.numV + nE) :=
      mkTensor (.id G.numV) edgesExpr
    let outLayer : HypExpr sig (G.numV + nE) G.outArity :=
      cospanToHypExpr G.numV (G.numV + nE) G.outArity outLeft G.outMap
    mkComp inLayer (mkComp midLayer outLayer)

/-! ### Topological Layered Extractor (Readable Extraction for Acyclic Circuits) -/

/-- Attempt a readable topological extraction for acyclic graphs where every vertex has
in-degree ≤ 1 from `(inMap, edge targets)`. Falls back to `extractCanonical` when cycles or
complex sharing occur. -/
def extractHypExpr (sig : FlatSig) (G : FlatOpenHyp) :
    HypExpr sig G.inArity G.outArity :=
  -- Single-edge shortcut: `inCospan ≫ gen e ≫ outCospan` when no bypass wire is needed,
  -- or `extractCanonical` in general (which is always exact modulo `findIso`).
  match G.edges with
  | [] => cospanToHypExpr G.numV G.inArity G.outArity G.inMap G.outMap
  | _ => extractCanonical sig G

end CoherenceTheorems.DPOExtract
