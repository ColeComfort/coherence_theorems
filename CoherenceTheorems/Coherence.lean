/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.FinSet
public import CoherenceTheorems.Coherence.CospanFinSet
public import CoherenceTheorems.Coherence.DecoratedCospan
public import CoherenceTheorems.Coherence.SpanFinSet
public import CoherenceTheorems.Coherence.FreeTracedBij
public import CoherenceTheorems.Coherence.Brauer
public import CoherenceTheorems.Coherence.OpenHypergraph

/-!
# Coherence Theorems Layer

Re-exports the combinatorial PROP coherence and representation theorems:
* `CoherenceTheorems.Coherence.FinSet` — `FinSetPROP`, `FinSetOpPROP`, and (co)monoid coherence.
* `CoherenceTheorems.Coherence.CospanFinSet` — `CospanFinSetPROP` and the Spider Theorem.
* `CoherenceTheorems.Coherence.DecoratedCospan` — `DecoratedCospanPROP G` and phase-spider
  coherence.
* `CoherenceTheorems.Coherence.SpanFinSet` — `SpanFinSetPROP`, `MatNatPROP`, and commutative
  bialgebra coherence.
* `CoherenceTheorems.Coherence.FreeTracedBij` — `FreeTracedBijPROP` and traced SMC coherence.
* `CoherenceTheorems.Coherence.Brauer` — `BrauerPROP` and self-dual compact closed coherence.
* `CoherenceTheorems.Coherence.OpenHypergraph` — `OpenHypergraphPROP` and BGKSZ Part I
  representation.
-/
