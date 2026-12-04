/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Rewriting.ARS
public import CoherenceTheorems.Rewriting.DPO
public import CoherenceTheorems.Rewriting.PhaseDPO
public import CoherenceTheorems.Rewriting.ColoredDPO
public import CoherenceTheorems.Rewriting.Monogamous

/-!
# Rewriting Layer

Re-exports abstract and hypergraph rewriting modules:
* `CoherenceTheorems.Rewriting.ARS` — Abstract rewriting systems, Newman's Lemma, and the
  Hindley–Rosen Lemma.
* `CoherenceTheorems.Rewriting.DPO` — Double Pushout Rewriting with Interfaces (DPOI) on open
  hypergraphs (BGKSZ Part I).
* `CoherenceTheorems.Rewriting.PhaseDPO` — Phase-decorated DPOI rewriting modulo spider fusion.
* `CoherenceTheorems.Rewriting.ColoredDPO` — Colored (thick-wire / symbolic-arity) DPOI rewriting.
* `CoherenceTheorems.Rewriting.Monogamous` — Monogamous acyclic open hypergraphs and convex
  matching (BGKSZ Part II).
-/
