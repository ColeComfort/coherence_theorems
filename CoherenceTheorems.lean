/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory
public import CoherenceTheorems.Algebra
public import CoherenceTheorems.Coherence
public import CoherenceTheorems.Rewriting
public import CoherenceTheorems.Tactics
public import CoherenceTheorems.Syntax
public import CoherenceTheorems.Semantics
public import CoherenceTheorems.Completeness
public import CoherenceTheorems.Examples

/-!
# CoherenceTheorems Root Barrel

Re-exports all 8 orthogonal layers of `CoherenceTheorems` plus `Examples`:

1. `CategoryTheory` — dagger, compact closed, self-dual, traced, `Int`, strictification, and core
   `PROP` infrastructure (Mathlib only, zero `Lean` meta).
2. `Algebra` — internal monoids, Frobenius algebras, bialgebras, Hopf algebras, and scalable
   spiders in arbitrary PROPs (`CategoryTheory` + Mathlib only).
3. `Coherence` — combinatorial models of structural coherence (`FinSet`, `CospanFinSet`,
   `DecoratedCospan`, `SpanFinSet`, `FreeTracedBij`, `Brauer`, `OpenHypergraph`).
4. `Rewriting` — abstract rewriting systems (`ARS`) and DPOI hypergraph rewriting (`DPO`,
   `Monogamous`).
5. `Tactics` — kernel-verified proof-by-reflection tactics (`dagger_simp`, `smc_wire`,
   `rewrite_local`, `brauer_wire`, `spider_fuse`, `bialg_norm`).
6. `Syntax` — pure generator-and-relation graphical calculi (`HAPROP`, `IHSp`, `IHRel`, `IH`).
7. `Semantics` — concrete mathematical models (`Matrix`, `Linear`).
8. `Completeness` — general transfer/rewriting/purification frameworks and concrete completeness
   theorems bridging `Syntax` and `Semantics`.
9. `Examples` — smoke tests and quantum circuit examples.
-/
