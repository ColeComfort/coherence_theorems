/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.Dagger
public import CoherenceTheorems.CategoryTheory.CompactClosed
public import CoherenceTheorems.CategoryTheory.SelfDual
public import CoherenceTheorems.CategoryTheory.Traced
public import CoherenceTheorems.CategoryTheory.IntConstruction
public import CoherenceTheorems.CategoryTheory.Strictification
public import CoherenceTheorems.CategoryTheory.PROP

/-!
# Categorical Foundations for Coherence Theorems

Barrel module re-exporting the pure `CategoryTheory` layer of `CoherenceTheorems` (depending only on
`Mathlib`):

* `Dagger` — dagger categories, dagger symmetric monoidal categories, dagger functors.
* `CompactClosed` — dagger compact closed categories.
* `SelfDual` — self-dual (dagger) compact closed categories and transposition.
* `Traced` — traced and dagger traced symmetric monoidal categories.
* `IntConstruction` — Joyal–Street–Verity `Int C` construction.
* `Strictification` — strictification of dagger symmetric monoidal categories.
* `PROP` — monochrome (dagger) PROPs, `PermPROP`, `SelfDualPROP`, `CPMProp`, and combinators.
-/
