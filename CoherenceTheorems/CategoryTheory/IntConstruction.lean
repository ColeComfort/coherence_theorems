/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.IntConstruction.Basic
public import CoherenceTheorems.CategoryTheory.IntConstruction.Dagger

/-!
# The Joyal–Street–Verity `Int C` Construction

Backward-compatible barrel re-exporting the split `Int C` construction modules:

* `CoherenceTheorems.CategoryTheory.IntConstruction.Basic` — pure SMC wiring helpers, `IntObj C`,
  `Category`, `MonoidalCategory`, `SymmetricCategory`, and `RightRigidCategory (IntObj C)`.
* `IntConstruction.Dagger` — `DaggerCompactClosedCategory (IntObj C)`
  lift and the canonical full and faithful symmetric monoidal (dagger) embedding
  `IntObj.embed : C ⥤ IntObj C`.
-/
