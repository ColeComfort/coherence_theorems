/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.IntConstruction.Basic
public import CoherenceTheorems.Coherence.IntConstruction.Dagger

/-!
# The Joyal–Street–Verity `Int C` Construction

Backward-compatible barrel re-exporting the split `Int C` construction modules:

* `CoherenceTheorems.Coherence.IntConstruction.Basic` — pure SMC wiring helpers, `IntObj C`,
  `Category`, `MonoidalCategory`, `SymmetricCategory`, and `RightRigidCategory (IntObj C)`.
* `CoherenceTheorems.Coherence.IntConstruction.Dagger` — `DaggerCompactClosedCategory (IntObj C)`
  lift and the canonical full and faithful symmetric monoidal (dagger) embedding
  `IntObj.embed : C ⥤ IntObj C`.
-/
