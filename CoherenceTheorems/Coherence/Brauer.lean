/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.Coherence.Brauer.Diagram
public import CoherenceTheorems.Coherence.Brauer.Coherence

/-!
# Self-Dual PROPs, the Brauer PROP, and Self-Dual Compact Closed Coherence

Backward-compatible barrel re-exporting the split Brauer modules:

* `CoherenceTheorems.CategoryTheory.PROP.SelfDual` — `SelfDualPROP`, `SelfDualDaggerPROP`, parallel
  cups/caps, scalar loop powers, and bridges to `SelfDualCompactCategory` /
  `SelfDualDaggerCompactCategory`.
* `CoherenceTheorems.Coherence.Brauer.Diagram` — `BrauerDiagram`, constructive composition via
  `FreeTracedBij`, `BrauerPROP : DaggerPROP.{0}`, and its `SelfDualPROP` / `SelfDualDaggerPROP`
  instances.
* `CoherenceTheorems.Coherence.Brauer.Coherence` — `BrauerFactor`, `exists_factor`,
  `interpFactor_eq`, `BrauerPROP.elim`, `BrauerPROP.elim_unique`, and `BrauerPROP.elimDagger`.
-/
