/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Semantics.Linear.FreeMod
public import CoherenceTheorems.Semantics.Linear.LinSpan
public import CoherenceTheorems.Semantics.Linear.LinRelMod
public import CoherenceTheorems.Semantics.Linear.SpanToRel

/-!
# Modular Linear Semantics Barrel

Re-exports the module-based non-strict and finite-dimensional linear semantics over a commutative
ring / PID `R`:

* `Semantics.Linear.FreeMod`: non-strict `FGFreeMod R`, PID pullbacks & short-exact splitting, and
  symmetric monoidal equivalence with `MatAddPROP R`.
* `Semantics.Linear.LinSpan`: non-strict `LinSpanMod R`, finite-dimensional `LinSpanFGFree R`,
  strict `SpanMatPROP R`, and symmetric monoidal dagger equivalence.
* `Semantics.Linear.LinRelMod`: non-strict `LinRelMod R`, finite-dimensional `LinRelFGFree R`, and
  symmetric monoidal dagger equivalence with `LinRelDaggerPROP R`.
* `Semantics.Linear.SpanToRel`: image functors `LinSpan → LinRel` and the PID bone kernel theorem.
-/
