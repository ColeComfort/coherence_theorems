/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Semantics.Matrix
public import CoherenceTheorems.Semantics.Linear

/-!
# Semantics Barrel

Re-exports all semantic models for graphical calculi and PROPs:

* `Semantics.Matrix`: additive (`MatAddPROP R`) and Kronecker tensor-power (`QuditMatPROP R d`)
  matrix PROPs, canonical algebraic structures, and concrete qubit gate identities.
* `Semantics.Linear`: `FGModuleBridge`, `FreeMod`, `LinRel`, `LinSpan`, `LinRelMod`, and
  `SpanToRel` linear/relational semantic models over commutative rings and PIDs.
-/
