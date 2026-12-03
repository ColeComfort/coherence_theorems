/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Completeness.Transfer
public import CoherenceTheorems.Completeness.Rewriting
public import CoherenceTheorems.Completeness.Purification
public import CoherenceTheorems.Completeness.RingBialgebra
public import CoherenceTheorems.Completeness.InteractingHopf

/-!
# Completeness Layer Barrel

Re-exports all completeness theorems and transfer combinators in `CoherenceTheorems.Completeness`:

* `Transfer`: normal-form criteria, Lack factorization, scalable transfer, and quotient/coproduct
  completeness characterizations.
* `Rewriting`: ARS and DPOI rewriting-based completeness bridges.
* `Purification`: CPM lifting and CJPV purification-based discard completeness transfer.
* `RingBialgebra`: universal property of `MatAddPROP R` and completeness of `Syntax.HAPROP R`
  (BSZ Proposition 3.3).
* `InteractingHopf`: matrix presentation isomorphism, linear span completeness (BSZ Theorem 5.5),
  and linear relation completeness (BSZ Theorem 6.1 & field specialization).
-/
