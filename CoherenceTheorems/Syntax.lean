/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Syntax.RingBialgebra
public import CoherenceTheorems.Syntax.InteractingHopf

/-!
# Pure Syntactic Graphical Calculi (`Syntax`)

Barrel module re-exporting the pure generator-and-relation `Syntax` layer of `CoherenceTheorems`
(depending only on `CategoryTheory`, `Algebra`, `Tactics`, and `Mathlib`, with zero dependence on
`Semantics`, `Completeness`, or `Matrix`):

* `RingBialgebra` — syntactic PROP `HAPROP R` ($\mathbf{HA}_R$) of `R`-linear commutative
  bialgebras via `PresentedPROP`.
* `InteractingHopf` — syntactic dagger PROPs `IHPre R`, `IHSp R` ($\mathbf{IH}_R^{\mathrm{Sp}}$),
  `IHRel R` ($\mathbf{IH}_R^{\mathrm{Rel}}$), and `IH R` ($\mathbf{IH}_R$), with purely syntactic
  derived laws, BSZ Proposition 5.4, and localization/field equivalences.
-/
