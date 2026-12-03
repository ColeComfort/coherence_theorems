/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Syntax.InteractingHopf.Span
public import CoherenceTheorems.Syntax.InteractingHopf.Rel

/-!
# Interacting Hopf Algebras: Syntactic Layer

Barrel module re-exporting the purely syntactic theories of Interacting Hopf Algebras:

* `Span` — pre-theory `IHPre R`, span theory `IHSp R` ($\mathbf{IH}_R^{\mathrm{Sp}}$),
  self-dual dagger compact closed structure (`blackCup`, `blackCap`), BSZ Proposition 5.4
  (`c_eq_transpose_g`, `dagger_eq_transpose`), and derived laws (`shear`, `shear_cancel`,
  `black_special`, `zero_copy_absorb`, `white_special_eq_id_tensor_bone`).
* `Rel` — relation theory `IHRel R` ($\mathbf{IH}_R^{\mathrm{Rel}}$), full theory `IH R`
  ($\mathbf{IH}_R$), field equivalence `IHRel.equivIH_of_field`, and localization equivalence
  `IH.equivIHRelFrac`.
-/
