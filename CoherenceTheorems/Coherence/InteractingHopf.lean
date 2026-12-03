/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.InteractingHopf.Theory
public import CoherenceTheorems.Coherence.InteractingHopf.SpanCompleteness
public import CoherenceTheorems.Coherence.InteractingHopf.RelCompleteness

/-!
# Interacting Hopf Algebras Completeness Barrel

Re-exports the Bonchi–Sobociński–Zanasi completeness theorems for linear spans and linear relations
over an arbitrary principal ideal domain `R`:

* `Coherence.InteractingHopf.Theory`: syntactic dagger PROP `IHSp R`, compact-closed transpose,
  arbitrary-domain determinant cancellation, and PID matrix pullback derivability.
* `Coherence.InteractingHopf.SpanCompleteness`: `IHSp R ≅ SpanMatPROP R ≃ LinSpanFGFree R`
  (BSZ Theorem 5.5).
* `Coherence.InteractingHopf.RelCompleteness`: `IHRel R ≅ LinRelDaggerPROP R ≃ LinRelFGFree R`
  over any PID `R`, plus `IH R ≅ LinRelDaggerPROP (FractionRing R)` (BSZ Theorem 6.1) and the
  field specialization `IHRel K ≅ IH K ≅ LinRelPROP K`.
-/
