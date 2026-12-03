/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.PROP.Basic
public import CoherenceTheorems.CategoryTheory.PROP.Combinators
public import CoherenceTheorems.CategoryTheory.PROP.Presented
public import CoherenceTheorems.CategoryTheory.PROP.Perm
public import CoherenceTheorems.CategoryTheory.PROP.OnWires
public import CoherenceTheorems.CategoryTheory.PROP.Traced
public import CoherenceTheorems.CategoryTheory.PROP.SelfDual
public import CoherenceTheorems.CategoryTheory.PROP.Composing
public import CoherenceTheorems.CategoryTheory.PROP.Scalable
public import CoherenceTheorems.CategoryTheory.PROP.CPM

/-!
# Monochrome PROPs and PROP Constructions

Barrel module re-exporting the PROP layer of `CoherenceTheorems.CategoryTheory`:

* `PROP.Basic` — `PROP`, `DaggerPROP`, `PROPFunctor`, `DaggerPROPFunctor`, `PROPEquiv`, `homCast`.
* `PROP.Combinators` — `wireApply`, `swapWires`, `parallel`, `tensorN`, structural PROP combinators.
* `PROP.Presented` — free/presented (dagger) PROPs from generators and relations.
* `PROP.Perm` — `PermPROP`, `PermDaggerPROP`, Mac Lane's coherence / initiality, `midSwap`.
* `PROP.OnWires` — local wire-application and congruence infrastructure.
* `PROP.Traced` — `TracedPROP`, `DaggerTracedPROP`, and bridges to traced SMCs.
* `PROP.SelfDual` — `SelfDualPROP`, `SelfDualDaggerPROP`, multi-wire cups/caps, `transpose`, `conj`.
* `PROP.Composing` — composing PROPs via distributive laws (Lack).
* `PROP.Scalable` — scalable / register-indexed PROPs.
* `PROP.CPM` — Selinger's `CPMProp`, pure embeddings, discarding, causality, and purification.
-/
