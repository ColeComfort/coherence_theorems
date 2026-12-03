/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.CategoryTheory.Traced
public import CoherenceTheorems.CategoryTheory.PROP.Basic

/-!
# Traced PROPs and Dagger Traced PROPs

Strict PROP counterparts `TracedPROP` and `DaggerTracedPROP` of `TracedSymmetricCategory` and
`DaggerTracedSymmetricCategory`, together with bridge instances on `P.Obj`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace CoherenceTheorems

/-! ### Traced PROPs and Dagger Traced PROPs -/

/-- A traced PROP: a monochrome PROP `P` equipped with a trace operation
`trace : P.Hom (m + u) (n + u) → P.Hom m n` satisfying the strict Joyal–Street–Verity axioms. -/
class TracedPROP (P : PROP.{u}) where
  /-- Partial trace along the rightmost `u` wires. -/
  trace : ∀ {m n u : ℕ}, P.Hom (m + u) (n + u) → P.Hom m n
  /-- Left tightening. -/
  trace_tightening_left : ∀ {m' m n u : ℕ} (g : P.Hom m' m) (f : P.Hom (m + u) (n + u)),
    trace (P.comp (P.tensor g (P.id u)) f) = P.comp g (trace f)
  /-- Right tightening. -/
  trace_tightening_right : ∀ {m n n' u : ℕ} (f : P.Hom (m + u) (n + u)) (h : P.Hom n n'),
    trace (P.comp f (P.tensor h (P.id u))) = P.comp (trace f) h
  /-- Vanishing I (tracing 0 wires). -/
  trace_vanishing_unit : ∀ {m n : ℕ} (f : P.Hom (m + 0) (n + 0)),
    trace (u := 0) f = homCast (Nat.add_zero m) (Nat.add_zero n) f
  /-- Vanishing II (tracing `u + v` wires = trace `v` then trace `u`). -/
  trace_vanishing_tensor : ∀ {m n u v : ℕ} (f : P.Hom (m + (u + v)) (n + (u + v))),
    trace (u := u + v) f =
      trace (u := u) (trace (u := v)
        (homCast (Nat.add_assoc m u v).symm (Nat.add_assoc n u v).symm f))
  /-- Superposing (tensoring `id w` on the left). -/
  trace_superposing : ∀ {w m n u : ℕ} (f : P.Hom (m + u) (n + u)),
    P.tensor (P.id w) (trace f) =
      trace (u := u) (homCast (Nat.add_assoc w m u).symm (Nat.add_assoc w n u).symm
        (P.tensor (P.id w) f))
  /-- Yanking (tracing `braid u u` gives `id u`). -/
  trace_yanking : ∀ (u : ℕ), trace (u := u) (P.braid u u) = P.id u
  /-- Sliding (dinaturality along `g : v ⟶ u`). -/
  trace_sliding : ∀ {m n u v : ℕ} (f : P.Hom (m + u) (n + v)) (g : P.Hom v u),
    trace (u := u) (P.comp f (P.tensor (P.id n) g)) =
      trace (u := v) (P.comp (P.tensor (P.id m) g) f)

/-- A dagger traced PROP: a `DaggerPROP` whose underlying `PROP` is traced and satisfies
`(trace f)† = trace (f†)`. -/
class DaggerTracedPROP (D : DaggerPROP.{u}) [TracedPROP D.toPROP] : Prop where
  /-- Dagger commutes with PROP trace. -/
  dagger_trace : ∀ {m n u : ℕ} (f : D.Hom (m + u) (n + u)),
    D.dagger (TracedPROP.trace f) = TracedPROP.trace (D.dagger f)

namespace TracedPROP

/-- Bridge from `TracedPROP P` to `TracedSymmetricCategory P.Obj`. -/
instance toTracedSymmetricCategory (P : PROP.{u}) [TracedPROP P] :
    TracedSymmetricCategory P.Obj where
  trace {_ _ _} f := TracedPROP.trace (P := P) f
  trace_tightening_left g f := TracedPROP.trace_tightening_left (P := P) g f
  trace_tightening_right f h := TracedPROP.trace_tightening_right (P := P) f h
  trace_vanishing_unit {X Y} f := by
    have h := TracedPROP.trace_vanishing_unit (P := P) (m := X.val) (n := Y.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_vanishing_tensor {X Y U V} f := by
    have h := TracedPROP.trace_vanishing_tensor (P := P)
      (m := X.val) (n := Y.val) (u := U.val) (v := V.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_superposing {W X Y U} f := by
    have h := TracedPROP.trace_superposing (P := P)
      (w := W.val) (m := X.val) (n := Y.val) (u := U.val) f
    rw [PROP.homCast_eq_eqToHom] at h
    exact h
  trace_yanking U := TracedPROP.trace_yanking (P := P) U.val
  trace_sliding f g := TracedPROP.trace_sliding (P := P) f g

end TracedPROP

namespace DaggerTracedPROP

/-- Bridge from `DaggerTracedPROP D` to `DaggerTracedSymmetricCategory D.toPROP.Obj`. -/
instance toDaggerTracedSymmetricCategory (D : DaggerPROP.{u}) [TracedPROP D.toPROP]
    [DaggerTracedPROP D] :
    DaggerTracedSymmetricCategory D.toPROP.Obj where
  dagger_trace f := DaggerTracedPROP.dagger_trace (D := D) f

end DaggerTracedPROP


end CoherenceTheorems
