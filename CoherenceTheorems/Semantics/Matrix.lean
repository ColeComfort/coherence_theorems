/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Semantics.Matrix.MatAdd
public import CoherenceTheorems.Semantics.Matrix.Qudit

/-!
# Matrix Semantics Barrel

Re-exports the matrix PROP semantics:
* `Semantics.Matrix.MatAdd`: additive matrix PROP `MatAddPROP R`, canonical algebraic structures
  (`commMon`, `commComon`, `commBialg`, `ringBialg`, `hopfAlg`), and `Scalable.matArrowOf`.
* `Semantics.Matrix.Qudit`: Kronecker tensor-power matrix PROP `QuditMatPROP R d`, Bell self-dual
  compact closed structure, and concrete qubit gate identities.
-/
