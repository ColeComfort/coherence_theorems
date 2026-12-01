# CoherenceTheorems

A Lean 4 + Mathlib4 library formalizing categorical coherence theorems and verified reflective diagrammatic tactics for **symmetric monoidal categories**, **dagger compact closed categories**, **traced monoidal categories**, **Frobenius / hypergraph categories**, and **PROPs**, aimed at formal completeness proofs for quantum circuits and graphical calculi (ZX, ZW, ZH, Interacting Hopf Algebras).

## Architecture

See [PLAN.md](PLAN.md) for the full phased roadmap, universal-property design, and verification gates.

- `CoherenceTheorems/Basic/`: Mixin typeclasses layered cleanly on Mathlib4 (`DaggerCategory`, `CompactClosedCategory`, `SelfDualCompactCategory`, bundled `PROP`, `PresentedPROP`).
- `CoherenceTheorems/Coherence/`: Mac Lane SMC coherence (`FreeSMC ≃ SList ≃ PermPROP`), Lack's *Composing PROPs*, `Cospan(FinSet)` (Spider Theorem), `Span(FinSet)` (Bialgebra), decorated cospans, Joyal–Street–Verity's `Int`-construction, Kelly–Laplaza / Brauer coherence, and Open Hypergraphs.
- `CoherenceTheorems/Tactics/`: Verified reflection tactics (`smc_wire`, `apply_local` / `focus_wires`, `brauer_wire`, `spider_fuse`, `dagger_simp`).
- `CoherenceTheorems/Semantics/`: `MatPROP`, equivalence with `FGModuleCat`, `LinRel`, and completeness transfer.
- `CoherenceTheorems/Examples/`: Smoke tests and completeness benchmarks.

## Building

```bash
lake exe cache get
lake build CoherenceTheorems
lake build Tests
```
