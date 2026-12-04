# CoherenceTheorems

A Lean 4 + Mathlib4 library formalizing categorical coherence theorems, verified reflective
diagrammatic tactics, modular semantic models, and formal completeness proofs for **symmetric
monoidal categories**, **dagger compact closed categories**, **traced monoidal categories**,
**Frobenius / hypergraph categories**, **PROPs**, and graphical calculi (Interacting Hopf
Algebras, and upcoming Symplectic / ZX / ZW / ZH calculi).

## Architecture

`CoherenceTheorems/` is organized into a strict, acyclic **8-layer architecture** (plus
`Examples/`), enforced at compile time over Lean's module import graph by
[`Tests/ArchitectureAudit.lean`](Tests/ArchitectureAudit.lean):

```text
                     CategoryTheory          (Mathlib only; zero Lean Meta)
                           │
                        Algebra              (CategoryTheory + Mathlib only)
                       ╱   │   ╲
              Coherence    │    ╲            (CategoryTheory + Algebra only)
               ╱     ╲     │     ╲
         Rewriting    ╲    │      ╲          (ARS: Mathlib only; DPO/Monogamous: + OpenHypergraph)
             ╲         ╲   │       │
              └───► Tactics │      │         (CategoryTheory..Rewriting + Lean)
                       ╲    │      │
                        ▼   ▼      ▼
                       Syntax   Semantics    (Syntax: never Semantics/Completeness;
                            ╲   ╱             Semantics: CategoryTheory + Algebra only)
                             ▼ ▼
                         Completeness        (Bridges Syntax ↔ Semantics + meta-theorems)
                              │
                           Examples
```

- **`CoherenceTheorems/CategoryTheory/`**: Mixin typeclasses on Mathlib4 (`Dagger`,
  `CompactClosed`, `SelfDual`, `Traced`, `Strictification`), Joyal–Street–Verity's
  `IntConstruction`, and core `PROP/` infrastructure (`Basic`, `Combinators`, `Presented`,
  `Perm`, `OnWires`, `Traced`, `SelfDual`, `Composing`, `Scalable`, `CPM`).
- **`CoherenceTheorems/Algebra/`**: Internal algebraic structures in PROPs (`Frobenius`,
  `Hopf` / `RingBialgInPROP` / `HopfAlgInPROP`, and `Scalable` thick-wire Frobenius spiders).
- **`CoherenceTheorems/Coherence/`**: Structural combinatorial models (`FinSet`, `CospanFinSet`
  spider theorem, `DecoratedCospan`, `SpanFinSet` bialgebra, `FreeTracedBij`, `Brauer`
  Kelly–Laplaza / self-dual coherence, and `OpenHypergraph` including `Dagger`, `Phase`, and
  `Colored` thick-wire open hypergraphs).
- **`CoherenceTheorems/Rewriting/`**: Abstract rewriting systems (`ARS`: Strip, Church–Rosser,
  Newman, Hindley–Rosen) and open-hypergraph DPOI rewriting (`DPO`, `PhaseDPO`, `ColoredDPO`,
  `Monogamous`).
- **`CoherenceTheorems/Tactics/`**: Verified reflective & rewriting tactics (`dagger_simp`,
  `smc_wire`, `rewrite_local`, `brauer_wire`, `bialg_norm`, `spider_fuse`, and reflective BGKSZ
  DPOI `dpo_iso` / `dpo_matches` / `dpo_prove` / `dpo_rw` with native `DaggerPROP`, phase-spider
  splitting over arbitrary `[AddCommMonoid M]`, and colored symbolic-arity `∀ m n k : ℕ` support).
- **`CoherenceTheorems/Syntax/`**: Pure generator-and-relation presentations and syntactic
  derived laws (`RingBialgebra` / `HAPROP`, `InteractingHopf` / `IHSp`, `IHRel`, `IH`).
- **`CoherenceTheorems/Semantics/`**: Concrete mathematical models (`Matrix/MatAdd`,
  `Matrix/Qudit`, modular `Linear/` semantics over modules, spans, and relations over PIDs).
- **`CoherenceTheorems/Completeness/`**: Completeness transfer meta-theorems (`Transfer`,
  `Rewriting`, `Purification`) and formal completeness proofs (`RingBialgebra`,
  `InteractingHopf` over PIDs and fraction fields).
- **`CoherenceTheorems/Examples/`**: Smoke tests and circuit verification examples.
- **`Tests/`**: Automated compile-time audits and tactic dogfood suites (`ArchitectureAudit`,
  `AxiomAudit`, `TacticBenchmarks`, `DPOTests`).

See [PLAN.md](PLAN.md) for design rules and the phased roadmap.

## Building

```bash
lake exe cache get
lake build CoherenceTheorems Tests
```
