# CoherenceTheorems — Architecture & Roadmap

## Toolchain & Dependencies
- Lean 4: `v4.36.0`
- Mathlib4: `v4.36.0` (sole external dependency; no external research repos pinned)
- Strict Lean options: `autoImplicit = false`, `relaxedAutoImplicit = false`,
  `weak.linter.mathlibStandardSet = true`
- Axiom hygiene: only `propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`,
  zero `native_decide` / `Lean.ofReduceBool`), verified at compile time by `Tests/AxiomAudit.lean`.
- Layer discipline: strict acyclic 8-layer import DAG verified at compile time by
  `Tests/ArchitectureAudit.lean`.

## Strict 8-Layer Architecture

1. **`CategoryTheory/`** *(Mathlib only; zero Lean Meta)*
   - Categorical mixins (`Dagger`, `CompactClosed`, `SelfDual`, `Traced`, `Strictification`),
     Joyal–Street–Verity `IntConstruction`, and bundled `PROP/` (`Basic` with `IsFull` /
     `IsFaithful` / `PROPEquiv`, `Combinators`, `Presented`, `Perm`, `OnWires`, `Traced`,
     `SelfDual`, `Composing`, `Scalable`, `CPM`).
2. **`Algebra/`** *(CategoryTheory + Mathlib only)*
   - Internal structures in PROPs: `Frobenius` (commutative monoids, Frobenius & phase
     Frobenius algebras), `Hopf` (commutative bialgebras, Hopf algebras, ring bialgebras),
     and `Scalable` (thick-wire Frobenius spiders).
3. **`Coherence/`** *(CategoryTheory + Algebra only)*
   - Combinatorial models of structural coherence: `FinSet`, `CospanFinSet` (Spider Theorem),
     `DecoratedCospan`, `SpanFinSet` (Bialgebra), `FreeTracedBij`, `Brauer` (Kelly–Laplaza
     & self-dual coherence), and `OpenHypergraph` (`Basic`, `Pushout`, `OpenHypergraph`,
     `Universal`, `Dagger`, `Phase`, `Colored`).
4. **`Rewriting/`** *(ARS: Mathlib only; DPO / PhaseDPO / ColoredDPO / Monogamous: + `OpenHypergraph`)*
   - Abstract Rewriting Systems (`ARS`: Strip, Church–Rosser, Newman, Hindley–Rosen) and
     BGKSZ DPOI hypergraph rewriting (`DPO`, `PhaseDPO`, `ColoredDPO`, `Monogamous`).
5. **`Tactics/`** *(CategoryTheory + Algebra + Coherence + Rewriting + Lean)*
   - Proof-by-reflection and local-rewriting tactics: `DaggerSimp`, `SmcWire`, `RewriteLocal`,
     `BrauerWire`, `BialgNorm`, `SpiderFuse`, and reflective BGKSZ `DPO` (`dpo_iso`,
     `dpo_matches`, `dpo_prove`, `dpo_rw` with native `DaggerPROP`, phase-spider fusion &
     splitting over arbitrary `[AddCommMonoid M]`, and colored symbolic-arity `∀ m n k : ℕ`).
6. **`Syntax/`** *(Never imports `Semantics` or `Completeness`)*
   - Pure generator-and-relation graphical calculi and syntactic derived laws:
     `RingBialgebra` (`HAPROP`), `InteractingHopf` (`IHSp`, `IHRel`, `IH`).
7. **`Semantics/`** *(CategoryTheory + Algebra only)*
   - Concrete mathematical models: `Matrix/{MatAdd,Qudit}` and modular `Linear/` models
     (`FGModuleBridge`, `FreeMod`, `LinSpan`, `LinRel`, `LinRelMod`, `SpanToRel`).
8. **`Completeness/`** *(Sole bridge between `Syntax` and `Semantics`)*
   - Completeness-transfer meta-theorems (`Transfer`, `Rewriting`, `Purification`) and
     calculus completeness proofs (`RingBialgebra`, `InteractingHopf/{MatrixPresentation,Span,Rel}`).

## Core Design Rules
1. **Mixin typeclasses on Mathlib4 (zero diamonds)**:
   - `DaggerCategory` is a mixin taking `[Category C]`.
   - `CompactClosedCategory` layers on Mathlib's
     `[MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]`.
   - `SelfDualCompactCategory` provides explicit `cup`/`cap` with a `scoped instance`
     (not global) to `ExactPairing X X` / `RightRigidCategory`.
2. **Bundled `PROP` with non-colliding `P.Obj` wrapper**:
   - Never register a global `Category ℕ` instance.
   - Every bundled `P : PROP` exposes `P.Obj` (isomorphic to `ℕ`) equipped with Mathlib
     `Category`, `MonoidalCategory`, and `SymmetricCategory` instances, following Mathlib's
     `Bicategory.Strict` `eqToIso` discipline.
3. **Universal properties over brute-force term rewriting**:
   - Lack's *Composing PROPs* → Spider Theorem (`CospanFinSet`), Bialgebra (`SpanFinSet`),
     and `InteractingHopf` (`IHSp`, `IHRel`, `IH`).
   - Joyal–Street–Verity `Int`-construction + constructive path-following trace on finite
     bijections → Kelly–Laplaza & Self-Dual Brauer coherence.
   - Decorated / Structured Cospans → phase-decorated spiders & `OpenHypergraph`.
4. **Quotient encapsulation**:
   - Every quotient (`PresentedPROP`, `QuotPROP`, `CoprodPROP`, Lack's coend, `Cospan`)
     immediately exposes `lift`/`elim`, `lift_mk`, `hom_ext`, and `inductionOn`.
5. **Proof-by-reflection tactics**:
   - Verified computable normalizer + one soundness theorem + kernel `rfl` (never `native_decide`).

## Status & Next Milestones
- **Completed**:
  - Core categorical mixins, `IntConstruction`, `PROP` combinators, `Scalable`, `CPM`.
  - Structural coherence: `PermPROP`, `FinSet` (`≌ FintypeCat`), `CospanFinSet`,
    `DecoratedCospan`, `SpanFinSet`, `FreeTracedBij`, `Brauer`, `OpenHypergraph` (including
    `Dagger`, `Phase`, and `Colored` thick-wire open hypergraphs).
  - Mathlib compatibility bridges (`ARS.Joinable`, `MonObj`/`ComonObj`/`BimonObj`/`HopfObj`,
    `FinSetPROP ≌ FintypeCat`, `FGFreeMod ⥤ FGModuleCat`).
  - Rewriting foundations: `ARS`, `DPO`, `PhaseDPO`, `ColoredDPO`, `Monogamous`.
  - Tactics: `dagger_simp`, `smc_wire`, `rewrite_local`, `brauer_wire`, `bialg_norm`,
    `spider_fuse`, and reflective BGKSZ `DPO` (`dpo_iso`, `dpo_matches`, `dpo_prove`, `dpo_rw`,
    native `DaggerPROP`, phase-decorated DPO, and colored symbolic-arity DPO) verified in
    `Tests/DPOTests.lean` (35 tests).
  - Modular linear semantics over PIDs (`MatAdd`, `Qudit`, `FreeMod`, `LinSpan`, `LinRel`,
    `LinRelMod`, `SpanToRel`).
  - Completeness: `HAPROP ≃ MatAddPROP ≃ FGFreeMod`, `IHSp ≃ SpanMatPROP ≃ LinSpanFGFree`,
    `IHRel ≃ LinRelPROP R ≃ LinRelFGFree R`, and `IH ≃ LinRelPROP (FractionRing R)`.
  - Strict 8-layer architecture with compile-time `ArchitectureAudit` and `AxiomAudit`.
- **Next**:
  - Unified Graphical Symplectic Algebra (`GSA`/`GASA`) & Delayed Stabilizer ZX (`DZX`)
    parameterized modularly over arbitrary involutive fields `(K, ★)`.
