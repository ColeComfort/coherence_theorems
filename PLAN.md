# CoherenceTheorems — Architecture & Roadmap

## Toolchain & Dependencies
- Lean 4: `v4.36.0`
- Mathlib4: `v4.36.0` (sole external dependency; no external research repos pinned)
- Strict Lean options: `autoImplicit = false`, `relaxedAutoImplicit = false`, `weak.linter.mathlibStandardSet = true`
- Axiom hygiene: only `propext`, `Classical.choice`, `Quot.sound` (zero `sorryAx`, zero `native_decide` / `Lean.ofReduceBool`)

## Core Design Rules
1. **Mixin typeclasses on Mathlib4 (zero diamonds)**:
   - `DaggerCategory` is a mixin taking `[Category C]`.
   - `CompactClosedCategory` layers on Mathlib's `[MonoidalCategory C] [SymmetricCategory C] [RightRigidCategory C]`.
   - `SelfDualCompactCategory` provides explicit `cup`/`cap` with a `scoped instance` (not global) to `ExactPairing X X` / `RightRigidCategory`.
2. **Bundled `PROP` with non-colliding `P.Obj` wrapper**:
   - Never register a global `Category ℕ` instance.
   - Every bundled `P : PROP` exposes an object type `P.Obj` (isomorphic to `ℕ`) equipped with full Mathlib `Category`, `MonoidalCategory`, and `SymmetricCategory` instances, following Mathlib's `Bicategory.Strict` `eqToIso` discipline.
3. **Universal properties over brute-force term rewriting**:
   - **Lack's *Composing PROPs*** (distributive laws $\mathcal{Q} ; \mathcal{P} \Rightarrow \mathcal{P} ; \mathcal{Q}$) → Spider Theorem ($\mathbf{Cospan}(\mathbf{FinSet})$), Bialgebra coherence ($\mathbf{Span}(\mathbf{FinSet})$), and $\mathbf{LinRel}_R$.
   - **Joyal–Street–Verity $\mathrm{Int}$-construction** + constructive path-following loop-preserving trace on finite bijections → Kelly–Laplaza & Self-Dual Brauer coherence.
   - **Decorated / Structured Cospans** → phase-decorated spiders & Open Hypergraphs $\mathbf{Cospan}(\mathbf{Hyp}_\Sigma)$.
4. **Quotient encapsulation**:
   - Every quotient (`PresentedPROP`, Lack's coend, `Cospan`) immediately exposes `lift`, `lift_mk`, `hom_ext`, and `inductionOn`.
5. **Proof-by-reflection tactics**:
   - Tiny verified AST + computable normalizer + one soundness theorem + kernel `decide`.

## Phases
- **Phase 0**: Toolchain, `lakefile.toml`, CI, axiom audit scaffold.
- **Phase 1**: Core `Basic/` interfaces (`Dagger`, `DaggerStrict`, `CompactClosed`, `SelfDual`, `PROP`, `PresentedPROP`), `DaggerSimp`, and compiling `SmokeTests.lean` validating downstream ergonomics.
- **Phase 2**: SMC coherence (`SymmetricLists`, `FreeSMC`, `PermPROP`) + reflective `smc_wire` and `apply_local` / `focus_wires`.
- **Phase 3 (Track C)**: `FinSetPROP`, Lack's *Composing PROPs*, `Cospan(FinSet)` (Spider Theorem), `Span(FinSet)` (Bialgebra), Decorated Cospans, and `spider_fuse`.
- **Phase 4 (Track D)**: `TracedSMC`, `FreeTracedBij` (path-following + loop multisets), `IntConstruction`, `Brauer` (Kelly–Laplaza + Self-Dual), and `brauer_wire`.
- **Phase 5 (Track E)**: `MatPROP`, `FGModuleBridge`, `LinRel`, `CompletenessTransfer`, `OpenHypergraphs`, and completeness benchmarks (`IH_R ≃ LinRel_R`, CNOT/Phase polynomials, Stabilizer ZX / `LagRel_F2`).
