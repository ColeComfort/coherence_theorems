/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DaggerSimp
public import CoherenceTheorems.Tactics.SmcWire
public import CoherenceTheorems.Tactics.RewriteLocal
public import CoherenceTheorems.Tactics.BrauerWire
public import CoherenceTheorems.Tactics.SpiderFuse
public import CoherenceTheorems.Tactics.BialgNorm
public import CoherenceTheorems.Tactics.DPO

/-!
# Tactics Layer

Re-exports all decision procedures and diagram-rewriting tactics:
* `CoherenceTheorems.Tactics.DaggerSimp` — `dagger_simp`
* `CoherenceTheorems.Tactics.SmcWire` — `smc_wire`
* `CoherenceTheorems.Tactics.RewriteLocal` — `rewrite_local`
* `CoherenceTheorems.Tactics.BrauerWire` — `brauer_wire` / `bend_wires`
* `CoherenceTheorems.Tactics.SpiderFuse` — `spider_fuse`
* `CoherenceTheorems.Tactics.BialgNorm` — `bialg_norm`
* `CoherenceTheorems.Tactics.DPO` — `dpo_iso`, `dpo_matches`, `dpo_prove`
-/
