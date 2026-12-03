/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Tactics.DPO.FlatHypergraph

/-!
# Native `DaggerPROP` Reification Combinators for `HypExpr`

Provides zero-overhead proof combinators allowing the DPO reifier (`Tactics/DPO/Reify.lean`)
to push `D.dagger` (and `DaggerCategory.dagger` on `D.toPROP.Obj`) structurally through
compositions, tensors, braids, identities, `homCast`, double daggers, and dagger-Frobenius
spiders/cups/caps without an external `dagger_simp` pre-pass.
-/

@[expose] public section

namespace CoherenceTheorems.HypExpr

universe u

section DaggerBridge

variable {D : DaggerPROP.{u}} (F : SpecialCommDaggerFrobInPROP D)
variable {sig : FlatSig}
variable (env : ∀ i : Fin sig.length, D.toPROP.Hom (sig.get i).1 (sig.get i).2)

private theorem dagger_homCast {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f : D.Hom m₁ n₁) :
    D.dagger (homCast hm hn f) = homCast hn hm (D.dagger f) := by
  subst hm; subst hn; rfl

theorem dagger_id_eq_denote (n : ℕ) :
    D.dagger (D.id n) = (HypExpr.id (sig := sig) n).denote F.toSpecialCommFrobInPROP env :=
  D.dagger_id n

theorem dagger_braid_eq_denote (m n : ℕ) :
    D.dagger (D.braid m n) =
      (HypExpr.braid (sig := sig) n m).denote F.toSpecialCommFrobInPROP env :=
  D.dagger_braid m n

theorem dagger_comp_congr {m k n : ℕ} {f : D.Hom m k} {g : D.Hom k n}
    {ef : HypExpr sig k m} {eg : HypExpr sig n k}
    (hf : D.dagger f = ef.denote F.toSpecialCommFrobInPROP env)
    (hg : D.dagger g = eg.denote F.toSpecialCommFrobInPROP env) :
    D.dagger (D.comp f g) =
      (HypExpr.comp eg ef).denote F.toSpecialCommFrobInPROP env := by
  rw [D.dagger_comp, hg, hf]; rfl

theorem dagger_tensor_congr {m₁ n₁ m₂ n₂ : ℕ} {f : D.Hom m₁ n₁} {g : D.Hom m₂ n₂}
    {ef : HypExpr sig n₁ m₁} {eg : HypExpr sig n₂ m₂}
    (hf : D.dagger f = ef.denote F.toSpecialCommFrobInPROP env)
    (hg : D.dagger g = eg.denote F.toSpecialCommFrobInPROP env) :
    D.dagger (D.tensor f g) =
      (HypExpr.tensor ef eg).denote F.toSpecialCommFrobInPROP env := by
  rw [D.dagger_tensor, hf, hg]; rfl

theorem dagger_cast_congr {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    {f : D.Hom m₁ n₁} {ef : HypExpr sig n₁ m₁}
    (hf : D.dagger f = ef.denote F.toSpecialCommFrobInPROP env) :
    D.dagger (homCast hm hn f) =
      (HypExpr.cast hn hm ef).denote F.toSpecialCommFrobInPROP env := by
  rw [dagger_homCast, hf]; rfl

theorem dagger_dagger_congr {m n : ℕ} {f : D.Hom m n} {ef : HypExpr sig m n}
    (hf : f = ef.denote F.toSpecialCommFrobInPROP env) :
    D.dagger (D.dagger f) = ef.denote F.toSpecialCommFrobInPROP env := by
  rw [D.dagger_dagger, hf]

theorem dagger_μ_eq_denote :
    D.dagger F.μ = (HypExpr.δ (sig := sig)).denote F.toSpecialCommFrobInPROP env :=
  F.dagger_μ

theorem dagger_η_eq_denote :
    D.dagger F.η = (HypExpr.ε (sig := sig)).denote F.toSpecialCommFrobInPROP env :=
  F.dagger_η

theorem dagger_δ_eq_denote :
    D.dagger F.δ = (HypExpr.μ (sig := sig)).denote F.toSpecialCommFrobInPROP env :=
  F.dagger_δ

theorem dagger_ε_eq_denote :
    D.dagger F.ε = (HypExpr.η (sig := sig)).denote F.toSpecialCommFrobInPROP env :=
  F.dagger_ε

theorem dagger_cup_eq_denote :
    D.dagger F.toSpecialCommFrobInPROP.toSelfDualPROP.cup =
      (HypExpr.cap (sig := sig)).denote F.toSpecialCommFrobInPROP env := by
  change D.dagger (D.comp F.η F.δ) = D.comp F.μ F.ε
  rw [D.dagger_comp, F.dagger_δ, F.dagger_η]

theorem dagger_cap_eq_denote :
    D.dagger F.toSpecialCommFrobInPROP.toSelfDualPROP.cap =
      (HypExpr.cup (sig := sig)).denote F.toSpecialCommFrobInPROP env := by
  change D.dagger (D.comp F.μ F.ε) = D.comp F.η F.δ
  rw [D.dagger_comp, F.dagger_ε, F.dagger_μ]

end DaggerBridge

end CoherenceTheorems.HypExpr
