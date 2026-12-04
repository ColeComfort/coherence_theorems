/-
Copyright (c) 2026 CoherenceTheorems contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: CoherenceTheorems contributors
-/
module

public import CoherenceTheorems.Coherence.OpenHypergraph.Colored
public import CoherenceTheorems.Rewriting.DPO

/-!
# Colored (Thick-Wire) DPOI Rewriting

Formalizes colored Double Pushout Rewriting with Interfaces (`ColoredDPORule`, `ColoredDPOIStep`,
`ColoredDPOIStar`) on colored open hypergraphs, and proves exact width-expansion compatibility
(`expand_dpoiStep`, `expand_dpoiStar`) and soundness (`colored_dpoi_sound`,
`colored_dpoiStar_sound`) by reducing directly to `DPORewriting.dpoi_sound` and
`DPORewriting.dpoiStar_sound`.
-/

@[expose] public section

universe u

namespace CoherenceTheorems

/-! ### Colored Boundary Expansion Compatibility -/

private theorem coloredVert_sigma_ext {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    (G : ColoredFinHypergraph S) {v₁ v₂ : Fin G.V}
    {t₁ : Fin (W (G.vColor v₁))} {t₂ : Fin (W (G.vColor v₂))}
    (hv : v₁ = v₂) (ht : t₁.val = t₂.val) :
    (⟨v₁, t₁⟩ : Σ v : Fin G.V, Fin (W (G.vColor v))) = ⟨v₂, t₂⟩ := by
  subst hv; congr 1; exact Fin.ext ht

private theorem expandPortMap_boundary {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {dom cod : List (Fin C)} (A : ColoredRawOpenHypergraph S dom cod)
    (x : Fin (sumWidths W dom + sumWidths W cod)) :
    expandPortMap W A.boundary A.boundary_color
        (Fin.cast (sumWidths_append W dom cod).symm x) =
      Fin.addCases (A.expand W).left (A.expand W).right x := by
  refine Fin.addCases (fun x₁ => ?_) (fun x₂ => ?_) x
  · obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W dom).surjective x₁
    rw [fin_addCases_left_const, ← listSigmaEquiv_append_left, expandPortMap_listSigmaEquiv]
    change expandVertEquiv W A.G _ =
      expandPortMap W A.left A.left_color (listSigmaEquiv W dom ⟨i, t⟩)
    rw [expandPortMap_listSigmaEquiv]
    have hb : A.boundary (Fin.cast List.length_append.symm (Fin.castAdd cod.length i)) =
        A.left i := by
      dsimp only [ColoredRawOpenHypergraph.boundary, Function.comp_apply]
      rw [Fin.cast_cast, Fin.cast_eq_self, fin_addCases_left_const]
    congr 1
    exact coloredVert_sigma_ext W A.G hb rfl
  · obtain ⟨⟨j, t⟩, rfl⟩ := (listSigmaEquiv W cod).surjective x₂
    rw [fin_addCases_right_const, ← listSigmaEquiv_append_right, expandPortMap_listSigmaEquiv]
    change expandVertEquiv W A.G _ =
      expandPortMap W A.right A.right_color (listSigmaEquiv W cod ⟨j, t⟩)
    rw [expandPortMap_listSigmaEquiv]
    have hb : A.boundary (Fin.cast List.length_append.symm (Fin.natAdd dom.length j)) =
        A.right j := by
      dsimp only [ColoredRawOpenHypergraph.boundary, Function.comp_apply]
      rw [Fin.cast_cast, Fin.cast_eq_self, fin_addCases_right_const]
    congr 1
    exact coloredVert_sigma_ext W A.G hb rfl

private theorem isPushoutSquare_preIso_dpo {S : PROPSignature.{0}}
    {I' I G₁ G₂ P : FinHypergraph S} (φ : HypergraphIso I' I)
    {i₁ : HypergraphHom I G₁} {i₂ : HypergraphHom I G₂}
    {p₁ : HypergraphHom G₁ P} {p₂ : HypergraphHom G₂ P}
    (h : FinHypergraph.IsPushoutSquare i₁ i₂ p₁ p₂) :
    FinHypergraph.IsPushoutSquare (φ.toHom.comp i₁) (φ.toHom.comp i₂) p₁ p₂ where
  comm := by rw [HypergraphHom.assoc, HypergraphHom.assoc, h.comm]
  universal H u v huv := by
    have huv' : i₁.comp u = i₂.comp v := by
      have h1 := congrArg (φ.invHom.comp ·) huv
      simpa only [← HypergraphHom.assoc, φ.invHom_comp_toHom, HypergraphHom.id_comp] using h1
    exact h.universal H u v huv'

/-- Width-expansion of a colored boundary pushout square yields a monochrome pushout square
matching `Fin.addCases (X.expand W).left (X.expand W).right`. -/
theorem expand_boundary_pushout {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {dom cod : List (Fin C)} (X : ColoredRawOpenHypergraph S dom cod)
    {C_ctx G : ColoredFinHypergraph S}
    {iC : Fin (dom ++ cod).length → Fin C_ctx.V}
    {iC_color : ∀ i, C_ctx.vColor (iC i) = (dom ++ cod)[i]}
    {mX : ColoredHypergraphHom X.G G} {cX : ColoredHypergraphHom C_ctx G}
    (hpo : ColoredIsPushoutSquare
      (ColoredFinHypergraph.discreteHom X.boundary X.boundary_color)
      (ColoredFinHypergraph.discreteHom iC iC_color) mX cX) :
    FinHypergraph.IsPushoutSquare
      (FinHypergraph.discreteHom (G := (X.expand W).G)
        (Fin.addCases (X.expand W).left (X.expand W).right))
      (FinHypergraph.discreteHom (G := C_ctx.expand W)
        (expandPortMap W iC iC_color ∘ Fin.cast (sumWidths_append W dom cod).symm))
      (mX.expand W) (cX.expand W) := by
  have h1 := expand_isPushoutSquare_discreteHom W hpo
  let φ : HypergraphIso
      (FinHypergraph.discrete (S.toMonoSig W) (sumWidths W dom + sumWidths W cod))
      (FinHypergraph.discrete (S.toMonoSig W) (sumWidths W (dom ++ cod))) :=
    { vEquiv := finCongr (sumWidths_append W dom cod).symm
      eEquiv := Equiv.refl _
      lbl_eq := fun e => e.elim0
      src_eq := fun e => e.elim0
      tgt_eq := fun e => e.elim0 }
  have h2 := isPushoutSquare_preIso_dpo φ h1
  have hl : φ.toHom.comp
      (FinHypergraph.discreteHom (G := X.G.expand W)
        (expandPortMap W X.boundary X.boundary_color)) =
      FinHypergraph.discreteHom (G := (X.expand W).G)
        (Fin.addCases (X.expand W).left (X.expand W).right) := by
    apply HypergraphHom.ext <;> funext x
    · exact expandPortMap_boundary W X x
    · exact x.elim0
  have hr : φ.toHom.comp
      (FinHypergraph.discreteHom (G := C_ctx.expand W)
        (expandPortMap W iC iC_color)) =
      FinHypergraph.discreteHom (G := C_ctx.expand W)
        (expandPortMap W iC iC_color ∘ Fin.cast (sumWidths_append W dom cod).symm) := by
    apply HypergraphHom.ext <;> funext x
    · rfl
    · exact x.elim0
  rwa [hl, hr] at h2

/-! ### Colored DPOI Rules, Single-Step Rewriting, and Multi-Step Rewriting -/

/-- A colored DPO rewrite rule `(lhs, rhs)` of colored open hypergraphs with common colored
boundary lists `(dom, cod)`. -/
structure ColoredDPORule {C : ℕ} (S : ColoredSig C) where
  /-- Colored input boundary list. -/
  dom : List (Fin C)
  /-- Colored output boundary list. -/
  cod : List (Fin C)
  /-- Left-hand side colored open hypergraph. -/
  lhs : ColoredRawOpenHypergraph S dom cod
  /-- Right-hand side colored open hypergraph. -/
  rhs : ColoredRawOpenHypergraph S dom cod

/-- Width-expansion of a colored DPO rewrite rule `r` to a monochrome `DPORewriting.DPORule`. -/
@[reducible]
def ColoredDPORule.expand {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    (r : ColoredDPORule S) : DPORewriting.DPORule (S.toMonoSig W) where
  m := sumWidths W r.dom
  n := sumWidths W r.cod
  lhs := r.lhs.expand W
  rhs := r.rhs.expand W

/-- An interface-preserving double pushout (colored DPOI) rewrite step applying colored rule `r`
to rewrite colored open hypergraph `G` into `H` through colored context hypergraph `C_ctx`. -/
structure ColoredDPOIStep {C : ℕ} {S : ColoredSig C} (r : ColoredDPORule S)
    {p q : List (Fin C)} (G H : ColoredRawOpenHypergraph S p q) where
  /-- Colored context (pushout complement) hypergraph. -/
  C_ctx : ColoredFinHypergraph S
  /-- Inner interface embedding `r.dom ++ r.cod → C_ctx.V`. -/
  iC : Fin (r.dom ++ r.cod).length → Fin C_ctx.V
  /-- Inner interface preserves colors. -/
  iC_color : ∀ i, C_ctx.vColor (iC i) = (r.dom ++ r.cod)[i]
  /-- Outer input interface `p → C_ctx.V`. -/
  jC_left : Fin p.length → Fin C_ctx.V
  /-- Outer input interface preserves colors. -/
  jC_left_color : ∀ i, C_ctx.vColor (jC_left i) = p[i]
  /-- Outer output interface `q → C_ctx.V`. -/
  jC_right : Fin q.length → Fin C_ctx.V
  /-- Outer output interface preserves colors. -/
  jC_right_color : ∀ j, C_ctx.vColor (jC_right j) = q[j]
  /-- Match morphism `r.lhs.G → G.G`. -/
  mL : ColoredHypergraphHom r.lhs.G G.G
  /-- Left context morphism `C_ctx → G.G`. -/
  cL : ColoredHypergraphHom C_ctx G.G
  /-- Co-match morphism `r.rhs.G → H.G`. -/
  mR : ColoredHypergraphHom r.rhs.G H.G
  /-- Right context morphism `C_ctx → H.G`. -/
  cR : ColoredHypergraphHom C_ctx H.G
  /-- Left colored pushout square `I → L, C_ctx ⇒ G`. -/
  leftPushout : ColoredIsPushoutSquare
    (ColoredFinHypergraph.discreteHom r.lhs.boundary r.lhs.boundary_color)
    (ColoredFinHypergraph.discreteHom iC iC_color) mL cL
  /-- Right colored pushout square `I → R, C_ctx ⇒ H`. -/
  rightPushout : ColoredIsPushoutSquare
    (ColoredFinHypergraph.discreteHom r.rhs.boundary r.rhs.boundary_color)
    (ColoredFinHypergraph.discreteHom iC iC_color) mR cR
  /-- Left outer input boundary compatibility. -/
  left_outer_L : ∀ i : Fin p.length, cL.vMap (jC_left i) = G.left i
  /-- Left outer output boundary compatibility. -/
  right_outer_L : ∀ j : Fin q.length, cL.vMap (jC_right j) = G.right j
  /-- Right outer input boundary compatibility. -/
  left_outer_R : ∀ i : Fin p.length, cR.vMap (jC_left i) = H.left i
  /-- Right outer output boundary compatibility. -/
  right_outer_R : ∀ j : Fin q.length, cR.vMap (jC_right j) = H.right j

/-- Single-step colored DPOI rewriting relation over a set of colored rules `rules`. -/
def ColoredDPOIStepOnSet {C : ℕ} {S : ColoredSig C} (rules : Set (ColoredDPORule S))
    {p q : List (Fin C)} (G H : ColoredRawOpenHypergraph S p q) : Prop :=
  ∃ r ∈ rules, Nonempty (ColoredDPOIStep r G H)

/-- Multi-step colored DPOI rewriting (`ColoredDPOIStar`) as the reflexive-transitive closure of
single-step colored DPOI rewriting over `rules`. -/
def ColoredDPOIStar {C : ℕ} {S : ColoredSig C} (rules : Set (ColoredDPORule S))
    {p q : List (Fin C)} :
    ColoredRawOpenHypergraph S p q → ColoredRawOpenHypergraph S p q → Prop :=
  Relation.ReflTransGen (ColoredDPOIStepOnSet rules)

/-! ### Expansion of DPOI Steps and Soundness Reduction -/

/-- Outer boundary compatibility is preserved by width-expansion. -/
theorem expand_outer_compat {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {cols : List (Fin C)} {C_ctx G : ColoredFinHypergraph S}
    (cHom : ColoredHypergraphHom C_ctx G)
    (jC : Fin cols.length → Fin C_ctx.V) (hjC : ∀ i, C_ctx.vColor (jC i) = cols[i])
    (gBdry : Fin cols.length → Fin G.V) (hgBdry : ∀ i, G.vColor (gBdry i) = cols[i])
    (hcompat : ∀ i : Fin cols.length, cHom.vMap (jC i) = gBdry i)
    (x : Fin (sumWidths W cols)) :
    (cHom.expand W).vMap (expandPortMap W jC hjC x) = expandPortMap W gBdry hgBdry x := by
  obtain ⟨⟨i, t⟩, rfl⟩ := (listSigmaEquiv W cols).surjective x
  change expandVertMap W cHom.vMap cHom.vColor_eq
      (expandPortMap W jC hjC (listSigmaEquiv W cols ⟨i, t⟩)) =
    expandPortMap W gBdry hgBdry (listSigmaEquiv W cols ⟨i, t⟩)
  rw [expandPortMap_listSigmaEquiv, expandPortMap_listSigmaEquiv, expandVertMap_apply]
  congr 1
  exact coloredVert_sigma_ext W G (hcompat i) rfl

/-- **Colored DPOI Expansion Theorem**: width-expanding a colored DPOI rewrite step yields a
standard monochrome `DPORewriting.DPOIStep` via `expand_isPushoutSquare_discreteHom`. -/
def expand_dpoiStep {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {r : ColoredDPORule S} {p q : List (Fin C)} {G H : ColoredRawOpenHypergraph S p q}
    (step : ColoredDPOIStep r G H) :
    DPORewriting.DPOIStep (r.expand W) (G.expand W) (H.expand W) where
  C := step.C_ctx.expand W
  iC := expandPortMap W step.iC step.iC_color ∘ Fin.cast (sumWidths_append W r.dom r.cod).symm
  jC_left := expandPortMap W step.jC_left step.jC_left_color
  jC_right := expandPortMap W step.jC_right step.jC_right_color
  mL := step.mL.expand W
  cL := step.cL.expand W
  mR := step.mR.expand W
  cR := step.cR.expand W
  leftPushout := expand_boundary_pushout W r.lhs step.leftPushout
  rightPushout := expand_boundary_pushout W r.rhs step.rightPushout
  left_outer_L := expand_outer_compat W step.cL step.jC_left step.jC_left_color
    G.left G.left_color step.left_outer_L
  right_outer_L := expand_outer_compat W step.cL step.jC_right step.jC_right_color
    G.right G.right_color step.right_outer_L
  left_outer_R := expand_outer_compat W step.cR step.jC_left step.jC_left_color
    H.left H.left_color step.left_outer_R
  right_outer_R := expand_outer_compat W step.cR step.jC_right step.jC_right_color
    H.right H.right_color step.right_outer_R

/-- Width-expansion of multi-step colored DPOI rewriting `ColoredDPOIStar` to monochrome
`DPORewriting.DPOIStar`. -/
theorem expand_dpoiStar {C : ℕ} {S : ColoredSig C} (W : Fin C → ℕ)
    {rules : Set (ColoredDPORule S)} {p q : List (Fin C)}
    {G H : ColoredRawOpenHypergraph S p q}
    (hstar : ColoredDPOIStar rules G H) :
    DPORewriting.DPOIStar (ColoredDPORule.expand W '' rules) (G.expand W) (H.expand W) := by
  induction hstar with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    rcases hstep with ⟨r, hr, ⟨step⟩⟩
    exact Relation.ReflTransGen.tail ih ⟨r.expand W, ⟨r, hr, rfl⟩, ⟨expand_dpoiStep W step⟩⟩

/-- **Single-Step Colored DPOI Soundness**: if `(P, F, W, interp)` validates a colored rule `r`,
then any colored DPOI rewrite step `step : ColoredDPOIStep r G H` preserves `evalColored`.
Reduces directly to `DPORewriting.dpoi_sound`. -/
theorem colored_dpoi_sound {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    {r : ColoredDPORule S} {p q : List (Fin C)} {G H : ColoredRawOpenHypergraph S p q}
    (step : ColoredDPOIStep r G H)
    (hrule : evalColored F W interp r.lhs = evalColored F W interp r.rhs) :
    evalColored F W interp G = evalColored F W interp H :=
  DPORewriting.dpoi_sound F (toMonoInterp W interp) (expand_dpoiStep W step) hrule

/-- **Multi-Step Colored DPOI Soundness**: if `(P, F, W, interp)` validates every rule in `rules`,
then multi-step colored DPOI rewriting `ColoredDPOIStar rules G H` preserves `evalColored`.
Reduces directly to `DPORewriting.dpoiStar_sound` via `expand_dpoiStar`. -/
theorem colored_dpoiStar_sound {C : ℕ} {S : ColoredSig C} {P : PROP.{u}}
    (F : SpecialCommFrobInPROP P) (W : Fin C → ℕ)
    (interp : ∀ {dom cod : List (Fin C)},
      S.Gen dom cod → P.Hom (sumWidths W dom) (sumWidths W cod))
    (rules : Set (ColoredDPORule S))
    (hrules : ∀ r ∈ rules, evalColored F W interp r.lhs = evalColored F W interp r.rhs)
    {p q : List (Fin C)} {G H : ColoredRawOpenHypergraph S p q}
    (hstar : ColoredDPOIStar rules G H) :
    evalColored F W interp G = evalColored F W interp H :=
  DPORewriting.dpoiStar_sound F (toMonoInterp W interp)
    (ColoredDPORule.expand W '' rules)
    (by rintro _ ⟨r, hr, rfl⟩; exact hrules r hr)
    (expand_dpoiStar W hstar)

end CoherenceTheorems
