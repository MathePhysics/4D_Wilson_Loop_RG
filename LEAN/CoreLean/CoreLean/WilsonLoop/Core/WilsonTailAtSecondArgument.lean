module

public import CoreLean.WilsonLoop.Core.BodyDataSecondArgument
public import CoreLean.WilsonLoop.Core.BodyLinksAtPair

/-!
# The Wilson tail at a real pair, with the second configuration — `lem:component-hypotheses`(ii)

The hypotheses of `lem:wilson-tail` hold at a real pair if the data of the third configuration are
near regular data outside the component
(`HasSupportMovedMinimiser.exists_hasWilsonTailAt`).  This file replaces the latter by the
hypotheses of `prop:second-configuration` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) on
the domains of the body, from which it follows.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument`: the
  hypotheses of `lem:wilson-tail` at a real pair with the hypotheses of `prop:second-configuration`,
  and those of the bound of `ω'_T` (`prop:lumped-real`) on the centres and the links of the body.

## Implementation notes

The hypotheses of `prop:second-configuration` are of two kinds.  `Label.AreSmallOld.IsFirstCentre`,
`Label.AreSmallOld.IsSecondCentre` and `Label.ChainCentre.HasSmallNumbers` are conditions on the
field `U` of the base, which in the Core is the new background.
`Label.AreSmallOld.IsFirstArgument` and `Label.AreSmallOld.IsSecondArgument` are conditions on the
pair, which in the Core hold on the domains of `def:evaluation-pairs` by `lem:argument-admissible`.

## References

* Core, `lem:component-hypotheses`(ii), `prop:second-configuration`, `lem:wilson-tail`,
  `prop:lumped-real`, `def:evaluation-pairs`, `lem:argument-admissible`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The hypotheses of `lem:wilson-tail` at a real pair, with the second configuration** (Core,
`lem:component-hypotheses`(ii)): the theorem `HasSupportMovedMinimiser.exists_hasWilsonTailAt`,
where the condition on the data of `c₁` outside the component follows from
`prop:second-configuration`.  There is `aᵥ > 0`, which depends on `G`, `r_G` and `L` only, such that
for the constants of `thm:minimiser` with `a^v_0 ≤ aᵥ` (`Label.ChainCentre.HasSmallNumbers`) there
are constants, chosen before the lattice, the label and the fields, with the following property.
Let the centres of the body be formed at a gauge field `U₀` whose restriction to `Y ⊇ 𝖻_X^{∼2}` is
the field `U` of the base of the pairs, and let them satisfy the hypotheses of
`prop:first-configuration` and `prop:second-configuration` on the reference field, on the domains
`𝖻_X^{∼2}`, `𝖻_X^{∼1}`.  Then there are functions `y₃`, `k₃` of `W₀`, `𝔄` and `𝐇₃`, the field and
the transformation of the first configuration, such that the hypotheses of `lem:wilson-tail` hold at
every real pair with the explicit conditions of `def:evaluation-pairs` which satisfies those of the
two propositions at a number `ς` with `Mς ≤ c`, for forms `𝐇₁` with values in `𝔤` and
`a_n‖𝐇₁‖ ≤ s ≤ c` on the bonds of `𝖻_X ∖ X^{∼-2}`, if `c₁` is defined.

With the same functions `y₃`, `k₃` the hypotheses of the bound of `ω'_T` (`prop:lumped-real`) on the
chain of the body hold too.  The centres are regular (`Label.AreSmallOld.AreBodyCentresRegular`),
with polydiscs which are small for every number `d` for which those of the chain are, and the links
are real (`Label.AreSmallOld.AreBodyLinksReal`), with plaquettes of the size `max (α, C₂₉Mς)`, for
every bound `h` of the `a_n‖𝐇_i‖` off `X^{∼1}`. -/
theorem MinimiserConstants.exists_hasWilsonTailAt_of_isSecondArgument {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL28 : 28 ≤ L) :
    ∃ aᵥ > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ}
      {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      HasSupportMovedMinimiser K hr hG Kd → K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      K.TwoMinimisersComparison hr hG eMc Kd' Q →
      ∀ {ν : FlowNumbers} {ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
      ∃ Kc Cτ c₀ δ : ℝ, 1 ≤ Kc ∧ 1 ≤ Cτ ∧ 0 < c₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = a →
      ∀ {ε rc α τ : ℝ},
      IsWilsonMoveSmall C n P.toOperationParams c₁₀'' c Kc C₂₄ Cτ ε rc α τ →
      Label.labelDataSize C P n δ ε ≤ c → ∀ {εs : ℝ}, 0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
      ∀ {Y : Finset (Site C.size)}, ℓ.bodyDomain X 2 ⊆ Y → ∀ {U₀ : GField G C.size}
        {U : SupportField G Y}, SupportField.restrict Y U₀ = U →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U₀ →
      (h𝒳 X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U₀ n) (f X).old (f X).box
        (𝒵.label X).coord →
      ∀ {t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ ϑ₁ → 0 ≤ tΛ →
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
        (𝒵.chainAt (f X)) t →
      h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
        (𝒵.chainAt (f X)) t tΛ →
      (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v aᵥ →
      ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
        (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size →
          (Matrix (Fin N) (Fin N) ℂ)ˣ),
        h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
          (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
            (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁) y₃ k₃ ∧
        ∀ {βd Br : ℝ} {bd : LayerBounds} {q : PairOn N Y} {A' : Form1 N C.size}
          {E : SecondEntryForms N C.size},
        IsLayerPairRep C G βd Br (h𝒳.chainNewSeq hL).Ω n bd q U A' E →
        (∀ m ≤ n, bd.plaq m ≤ α) → (∀ m ≤ n, bd.form m ≤ τ) →
        ∀ {F : GField G C.size}, q.toConfig = F.toConfig →
        (∀ {d : ℝ}, (𝒵.chainAt (f X)).HasSmallPolydisc ν.a₀v d →
          h𝒳.AreBodyCentresRegular hL 𝔫 X 𝒵 f d) ∧
        ∀ {H₁ H₂ H₃ : Form1 N C.size},
        h𝒳.IsBodyConfigDefined hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f F.toConfig H₁ H₂ H₃ →
        ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales}
          {g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {𝔄 A'' : Form1 N C.size},
        h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A''
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃) →
        h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1)
          𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
            (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃)
                (k₃ B 𝔄 H₃) →
        h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
          (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 F.toConfig f H₁ H₂ H₃) →
        C.M * ς ≤ c →
        (∃ F₃ F₂ : GField G C.size, ∀ {h : ℝ},
          (∀ b ∈ bondsIn (ℓ.bodyDomain X 2 \ ℓ.componentNbhd X 1),
            C.spacing n * ‖H₃ b.1 b.2‖ ≤ h) →
          (∀ b ∈ bondsIn (ℓ.bodyDomain X 1 \ ℓ.componentNbhd X 1),
            C.spacing n * ‖H₂ b.1 b.2‖ ≤ h) →
          (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
            H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ h) →
          h𝒳.AreBodyLinksReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f H₁ H₂ H₃ F F₃ F₂
            (max α (C₂₉ * (C.M * ς))) h) ∧
        ∀ {s₁ : ℝ}, 0 ≤ s₁ → s₁ ≤ c →
        (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentInterior X 2),
          H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ s₁) →
        h𝒳.HasWilsonTailAt hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 F f H₁ H₂ H₃ 0
          (2 * (L : ℝ) ^ 2 * K.B₃ * a) := by
  obtain ⟨aᵥ, haᵥ, Hbody⟩ :=
    AreSmallOld.exists_isBodyDataNear_of_isSecondArgument (G := G) hr hG (L := L) (by omega)
  refine ⟨aᵥ, haᵥ, ?_⟩
  intro K Kd Kd' eMc Q c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hS hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨c₄, Cτ₃, hc₄, hCτ₃, Hfull⟩ := hS.exists_fullCentre_and_defined hK hMc
  have hC₂₄' : 0 ≤ C₂₄ := zero_le_one.trans hC₂₄
  obtain ⟨Kc₁, Cτ₁, e₁, δ₁, hKc₁, hCτ₁, he₁, hδ₁, Htail⟩ :=
    hS.exists_hasWilsonTailAt hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  obtain ⟨Kc₂, Cτ₂, e₂, δ₂, hKc₂, -, he₂, hδ₂, Hlabel⟩ :=
    hS.exists_isRealLabelAt_of_isLayerPairRep hK hL28 hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox hQ
  intro ν ϑcol ϑf ϑ Cl Cfl cg Cβ hν₀ hν₁ hδ hBd hβ₀ hβ₁ hfl hl
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c₃, hc₃, C₃, hC₃, C₂₉, hC₂₉, Hbody⟩ :=
    Hbody hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀' hC₂₄' hbox hfl hl
  have hC₂₉₀ : 0 < C₂₉ := by linarith
  refine ⟨ϑ₁, hϑ₁, C₃, hC₃, C₂₉, hC₂₉, max Kc₁ Kc₂, max (max Cτ₁ Cτ₂) Cτ₃, min e₁ e₂, min δ₁ δ₂,
    hKc₁.trans (le_max_left _ _), hCτ₃.trans (le_max_right _ _), by positivity, by positivity,
      fun a ha hac ↦ ?_⟩
  obtain ⟨d₁, x₁, hd₁, hd₁', hd₁'', hx₁, Htail⟩ := Htail a ha (hac.trans (min_le_left _ _))
  obtain ⟨d₂, x₂, hd₂, -, -, hx₂, Hlabel⟩ := Hlabel a ha (hac.trans (min_le_right _ _))
  refine ⟨min (min d₁ d₂) (c₃ / 5),
    min (min x₁ x₂) (min (min c₁₄ ϑ₄) (min (min c₃ c₄) (x₁ / C₂₉))), by positivity,
      ((min_le_left _ _).trans (min_le_left _ _)).trans hd₁',
      ((min_le_left _ _).trans (min_le_left _ _)).trans hd₁'', by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X hX hPa ε rc α τ hsm hsize εs hεs hεs' Y hY U₀ U hU R f 𝒵 h𝒵 hF t
    tΛ Zr Zr₂ ht htΛ hZ hZ₂ hsmall
  have h16 := hsm.pow_mul_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ (c₃ / 5))
    (by norm_num : (0 : ℝ) ≤ 5))
  have h5 := hsm.pow_mul_R_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ (c₃ / 5))
    (by norm_num : (0 : ℝ) ≤ 5))
  rw [mul_div_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)] at h16 h5
  have hbx := hsm.box_le
  simp only [le_min_iff] at hbx hsize
  have h𝔱' : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, h𝔫.mean_eq]
  obtain ⟨y₃, k₃, hmap, Hbody⟩ := Hbody h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ h𝔱' (h𝒳 := h𝒳)
    (hL := hL) hX (hsm.rc_pos.trans_le hsm.rc_le) h16 h5 hbx.2.1.1 ht htΛ hZ hZ₂ hsmall
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro βd Br bd q A' E hq hbα hbτ F hqF
  -- the centres
  have hM : (1 : ℝ) ≤ (C.M : ℝ) ^ 7 := one_le_pow₀ (by exact_mod_cast (pow_pos C.L_pos _ : 0 < C.M))
  have hε : 0 < ε := hsm.rc_pos.trans_le hsm.rc_le
  have hεc := (le_mul_of_one_le_left hε.le (one_le_mul_of_one_le_of_one_le hC₂₄ hM)).trans
    hbx.2.2.1.2
  obtain ⟨hzfull, hfull⟩ := Hfull h𝔫 hX hsm.plaq_nonneg hsm.plaq_le hsm.form_nonneg
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hsm.form_nonneg).trans
      (hsm.form_le.trans hsm.rc_le)) hεc hY hU h𝒵.full hq hbα hbτ
  refine ⟨h𝒵.areBodyCentresRegular hS h𝔫 hMc hεs hεs' hν₀ hν₁ hBd hZ hZ₂ hzfull, ?_⟩
  intro H₁ H₂ H₃ hdef τ₀ ς B g₂ 𝔄 A'' hA₁ hA₂ hreal hς
  simp only [le_min_iff] at hς
  have hςx := (le_div_iff₀' hC₂₉₀).1 hς.2.2.2
  obtain ⟨hreal', Hbody⟩ := Hbody hA₁ hA₂ hreal hς.2.1.2
  refine ⟨?_, fun {s₁} hs₁ hs₁c hH₁ ↦ ?_⟩
  · obtain ⟨F₃, F₂, hF₃₂⟩ := hreal'
    have hXX (k : ℕ) := (sdiff_subset (s := ℓ.bodyDomain X k)
      (t := ℓ.componentNbhd X 1)).trans ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _)
    refine ⟨F₃, F₂, fun {h} h₃ h₂ h₁ ↦ AreSmallOld.AreBodyConfigsReal.areBodyLinksReal
      ⟨hF₃₂.first.mono (le_max_right _ _), hF₃₂.second.mono (le_max_right _ _)⟩
      (hsm.plaq_nonneg.trans (le_max_left _ _)) hY hq
      (fun m hm ↦ (hbα m hm).trans (le_max_left _ _)) hqF hdef (hqF ▸ hfull)
      (fun b hb ↦ ⟨hreal.form₃_mem b (bondsIn_mono (hXX 2) hb), h₃ b hb⟩)
      (fun b hb ↦ ⟨hreal.form₂_mem b (bondsIn_mono (hXX 1) hb), h₂ b hb⟩) h₁⟩
  simp only [le_min_iff] at hs₁c
  have hsx := (le_div_iff₀' hC₂₉₀).1 hs₁c.2.2.2
  have hsm₁ := hsm.of_le ((min_le_left _ _).trans (min_le_left d₁ d₂))
    ((min_le_left _ _).trans (min_le_left x₁ x₂))
      (labelMoveSize_mono (zero_le_one.trans hKc₁) (le_max_left _ _) hC₂₄' hsm.rc_pos.le le_rfl)
        ((le_max_left _ _).trans (le_max_left _ _))
  have hsm₂ := hsm.of_le ((min_le_left _ _).trans (min_le_right d₁ d₂))
    ((min_le_left _ _).trans (min_le_right x₁ x₂))
      (labelMoveSize_mono (zero_le_one.trans hKc₂) (le_max_right _ _) hC₂₄' hsm.rc_pos.le le_rfl)
        ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨havg, -, -⟩ := Hlabel h𝔫 h𝔱 hPa hsm₂ ((labelDataSize_antitone
    (min_le_right δ₁ δ₂)).trans hsize.1.2) hY hU h𝒵.label hF hq hbα hbτ hqF
  exact Htail h𝔫 h𝔱 hPa hsm₁ ((labelDataSize_antitone (min_le_left δ₁ δ₂)).trans hsize.1.1) hεs
    hεs' hY hU h𝒵 hF hq hbα hbτ hqF hdef (ε₂ := max (C₂₉ * (C.M * ς)) (C₂₉ * s₁))
      ((by positivity : 0 ≤ C₂₉ * s₁).trans (le_max_right _ _)) (max_le hςx hsx)
        (Hbody hs₁ hs₁c.2.2.1.1 hH₁ havg (le_max_left _ _) (le_max_right _ _))

end CoreLean.WilsonLoop
