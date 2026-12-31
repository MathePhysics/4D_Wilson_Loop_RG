module

public import CoreLean.WilsonLoop.Core.BodyDataNear
public import CoreLean.WilsonLoop.Core.BodySecondConfig

/-!
# The links of the body under the hypotheses of `prop:second-configuration`

At a real pair which satisfies the hypotheses of `prop:first-configuration` and
`prop:second-configuration` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) on the domains
`𝖻_X^{∼1}`, `𝖻_X^{∼2}` of the body of a component `X`, the first two configurations are gauge fields
with small plaquettes (`Label.AreSmallOld.AreBodyConfigsReal`).  So the data of the third
configuration `c₁` are, outside the component, near regular data
(`Label.AreSmallOld.IsBodyDataNear`).  This is the condition of `lem:component-hypotheses`(ii) on
the averages of the second configuration.

## Main definitions

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsRealArgument`: the data of a pair which the first and the
  second configuration read are real.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_areBodyConfigsReal_of_isSecondArgument`: `c₃` and
  `c₂` are real minimisers at a real pair with the hypotheses of the two propositions.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isBodyDataNear_of_isSecondArgument`: the data of
  `c₁` outside the component at a real pair with the hypotheses of `prop:second-configuration`.

## Implementation notes

The hypotheses on the reference field and the centres (`IsFirstCentre`, `IsSecondCentre`,
`HasSmallNumbers`) and those on the pair (`IsFirstArgument`, `IsSecondArgument`) are the ones of
`MinimiserConstants.exists_isSecondConfig`; they are not proved here.

## References

* Core, `lem:component-hypotheses`(ii), `prop:first-configuration`, `prop:second-configuration`,
  `def:chain-pair`, `def:chain-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

variable {N : ℕ} {G : GaugeGroup N}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Real

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx)

/-- The setting of the first link. -/
local notation "𝔖₃" =>
  firstSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y)

/-- The setting of the second link. -/
local notation "𝔖₂" =>
  secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂)

/-- **Real data of the first and of the second configuration** (Core, the last sentence of
`prop:second-configuration`): the base `W₀` is a gauge field, its transformations `g₀` and `g₂` have
values in `G`, and the fluctuation `𝔄` and the forms `𝐇₃`, `𝐇₂` have values in `𝔤`. -/
structure IsRealArgument (B : FlowBase N C.toScales)
    (g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (𝔄 : Form1 N C.size)
    (A : ℓ.ChainArguments N) : Prop where
  config_mem : ∀ b ∈ bondsIn (𝔖₃).X, B.config b.1 b.2 ∈ G.carrier
  gauge_mem : ∀ x ∈ (𝔖₃).Y, B.gauge x ∈ G.carrier
  second_gauge_mem : ∀ x ∈ (𝔖₂).Y, g₂ x ∈ G.carrier
  fluctuation_mem : ∀ b ∈ bondsIn (𝔖₃).X, 𝔄 b.1 b.2 ∈ G.lie
  form₃_mem : ∀ b ∈ bondsIn (𝔖₃).X, A.form₃ b.1 b.2 ∈ G.lie
  form₂_mem : ∀ b ∈ bondsIn (𝔖₂).X, A.form₂ b.1 b.2 ∈ G.lie

end Real

variable [NeZero N] [CompactSpace G.carrier]

/-- **The first two configurations at a real pair** (Core, `prop:first-configuration`,
`prop:second-configuration`, with `cor:moved-plaquette`).  With the constants of
`MinimiserConstants.exists_isSecondConfig` there are `ϑ₁, ϑ₄, c > 0` and `C₃, C₂₉ ≥ 1` with the
following property.  Let the centres of the body satisfy the hypotheses of
`prop:first-configuration` and `prop:second-configuration` on the reference field, on the domains
`𝖻_X^{∼2}` and `𝖻_X^{∼1}`.  Then there are functions `y₃`, `k₃` of `W₀`, `𝔄` and `𝐇₃`, the field
and the transformation of the first configuration, such that at every real pair which satisfies the
hypotheses of the two propositions at a number `ς` with `Mς ≤ ϑ₄`, the configurations `c₃` and `c₂`
are on their supports gauge fields with plaquettes of the size `C₂₉Mς`. -/
theorem exists_areBodyConfigsReal_of_isSecondArgument {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {L : ℕ} (hL₀ : 0 < L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
          {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
          (𝒵.chainAt (f X)) t tΛ →
        (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a →
        ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
          (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN),
          h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
            (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁) y₃ k₃ ∧
          ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales} {g₂ : Site C.size → GLN}
            {𝔄 A' : Form1 N C.size} {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
            (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2)
            (ℓ.bodyCubes X 1) 𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
              (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) (k₃ B 𝔄 H₃) →
          h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          C.M * ς ≤ ϑ₄ → 0 ≤ ς ∧ ∃ F₃ F₂ : GField G C.size,
            h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃ F₃ F₂
              (C₂₉ * (C.M * ς)) := by
  obtain ⟨a₁, ha₁, H⟩ := MinimiserConstants.exists_isSecondConfig (G := G) hr hG L
  refine ⟨a₁, ha₁, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  have hCfl := hfl.nonneg
  have hCl := hl.nonneg
  have hB₈ := hc.one_le
  have hMc' : K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hL₀)).trans hMc
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc', C₃, hC₃, C₂₈, hC₂₈, -, H⟩ := H hK hMc' hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc
    hc₁₀ hC₂₄ hbox hfl hl
  have hN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  -- the constants of the bounds of the fields `𝔶₃` and `𝔶₂`
  set K₃ := 2 * Cfl * (2 + Cl) with hK₃
  set K₂ := 2 * Cfl * (ν.boundFactor L Cfl * (2 + Cl) + 2 * C₂₈ + Cl) with hK₂
  have hbF : 0 ≤ ν.boundFactor L Cfl := FlowNumbers.boundFactor_nonneg hCfl
  have hK₃₀ : 0 ≤ K₃ := by positivity
  have hK₂₀ : 0 ≤ K₂ := by positivity
  set Λ := 21 + 20 * (K₃ + K₂) with hΛ
  have hΛ₁ : 1 ≤ Λ := by linarith
  have hΛ₀ : 0 < Λ := by linarith
  refine ⟨ϑ₁, hϑ₁, min ϑ₄ (min (1 / 1024 / Λ) (1 / (512 * √(N : ℝ)) / Λ)), by positivity, c, hc',
    C₃, hC₃, Λ, hΛ₁, ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 h14 R t tΛ 𝒵 f Zr Zr₂ ht htΛ hZ hZ₂ hsm
  have hA := (h𝒳 X hX).isActive
  have h1 : 1 ≤ P.oldOrder n := hA.one_le_oldOrder
  have hD := h𝒳.areConfigDomains_bodyCubes hX
  have hM₁ : 𝔫.cubeTest.M₁ ≤ C.L ^ 𝔫.toBoundaryParams.eMc :=
    h𝔫.M₁_le (K.eM₁_le_of_mul_le hMc')
  have hMc1 : 1 ≤ 𝔫.toBoundaryParams.eMc := 𝔫.one_le_eMc
  obtain ⟨χ₃, hχ₃⟩ := (h𝒳.firstSetting 𝔫.toBoundaryParams hL
    (ℓ.bodyDomain X 2)).exists_isBoundaryCutoff (by omega) hM₁ hMc1 ℓ.ord_le (ℓ.bodyDomain X 2)
  obtain ⟨χ₂, hχ₂⟩ := (h𝒳.secondSetting 𝔫.toBoundaryParams hL
    (ℓ.bodyDomain X 1)).exists_isBoundaryCutoff (by omega) hM₁ hMc1 ℓ.ord_le (ℓ.bodyDomain X 1)
  obtain ⟨y₁, g₁, 𝒜₁, E₁, υ₁, y₂, g₂, 𝒜₂, E₂, υ₂, h₀, v, A₀, θ, -, -, hmap, -, -, -, -, hmap₂, H⟩ :=
    H C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) ℓ.supportPlus h1
      (h𝒳 X hX).oldOrder_lt hD (h𝒳.bodyDomain_sdiff_inter_supportPlus hX (by norm_num)) ε hε h16 h5
        h14 R t tΛ 𝒵.box Zr Zr₂ (𝒵.chainAt (f X)) ht htΛ hZ hZ₂ hsm χ₃ χ₂ hχ₃ hχ₂
  refine ⟨_, _, hmap, ?_⟩
  intro τ₀ ς B g 𝔄 A' U H₁ H₂ H₃ hA₁ hA₂ hreal hς
  simp only [le_min_iff] at hς
  obtain ⟨hς₄, hςc, hςN⟩ := hς
  rw [le_div_iff₀ hΛ₀] at hςc hςN
  -- the numbers are nonnegative
  obtain ⟨m₃, m₂, hm₃, hm₃₀, hm₂₀, hm₂, hle⟩ := hA₂.exists_le
  have ht₀ := hZ.nonneg
  have hτ₀ := hA₁.nonneg
  have hM := C.one_le_cast_M
  have he₁ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := by positivity
  have he₂ : 0 ≤ B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
  have hς₀ : 0 ≤ ς := by linarith
  have hςM : ς ≤ C.M * ς := le_mul_of_one_le_left hς₀ hM
  have hMς₀ : 0 ≤ C.M * ς := hς₀.trans hςM
  have out :=
    H τ₀ ς B g 𝔄 A' _ _ _ rfl rfl hA₁ hA₂ hς₄ 7 (.inl rfl) _ _ rfl rfl
  have hform := fun b hb ↦ And.intro (hreal.fluctuation_mem b hb) (hreal.form₃_mem b hb)
  obtain ⟨hy₁, hk₁⟩ := hmap.real B 𝔄 H₃ ⟨τ₀, A', _, rfl, hA₁⟩ hreal.config_mem hreal.gauge_mem hform
  obtain ⟨-, -, -, -, hy, hk⟩ := hmap₂.real B g 𝔄 _ ⟨τ₀, ς, A', hA₁, hA₂, hς₄⟩ hreal.config_mem
    hreal.gauge_mem hreal.second_gauge_mem hform hreal.form₂_mem _ _ rfl rfl
  have hXX := bondsIn_mono (secondSetting_X_subset_firstSetting_X (h𝒳 := h𝒳) (hL := hL)
    (𝔫 := 𝔫) hD.enlargeSites_subset)
  -- the bounds of `𝔶₃` and `𝔶₂`
  have hm₃ς := fun x hx ↦ (hm₃ x hx).trans (by linarith : m₃ ≤ ς)
  have hn₃ := fun x hx ↦ (out.firstConfig.unitNorm_le_mul (x := x) hδ hCfl hCl (by positivity)
    (by linarith) hm₃ς hx).trans (mul_le_mul_of_nonneg_left hςM hK₃₀)
  have hn₂ : ∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites (ℓ.bodyCubes X 1))).Y, _ ≤ K₂ * (C.M * ς) :=
    fun x hx ↦ h𝔫.L_eq ▸ out.secondConfig.unitNorm_le_mul (x := x) out.source
    (CubeGrid.unionSites_mono hD.second_subset_first) hδ hCfl hCl (zero_le_one.trans hC₂₈)
      (by positivity) (by linarith) hm₃ς (fun x hx ↦ (hm₂ x hx).trans (by linarith)) hx
  have h₂₀ := mul_nonneg hK₂₀ hMς₀
  have h₃₀ := mul_nonneg hK₃₀ hMς₀
  have hsum : Λ * (C.M * ς) =
      21 * (C.M * ς) + 20 * (K₃ * (C.M * ς)) + 20 * (K₂ * (C.M * ς)) := by rw [hΛ]; ring
  have htN : √(N : ℝ) * t ≤ 1 / 512 := by
    have h : t ≤ C.M * ς * Λ := by linarith
    have h' := (le_div_iff₀ (by positivity)).1 (h.trans hςN)
    linarith
  have ha₀ := hν₀.trans h𝔫.a₀v_eq.symm
  obtain ⟨F₃, hF₃⟩ := out.firstConfig.exists_isRealMinimiser hX ha₀ hZ.isReferenceField
    hA₁.isFlowBase.isBaseRep hn₃ ht₀ htN (by linarith) hreal.config_mem hy₁ fun x _ ↦ hk₁ x
  obtain ⟨F₂, hF₂⟩ := out.secondConfig.exists_isRealMinimiser hX ha₀ hZ₂.isReferenceField
    hA₂.isFlowBase.isBaseRep hn₂ ht₀ htN (by linarith) (fun b hb ↦ hreal.config_mem b (hXX hb)) hy
      hk
  exact ⟨hς₀, F₃, F₂, hF₃.mono (by linarith), hF₂.mono (by linarith)⟩

/-- **The data of `c₁` outside the component at a real pair** (Core, the proof of
`lem:component-hypotheses`(ii), with `prop:second-configuration`).  In the setting of
`exists_areBodyConfigsReal_of_isSecondArgument`, with constants of the same kind, also the following
holds at every real pair with `Mς ≤ ϑ₄`.  For every form `𝐇₁` with values in `𝔤` and
`a_n‖𝐇₁‖ ≤ s ≤ c` on the bonds of `𝖻_X ∖ X^{∼1}`, the data of `c₁` are outside `X^{∼-2}` within
`ε'` of data regular with `ε'`, for every `ε' ≥ C₂₉Mς, C₂₉s`.  The functions `y₃`, `k₃` are the same
for the two conclusions. -/
theorem exists_isBodyDataNear_of_isSecondArgument {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
    {L : ℕ} (hL₀ : 0 < L) :
    ∃ a > (0 : ℝ), ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers}
      {Kd : BackgroundFieldNumbers} {c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ},
      K.IsMinimalOrbit hr hG → L * K.R₂ * K.M₁ ≤ L ^ eMc → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v →
      0 ≤ ν.rate → 0 ≤ ν.bound → 0 ≤ ν.βd → ν.βd ≤ 1 →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → 0 < c₁₀ → 0 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄ →
      K.IsCollarFlowConstants hr hG eMc ν ϑcol Cfl cg Cβ →
      K.IsChainLinkConstants hr hG eMc ν ϑcol ϑf ϑ Cl →
      ∃ ϑ₁ > (0 : ℝ), ∃ ϑ₄ > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∃ C₂₉ ≥ (1 : ℝ),
        ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
        eMc ≤ C.eM₂ → ∀ {𝔱 : RetainedGauge.TransportRule},
        𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG 𝔱 →
        ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
          {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
          {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx}, X ∈ 𝒳 →
        ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
        C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ →
        ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {t tΛ : ℝ}
          {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
          {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
          {Zr Zr₂ : MinimiserCentre G C.toScales}, t ≤ ϑ₁ → 0 ≤ tΛ →
        h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
          (𝒵.chainAt (f X)) t →
        h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) 𝒵.box Zr₂
          (𝒵.chainAt (f X)) t tΛ →
        (𝒵.chainAt (f X)).HasSmallNumbers Zr ν.a₀v a →
        ∃ (y₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Form1 N C.size)
          (k₃ : FlowBase N C.toScales → Form1 N C.size → Form1 N C.size → Site C.size → GLN),
          h𝒳.IsFirstConfigMap hL 𝔫 (ℓ.bodyCubes X 2) (h𝒳.IsFirstAdmissible hL 𝔫 R
            (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr (𝒵.chainAt (f X)) hr c₉ B₈
              (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t ε ϑ₁) y₃ k₃ ∧
          ∀ {τ₀ ς : ℝ} {B : FlowBase N C.toScales} {g₂ : Site C.size → GLN}
            {𝔄 A' : Form1 N C.size} {U : Config N C.size} {H₁ H₂ H₃ : Form1 N C.size},
          h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) 𝒵.box Zr
            (𝒵.chainAt (f X)) hr c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ C₃ t τ₀ ε ϑ₁ B 𝔄 A'
              (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2)
            (ℓ.bodyCubes X 1) 𝒵.box Zr₂ (𝒵.chainAt (f X)) t τ₀ tΛ (C₂₄ * (C.M : ℝ) ^ 7 * ε)
              (32000 * B₈ * (C.M : ℝ) ^ 7 * ε) ς B g₂ 𝔄
                (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) (k₃ B 𝔄 H₃) →
          h𝒳.IsRealArgument hL 𝔫 (ℓ.bodyCubes X 2) (ℓ.bodyCubes X 1) B g₂ 𝔄
            (h𝒳.pairArguments hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) 𝒵 U f H₁ H₂ H₃) →
          C.M * ς ≤ ϑ₄ →
          (∃ F₃ F₂ : GField G C.size, h𝒳.AreBodyConfigsReal hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U
            H₁ H₂ H₃ F₃ F₂ (C₂₉ * (C.M * ς))) ∧
          ∀ {s₁ : ℝ}, 0 ≤ s₁ → s₁ ≤ c →
          (∀ b ∈ bondsIn (ℓ.bodyDomain X 0 \ ℓ.componentNbhd X 1),
            H₁ b.1 b.2 ∈ G.lie ∧ C.spacing n * ‖H₁ b.1 b.2‖ ≤ s₁) →
          ∀ {A : Data G C.toScales},
          (∀ i hi, ∀ b ∈ (h𝒳.chainNewSeq hL).layerBonds i hi,
            b ∈ C.bondsWithin i hi (ℓ.bodyDomain X 0) →
              C.complexAverages U i b.1 b.2 = A i b.1 b.2) →
          ∀ {ε' : ℝ}, C₂₉ * (C.M * ς) ≤ ε' → C₂₉ * s₁ ≤ ε' →
          h𝒳.IsBodyDataNear hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) X 𝒵 f U H₁ H₂ H₃ A ε' := by
  obtain ⟨a₁, ha₁, H⟩ := exists_areBodyConfigsReal_of_isSecondArgument (G := G) hr hG hL₀
  obtain ⟨c₀, K₁, hc₀, hK₁, H'⟩ := exists_isBodyDataNear (N := N) hr hG L
  refine ⟨min a₁ c₀, by positivity, ?_⟩
  intro K eMc ν Kd c₉ B₈ c₁₀ c₁₄ C₂₄ ϑcol ϑf ϑ Cl Cfl cg Cβ hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc hc₁₀
    hC₂₄ hbox hfl hl
  have hB₃ := K.B₃_pos
  have ha₁v := K.a₁v_pos
  obtain ⟨ϑ₁, hϑ₁, ϑ₄, hϑ₄, c, hc', C₃, hC₃, C₂₉, hC₂₉, H⟩ := H hK hMc hν₀ hν₁ hδ hBd hβ₀ hβ₁ hc
    hc₁₀ hC₂₄ hbox hfl hl
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL₀)
  set Λ := 2 * ((L : ℝ) ^ 2 * C₂₉) with hΛ
  have hΛ₀ : 0 < Λ := by positivity
  have hCΛ : C₂₉ ≤ Λ := by nlinarith
  refine ⟨ϑ₁, hϑ₁, min ϑ₄ (min (c₀ / Λ) (min (K.a₁v / Λ) (c₀ / (K.B₃ * Λ)))), by positivity,
    min c c₀, by positivity, C₃, hC₃, max Λ K₁, hK₁.trans (le_max_right _ _), ?_⟩
  intro C 𝔫 h𝔫 hM₂ 𝔱 h𝔱 n ℓ P 𝒳 h𝒳 hL X hX ε hε h16 h5 h14 R t tΛ 𝒵 f Zr Zr₂ ht htΛ hZ hZ₂ hsm
  obtain ⟨y₃, k₃, hmap, H⟩ := H h𝔫 hM₂ h𝔱 hX hε (h16.trans (min_le_left _ _))
    (h5.trans (min_le_left _ _)) h14 ht htΛ hZ hZ₂ ⟨hsm.toHasSmallPolydisc.mono (min_le_left _ _),
      hsm.bound_mul_radius_reference_le.trans (min_le_left _ _)⟩
  refine ⟨y₃, k₃, hmap, ?_⟩
  intro τ₀ ς B g 𝔄 A' U H₁ H₂ H₃ hA₁ hA₂ hreal hς
  simp only [le_min_iff] at hς
  obtain ⟨hς₄, hςc, hςa, hςB⟩ := hς
  rw [le_div_iff₀ hΛ₀] at hςc hςa
  rw [le_div_iff₀ (by positivity)] at hςB
  obtain ⟨hς₀, F₃, F₂, hF⟩ := H hA₁ hA₂ hreal hς₄
  have hMς₀ : 0 ≤ C.M * ς := by positivity
  have hle := mul_le_mul_of_nonneg_right (hCΛ.trans (le_max_left Λ K₁)) hMς₀
  refine ⟨⟨F₃, F₂, hF.first.mono hle, hF.second.mono hle⟩, ?_⟩
  intro s₁ hs₁ hs₁c hH₁ A hAv ε' hε' hε's
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hcentre := hZ₂.isRegularCentre
  rw [hν₀, hν₁, ← h𝔫.a₀v_eq, ← h𝔫.a₁v_eq] at hcentre
  have hcentre' : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre
      𝔫.cubeTest.hr 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) := by
    rw [inter_chainOuterRegion_inter_eq (P := P) (𝒳 := 𝒳)
      (h𝒳.bodyDomain_sdiff_inter_supportPlus hX (k := 1) (by norm_num))]
    exact hcentre
  rw [hν₀, ← h𝔫.a₀v_eq] at hsm
  have hα : 2 * ((C.L : ℝ) ^ 2 * (C₂₉ * (C.M * ς))) = C.M * ς * Λ := by rw [hΛ]; ring
  have hα₀ : 0 ≤ (C.L : ℝ) ^ 2 * (C₂₉ * (C.M * ς)) := by positivity
  refine H' rfl rfl h𝔟 hK hX hcentre'
      (hZ.bound_eq ▸ hBd) (hsm.toHasSmallPolydisc.mono (min_le_right _ _)) hF.second (by positivity)
        (by linarith) (by rw [h𝔫.a₁v_eq]; linarith) ?_ hs₁ (hs₁c.trans (min_le_right _ _)) hH₁ hAv
          ?_ ((mul_le_mul_of_nonneg_right (le_max_right _ _) hs₁).trans hε's)
  · rw [hα]
    linarith
  · rw [hα, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hMς₀).trans hε'

end CoreLean.WilsonLoop.Label.AreSmallOld
