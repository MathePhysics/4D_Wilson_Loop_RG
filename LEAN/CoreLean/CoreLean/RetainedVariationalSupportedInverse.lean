module

public import CoreLean.RetainedVariationalSupportedRepresentative

@[expose] public section

/-! Restriction of the fine inverse to the actual supported configuration space. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  BlockFormDirichlet LayerBump RetainedGauge RetainedAdmissiblePair RetainedAxialRepresentative
  LatticePaths LatticeKappa AverageHolo PairConcrete WalkLocal Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom) {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

omit [NeZero N] in
theorem supportedConfigValue_continuous (W : Set Fine) :
    Continuous (supportedConfigValue S W (N := N)) := by
  refine continuous_pi fun μ => continuous_pi fun x => ?_
  by_cases hx : (μ, x) ∈ supportBondSet S W
  · let b : supportBondSet S W := ⟨(μ, x), hx⟩
    simpa only [supportedConfigValue, dite_eq_left hx] using
      (continuous_apply b : Continuous (fun V : SupportedConfig S W N => V b))
  · simp only [supportedConfigValue, dite_eq_right hx, continuous_const]

private theorem support_chartCoordinate_off {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U V : SupportedConfig S W N) (A₀ : Form)
    (μ : Fin 4) (x : Fine) (hx : x ∉ bondsOf W μ) :
    let U₀ := supportedConfigValue S W U
    let u := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A₀))
    axialChartCoordinate S U₀ (supportedConfigValue S W V) u μ x = 0 := by
  intro U₀ u
  obtain ⟨h₁, h₂⟩ := support_off_bond_determining_zero S hW hRM μ x hx
  have hb : (μ, x) ∉ supportBondSet S W := hx
  have hu₁ : u x = 1 := support_chart_gauge_zero S U₀ A₀ x h₁
  have hu₂ : u (x + unit _ μ) = 1 := support_chart_gauge_zero S U₀ A₀ _ h₂
  let V₀ := supportedConfigValue S W V
  have hv₁ := axialRepresentative_scale_zero S U₀ V₀ x h₁
  have hv₂ := axialRepresentative_scale_zero S U₀ V₀ (x + unit _ μ) h₂
  have hU₀ : U₀ μ x = 1 := dite_eq_right hb
  have hV₀ : V₀ μ x = 1 := dite_eq_right hb
  change fineLogCoordinate S
    (((V₀.gauge (axialRepresentative S .mean U₀ V₀)).gauge (fun y => (u y)⁻¹)) μ x * (U₀ μ x)⁻¹) = 0
  simp only [Config.gauge, hu₁, hu₂, hv₁, hv₂, hU₀, hV₀, _root_.inv_one, mul_one,
    fineLogCoordinate, Units.val_one, LogM_one, smul_zero]

private theorem support_inverse_zero {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U V : SupportedConfig S W N) {Y : Form}
    (hY : IsSupportedRealForm S G W Y)
    {c₄ C₁ C₂ : ℝ} (hPair : AdmissiblePairAt G S (supportedConfigValue S W U) 0 Y c₄ C₁ C₂)
    (hMove : let U₀ := supportedConfigValue S W U
      let V₀ := supportedConfigValue S W V
      V₀.gauge (axialRepresentative S .mean U₀ V₀) = moveC U₀ (aC S • Y))
    (hAxial : IsAxialRepresentative G S .mean (supportedConfigValue S W U) (supportedConfigValue S W V)
      (axialRepresentative S .mean (supportedConfigValue S W U) (supportedConfigValue S W V)))
    (hData : let U₀ := supportedConfigValue S W U
      let V₀ := supportedConfigValue S W V
      layerData S (V₀.gauge (axialRepresentative S .mean U₀ V₀)) = layerData S V₀)
    (hFibre : let U₀ := supportedConfigValue S W U
      restrictSupport S W (constraintChartMove S U₀ Y) ∈ SupportedDataFibre S W (layerData S U₀) ↔
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ Y c = 0) :
    let U₀ := supportedConfigValue S W U
    principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • Y)) = (fun _ => 1) ∧
      (V ∈ SupportedDataFibre S W (layerData S U₀) →
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ Y c = 0) := by
  intro U₀
  have hAx : InAxialGauge S .mean U₀ (moveC U₀ (aC S • Y)) := by rw [← hMove]; exact hAxial.2.2
  have hu := principalAdmissibleTransformation_eq_one_of_axial_move S G U₀ Y hPair hAx
  refine ⟨hu, fun hV => hFibre.mp ?_⟩
  intro c hc
  rw [support_chartMove_extension S hW hRM U hY]
  have he : constraintChartMove S U₀ Y = moveC U₀ (aC S • Y) := by
    change (moveC U₀ (aC S • Y)).gauge (principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • Y))) = _
    rw [hu]
    funext μ x
    simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
  rw [he, ← hMove, hData]
  exact hV c hc

theorem supported_neighbourhood_data_transfer {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N)
    (A₀ : Form) (hA₀ : IsSupportedRealForm S G W A₀) {c₄ C₁ C₂ ε : ℝ}
    (hSmall : ∀ μ x, vectorBlockSpacing S x * ‖A₀ μ x‖ < ε)
    (hPair : ∀ B : Form, (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
      AdmissiblePairAt G S (supportedConfigValue S W U) 0 B c₄ C₁ C₂)
    (hFibre : ∀ B : Form, IsSupportedRealForm S G W B →
      (∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε) →
      let U₀ := supportedConfigValue S W U
      restrictSupport S W (constraintChartMove S U₀ B) ∈ SupportedDataFibre S W (layerData S U₀) ↔
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ B c = 0)
    (hNear : let U₀ := supportedConfigValue S W U
      let u := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A₀))
      let W₀ := constraintChartMove S U₀ A₀
      let v (V : Cfg) := axialRepresentative S .mean U₀ V
      let Y (V : Cfg) := axialChartCoordinate S U₀ V u
      ∀ s ∈ 𝓝 A₀, ∀ᶠ V in 𝓝[{V : Cfg | IsGField G V}] W₀,
        Y V ∈ s ∧ (∀ μ x, Y V μ x ∈ G.lie) ∧
        V.gauge (v V) = (moveC U₀ (aC S • Y V)).gauge u ∧
        (∃! g : Fine → GLN, IsAxialRepresentative G S .mean U₀ V g) ∧
        layerData S (V.gauge (v V)) = layerData S V ∧ IsAxialRepresentative G S .mean U₀ V (v V)) :
    let U₀ := supportedConfigValue S W U
    let u := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • A₀))
    let expChart (B : Form) := (moveC U₀ (aC S • B)).gauge u
    let U₁ := restrictSupport S W (constraintChartMove S U₀ A₀)
    let v (V : SupportedConfig S W N) := axialRepresentative S .mean U₀ (supportedConfigValue S W V)
    let Y (V : SupportedConfig S W N) := axialChartCoordinate S U₀ (supportedConfigValue S W V) u
    ∀ s ∈ 𝓝 A₀, ∀ᶠ V in 𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U₁,
      Y V ∈ s ∧ IsSupportedRealForm S G W (Y V) ∧
      (supportedConfigValue S W V).gauge (v V) = expChart (Y V) ∧
      IsAxialRepresentative G S .mean U₀ (supportedConfigValue S W V) (v V) ∧
      (∃! g : Fine → GLN, IsAxialRepresentative G S .mean U₀ (supportedConfigValue S W V) g ∧
        ∀ x ∉ W, g x = 1) ∧
      (∀ x, (determiningBlockOfFine S x).val.1 = 0 → v V x = 1) ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W),
        layerData S ((supportedConfigValue S W V).gauge (v V)) c =
          layerData S (supportedConfigValue S W V) c) ∧
      (A₀ = 0 → principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • Y V)) = (fun _ => 1) ∧
        (V ∈ SupportedDataFibre S W (layerData S U₀) →
          ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ (Y V) c = 0)) := by
  intro U₀ u expChart U₁ v Y s hs
  let W₀ := constraintChartMove S U₀ A₀
  have hW₀ : supportedConfigValue S W U₁ = W₀ := support_chartMove_extension S hW hRM U hA₀
  have hT : Tendsto (supportedConfigValue S W (N := N))
      (𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U₁)
      (𝓝[{V : Cfg | IsGField G V}] W₀) := by
    rw [show 𝓝[{V : Cfg | IsGField G V}] W₀ = 𝓝 W₀ ⊓ 𝓟 {V : Cfg | IsGField G V} from rfl, tendsto_inf]
    refine ⟨?_, tendsto_principal.mpr ?_⟩
    · rw [← hW₀]
      exact (supportedConfigValue_continuous S W).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · have hWithin : ∀ᶠ V in 𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U₁,
          ∀ b, V b ∈ G.carrier := self_mem_nhdsWithin
      exact hWithin.mono fun V hV => supportedConfigValue_isGField S G W V hV
  let D : Set Form := {B | ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < ε}
  have hD : D ∈ 𝓝 A₀ := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    exact (((analyticAt_coord μ x A₀).continuousAt.norm).const_mul (vectorBlockSpacing S x)).eventually_lt
      continuousAt_const (hSmall μ x)
  filter_upwards [hT.eventually (hNear (s ∩ D) (inter_mem hs hD))] with V hV
  let V₀ := supportedConfigValue S W V
  obtain ⟨hIn, hLie, hMove, hUnique, hData, hAxial⟩ := hV
  have hSupp : IsSupportedRealForm S G W (Y V) :=
    ⟨hLie, support_chartCoordinate_off S hW hRM U V A₀⟩
  have hZero (x : Fine) (hx : (determiningBlockOfFine S x).val.1 = 0) : v V x = 1 :=
    axialRepresentative_scale_zero S U₀ V₀ x hx
  refine ⟨hIn.1, hSupp, hMove, hAxial, ⟨v V, ⟨hAxial, ?_⟩, ?_⟩, hZero,
    fun c _ => congrFun hData c, ?_⟩
  · exact fun x hx => hZero x (support_off_site_determining_zero S hW hRM x hx)
  · intro g hg
    obtain ⟨g₀, _, hg₀⟩ := hUnique
    exact (hg₀ g hg.1).trans (hg₀ (v V) hAxial).symm
  · intro h₀
    have huOne : u = fun _ => 1 := by
      dsimp only [u]
      rw [h₀, smul_zero, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]
    have hRaw : V₀.gauge (v V) = moveC U₀ (aC S • Y V) := by
      change V₀.gauge (v V) = (moveC U₀ (aC S • Y V)).gauge u at hMove
      rw [hMove, huOne]
      funext μ x
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    exact support_inverse_zero S hW hRM U V hSupp (hPair (Y V) hIn.2) hRaw hAxial hData
      (hFibre (Y V) hSupp hIn.2)

end

end CoreLean.RetainedVariational
