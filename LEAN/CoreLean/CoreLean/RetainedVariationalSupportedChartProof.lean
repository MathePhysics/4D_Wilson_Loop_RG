module

public import CoreLean.RetainedVariationalSupportedStationarity

@[expose] public section

/-! The real supported chart and arbitrary-curve first variation. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  BlockFormDirichlet LayerBump RetainedGauge RetainedAdmissiblePair RetainedAxialRepresentative
  LatticePaths LatticeKappa AverageHolo PairConcrete ConcretePairing RelativeAverage WalkLocal Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Form[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The chart clauses and the first variation use only plaquettes of the support. -/
theorem retained_supported_constraint_chart (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (W : Set Fine[S]), SupportCollar S W → ∀ (U : SupportedConfig S W N),
      (∀ b, U b ∈ G.carrier) → ∀ α : ℝ, 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
      SupportedChartPlaquettes S W U α → SupportedConstraintChart hG S W U ε := by
  obtain ⟨c₄, _, s, C₁, C₂, _, _, hs, _, _, _, _, _, hPairs⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  obtain ⟨eM, heM, hMoves⟩ := retained_constraintChart_nearby_moves_of_block_charts G hGc h hh
  obtain ⟨eN, heN, hFields⟩ := retained_constraintChart_nearby_fields_of_block_charts G hGc h hh
  obtain ⟨eF, heF, hFibre⟩ := retained_constraintChart_data_fibre_of_local_charts G hGc h hh
  obtain ⟨eR, heR, hRows⟩ := retained_relativeAverage_rows_at_zero_of_row_plaquettes G hGc h hh
  let ε := min (s / 2) (min eM (min eN (min eF eR)))
  have hε : 0 < ε := lt_min (half_pos hs) (lt_min heM (lt_min heN (lt_min heF heR)))
  refine ⟨ε, hε, ?_⟩
  intro S hS' hRM W hW U hU α hα hSmall hP
  let U₀ := supportedConfigValue S W U
  have hUG : IsGField G U₀ := supportedConfigValue_isGField S G W U hU
  have hBlock := support_determining_plaquettes S hW hRM U hα hP
  have hRow := support_row_chart_plaquettes S hW hRM U hP
  have hEs : ε ≤ s / 2 := min_le_left _ _
  have hErest : ε ≤ min eM (min eN (min eF eR)) := min_le_right _ _
  have hEM : ε ≤ eM := hErest.trans (min_le_left _ _)
  have hEN : ε ≤ eN := hErest.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hEF : ε ≤ eF := hErest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hER : ε ≤ eR := hErest.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Small (A : Form[S]) := ∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ < ε
  have hn (A : Form[S]) (hA : Small A) : ∀ᶠ B : Form[S] in 𝓝 A, Small B := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    exact (((analyticAt_coord μ x A).continuousAt.norm).const_mul (vectorBlockSpacing S x)).eventually_lt
      continuousAt_const (hA μ x)
  have hPair (A : Form[S]) (hA : Small A) : AdmissiblePairAt G S U₀ 0 A c₄ C₁ C₂ :=
    (hPairs S hS' U₀ 0 A α hα ((hSmall.trans hEs).trans (half_le_self hs.le)) hUG hBlock
      (fun μ x => ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hs).le,
        (hA μ x).le.trans hEs⟩)).1
  have hPairNear (A : Form[S]) (hA : Small A) : ∀ᶠ B : Form[S] in 𝓝 A, AdmissiblePairAt G S U₀ 0 B c₄ C₁ C₂ :=
    (hn A hA).mono hPair
  obtain ⟨hDataFull, hFibreFull⟩ := hFibre S hS' hRM U₀ α hα (hSmall.trans hEF) hUG hBlock hRow
  have hFibreW (A : Form[S]) (hA : IsSupportedRealForm S G W A) (hN : Small A) :
      restrictSupport S W (constraintChartMove S U₀ A) ∈ SupportedDataFibre S W (layerData S U₀) ↔
        ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ A c = 0 :=
    support_chart_fibre_iff S hW hRM U hA
      (hFibreFull A (fun μ x => (hN μ x).trans_le hEF) hA.1)
      (constraintChartMove_real_axial S G U₀ A (hPair A hN) hUG hA.1).1
  have hgComplex (μ : Fin 4) (x : Fine[S]) : U₀ μ x ∈ G.complexified :=
    carrier_le_complexified G hGc hconn (hUG μ x)
  have hSmall0 : Small 0 := fun _ _ => by simpa only [Pi.zero_apply, norm_zero, mul_zero] using hε
  have hReal0 : IsSupportedRealForm S G W (0 : Form[S]) := ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl⟩
  refine ⟨?_, ?_, ?_, ?_, hFibreW, ?_, ?_, ?_⟩
  · rw [constraintChartMove_zero, support_config_restrict]
  · intro A hA hN
    exact support_chart_representative S hW hRM U hU A hA (hPairNear A hN)
  · intro A hA hA0
    apply supportAction_chart_curve S hG hW U hgComplex A (fun μ x => G.lie_subset_lieC (hA.1 μ x))
      hA0 (fun t : ℝ => t • A) (zero_smul ℝ A)
    · simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const A
    · exact Filter.Eventually.of_forall fun t c hc => by rw [Pi.smul_apply, Pi.smul_apply, hA0 c hc, smul_zero]
  · intro A B hA hB hAN hBN
    exact support_chart_data_iff S hW hRM U hA hB
      (hDataFull A B (fun μ x => (hAN μ x).trans_le hEF) (fun μ x => (hBN μ x).trans_le hEF))
  · exact fun A => support_relativeAverage_zero_scale S U₀
  · intro A₀ hA₀ hA
    obtain ⟨_, _, _, hvA, hYA, _⟩ := hMoves S hS' hRM U₀ α hα (hSmall.trans hEM) hUG hBlock A₀
      (fun μ x => (hA μ x).trans_le hEM) hA₀.1
    obtain ⟨hv0, hY0, hNear⟩ := hFields S hS' hRM U₀ α hα (hSmall.trans hEN) hUG hBlock A₀
      (fun μ x => (hA μ x).trans_le hEN) hA₀.1
    have hExt := support_chartMove_extension S hW hRM U hA₀
    refine ⟨?_, ?_, fun x => hvA x.val, fun b => hYA b.val.1 b.val.2, ?_⟩
    · change axialRepresentative S .mean U₀ (supportedConfigValue S W (restrictSupport S W
        (constraintChartMove S U₀ A₀))) = (fun _ => 1)
      rw [hExt]; exact hv0
    · change axialChartCoordinate S U₀ (supportedConfigValue S W (restrictSupport S W
        (constraintChartMove S U₀ A₀))) _ = A₀
      rw [hExt]; exact hY0
    · exact supported_neighbourhood_data_transfer S hW hRM U A₀ hA₀ hA hPair hFibreW hNear
  · obtain ⟨_, _, hY0, _, hYA, _⟩ := hMoves S hS' hRM U₀ α hα (hSmall.trans hEM) hUG hBlock 0
      (fun μ x => (hSmall0 μ x).trans_le hEM) hReal0.1
    obtain ⟨_, _, hNear⟩ := hFields S hS' hRM U₀ α hα (hSmall.trans hEN) hUG hBlock 0
      (fun μ x => (hSmall0 μ x).trans_le hEN) hReal0.1
    let u : Fine[S] → GLN := principalAdmissibleTransformation S .mean U₀ (moveC U₀ (aC S • (0 : Form[S])))
    have hId : u = fun _ => 1 := by
      dsimp only [u]
      rw [smul_zero, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]
    have hGaugeOne (V : Cfg[S]) : V.gauge (fun _ => 1) = V := by
      funext μ x
      simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
    have hAt : axialChartCoordinate S U₀ U₀ (fun _ => 1) = 0 := by
      change axialChartCoordinate S U₀ ((moveC U₀ (aC S • (0 : Form[S]))).gauge u) u = 0 at hY0
      rwa [hId, hGaugeOne, smul_zero, RelativeAverage.moveC_zero] at hY0
    have hAnalytic : AnalyticAt ℂ (fun B => axialChartCoordinate S U₀ (moveC U₀ (aC S • B)) (fun _ => 1)) 0 := by
      refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
      have he := hYA μ x
      change AnalyticAt ℂ (fun B : Form[S] => axialChartCoordinate S U₀ ((moveC U₀ (aC S • B)).gauge u) u μ x) 0 at he
      simpa only [hId, hGaugeOne] using he
    have hRows' := hRows S hS' hRM U₀ α hα (hSmall.trans hER) hUG
    have hQ := (relativeAverage_expansion_at_zero_of_rows S U₀
      (fun c => (hRows' c (hRow c)).1) (fun c => (hRows' c (hRow c)).2)).2
    apply supported_fibre_curve_action_derivative S hG hGc hconn hW hRM U hU hAt hAnalytic hQ
    have hNearW := supported_neighbourhood_data_transfer S hW hRM U 0 hReal0 hSmall0 hPair hFibreW hNear
      Set.univ Filter.univ_mem
    change ∀ᶠ V in 𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}]
      (restrictSupport S W (constraintChartMove S U₀ 0)), _ at hNearW
    rw [constraintChartMove_zero, support_config_restrict] at hNearW
    filter_upwards [hNearW] with V hV
    obtain ⟨_, hY, hMove, _, _, _, _, hZero⟩ := hV
    change IsSupportedRealForm S G W (axialChartCoordinate S U₀ (supportedConfigValue S W V) u) at hY
    change (supportedConfigValue S W V).gauge (axialRepresentative S .mean U₀ (supportedConfigValue S W V)) =
      (moveC U₀ (aC S • axialChartCoordinate S U₀ (supportedConfigValue S W V) u)).gauge u at hMove
    have he := (hZero rfl).2
    change V ∈ SupportedDataFibre S W (layerData S U₀) →
      ∀ c ∈ retainedLayerBonds S (S.ef '' W),
        relativeAverage S U₀ (axialChartCoordinate S U₀ (supportedConfigValue S W V) u) c = 0 at he
    exact ⟨by simpa only [hId] using hY, by simpa only [hId, hGaugeOne] using hMove,
      by simpa only [hId] using he⟩

end

end CoreLean.RetainedVariational
