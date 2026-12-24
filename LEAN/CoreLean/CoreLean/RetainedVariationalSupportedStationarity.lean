module

public import CoreLean.RetainedVariationalSupportedInverse

@[expose] public section

/-! Differentiation of arbitrary curves in the supported data fibre. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages
  BlockFormDirichlet LayerBump RetainedGauge RetainedAdmissiblePair RetainedAxialRepresentative
  LatticePaths LatticeKappa AverageHolo PairConcrete ConcretePairing RelativeAverage Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] (S : SeqDom) {G : GaugeGroup N}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Form" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Q[" U "]" => Qseq S (fun _ => True) (fun V : GLN => LogM (V : Mat)) U

def supportedRealForms (hG : G.LieInput) (W : Set Fine) : Submodule ℝ Form where
  carrier := {A | IsSupportedRealForm S G W A}
  zero_mem' := ⟨fun _ _ => G.zero_mem_lie, fun _ _ _ => rfl⟩
  add_mem' hA hB := ⟨fun μ x => hG.add_mem _ (hA.1 μ x) _ (hB.1 μ x),
    fun μ x hx => by simp only [Pi.add_apply, hA.2 μ x hx, hB.2 μ x hx, add_zero]⟩
  smul_mem' r _ hA := ⟨fun μ x => G.smul_mem_lie (hA.1 μ x) r,
    fun μ x hx => by simp only [Pi.smul_apply, hA.2 μ x hx, smul_zero]⟩

private theorem support_action_coordinate_eq {W : Set Fine} (U V : SupportedConfig S W N) (Y : Form)
    (v : Fine → GLN)
    (hMove : (supportedConfigValue S W V).gauge v = moveC (supportedConfigValue S W U) (aC S • Y)) :
    supportAction S W V = supportAction S W (restrictSupport S W (constraintChartMove S (supportedConfigValue S W U) Y)) := by
  have hEq := supportAction_gauge S W (supportedConfigValue S W V) v
  rw [support_config_restrict, hMove] at hEq
  rw [← hEq]
  exact (supportAction_gauge S W _ _).symm

/-- The zero-based nearby inverse supplies a supported kernel direction for
every differentiable curve in the supported real data fibre. -/
theorem supported_fibre_curve_action_derivative (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {W : Set Fine} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (U : SupportedConfig S W N) (hU : ∀ b, U b ∈ G.carrier)
    (hY₀ : let U₀ := supportedConfigValue S W U
      axialChartCoordinate S U₀ U₀ (fun _ => 1) = 0)
    (hAnalytic : let U₀ := supportedConfigValue S W U
      AnalyticAt ℂ (fun B => axialChartCoordinate S U₀ (moveC U₀ (aC S • B)) (fun _ => 1)) 0)
    (hQ : let U₀ := supportedConfigValue S W U
      HasFDerivAt (relativeAverage S U₀) (Q[U₀]).toContinuousLinearMap 0)
    (hNearby : let U₀ := supportedConfigValue S W U
      let Y (V : SupportedConfig S W N) := axialChartCoordinate S U₀ (supportedConfigValue S W V) (fun _ => 1)
      ∀ᶠ V in 𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U,
        IsSupportedRealForm S G W (Y V) ∧
        (supportedConfigValue S W V).gauge (axialRepresentative S .mean U₀ (supportedConfigValue S W V)) =
          moveC U₀ (aC S • Y V) ∧
        (V ∈ SupportedDataFibre S W (layerData S U₀) →
          ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ (Y V) c = 0))
    (Γ : ℝ → SupportedConfig S W N) (hΓ₀ : Γ 0 = U)
    (hΓ : ∀ b, DifferentiableAt ℝ (fun t => (Γ t b : Mat)) 0)
    (hΓFibre : ∀ᶠ t : ℝ in 𝓝 0, (∀ b, Γ t b ∈ G.carrier) ∧
      Γ t ∈ SupportedDataFibre S W (layerData S (supportedConfigValue S W U))) :
    ∃ A : Form, IsSupportedRealForm S G W A ∧
      (∀ c ∈ retainedLayerBonds S (S.ef '' W), Q[supportedConfigValue S W U] A c = 0) ∧
      HasDerivAt (fun t : ℝ => supportAction S W (Γ t))
        (pairForm1 (aC S) A (supportCurrent S hG W (supportedConfigValue S W U))).re 0 := by
  let U₀ := supportedConfigValue S W U
  let V (t : ℝ) := supportedConfigValue S W (Γ t)
  let Y (t : ℝ) := axialChartCoordinate S U₀ (V t) (fun _ => 1)
  have hV₀ : V 0 = U₀ := congrArg (supportedConfigValue S W) hΓ₀
  have hVD (μ : Fin 4) (x : Fine) : DifferentiableAt ℝ (fun t => (V t μ x : Mat)) 0 := by
    by_cases hx : (μ, x) ∈ supportBondSet S W
    · simpa only [V, supportedConfigValue, dite_eq_left hx] using hΓ ⟨(μ, x), hx⟩
    · simp only [V, supportedConfigValue, dite_eq_right hx, differentiableAt_const]
  have hY₀' : Y 0 = 0 := by change axialChartCoordinate S U₀ (V 0) (fun _ => 1) = 0; rw [hV₀]; exact hY₀
  have gauge_one (F : Cfg) : F.gauge (fun _ => 1) = F := by
    funext μ x
    simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]
  have hVG : Tendsto V (𝓝 0) (𝓝[{F : Cfg | IsGField G F}] U₀) := by
    have hVC := continuousAt_config_of_entries S V (fun μ x => (hVD μ x).continuousAt)
    rw [nhdsWithin, tendsto_inf, ← hV₀]
    exact ⟨hVC.tendsto, tendsto_principal.2 (hΓFibre.mono
      fun t ht => supportedConfigValue_isGField S G W (Γ t) ht.1)⟩
  let B (t : ℝ) := fineFieldCoordinate S U₀ (fun _ => 1) (V t)
  obtain ⟨q, hq, hFine⟩ := retained_fine_field_coordinate G hGc
  have hFine₀ (μ : Fin 4) (x : Fine) : ‖aC S • (0 : Form) μ x‖ < q := by
    simpa only [Pi.zero_apply, smul_zero, norm_zero] using hq
  obtain ⟨hB₀, hRaw⟩ := hFine S U₀ (supportedConfigValue_isGField S G W U hU) (fun _ => 1)
    (fun _ => G.carrier.one_mem) 0 hFine₀
  have hRaw₀ : (moveC U₀ (aC S • (0 : Form))).gauge (fun _ => 1) = U₀ := by
    rw [smul_zero, RelativeAverage.moveC_zero, gauge_one]
  have hB₀' : B 0 = 0 := by simpa only [B, hV₀, hRaw₀] using hB₀
  have hEventuallyRaw : ∀ᶠ t in 𝓝 (0 : ℝ), V t = moveC U₀ (aC S • B t) := by
    have h := hRaw Set.univ Filter.univ_mem
    rw [hRaw₀] at h
    filter_upwards [hVG.eventually h] with t ht
    simpa only [B, gauge_one] using ht.2.2
  have hBD : DifferentiableAt ℝ B 0 := by
    apply fineFieldCoordinate_differentiableAt S U₀ (fun _ => 1) V 0 hVD
    intro μ x
    rw [hV₀, fineFieldRatio]
    simp only [_root_.inv_one, gauge_one, mul_inv_cancel, Units.val_one, sub_self, norm_zero, zero_lt_one]
  let H (A : Form) := axialChartCoordinate S U₀ (moveC U₀ (aC S • A)) (fun _ => 1)
  have hHD : DifferentiableAt ℝ H (B 0) := by rw [hB₀']; exact hAnalytic.restrictScalars.differentiableAt
  have hYD' : DifferentiableAt ℝ Y 0 := by
    refine (hHD.comp 0 hBD).congr_of_eventuallyEq ?_
    filter_upwards [hEventuallyRaw] with t ht
    exact congrArg (fun F => axialChartCoordinate S U₀ F (fun _ => 1)) ht
  let A := deriv Y 0
  have hYD : HasDerivAt Y A 0 := hYD'.hasDerivAt
  have hΓT : Tendsto Γ (𝓝 0) (𝓝[{V : SupportedConfig S W N | ∀ b, V b ∈ G.carrier}] U) := by
    have hΓC : ContinuousAt Γ 0 := by
      refine continuousAt_pi.2 fun b => ?_
      have hVcoord := (continuousAt_pi.1 (continuousAt_pi.1 (continuousAt_config_of_entries S V
        (fun μ x => (hVD μ x).continuousAt)) b.val.1) b.val.2)
      simpa only [V, supportedConfigValue, dite_eq_left b.property] using hVcoord
    rw [nhdsWithin, tendsto_inf, ← hΓ₀]
    exact ⟨hΓC.tendsto, tendsto_principal.2 (hΓFibre.mono fun _ ht => ht.1)⟩
  have hYEventually : ∀ᶠ t : ℝ in 𝓝 0, IsSupportedRealForm S G W (Y t) ∧
      relativeAverage S U₀ (Y t) = 0 ∧
      supportAction S W (Γ t) = supportAction S W (restrictSupport S W (constraintChartMove S U₀ (Y t))) := by
    filter_upwards [hΓT.eventually hNearby, hΓFibre] with t ht hFt
    have hz : IsSupportedRealForm S G W (0 : Form) := (supportedRealForms S hG W).zero_mem
    obtain ⟨hLie, hMove, hX⟩ := ht
    have hXeq : ∀ c ∈ retainedLayerBonds S (S.ef '' W), relativeAverage S U₀ (Y t) c = relativeAverage S U₀ 0 c := by
      simpa only [relativeAverage_zero, Pi.zero_apply] using hX hFt.2
    exact ⟨hLie, by simpa only [relativeAverage_zero] using
      (support_relativeAverage_eq S hW hRM U₀ hLie hz).mp hXeq, support_action_coordinate_eq S U (Γ t) (Y t) _ hMove⟩
  have hSlope : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (Y (0 + t) - Y 0) ∈ supportedRealForms S hG W := by
    filter_upwards [hYEventually.filter_mono nhdsWithin_le_nhds] with t ht
    rw [zero_add, hY₀', sub_zero]
    exact (supportedRealForms S hG W).smul_mem _ ht.1
  have hA : IsSupportedRealForm S G W A :=
    (supportedRealForms S hG W).isClosed_of_finiteDimensional.mem_of_tendsto hYD.tendsto_slope_zero hSlope
  have hQDeriv := (hQ.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hYD hY₀'.symm
  have hQZero : HasDerivAt (fun t => relativeAverage S U₀ (Y t)) (0 : LBond S → Mat) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : LBond S → Mat)).congr_of_eventuallyEq
      (hYEventually.mono fun _ ht => ht.2.1)
  have hQA : Q[U₀] A = 0 := hQDeriv.unique hQZero
  have hA₀ : VanishesOnScaleZero S A := by
    intro c hc
    have he := congrFun hQA c
    rw [Qseq_scale_zero _ _ _ _ _ _ hc] at he
    exact he
  have hYzero : ∀ᶠ t : ℝ in 𝓝 0, VanishesOnScaleZero S (Y t) := by
    filter_upwards [hYEventually] with t ht
    exact support_relativeAverage_zero_scale S U₀ ht.1 (fun c _ => congrFun ht.2.1 c)
  have hComplex (μ : Fin 4) (x : Fine) : U₀ μ x ∈ G.complexified :=
    carrier_le_complexified G hGc hconn (supportedConfigValue_isGField S G W U hU μ x)
  have hAction := supportAction_chart_curve S hG hW U hComplex A (fun μ x => G.lie_subset_lieC (hA.1 μ x))
    hA₀ Y hY₀' hYD hYzero
  exact ⟨A, hA, fun c _ => congrFun hQA c,
    hAction.congr_of_eventuallyEq (hYEventually.mono fun _ ht => ht.2.2)⟩

end

end CoreLean.RetainedVariational
