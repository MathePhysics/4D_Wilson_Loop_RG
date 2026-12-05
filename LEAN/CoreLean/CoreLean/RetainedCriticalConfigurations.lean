import CoreLean.RetainedCriticalPairAssembly
import CoreLean.RetainedLandauOperatorsCommonConstants
import CoreLean.RetainedCriticalComparison

/-! Critical configurations near a regular reference field. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedGauge RetainedVariational BlockFormDirichlet Blocks SFBounds SmallFieldBlocks
  WalkBridge MultiscaleAverages CompressedInverse BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
set_option quotPrecheck false in
local notation "Ω[" S "]" => (Set.univ : Set (Tor (ellT (SeqDom.L S) (SeqDom.mT S))))

private theorem critical_zero_cov (S : SeqDom) (E : Set (Site (SequenceAverages.N0 S))) (U : Cfg[S]) :
    RegCovFieldOn S E U (0 : Forms[S]) 0 := by
  constructor <;> intros <;> simp [Ad]

private theorem critical_CQ_perturbation_zero (S : SeqDom) (U : Cfg[S]) (p : Forms[S]) :
    landauDivergenceCurrent U 0 0 p = p := by
  funext i x
  simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]

private theorem critical_sum_radius (T S : SeqDom) (hSL : S.L = T.L) (θ : ℝ) :
    S.toContSeq.r1 (1 / 2) (θ / 2) = T.toContSeq.r1 (1 / 2) (θ / 2) := by
  simp only [Summation.ContSeq.r1, show S.toContSeq.L = S.L from rfl,
    show T.toContSeq.L = T.L from rfl, hSL]

private theorem critical_global_bound_constant (T S : SeqDom) (hSL : S.L = T.L) (δ C : ℝ) :
    retainedGlobalBoundConstant S δ C = retainedGlobalBoundConstant T δ C := by
  simp only [retainedGlobalBoundConstant, Summation.ContSeq.c1,
    show S.toContSeq.L = S.L from rfl, show T.toContSeq.L = T.L from rfl, hSL]

private theorem critical_parameters_cast {L L' : ℕ} (e : L = L')
    (P : RetainedPropagatorCorollaryParameters L) (c : ℝ) :
    ((e ▸ P).size.R_sf = P.size.R_sf) ∧ ((e ▸ P).size.m₁ = P.size.m₁) ∧
      (e ▸ P).cutoff N c = P.cutoff N c := by
  cases e
  exact ⟨rfl, rfl, rfl⟩

/-- The critical configurations and the weighted estimates for the same
fixed-point data and the same physical linear lift. -/
def RetainedCriticalConfigurationsWithEstimatesTheorem
    (hG : G.LieInput) (L M₁ R₁ : ℕ) (ϱb : ℝ) : Prop :=
  ∃ a₄ B_H C₆ a₅ B₅ θ C₅ : ℝ,
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < θ ∧ 0 ≤ C₅ ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField S hG U α₀ → S.toDomSeq.RegWide G S.mM U α₀ Set.univ true →
      (((S.L ^ S.mM : ℕ) : ℝ) + 1) * α₀ ≤ a₅ →
      ∃ d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆,
        RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
        RetainedCriticalSolutionEstimates d ((L : ℝ)^3 * α₀) ∧
        RetainedPairMinimiserBound Ω[S] U (dirichletH0 hG Ω[S] U) θ B_H ∧
        (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄) = C₅ ∧
        RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅

/-- Analytic reconstructions and the scalar Green bound for the same physical reference. -/
def RetainedCriticalConfigurationsWithAnalyticEstimatesTheorem
    (hG : G.LieInput) (L M₁ R₁ : ℕ) (ϱb : ℝ) : Prop :=
  ∃ a₄ B_H C₆ a₅ B₅ θ C₅ rGreen BGreen : ℝ,
    0 < a₄ ∧ 0 < B_H ∧ 1 ≤ C₆ ∧ 0 < a₅ ∧ 0 ≤ B₅ ∧ 0 < θ ∧ 0 ≤ C₅ ∧ 0 < rGreen ∧ 0 ≤ BGreen ∧
    ∀ (S : SeqDom), S.L = L → M₁ ≤ S.L ^ S.mM → R₁ ≤ S.R →
      ϱb ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (U : Cfg[S]) (α₀ : ℝ), 0 ≤ α₀ →
      RegularField S hG U α₀ → S.toDomSeq.RegWide G S.mM U α₀ Set.univ true →
      (((S.L ^ S.mM : ℕ) : ℝ) + 1) * α₀ ≤ a₅ →
      ∃ d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆,
        RetainedCriticalConfigurationsConclusion d a₅ B₅ ∧
        RetainedCriticalSolutionEstimates d ((L : ℝ)^3 * α₀) ∧
        RetainedPairMinimiserBound Ω[S] U (dirichletH0 hG Ω[S] U) θ B_H ∧
        (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄) = C₅ ∧
        RetainedCriticalSliceMinimumAt d ∧ RetainedCriticalComparisonAt d a₅ ∧
        d.B = B_H ∧ RetainedCriticalSolutionsAnalytic d ∧ RetainedGlobalGreenClaims hG Ω[S] U rGreen BGreen

theorem retained_critical_configurations_with_analytic_estimates (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ,
      10 ≤ M₁ ∧ 21 * T.L ≤ R₁ ∧ RetainedCriticalConfigurationsWithAnalyticEstimatesTheorem hG T.L M₁ R₁ ϱb := by
  let L := T.L
  have hL : 3 ≤ L := T.three_le_L
  have hL₀ : 0 < L := T.Lpos
  have hL₁ : 1 < L := by omega
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL₀
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  let cAvg : ℝ := 1
  let c₆ := min (1 / 512 : ℝ) ((48 * Real.sqrt N)⁻¹)
  let cS := retainedVectorSchauderGaugeCutoff N
  have hc₆ : 0 < c₆ := by unfold c₆; positivity
  have hcS : 0 < cS := by unfold cS retainedVectorSchauderGaugeCutoff; positivity
  obtain ⟨P, cPair, θ, ϱₚ, hcPair, hθ, hδ, hθr, hDivergence⟩ :=
    retained_divergence_fixed_points_with_operators G hGc hG hconn T (cAvg := cAvg) (c₆ := c₆)
      (cS := cS) (by unfold cAvg; norm_num) hc₆.le (min_le_left _ _) (min_le_right _ _) le_rfl
  let βd : ℝ := 1 / 2
  obtain ⟨cDiv, B, c₄, κ, κ', a₃', a₄, C₄, C, hcDiv, hcDivP, hB, hc₄, hκ, hκ', ha₃', h₃'r,
    ha₄, ha₄', hC₄, hC, hFixed⟩ := hDivergence βd (by unfold βd; norm_num) (by unfold βd; norm_num)
  obtain ⟨M_L, R_L, hML, hRL, ϱ_L, aLandau, δ₁, B₁, haLandau, hδ₁, hB₁, _, _, _, _, _, _, Bβ, Bmix, _,
    hLandau⟩ := retained_landau_and_fluctuation_theorems T G hGc hG hconn
      (ā₀ := 1) (cPair := cPair) (c₄ := cAvg) (cRS := 1) (cDiv := cDiv)
      zero_lt_one hcPair (by unfold cAvg; norm_num) zero_lt_one hcDiv
  obtain ⟨aGeo, haGeo, hRealGeometry⟩ := retained_landau_moved_real_geometry G hGc hG L hL
  obtain ⟨aGood, haGood, hGoodGeometry⟩ := Qseq_analyticAt_and_good_of_wide_regular G hGc L hL
  obtain ⟨δCharts, tCharts, hδCharts, htCharts, hCharts⟩ := retained_critical_charts hG hGc L hL
  obtain ⟨δNear, tNear, hδNear, htNear, hNear⟩ := retained_critical_nearby_chart hG hGc L hL
  obtain ⟨δCorr, c_ap, C_ap, hδCorr, hc_ap, hCorr⟩ := retained_critical_reference_correction T hG hGc hconn P
  obtain ⟨cCurve, hcCurve, hCurve⟩ := retained_critical_moved_curve hG hGc hconn L hL
  obtain ⟨cb, CJ, hcb, hCJ, hThree⟩ := retained_critical_three_norms hG hGc hconn L hL
  obtain ⟨η, hη, hMoveBudget⟩ := critical_move_budget_choose L N hL₀ (NeZero.pos N) hcb hCJ hcCurve
  let t := min tCharts tNear
  let r := retainedLinearisingRadius L c₄ κ κ' B
  let K := (L : ℝ)^3
  let q := 2 * retainedAverageWeightLoss T P.rate
  let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * L / c₄)
  let β := min c_ap (((2 : ℝ)⁻¹ ^ 14) / (L : ℝ))
  have hK : 1 ≤ K := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt hL₀)
  have hq : 0 ≤ q := by unfold q retainedAverageWeightLoss; positivity
  have hC₅ : 0 ≤ C₅ := by unfold C₅; positivity
  have ht : 0 < t := lt_min htCharts htNear
  have hr : 0 < r := ha₃'.trans_le h₃'r
  have hβ : 0 < β := lt_min hc_ap (by positivity)
  have hβs : (L : ℝ) * β ≤ (2 : ℝ)⁻¹ ^ 14 := by
    rw [mul_comm]
    exact (le_div_iff₀ hLp).1 (min_le_right _ _)
  obtain ⟨a, ρ, a₅₀, hRadii⟩ := critical_radii_choose hB hC hK hq hC₅ hr ht ha₄ hβ hη
  let m := max 2 (max P.size.m₁ P.size.m_sf)
  let M₁ := max M_L (L^m)
  let R₁ := max R_L P.size.R_sf
  let ϱ := max ϱ_L (max ϱₚ (max (4 * (L : ℝ)^2) (T.toContSeq.r1 (1 / 2) (θ / 2))))
  let Bg := retainedGlobalBoundConstant T P.rate (P.coefficient N)
  have hPCoeff : 0 ≤ P.coefficient N := (P.B_sf_pos.le.trans P.B_G_ge).trans (le_max_left _ _)
  have hBg : 0 ≤ Bg := by unfold Bg retainedGlobalBoundConstant Summation.ContSeq.c1; positivity
  let A₁ := C * K
  let B₅ := A₁ + 2 * aprioriRegionalCoefficient L N Bg 1 * ((1 + CJ) * (1 + 10 * A₁) + A₁)
  let cSet := retainedRegularSettingCutoff P N cPair cAvg c₆ cS
  have hCutP := (retained_propagator_corollary_cutoff_bounds (N := N) (Nat.succ_le_of_lt hL₀) P
    (show 0 < cAvg by unfold cAvg; norm_num)).1
  have hcSet : 0 < cSet := by unfold cSet retainedRegularSettingCutoff; positivity
  let e₀ := min η (min (cDiv / K) (min (cSet / (30 * (N : ℝ) * (L : ℝ)^3))
    (min (aLandau / (1 + K)) (min aGeo (min aGood (min (δCharts / (L : ℝ)^2)
      (min (δNear / (L : ℝ)^2) (δCorr / (L : ℝ)^2))))))))
  have he₀ : 0 < e₀ := by unfold e₀; positivity
  let e := min e₀ (a₄ / (C * K))
  have he : 0 < e := lt_min he₀ (by positivity)
  let a₅ := min a₅₀ e
  have ha₅ : 0 < a₅ := lt_min hRadii.a5_pos he
  have hB₅ : 0 ≤ B₅ := by
    have hC : 0 ≤ aprioriRegionalCoefficient L N Bg 1 := (by
      unfold aprioriRegionalCoefficient
      exact zero_le_one.trans (le_max_left _ _))
    unfold B₅ A₁
    positivity
  refine ⟨M₁, R₁, ϱ, hML.trans (le_max_left _ _), hRL.trans (le_max_left _ _),
    a₄, B, C, a₅, B₅, θ, C₅, P.rate, Bg, ha₄, zero_lt_one.trans_le hB, hC, ha₅, hB₅, hθ, hC₅, hδ, hBg, ?_⟩
  intro S hSL hM hR hSep hWalk U α hα hReg hWide hSmall
  have hSᵣ : (S.L : ℝ) = L := by exact_mod_cast hSL
  have hm : m ≤ S.mM := by
    have hp : (L : ℝ)^m ≤ (L : ℝ)^S.mM := by
      exact_mod_cast ((le_max_right M_L (L^m)).trans (by simpa only [hSL] using hM))
    exact (pow_le_pow_iff_right₀ (by exact_mod_cast hL₁ : 1 < (L : ℝ))).1 hp
  have h2 : 2 ≤ S.mM := (le_max_left _ _).trans hm
  have hmP : P.size.m₁ ≤ S.mM := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hRP : P.size.R_sf ≤ S.R := (le_max_right _ _).trans hR
  have hR21 : 21 * S.L ≤ S.R := by rw [hSL]; exact P.size.R_sf_ge.trans hRP
  have hRM₄ : 4 * S.L ≤ S.R * S.L^S.mM :=
    (by omega : 4 * S.L ≤ S.R).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hRM₂ : 2 * S.L ≤ S.R * S.L^S.mM := (by omega : 2 * S.L ≤ 4 * S.L).trans hRM₄
  have hRM₈ : 8 * (S.L : ℝ)^2 ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (by omega : 8 ≤ S.R) (Nat.pow_le_pow_right S.Lpos h2))
  have hn := hn_of_mM S h2
  have hT : 16 ≤ ellT S.L S.mT := by
    have hp : 1 ≤ S.L^S.mM := Nat.one_le_of_lt (pow_pos S.Lpos _)
    have hi : 8 ≤ S.L ^ S.mT := by omega
    unfold ellT
    exact_mod_cast (Nat.mul_le_mul_left 2 hi)
  let D := S.ef ⁻¹' Ω[S]
  have hWideD : WideDom S D := (retained_landau_wide_domain_conditions Ω[S] (Or.inl rfl)).1
  let M := (S.L : ℝ)^S.mM
  have hM₁ : 1 ≤ M := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt S.Lpos)
  have hCut : (M + 1) * α ≤ e := by
    have h := hSmall.trans (min_le_right a₅₀ e)
    change (((S.L ^ S.mM : ℕ) : ℝ) + 1) * α ≤ e at h
    simpa only [Nat.cast_pow] using h
  have hMα : M * α ≤ e₀ := ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hα).trans hCut).trans (min_le_left _ _)
  have hα₅ : α ≤ a₅ :=
    (le_mul_of_one_le_left hα (le_add_of_nonneg_left (by exact_mod_cast (Nat.zero_le (S.L^S.mM))))).trans hSmall
  have hαe : α ≤ e₀ := (hα₅.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hηα : α ≤ η := hαe.trans (min_le_left _ _)
  have hDivα : K * α ≤ cDiv := by
    rw [mul_comm]
    exact (le_div_iff₀ (zero_lt_one.trans_le hK)).1
      (hαe.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hSet : 30 * (N : ℝ) * (S.L : ℝ)^3 * M * α ≤ cSet := by
    have h : e₀ ≤ cSet / (30 * (N : ℝ) * (L : ℝ)^3) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [hSᵣ, mul_assoc, mul_comm (30 * (N : ℝ) * (L : ℝ)^3)]
    exact (le_div_iff₀ (by positivity)).1 (hMα.trans h)
  have hESep : max ϱₚ (max (4 * (S.L : ℝ)^2) (S.toContSeq.r1 (1 / 2) (θ / 2))) ≤
      ((S.R * S.L^S.mM : ℕ) : ℝ) := by
    rw [hSᵣ, critical_sum_radius T S hSL]
    exact (le_max_right _ _).trans hSep
  let P' : RetainedPropagatorCorollaryParameters S.L := hSL.symm ▸ P
  have hSetData : RetainedPairBackgroundSetting G Ω[S] U 0 P' cPair cAvg c₆ cS θ ϱₚ α 0
      (30 * Real.sqrt N * (S.L : ℝ)^3 * M * α) := by
    obtain ⟨hPC_R, hPC_m, hPC_c⟩ := critical_parameters_cast (N := N) hSL.symm P cAvg
    have hR' : P'.size.R_sf ≤ S.R := hPC_R.trans_le hRP
    have hm' : P'.size.m₁ ≤ S.mM := hPC_m.trans_le hmP
    have hBudget : 30 * (N : ℝ) * (S.L : ℝ)^3 * M * α ≤ retainedRegularSettingCutoff P' N cPair cAvg c₆ cS := by
      unfold retainedRegularSettingCutoff
      rw [hPC_c, hSᵣ]
      simpa only [hSᵣ, cSet, retainedRegularSettingCutoff] using hSet
    exact retained_critical_reference_pair_setting hG hGc hconn P' cPair cAvg c₆ cS θ ϱₚ
      (by unfold cAvg; norm_num) U α hα hReg hWide hR' hm' hESep hT hBudget
  let J := current (aC S) hG U
  let γ := K * α
  have hγ : 0 ≤ γ := mul_nonneg (zero_le_one.trans hK) hα
  have hJw : ∀ i x, vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ γ := by
    intro i x
    simpa only [γ, K, hSᵣ] using retained_critical_reference_current_norm hG U hReg hRM₄ i x
  have hUc := AverageHolo.carrier_le_complexified G hGc hconn
  have hUcomplex (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : U i x ∈ G.complexified := hUc (hReg.1 i x)
  have hJlie (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : J i x ∈ G.lieC := current_mem (aC S) hG hUcomplex i x
  have hV := retained_critical_moved_zero U
  have hSource : RetainedPairDivergenceWitness G
      (AverageHolo.moveC U (truncD S D (0 : Forms[S])))
      (landauDivergenceCurrent (AverageHolo.moveC U (truncD S D (0 : Forms[S]))) 0 0 J)
      βd γ 0 0 J := by
    rw [hV, critical_CQ_perturbation_zero]
    exact retained_critical_current_as_value hG U βd γ hγ hJlie hJw
  obtain ⟨hDfixed, aD, CQ, κRef, γb, CT₀, CP, CT, r₃, C₂, C₃, C_Q, C_K, hC₂, hC₃, hκeq, hκ'eq,
    hChart, hOps, hRem⟩ := hFixed S hSL Ω[S] U 0 0 0 J α 0 _ γ hγ hDivα hSetData (Or.inl hWalk) hSource
  have hJ : landauDivergenceCurrent (AverageHolo.moveC U (truncD S D (0 : Forms[S]))) 0 0 J = J := by
    rw [hV, critical_CQ_perturbation_zero]
  have hLifts := retained_critical_reference_lift_bounds hG U hθ.le hB hOps
  have hRadS : retainedLinearisingRadius S.L c₄ κ κ' B = r := by rw [hSL]
  have hKα : γ ≤ a₄ / C := by
    have hα' : α ≤ a₄ / (C * K) := (hα₅.trans (min_le_right _ _)).trans (min_le_right _ _)
    apply (le_div_iff₀ (zero_lt_one.trans_le hC)).2
    unfold γ
    have h := (le_div_iff₀ (show 0 < C * K by positivity)).1 hα'
    nlinarith only [h]
  obtain ⟨d, hDb, hDθ, hDc₄, hDκ, hDκ', hEst, hAnalytic⟩ := retained_critical_solution_data_with_analytic_estimates hG U
    (le_mul_of_one_le_left hα hK) hKα (by rw [hRadS]; linarith only [ha₃', h₃'r, ha₄', ha₄])
    (fun b _ => hLifts.2 b) hDfixed
  have hR_for_d := hRem
  rw [hV, ← hDc₄] at hR_for_d
  have hHbound := hLifts.1
  rw [← hDb, ← hDθ] at hHbound
  have hChartV := hChart.vectorAverage
  rw [hV] at hChartV
  have hInv := (hChart.propagator βd (by unfold βd; norm_num) (by unfold βd; norm_num)).invertible
  rw [hV] at hInv
  have hPair := hOps.1.1
  rw [hJ] at hPair
  unfold RetainedPairOperatorsAt at hPair
  dsimp only at hPair
  rw [hV] at hPair
  have hFπ := hPair.1.2.1
  have hF₁ := hPair.1.2.2.1
  have hFc := hPair.1.2.2.2.1
  have hL₀ := hPair.2.1.1.unit
  have hLπ := hPair.2.1.2.1.unit
  have hL₁ := hPair.2.1.2.2.1.unit
  have hLc := hPair.2.1.2.2.2.1.unit
  have hWeightedLift : RetainedPairMinimiserBound Ω[S] U (dirichletH0 hG Ω[S] U) θ B :=
    hPair.2.2.1.2.2.1
  have hRegGlobal := retained_critical_first_order_regular U α Set.univ hWide
  have hRegRegion := retained_critical_first_order_regular U α (dirichletRegularSites S Ω[S]) hWide
  have hZcov := critical_zero_cov S (nearD S D) U
  have hBu : M * α + γ ≤ aLandau := by
    have hc : e₀ ≤ aLandau / (1 + K) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 := (le_div_iff₀ (show 0 < 1 + K by positivity)).1 (hMα.trans hc)
    have h2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hα hM₁) (zero_le_one.trans hK)
    unfold γ
    nlinarith only [h1,h2]
  have hSmallRef (c : ℝ) (hc : e₀ ≤ c) : M * α + 0 ≤ c := by rw [add_zero]; exact hMα.trans hc
  have hGeoCut : e₀ ≤ aGeo :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have hGoodCut : e₀ ≤ aGood :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hChartCuts : e₀ ≤ δCharts / (L : ℝ)^2 ∧ e₀ ≤ δNear / (L : ℝ)^2 ∧ e₀ ≤ δCorr / (L : ℝ)^2 := by
    have he := le_refl e₀
    simp only [e₀, le_min_iff] at he
    exact ⟨he.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.1, he.2.2.2.2.2.2.2.2⟩
  have hαChart (d : ℝ) (hd : e₀ ≤ d / (L : ℝ)^2) : (S.L : ℝ)^2 * α ≤ d := by
    rw [hSᵣ, mul_comm]
    exact (le_div_iff₀ (sq_pos_of_pos hLp)).1 (hαe.trans hd)
  have hGeom := hRealGeometry S hSL hR21 hn hWideD U α hα hReg.1 hRegRegion 0 0 le_rfl hZcov (hSmallRef aGeo hGeoCut)
  rw [hV] at hGeom
  obtain ⟨hW, hQR, hQuad⟩ := hGeom hReg.1
  have hWunit (y : Site (SequenceAverages.N0 S)) (hy : y ∈ detB S.toDomSeq)
      (x : Site (SequenceAverages.N0 S)) (_ : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) := G.unitary _ (hW y hy x)
  have hGoodAt := (hGoodGeometry S hSL hR21 hn hWideD U α hα hReg.1 hRegRegion
    0 0 le_rfl hZcov (hSmallRef aGood hGoodCut)).1
  dsimp only at hGoodAt
  rw [hV] at hGoodAt
  have h₂ (c : LBond S) := (hQuad c (hGoodAt c)).1
  have hC₂real (A A' : Forms[S]) (hA : ∀ i x, A i x ∈ G.lie) (hA' : ∀ i x, A' i x ∈ G.lie)
      (c : LBond S) := (hQuad c (hGoodAt c)).2 A A' hA hA'
  have hZcovFull := critical_zero_cov S Set.univ U
  have hZeroC : ∀ i x, (0 : Forms[S]) i x ∈ G.lieC := fun _ _ => (G.lieCSubmodule hG).zero_mem
  have hLand := hLandau S hSL ((le_max_left _ _).trans hM) ((le_max_left _ _).trans hR)
    ((le_max_left _ _).trans hSep) hWalk Ω[S] (Or.inl rfl) (fun _ _ => Or.inl rfl)
    U α hα hReg.1 hRegGlobal 0 J 0 γ le_rfl hγ hZcovFull hZeroC hJlie hJw (by rwa [add_zero])
  have hCurrent := hLand.1.2.2.2.2
  dsimp only at hCurrent
  rw [hV] at hCurrent
  have hFluct := hLand.2
  have hCharts₀ := hCharts S hSL hRM₂ U α hα (hαChart _ hChartCuts.1) hReg hQR
  have hChartsT : RetainedCriticalChartsAt S G U t := by
    refine ⟨fun A hA hAv => hCharts₀.remainder_real A hA (hAv.trans_le (min_le_left _ _)),
      fun A hA hAv => hCharts₀.realAnalytic A hA (hAv.trans_le (min_le_left _ _)),
      fun A B hA hB => hCharts₀.same_data_iff A B (hA.trans_le (min_le_left _ _)) (hB.trans_le (min_le_left _ _))⟩
  have hNear₀ := hNear S hSL hRM₂ hn U α hα (hαChart _ hChartCuts.2.1) hReg
  have hNearT : RetainedCriticalNearbyChartAt S G U t :=
    ⟨fun A hA hAv => hNear₀.representative A hA (hAv.trans_le (min_le_right _ _)),
      fun A hA hAv => hNear₀.inverse A hA (hAv.trans_le (min_le_right _ _))⟩
  have hDθpos : 0 < d.θ := by rw [hDθ]; positivity
  have hDθδ : d.θ ≤ P.rate / 8 := by rw [hDθ]; linarith only [hθr,hδ]
  have hDκ₀ : 0 ≤ d.κ := hDκ.symm ▸ hκ.le
  have hDκ'₀ : 0 ≤ d.κ' := hDκ'.symm ▸ hκ'.le
  have hDc₄pos : 0 < d.c₄ := hDc₄.symm ▸ hc₄
  have hFreal := retained_critical_reference_real_operators hG U hReg.1 hUcomplex hWunit hInv hQR h₂ hC₂real
    hFπ hLπ hF₁ hL₁
  obtain ⟨hTreal, hHreal, hH₁real, hΔπreal, hC₂R⟩ := hFreal
  have hRemainder := hRem
  rw [hV, ← hDc₄] at hRemainder
  have hTR := retained_critical_reference_transform_real hG hGc U d (hDb.symm ▸ hB) hDθpos hDθδ hDc₄pos hC₂ hC₃
    (hDκ.trans hκeq) (hDκ'.trans hκ'eq) hRemainder hChartsT ht hHbound hHreal
  have hFP := retained_critical_functional_and_potentials hG U d hδ.le hDc₄pos hC₃ hDκ₀ ha₄
    hInv hUcomplex hRemainder hCurrent
  obtain ⟨hFunc, hPot, hPotπ⟩ := hFP
  have hMin := retained_critical_slice_minimum hG hGc U d ha₄ hRM₂ hReg.1 hInv hQR hF₁ hL₁ hFluct hCurrent
    hFunc hPotπ hTreal hHreal hΔπreal (fun A hA hAv => (hTR A hA hAv).1) hC₂R hH₁real
  have hCorrAt (hk : 0 < S.k) := hCorr S hSL hk hn U α hα (hαChart _ hChartCuts.2.2) hReg hW
    aD θ CQ κRef γb CT₀ CP CT hChart
  have hMoved (A : Forms[S]) (hA : ∀ i x, A i x ∈ G.lie) (hAn : landauFieldNorm U (fun _ => 1) A ≤ η)
      (hAv : landauValueNorm (fun _ => 1) (-1) A < t) :
      let V := AverageHolo.moveC U (aC S • A)
      let W := constraintChartMove S U A
      (CriticalField S hG V → StationaryInDataFibre S G W) ∧
      (IsLocalMinOn (fun W' : Cfg[S] => (action W').re) (DataFibre S G (layerData S W)) W → CriticalField S hG V) := by
    intro V W
    obtain ⟨hu, _, _⟩ := hNearT.representative A hA hAv
    let σ := landauFieldNorm U (fun _ => 1) A
    have hσ : 0 ≤ σ := landauFieldNorm_nonneg U _ (fun _ => zero_le_one) A
    have hBudget := hMoveBudget α σ hηα hAn
    exact hCurve S hSL hRM₄ U A α σ hα hσ hReg hA le_rfl hBudget.reference hBudget.move (by rw [hSᵣ]; exact hBudget.stationary) _ hu
  have hGreen := hChart.globalGreen
  rw [hV, critical_global_bound_constant T S hSL] at hGreen
  have hThreeAt (A : Forms[S]) (σ : ℝ) (hσ : 0 ≤ σ) (hση : σ ≤ η)
      (hN : landauFieldNorm U (fun _ => 1) A ≤ σ) (hA : ∀ i x, A i x ∈ G.lie)
      (hGauge : retainedFunctionalGauge hG Ω[S] U A = 0)
      (hCrit : CriticalField S hG (AverageHolo.moveC U (aC S • A))) := by
    have hBudget := hMoveBudget α σ hηα hση
    exact hThree S hSL hRM₄ hRM₈ (Or.inl rfl) U A α σ P.rate Bg hα hσ hδ.le hReg hA hN hGauge hGreen
      hBudget.reference hBudget.move hBudget.current hBudget.current_small hBudget.field_small hBudget.absorb hCrit
  have hAve := hChart.average
  rw [hV] at hAve
  have hLoss : retainedAverageWeightLoss S P.rate = retainedAverageWeightLoss T P.rate := by
    simp only [retainedAverageWeightLoss, hSL]
  have hQbound (A : Forms[S]) : retainedLinearisingLayerNorm Ω[S] (fun _ => 1) (retainedLinearisingAverage Ω[S] U A)
      ≤ q * landauValueNorm (fun _ => 1) (-1) A := by
    unfold q
    rw [← hLoss]
    exact retained_critical_reference_Q_bound hG U hδ.le hAve A
  have hRadS' : retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B = r := by
    rw [hDc₄, hDκ, hDκ', hDb, hRadS]
  let C₅' := (1 + d.κ') * (1 + d.B) * (2 * d.κ + 18 * d.κ' + 72 * S.L / d.c₄)
  have hC₅' : C₅' = C₅ := by unfold C₅' C₅; rw [hDκ', hDκ, hDb, hDc₄, hSL]
  have hRadii' : CriticalRadii B C K q C₅' (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) t a₄ β η a ρ a₅₀ := by
    rwa [hC₅', hRadS']
  have hC₅nonneg : 0 ≤ C₅' := by rw [hC₅']; exact hC₅
  have hResult := retained_critical_configurations_of_pair hG U (cb := cb) d hDb hB hC hK hq ha₄ hα hα₅ (min_le_left _ _)
    hηα hEst hDc₄pos hRemainder hChartsT hNearT hInv hRM₂ hQR hChartV hQbound hβ.le (min_le_left _ _)
    (by rw [hSᵣ]; exact hβs) hCJ hBg hRadii' hC₅nonneg hL₀ hFc hLc hF₁ hL₁
    hCurrent hPot hFluct hHreal hH₁real (fun A hA hAv => (hTR A hA hAv).2)
    hCorrAt hMoved hThreeAt hMin
  have hA₅a : a₅ ≤ a := (min_le_left a₅₀ e).trans hRadii'.a5_le
  have hA₅t : a₅ < t := by
    linarith only [hA₅a, hRadii'.a_pos, hRadii'.converse_ray, hRadii'.rho_pos, hRadii'.chart]
  have hComparison := retained_critical_comparison_of_charts hG U d ht hA₅t
    (hA₅a.trans hRadii'.converse_ball) hChartsT hNearT hCurrent hHreal
  refine ⟨d, ?_, hEst, hWeightedLift, hC₅', hMin, hComparison, hDb, hAnalytic, hGreen⟩
  simpa only [hSL, B₅, A₁] using hResult

theorem retained_critical_configurations_with_estimates (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ,
      10 ≤ M₁ ∧ 21 * T.L ≤ R₁ ∧ RetainedCriticalConfigurationsWithEstimatesTheorem hG T.L M₁ R₁ ϱb := by
  obtain ⟨M₁, R₁, ϱb, hM, hR, a₄, B_H, C₆, a₅, B₅, θ, C₅, _, _,
    ha₄, hBH, hC₆, ha₅, hB₅, hθ, hC₅, _, _, h⟩ :=
    retained_critical_configurations_with_analytic_estimates T hG hGc hconn
  refine ⟨M₁, R₁, ϱb, hM, hR, a₄, B_H, C₆, a₅, B₅, θ, C₅,
    ha₄, hBH, hC₆, ha₅, hB₅, hθ, hC₅, ?_⟩
  intro S hSL hM' hR' hϱ hTor U α hα hReg hWide hCut
  obtain ⟨d, hCrit, hEst, hLift, hConst, hMin, hCompare, _, _, _⟩ :=
    h S hSL hM' hR' hϱ hTor U α hα hReg hWide hCut
  exact ⟨d, hCrit, hEst, hLift, hConst, hMin, hCompare⟩

/-- The critical configurations near a regular reference field,
with uniform radii and constants at the physical current. -/
theorem retained_critical_configurations (T : SeqDom) (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) :
    ∃ M₁ R₁ : ℕ, ∃ ϱb : ℝ,
      10 ≤ M₁ ∧ 21 * T.L ≤ R₁ ∧ RetainedCriticalConfigurationsTheorem hG T.L M₁ R₁ ϱb := by
  obtain ⟨M₁, R₁, ϱb, hM, hR, a₄, B_H, C₆, a₅, B₅, θ, C₅, ha₄, hBH, hC₆, ha₅,
    hB₅, hθ, hC₅, h⟩ := retained_critical_configurations_with_estimates T hG hGc hconn
  refine ⟨M₁, R₁, ϱb, hM, hR, a₄, B_H, C₆, a₅, B₅, ha₄, hBH, hC₆, ha₅, hB₅, ?_⟩
  intro S hSL hM' hR' hϱ hTor U α hα hReg hWide hCut
  obtain ⟨d, hResult, -, -, -, -, -⟩ := h S hSL hM' hR' hϱ hTor U α hα hReg hWide hCut
  exact ⟨d, hResult⟩

end

end CoreLean.WalkLocal
