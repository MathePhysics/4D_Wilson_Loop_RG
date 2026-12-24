module

public import CoreLean.RetainedVariationalCritical
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! First variations of arbitrary curves in a retained data fibre. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete RetainedGauge LatticeKappa
  RetainedAdmissiblePair RetainedAxialRepresentative BlockFormDirichlet BlockHolonomies ConcretePairing
  WalkLocal Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Q[" S "," U "]" => Qseq S (fun _ => True) (fun W : GLN => LogM (W : Mat)) U

private theorem gauge_one_config {n : ℕ} [NeZero n] (U : Config N n) : U.gauge (fun _ => 1) = U := by
  funext μ x
  simp only [Config.gauge, one_mul, _root_.inv_one, mul_one]

/-- Continuity of the matrix entries of an invertible link curve. -/
theorem continuousAt_link_of_entries (Γ : ℝ → GLN)
    (hC : ContinuousAt (fun t => (Γ t : Mat)) 0) : ContinuousAt Γ 0 := by
  have hI : AnalyticAt ℂ Ring.inverse (Γ 0 : Mat) :=
    analyticAt_inverse (𝕜 := ℂ) (Γ 0)
  have hComp : ContinuousAt (fun t => Ring.inverse (Γ t : Mat)) 0 :=
    hI.continuousAt.comp_of_eq hC rfl
  have hInv : ContinuousAt (fun t => (((Γ t)⁻¹ : GLN) : Mat)) 0 := by
    simpa only [Ring.inverse_unit] using hComp
  have hOp : ContinuousAt (fun t => MulOpposite.op (((Γ t)⁻¹ : GLN) : Mat)) 0 :=
    MulOpposite.continuous_op.continuousAt.comp_of_eq hInv rfl
  exact (Units.isInducing_embedProduct (M := Mat)).continuousAt_iff.2
    (by simpa only [Function.comp_def, Units.embedProduct_apply] using hC.prodMk hOp)

/-- Continuity of the matrix entries of a field curve implies continuity
of the curve in the topology on invertible link configurations. -/
theorem continuousAt_config_of_entries (S : SeqDom) (Γ : ℝ → Cfg[S])
    (hC : ∀ μ x, ContinuousAt (fun t => (Γ t μ x : Mat)) 0) : ContinuousAt Γ 0 :=
  continuousAt_pi.2 fun μ => continuousAt_pi.2 fun x =>
    continuousAt_link_of_entries (fun t => Γ t μ x) (hC μ x)

private theorem derivative_mem_real_form (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    {Y : ℝ → Forms[S]} {A : Forms[S]} (hY₀ : Y 0 = 0) (hD : HasDerivAt Y A 0)
    (hY : ∀ᶠ t : ℝ in 𝓝 0, Y t ∈ realTorusForms S hG) : A ∈ realTorusForms S hG := by
  have hNear := hY.filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
  have hSlope : ∀ᶠ t : ℝ in 𝓝[≠] 0, t⁻¹ • (Y (0 + t) - Y 0) ∈ realTorusForms S hG := by
    filter_upwards [hNear] with t ht
    rw [zero_add, hY₀, sub_zero]
    exact (realTorusForms S hG).smul_mem _ ht
  exact (realTorusForms S hG).isClosed_of_finiteDimensional.mem_of_tendsto hD.tendsto_slope_zero hSlope

private theorem fibre_coordinate_zero_action (S : SeqDom) (G : GaugeGroup N)
    (U W : Cfg[S]) (B Y : Forms[S]) {c₄ C₁ C₂ : ℝ}
    (hU : IsGField G U) (hW : W ∈ DataFibre S G (layerData S U))
    (hB : ∀ μ x, B μ x ∈ G.lie) (hY : ∀ μ x, Y μ x ∈ G.lie)
    (hPairB : AdmissiblePairAt G S U 0 B c₄ C₁ C₂)
    (hPairY : AdmissiblePairAt G S U 0 Y c₄ C₁ C₂)
    (hRaw : W = AverageHolo.moveC U (aC S • B))
    (hMove : W.gauge (axialRepresentative S .mean U W) = AverageHolo.moveC U (aC S • Y))
    (hData : layerData S (W.gauge (axialRepresentative S .mean U W)) = layerData S W)
    (hFibre : constraintChartMove S U Y ∈ DataFibre S G (layerData S U) ↔ relativeAverage S U Y = 0) :
    relativeAverage S U Y = 0 ∧ action W = action (constraintChartMove S U Y) := by
  let v := axialRepresentative S .mean U W
  have hT := hPairB.mean_transports (fun _ _ => G.zero_mem_lie) hB
  have hUT : AxialTransportData G S .mean U := by
    simpa only [smul_zero, RelativeAverage.moveC_zero] using hT.1
  have hWT : AxialTransportData G S .mean W := by
    rw [hRaw]
    simpa only [smul_zero, RelativeAverage.moveC_zero] using hT.2
  have hAx := (retained_axial_representative.{0} G S .mean).representative U W hUT hWT
  have hRawAx : InAxialGauge S .mean U (AverageHolo.moveC U (aC S • Y)) := hMove ▸ hAx.2.2
  have huY := principalAdmissibleTransformation_eq_one_of_axial_move S G U Y hPairY hRawAx
  have hψ : constraintChartMove S U Y = W.gauge v := by
    change (AverageHolo.moveC U (aC S • Y)).gauge
      (principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • Y))) = W.gauge v
    rw [huY, gauge_one_config, ← hMove]
  have hψG := (constraintChartMove_real_axial S G U Y hPairY hU hY).1
  have hψData : layerData S (constraintChartMove S U Y) = layerData S U := by rw [hψ, hData, hW.2]
  exact ⟨hFibre.1 ⟨hψG, hψData⟩, (action_gauge W v).symm.trans (congrArg action hψ).symm⟩

/-- Every differentiable curve in the physical real data fibre has a
real kernel direction and the corresponding first variation of the action. -/
theorem retained_fibre_curve_action_derivative {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), IsGField G U → ∀ α : ℝ, 0 ≤ α → (S.L : ℝ)^2 * α ≤ ε →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j)^2)) →
      ∀ (Γ : ℝ → Cfg[S]), Γ 0 = U →
      (∀ μ x, DifferentiableAt ℝ (fun t => (Γ t μ x : Mat)) 0) →
      (∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S U)) →
      ∃ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) ∧ Q[S,U] A = 0 ∧
        HasDerivAt (fun t : ℝ => action (Γ t)) (pairForm1 (aC S) A (current (aC S) hG U)) 0 := by
  obtain ⟨eF, heF, hFibre⟩ := retained_constraintChart_data_fibre G hGc h hh
  obtain ⟨eM, heM, hZeroChart⟩ := retained_constraintChart_inverse_at_zero G hGc h hh
  obtain ⟨eN, heN, hNearby⟩ := retained_constraintChart_nearby_fields G hGc h hh
  obtain ⟨eR, heR, hRows⟩ := retained_relativeAverage_rows_at_zero G hGc h hh
  obtain ⟨c₄, _, s, C₁, C₂, _, _, hspos, _, _, _, _, _, hPairs⟩ :=
    retained_admissible_pair_small_fields_all_scales G hGc h hh (r₀ := 1) zero_lt_one
  obtain ⟨q, hq, hFine⟩ := retained_fine_field_coordinate G hGc
  let b := min eF (s / 2)
  have hb : 0 < b := lt_min heF (half_pos hspos)
  let ε := min eM (min eN (min eR b))
  refine ⟨ε, lt_min heM (lt_min heN (lt_min heR hb)), ?_⟩
  intro S hS' hRM U hU α hα hαε hP Γ hΓ₀ hΓ hΓFibre
  have hRMreal : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hP' (j : ℕ) (hj : j ≤ S.k) (μ ν : Fin 4) (x : Fine[S]) (_ : μ ≠ ν)
      (hx : LatticePaths.PlaqIn (S.ef ⁻¹' S.Ω j) μ ν x) :
      hs ((plaq U μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k j)^2 := hP j hj μ ν x hx
  have hαb : (S.L : ℝ)^2 * α ≤ b := hαε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hαPair : (S.L : ℝ)^2 * α ≤ s := (hαb.trans (min_le_right _ _)).trans (half_le_self hspos.le)
  have hPair (B : Forms[S]) (hB : ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < b) :
      AdmissiblePairAt G S U 0 B c₄ C₁ C₂ :=
    (hPairs S hS' hRMreal U 0 B α hα hαPair hU hP' fun μ x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hspos).le,
        (hB μ x).le.trans (min_le_right _ _)⟩).1
  let D : Set Forms[S] := {B | ∀ μ x, vectorBlockSpacing S x * ‖B μ x‖ < b}
  have hD : D ∈ 𝓝 (0 : Forms[S]) := by
    refine eventually_all.2 fun μ => eventually_all.2 fun x => ?_
    have hc := ((analyticAt_coord μ x (0 : Forms[S])).continuousAt.norm).const_mul (vectorBlockSpacing S x)
    exact hc.eventually_lt continuousAt_const (by simpa only [Pi.zero_apply, norm_zero, mul_zero] using hb)
  have hΓC : Tendsto Γ (𝓝 0) (𝓝 U) := by
    rw [← hΓ₀]
    exact (continuousAt_config_of_entries S Γ (fun μ x => (hΓ μ x).continuousAt)).tendsto
  have hΓG : Tendsto Γ (𝓝 0) (𝓝[{W : Cfg[S] | IsGField G W}] U) := by
    rw [nhdsWithin, tendsto_inf]
    exact ⟨hΓC, tendsto_principal.2 (hΓFibre.mono fun _ h => h.1)⟩
  let idGauge : Fine[S] → GLN := fun _ => 1
  let B (t : ℝ) := fineFieldCoordinate S U idGauge (Γ t)
  let Y (t : ℝ) := axialChartCoordinate S U (Γ t) idGauge
  have hFineZero (μ : Fin 4) (x : Fine[S]) : ‖aC S • (0 : Forms[S]) μ x‖ < q := by
    simpa only [Pi.zero_apply, smul_zero, norm_zero] using hq
  obtain ⟨hB₀, hFineNear⟩ := hFine S U hU idGauge (fun _ => G.carrier.one_mem) 0 hFineZero
  have hRaw₀ : (AverageHolo.moveC U (aC S • (0 : Forms[S]))).gauge idGauge = U := by
    rw [smul_zero, RelativeAverage.moveC_zero, gauge_one_config]
  have hB₀' : B 0 = 0 := by
    change fineFieldCoordinate S U idGauge (Γ 0) = 0
    simpa only [hRaw₀, hΓ₀] using hB₀
  have hRaw : ∀ᶠ t : ℝ in 𝓝 0,
      B t ∈ D ∧ (∀ μ x, B t μ x ∈ G.lie) ∧ Γ t = AverageHolo.moveC U (aC S • B t) := by
    have h := hFineNear D hD
    rw [hRaw₀] at h
    filter_upwards [hΓG.eventually h] with t ht
    exact ⟨ht.1, ht.2.1, by simpa only [idGauge, gauge_one_config] using ht.2.2⟩
  have hBdiff : DifferentiableAt ℝ B 0 := by
    apply fineFieldCoordinate_differentiableAt S U idGauge Γ 0 hΓ
    intro μ x
    rw [hΓ₀, fineFieldRatio]
    simp only [idGauge, _root_.inv_one, gauge_one_config, mul_inv_cancel, Units.val_one, sub_self, norm_zero, zero_lt_one]
  obtain ⟨hYAt, hYAnalytic⟩ := hZeroChart S hS' hRM U α hα
    (hαε.trans (min_le_left _ _)) hU hP'
  have hId : principalAdmissibleTransformation S .mean U (AverageHolo.moveC U (aC S • (0 : Forms[S]))) = idGauge := by
    rw [smul_zero, RelativeAverage.moveC_zero, principalAdmissibleTransformation_self]
  have hY₀ : Y 0 = 0 := by
    change axialChartCoordinate S U (Γ 0) idGauge = 0
    rw [hΓ₀]
    exact hYAt
  let H (C : Forms[S]) := axialChartCoordinate S U (AverageHolo.moveC U (aC S • C)) idGauge
  have hH : AnalyticAt ℂ H 0 := hYAnalytic
  have hHℝ : AnalyticAt ℝ H 0 := hH.restrictScalars
  have hHD : DifferentiableAt ℝ H (B 0) := by rw [hB₀']; exact hHℝ.differentiableAt
  have hYdiff : DifferentiableAt ℝ Y 0 := by
    have hd : DifferentiableAt ℝ (H ∘ B) 0 := hHD.comp 0 hBdiff
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hRaw] with t ht
    exact congrArg (fun W => axialChartCoordinate S U W idGauge) ht.2.2
  let A := deriv Y 0
  have hYD : HasDerivAt Y A 0 := hYdiff.hasDerivAt
  have hNear₀ (μ : Fin 4) (x : Fine[S]) : vectorBlockSpacing S x * ‖(0 : Forms[S]) μ x‖ < eN := by
    simpa only [Pi.zero_apply, norm_zero, mul_zero] using heN
  have hNearFields := (hNearby S hS' hRM U α hα (hαε.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hU hP' 0 hNear₀ (fun _ _ => G.zero_mem_lie)).2.2 D hD
  rw [constraintChartMove_zero] at hNearFields
  have hYNear := hΓG.eventually hNearFields
  have hYReal : ∀ᶠ t in 𝓝 0, Y t ∈ realTorusForms S hG := by
    filter_upwards [hYNear] with t ht
    change ∀ μ x, Y t μ x ∈ G.lie
    simpa only [Y, hId] using ht.2.1
  have hA : A ∈ realTorusForms S hG := derivative_mem_real_form S hG hY₀ hYD hYReal
  have hPair (B : Forms[S]) (hB : B ∈ D) : AdmissiblePairAt G S U 0 B c₄ C₁ C₂ :=
    (hPairs S hS' hRMreal U 0 B α hα hαPair hU hP' fun μ x =>
      ⟨by simpa only [Pi.zero_apply, norm_zero, mul_zero] using (half_pos hspos).le,
        (hB μ x).le.trans (min_le_right _ _)⟩).1
  have hEventually : ∀ᶠ t : ℝ in 𝓝 0,
      relativeAverage S U (Y t) = 0 ∧ action (Γ t) = action (constraintChartMove S U (Y t)) := by
    filter_upwards [hRaw, hYNear, hΓFibre] with t hRt hNt hFt
    have hYNorm : Y t ∈ D := by simpa only [Y, hId] using hNt.1
    have hYLie : ∀ μ x, Y t μ x ∈ G.lie := by simpa only [Y, hId] using hNt.2.1
    let v := axialRepresentative S .mean U (Γ t)
    have hMove : (Γ t).gauge v = AverageHolo.moveC U (aC S • Y t) := by
      simpa only [Y, v, hId, idGauge, gauge_one_config] using hNt.2.2.1
    have hData : layerData S ((Γ t).gauge v) = layerData S (Γ t) := hNt.2.2.2.2
    have hF := (hFibre S hS' hRM U α hα (hαb.trans (min_le_left _ _)) hU hP').2
      (Y t) (fun μ x => (hYNorm μ x).trans_le (min_le_left _ _)) hYLie
    exact fibre_coordinate_zero_action S G U (Γ t) (B t) (Y t) hU hFt hRt.2.1 hYLie
      (hPair (B t) hRt.1) (hPair (Y t) hYNorm) hRt.2.2 hMove hData hF
  have hR := hRows S hS' hRM U α hα (hαε.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))) hU hP'
  have hX := (relativeAverage_expansion_at_zero_of_rows S U (fun c => (hR c).1) (fun c => (hR c).2)).2
  have hXD := (hX.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 hYD hY₀.symm
  have hXzero : HasDerivAt (fun t => relativeAverage S U (Y t)) (0 : LBond S → Mat) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : LBond S → Mat)).congr_of_eventuallyEq (hEventually.mono fun _ ht => ht.1)
  have hQ : Q[S,U] A = 0 := hXD.unique hXzero
  have hUcomplex (μ : Fin 4) (x : Fine[S]) : U μ x ∈ G.complexified :=
    AverageHolo.carrier_le_complexified G hGc hconn (hU μ x)
  have hAction := constraintChartMove_action_curve S hG U hUcomplex A
    (fun μ x => G.lie_subset_lieC (hA μ x)) Y hY₀ hYD
  exact ⟨A, hA, hQ, hAction.congr_of_eventuallyEq (hEventually.mono fun _ ht => ht.2)⟩

/-- Stationarity of the action along continuously differentiable curves in
the physical real data fibre through the reference field. -/
def StationaryInDataFibre (S : SeqDom) (G : GaugeGroup N) (U : Cfg[S]) : Prop :=
  ∀ (Γ : ℝ → Cfg[S]), Γ 0 = U →
    (∀ μ x, ContDiffAt ℝ 1 (fun t => (Γ t μ x : Mat)) 0) →
    (∀ᶠ t : ℝ in 𝓝 0, Γ t ∈ DataFibre S G (layerData S U)) →
    deriv (fun t : ℝ => action (Γ t)) 0 = 0

/-- On the retained torus, the physical criticality predicate is equivalent
to stationarity in the real data fibre, under the plaquette-only smallness bound. -/
theorem retained_critical_torus_iff_stationary {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ (U : Cfg[S]), IsGField G U → ∀ α : ℝ, 0 ≤ α → α ≤ ε →
      (∀ j ≤ S.k, PlaqBoundHS U (S.toDomSeq.Ω j) (α * (a0 S / sp S.L S.k j)^2)) →
      (CriticalField S hG U ↔ StationaryInDataFibre S G U) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp [h]; omega
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨eK, heK, hKernel⟩ := retained_kernel_variation_curve hG hGc hconn L hL
  obtain ⟨eC, heC, hCurves⟩ := retained_fibre_curve_action_derivative hG hGc hconn h hh
  let ε := min eK (eC / (L : ℝ)^2)
  refine ⟨ε, lt_min heK (div_pos heC (pow_pos hLpos 2)), ?_⟩
  intro S hSL hRM U hU α hα hαε hP
  have hS' : hS S = h := by simp only [hS, hSL, h]
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  have hSmall : (S.L : ℝ)^2 * α ≤ eC := by
    rw [hSL, mul_comm]
    exact (le_div_iff₀ (pow_pos hLpos 2)).mp (hαε.trans (min_le_right _ _))
  constructor
  · intro hCrit Γ hΓ₀ hΓ hFibre
    obtain ⟨A, hA, hQ, hDeriv⟩ := hCurves S hS' hRM₂ U hU α hα hSmall hP Γ hΓ₀
      (fun μ x => (hΓ μ x).differentiableAt (by decide)) hFibre
    exact hDeriv.deriv.trans (hCrit A hA hQ)
  · intro hStat A hA hQ
    obtain ⟨Γ, hΓ₀, hΓ, hFibre, hDeriv⟩ :=
      hKernel S hSL hRM U hU α hα (hαε.trans (min_le_left _ _)) hP A hA hQ
    exact hDeriv.deriv.symm.trans (hStat Γ hΓ₀ (fun μ x => (hΓ μ x).contDiffAt) hFibre)

end

end CoreLean.RetainedVariational
