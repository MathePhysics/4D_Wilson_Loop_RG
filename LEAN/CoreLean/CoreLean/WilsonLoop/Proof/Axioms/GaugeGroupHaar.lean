import CoreLean.WilsonLoop.GaugeGroup.AdaptedChart
import CoreLean.WilsonLoop.GaugeGroup.HaarDensity
import CoreLean.WilsonLoop.GaugeGroup.HaarDensityGroupLaw

/-!
# Axiom guards: the Haar measure in coordinates (`GaugeGroup/HaarDensity*.lean`, `AdaptedChart`)

`#guard_msgs` checks of `#print axioms` for the density `σ` of the Haar measure of the gauge group
in exponential coordinates (`lem:haar-density`, `eq:haar-density`), its invariance under the right
translations `e^{iX} ↦ e^{iX} e^{iY}` (`GaugeGroup/HaarDensityGroupLaw.lean`), the bridge from
`GaugeGroup.LieSpace` to upstream's copy `RetainedUnit.lieSub` of `𝔤`, and the Haar measure in
coordinates adapted to a map (the proof of `thm:fluctuation-coordinates`(iii)).  The guards are
grouped by the module which declares the result; each fails the build if the list of axioms of
the declaration changes.
-/

/-! ### `GaugeGroup.AdaptedChart` -/

/--
info: 'CoreLean.WilsonLoop.continuousAt_adaptedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_adaptedMap

/--
info: 'CoreLean.WilsonLoop.chartJacobian_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartJacobian_nonneg

/--
info: 'CoreLean.WilsonLoop.measurable_det_of_continuousOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_det_of_continuousOn

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.injOn

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.measurableSet_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.measurableSet_image

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.norm_val_lt_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.norm_val_lt_pi

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.adaptedMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.adaptedMap_eq

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.piSumSplit_symm_mem_image_adaptedMap_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.piSumSplit_symm_mem_image_adaptedMap_iff

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.injOn_adaptedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.injOn_adaptedMap

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.measurable_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.measurable_abs_det

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.lintegral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.lintegral_eq

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.aemeasurable_chartJacobian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.aemeasurable_chartJacobian

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.map_withDensity_chartJacobian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.map_withDensity_chartJacobian

/--
info: 'CoreLean.WilsonLoop.IsAdaptedChart.integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsAdaptedChart.integral_eq

/-! ### `GaugeGroup.HaarDensity` -/

/--
info: 'CoreLean.GaugeGroup.LieSpace.equivLieSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.equivLieSub

/--
info: 'CoreLean.GaugeGroup.LieSpace.coe_equivLieSub_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.coe_equivLieSub_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_equivLieSub_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_equivLieSub_symm_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.norm_equivLieSub_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.norm_equivLieSub_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.preimage_equivLieSub_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.preimage_equivLieSub_ball

/--
info: 'CoreLean.GaugeGroup.LieSpace.chartG_equivLieSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.chartG_equivLieSub

/--
info: 'CoreLean.GaugeGroup.LieSpace.measurableEmbedding_equivLieSub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.measurableEmbedding_equivLieSub

/--
info: 'CoreLean.GaugeGroup.LieSpace.preimage_equivLieSub_ballL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.preimage_equivLieSub_ballL

/--
info: 'CoreLean.GaugeGroup.LieSpace.isometryHS' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.isometryHS

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_isometryHS_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_isometryHS_apply

/--
info: 'CoreLean.GaugeGroup.LieSpace.measurePreserving_equivLieSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.measurePreserving_equivLieSub

/--
info: 'CoreLean.RetainedUnit.hsInner_eq_traceForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.hsInner_eq_traceForm

/--
info: 'CoreLean.WilsonLoop.chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartBall

/--
info: 'CoreLean.WilsonLoop.mem_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_chartBall

/--
info: 'CoreLean.WilsonLoop.isOpen_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOpen_chartBall

/--
info: 'CoreLean.WilsonLoop.measurableSet_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurableSet_chartBall

/--
info: 'CoreLean.WilsonLoop.zero_mem_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.zero_mem_chartBall

/--
info: 'CoreLean.WilsonLoop.neg_mem_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.neg_mem_chartBall

/--
info: 'CoreLean.WilsonLoop.injOn_expChart_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.injOn_expChart_chartBall

/--
info: 'CoreLean.WilsonLoop.measurableEmbedding_expChart_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurableEmbedding_expChart_chartBall

/--
info: 'CoreLean.WilsonLoop.mapsTo_phiAd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mapsTo_phiAd

/--
info: 'CoreLean.WilsonLoop.haarChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart

/--
info: 'CoreLean.WilsonLoop.haarChart_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart_R

/--
info: 'CoreLean.WilsonLoop.haarChart_phi_equivLieSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart_phi_equivLieSub

/--
info: 'CoreLean.WilsonLoop.preimage_equivLieSub_haarChart_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.preimage_equivLieSub_haarChart_ball

/--
info: 'CoreLean.WilsonLoop.image_expChart_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.image_expChart_chartBall

/--
info: 'CoreLean.WilsonLoop.isOpen_image_expChart_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOpen_image_expChart_chartBall

/--
info: 'CoreLean.WilsonLoop.haarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity

/--
info: 'CoreLean.WilsonLoop.haarDensityZero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensityZero

/--
info: 'CoreLean.WilsonLoop.haarDensityZero_def' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensityZero_def

/--
info: 'CoreLean.WilsonLoop.haarDensity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_nonneg

/--
info: 'CoreLean.WilsonLoop.continuousOn_haarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_haarDensity

/--
info: 'CoreLean.WilsonLoop.haarDensity_eq_zero_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_eq_zero_of_notMem

/--
info: 'CoreLean.WilsonLoop.measurable_haarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_haarDensity

/--
info: 'CoreLean.WilsonLoop.haarDensityZero_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensityZero_pos

/--
info: 'CoreLean.WilsonLoop.dens_equivLieSub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.dens_equivLieSub

/--
info: 'CoreLean.WilsonLoop.setLIntegral_image_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.setLIntegral_image_chartBall

/--
info: 'CoreLean.WilsonLoop.chartHaar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartHaar

/--
info: 'CoreLean.WilsonLoop.map_equivLieSub_chartHaar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.map_equivLieSub_chartHaar

/--
info: 'CoreLean.WilsonLoop.measurableSet_image_expChart_chartBall_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurableSet_image_expChart_chartBall_inter

/--
info: 'CoreLean.WilsonLoop.chartHaar_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartHaar_apply

/--
info: 'CoreLean.WilsonLoop.map_comap_expChart_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.map_comap_expChart_chartBall

/--
info: 'CoreLean.WilsonLoop.chartHaar_eq_withDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartHaar_eq_withDensity

/--
info: 'CoreLean.WilsonLoop.integral_eq_setIntegral_haarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_eq_setIntegral_haarDensity

/--
info: 'CoreLean.WilsonLoop.haarDensity_ae_eq_rnDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_ae_eq_rnDeriv

/--
info: 'CoreLean.WilsonLoop.eqOn_haarDensity_of_integral_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eqOn_haarDensity_of_integral_eq

/--
info: 'CoreLean.WilsonLoop.haarDensity_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_neg

/--
info: 'CoreLean.WilsonLoop.haarDensity_eq_retainedUnit_haarDensity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_eq_retainedUnit_haarDensity

/--
info: 'CoreLean.WilsonLoop.haarDensity_eq_mul_abs_det' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_eq_mul_abs_det

/--
info: 'CoreLean.WilsonLoop.norm_val_lt_pi_of_mem_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_val_lt_pi_of_mem_chartBall

/--
info: 'CoreLean.WilsonLoop.chartBall_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartBall_subset

/--
info: 'CoreLean.WilsonLoop.expChart_mem_haarChart_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.expChart_mem_haarChart_U

/--
info: 'CoreLean.WilsonLoop.haarChart_log_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart_log_eq

/--
info: 'CoreLean.WilsonLoop.haarChart_Lg_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart_Lg_apply

/--
info: 'CoreLean.WilsonLoop.haarChart_T_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarChart_T_eq

/--
info: 'CoreLean.WilsonLoop.setLIntegral_pi_image_chartBall' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.setLIntegral_pi_image_chartBall

/--
info: 'CoreLean.WilsonLoop.norm_equivLieSub_lt_haarChart_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_equivLieSub_lt_haarChart_R

/--
info: 'CoreLean.WilsonLoop.haarDensity_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_pos

/--
info: 'CoreLean.GaugeGroup.LieSpace.val_hsOrthonormalBasis' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.val_hsOrthonormalBasis

/-! ### `GaugeGroup.HaarDensityGroupLaw` -/

/--
info: 'CoreLean.GaugeGroup.LieSpace.chartMul_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.GaugeGroup.LieSpace.chartMul_zero

/--
info: 'CoreLean.WilsonLoop.eventually_expChart_mul_mem_haarChart_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventually_expChart_mul_mem_haarChart_U

/--
info: 'CoreLean.WilsonLoop.eventually_expChart_chartMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eventually_expChart_chartMul

/--
info: 'CoreLean.WilsonLoop.chartMul_eventuallyEq_haarChart_Ψ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartMul_eventuallyEq_haarChart_Ψ

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_chartMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_chartMul

/--
info: 'CoreLean.WilsonLoop.differentiableAt_chartMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableAt_chartMul

/--
info: 'CoreLean.WilsonLoop.haarDensity_mul_abs_det_fderiv_chartMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.haarDensity_mul_abs_det_fderiv_chartMul
