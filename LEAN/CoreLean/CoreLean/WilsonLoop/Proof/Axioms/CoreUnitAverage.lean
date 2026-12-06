import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.UnitAverageBridge
import CoreLean.WilsonLoop.Core.UnitAverageCovariance
import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.WilsonLoop.Core.UnitAverageLieC
import CoreLean.WilsonLoop.Core.UnitAverageLinearPart
import CoreLean.WilsonLoop.Core.UnitAverageLoops
import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
import CoreLean.WilsonLoop.Core.UnitAverageReal
import CoreLean.WilsonLoop.Core.UnitAverageSubspace
import CoreLean.WilsonLoop.Core.UnitAverageTrivial

/-!
# Axiom guards: CoreUnitAverage

The guards of the average on the unit lattice at one bond of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`): the block average as
upstream's `avgM` and `Q̃ = Q^{pl}(V)` (`Core/UnitAverageBridge.lean`), the analyticity of the
block average and of `F` (`Core/BlockAverageAnalytic.lean`), the loops of a bond of a field near a
gauge transform of the trivial field (`Core/UnitAverageLoops.lean`), the numbers, the norm `‖·‖_c`
and the hypothesis of the lemma (`Core/UnitAverageNearTrivial.lean`), the value `q_c = L⁻⁴` at the
trivial field (`Core/UnitAverageTrivial.lean`), the covariance and locality of `F`, `Q̃` and `q_c`
(`Core/UnitAverageCovariance.lean`), the form of `q_c` near the trivial field
(`Core/UnitAverageLinearPart.lean`), the closed real subspaces which `Q̃`, `C̃` and `q_c` preserve
with `F` (`Core/UnitAverageSubspace.lean`), the reality of `F`, `Q̃`, `C̃` and `q_c`
(`Core/UnitAverageReal.lean`), their statements on `𝔤^c` (`Core/UnitAverageLieC.lean`), and the
parts (i), (ii), (iv) of `lem:unit-average-bond` on `q_c` and `C̃`
(`Core/UnitAverageEstimates.lean`).  The fixed point `D̃` is guarded in
`CoreUnitFixedPoint.lean`.  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.BlockAverageAnalytic` -/

/--
info: 'CoreLean.Config.analyticAt_blockAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_blockAverage_apply

/--
info: 'CoreLean.Config.analyticAt_gauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.analyticAt_gauge_apply

/--
info: 'CoreLean.AverageHolo.analyticAt_moveC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.analyticAt_moveC_apply

/--
info: 'CoreLean.WilsonLoop.analyticAt_unitAvgLog_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_unitAvgLog_apply_comp

/--
info: 'CoreLean.WilsonLoop.analyticOnNhd_unitAvgLog_apply_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticOnNhd_unitAvgLog_apply_of_forall

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_of_forall

/--
info: 'CoreLean.WilsonLoop.analyticAt_fderiv_unitAvgLog_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_fderiv_unitAvgLog_apply_comp

/--
info: 'CoreLean.WilsonLoop.analyticAt_smul_unitQc_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_smul_unitQc_comp

/--
info: 'CoreLean.WilsonLoop.analyticAt_unitC_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_unitC_apply_comp

/--
info: 'CoreLean.AverageHolo.analyticAt_gauge_moveC_one_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.analyticAt_gauge_moveC_one_apply

/-! ### `Core.UnitAverageBridge` -/

/--
info: 'CoreLean.Config.AvgLoopsLtAt.loopsGood' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.AvgLoopsLtAt.loopsGood

/--
info: 'CoreLean.Config.blockAverage_eventuallyEq_avgM' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.blockAverage_eventuallyEq_avgM

/--
info: 'CoreLean.Config.differentiableAt_blockAverage_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.differentiableAt_blockAverage_apply

/--
info: 'CoreLean.Config.differentiableAt_gauge_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.differentiableAt_gauge_apply

/--
info: 'CoreLean.AverageHolo.differentiableAt_moveC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.differentiableAt_moveC_apply

/--
info: 'CoreLean.RelativeAverage.avgRatioLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.avgRatioLog

/--
info: 'CoreLean.RelativeAverage.Qpl_eq_smul_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.Qpl_eq_smul_fderiv

/--
info: 'CoreLean.RelativeAverage.avgRatioLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.avgRatioLog_zero

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eq_avgRatioLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eq_avgRatioLog

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eventuallyEq_avgRatioLog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eventuallyEq_avgRatioLog

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_eq_Qpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_eq_Qpl

/--
info: 'CoreLean.WilsonLoop.unitQc_apply_eq_Qpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_apply_eq_Qpl

/--
info: 'CoreLean.WilsonLoop.differentiableAt_unitAvgLog_apply_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableAt_unitAvgLog_apply_comp

/-! ### `Core.UnitAverageCovariance` -/

/--
info: 'CoreLean.RelativeAverage.AdF_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdF_single

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_congr_config

/--
info: 'CoreLean.WilsonLoop.unitQ_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_congr_config

/--
info: 'CoreLean.WilsonLoop.unitQc_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_congr_config

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_gauge

/--
info: 'CoreLean.WilsonLoop.unitQ_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_gauge

/--
info: 'CoreLean.WilsonLoop.unitQc_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_gauge

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.gauge_apply_eq_moveC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.gauge_apply_eq_moveC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_eq

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_apply_eq

/--
info: 'CoreLean.WilsonLoop.unitC_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_congr_config

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.apply_eq_gauge_moveC_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.apply_eq_gauge_moveC_one

/-! ### `Core.UnitAverageLieC` -/

/--
info: 'CoreLean.Form1.ValuedIn.realPart_add_smul_imaginaryPart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Form1.ValuedIn.realPart_add_smul_imaginaryPart

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lieC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lieC

/-! ### `Core.UnitAverageLinearPart` -/

/--
info: 'CoreLean.WilsonLoop.isNearTrivialWith_moveC_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isNearTrivialWith_moveC_one

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_unitAvgLog_apply_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_unitAvgLog_apply_le_half

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.differentiableOn_unitAvgLog_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.differentiableOn_unitAvgLog_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_moveC_one_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_moveC_one_apply

/--
info: 'CoreLean.WilsonLoop.norm_unitAvgLog_moveC_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitAvgLog_moveC_one_sub_le

/--
info: 'CoreLean.WilsonLoop.smul_unitQc_eq_fderiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.smul_unitQc_eq_fderiv_comp

/--
info: 'CoreLean.WilsonLoop.differentiableAt_unitAvgLog_moveC_one_apply_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableAt_unitAvgLog_moveC_one_apply_zero

/--
info: 'CoreLean.WilsonLoop.norm_smul_unitQc_moveC_one_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_smul_unitQc_moveC_one_sub_le

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.exists_unitQc_eq_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.exists_unitQc_eq_of_lt

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.analyticOnNhd_unitAvgLog_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.analyticOnNhd_unitAvgLog_apply

/-! ### `Core.UnitAverageLoops` -/

/--
info: 'CoreLean.WilsonLoop.norm_expU_mul_expU_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_expU_mul_expU_sub_one_le

/--
info: 'CoreLean.WilsonLoop.norm_moveC_gauge_apply_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_moveC_gauge_apply_sub_one_le

/--
info: 'CoreLean.WilsonLoop.norm_hol_lpathZ_moveC_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_hol_lpathZ_moveC_sub_one_le

/--
info: 'CoreLean.WilsonLoop.avgLoopsLtAt_moveC_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgLoopsLtAt_moveC_of_lt

/-! ### `Core.UnitAverageNearTrivial` -/

/--
info: 'CoreLean.WilsonLoop.unitRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRadius_pos

/--
info: 'CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.twelve_mul_unitConst_mul_unitFixedRadius

/--
info: 'CoreLean.WilsonLoop.blockNorm_eq_norm_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_eq_norm_restrictOn

/--
info: 'CoreLean.WilsonLoop.blockNorm_eq_iSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_eq_iSup

/--
info: 'CoreLean.WilsonLoop.blockNorm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_zero

/--
info: 'CoreLean.WilsonLoop.blockNorm_le_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_le_norm

/--
info: 'CoreLean.WilsonLoop.isOpen_setOf_blockNorm_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOpen_setOf_blockNorm_lt

/--
info: 'CoreLean.WilsonLoop.unitRadius_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRadius_le_one

/--
info: 'CoreLean.WilsonLoop.blockNorm_lt_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_lt_of_mem_ball

/--
info: 'CoreLean.WilsonLoop.blockNorm_eq_supNormOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_eq_supNormOn

/--
info: 'CoreLean.WilsonLoop.blockNorm_add_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_add_le

/--
info: 'CoreLean.WilsonLoop.blockNorm_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_smul

/--
info: 'CoreLean.WilsonLoop.blockNorm_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_neg

/--
info: 'CoreLean.WilsonLoop.blockNorm_sub_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_sub_comm

/--
info: 'CoreLean.WilsonLoop.blockNorm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_nonneg

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.apply_unitCentralBond_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.apply_unitCentralBond_mem

/--
info: 'CoreLean.WilsonLoop.unitRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitRadius_le

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_le_unitRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_le_unitRadius

/--
info: 'CoreLean.WilsonLoop.exp_six_mul_sub_one_lt_of_lt_unitRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exp_six_mul_sub_one_lt_of_lt_unitRadius

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt_moveC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt_moveC

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.avgLoopsLtAt

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq_Qpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_eq_Qpl

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_apply_eq_Qpl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_apply_eq_Qpl

/--
info: 'CoreLean.WilsonLoop.isNearTrivialWith_gauge_moveC_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isNearTrivialWith_gauge_moveC_one

/--
info: 'CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le

/--
info: 'CoreLean.WilsonLoop.natCast_mul_unitRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.natCast_mul_unitRadius_le

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_moveC_gauge_sub_one_le

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_gauge_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_gauge_sub_one_le

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_le_unitRadius_div_32' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_le_unitRadius_div_32

/--
info: 'CoreLean.WilsonLoop.unitFixedRadius_le_unitRadius_div_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedRadius_le_unitRadius_div_two

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_blockAverage_mul_inv_sub_one_le

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_le_unitRadius_div_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_le_unitRadius_div_four

/--
info: 'CoreLean.WilsonLoop.unitFixedRadius_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedRadius_pos

/--
info: 'CoreLean.WilsonLoop.unitConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConst_pos

/--
info: 'CoreLean.WilsonLoop.unitConst_mul_unitFixedRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitConst_mul_unitFixedRadius_le

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_lt_unitRadius_div_four' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_lt_unitRadius_div_four

/--
info: 'CoreLean.WilsonLoop.blockNorm_realPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_realPart_le

/--
info: 'CoreLean.WilsonLoop.blockNorm_imaginaryPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_imaginaryPart_le

/--
info: 'CoreLean.WilsonLoop.convex_setOf_blockNorm_add_smul_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.convex_setOf_blockNorm_add_smul_lt

/--
info: 'CoreLean.WilsonLoop.isOpen_setOf_blockNorm_add_smul_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isOpen_setOf_blockNorm_add_smul_lt

/-! ### `Core.UnitAverageEstimates` -/

/--
info: 'CoreLean.WilsonLoop.exists_unitQc_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_unitQc_eq

/--
info: 'CoreLean.WilsonLoop.isUnit_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isUnit_unitQc

/--
info: 'CoreLean.WilsonLoop.norm_inverse_unitQc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_inverse_unitQc_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC2_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC2_apply_le

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo_lie

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.exists_inverse_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_inverse_unitQc

/--
info: 'CoreLean.WilsonLoop.norm_single_inverse_unitQc_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_single_inverse_unitQc_le

/--
info: 'CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_one

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_gauge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_gauge

/--
info: 'CoreLean.WilsonLoop.norm_unitQ_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitQ_apply_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_sub_le

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitC_apply

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_two

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitC_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitC_apply_zero

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitC_apply_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitC_apply_ball

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_of_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_of_lt

/--
info: 'CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_half' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_half

/--
info: 'CoreLean.WilsonLoop.norm_unitC2_apply_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC2_apply_le_two_mul

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.analyticOnNhd_unitC_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.analyticOnNhd_unitC_apply

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.norm_unitC2_apply_le_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.norm_unitC2_apply_le_of_forall

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo_lieC

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.exists_unitQc_eq_of_lieC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_unitQc_eq_of_lieC

/-! ### `Core.UnitAverageReal` -/

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.apply_mem_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.apply_mem_carrier

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.moveC_apply_mem_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.moveC_apply_mem_carrier

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.blockAverage_moveC_mul_inv_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.blockAverage_moveC_mul_inv_mem

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.eventually_unitAvgLog_smul_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitAvgLog_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.fderiv_unitAvgLog_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQ_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitC_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.unitQc_mapsTo_lie

/-! ### `Core.UnitAverageSubspace` -/

/--
info: 'CoreLean.WilsonLoop.fderiv_unitAvgLog_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fderiv_unitAvgLog_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo

/-! ### `Core.UnitAverageTrivial` -/

/--
info: 'CoreLean.RelativeAverage.BsumL_eq_zero_of_forall_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.BsumL_eq_zero_of_forall_mem

/--
info: 'CoreLean.RelativeAverage.BsumL_stair_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.BsumL_stair_eq_zero

/--
info: 'CoreLean.RelativeAverage.siteL_ofs_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.siteL_ofs_eq_zero

/--
info: 'CoreLean.RelativeAverage.TsumL_single_ofs_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.TsumL_single_ofs_single

/--
info: 'CoreLean.RelativeAverage.hasFDerivAt_avgRatioLog_oneC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.hasFDerivAt_avgRatioLog_oneC

/--
info: 'CoreLean.RelativeAverage.Qpl_oneC_single_ofs_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.Qpl_oneC_single_ofs_single

/--
info: 'CoreLean.WilsonLoop.unitQc_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_one

/--
info: 'CoreLean.RelativeAverage.oneC_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.oneC_eq_one
