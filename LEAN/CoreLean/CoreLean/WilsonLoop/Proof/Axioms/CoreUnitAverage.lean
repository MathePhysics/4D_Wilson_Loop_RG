import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
import CoreLean.WilsonLoop.Core.UnitAverage
import CoreLean.WilsonLoop.Core.UnitAverageBridge
import CoreLean.WilsonLoop.Core.UnitAverageCovariance
import CoreLean.WilsonLoop.Core.UnitAverageLinearPart
import CoreLean.WilsonLoop.Core.UnitAverageLoops

/-!
# Axiom guards: CoreUnitAverage

The guards of the average on the unit lattice at one bond of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:unit-average-bond`): when `F` vanishes
(`Core/UnitAverage.lean`), the block average as upstream's `avgM` and `Q̃ = Q^{pl}(V)`
(`Core/UnitAverageBridge.lean`), the analyticity of the
block average and of `F` (`Core/BlockAverageAnalytic.lean`), the loops of a bond of a field near a
gauge transform of the trivial field (`Core/UnitAverageLoops.lean`), the covariance and locality of
`F`, `Q̃`, `q_c`, `h` and `C` (`Core/UnitAverageCovariance.lean`), and the form of `q_c` near the
trivial field (`Core/UnitAverageLinearPart.lean`).  The numbers, the norm `‖·‖_c`, the hypothesis
of the lemma, the value `q_c = L⁻⁴` at the trivial field and the parts (i), (ii), (iv) of
`lem:unit-average-bond` are guarded in `CoreUnitAverageEstimates.lean`.  The closed real
subspaces which `F`, `Q̃`, `C̃` and `q_c` preserve, the reality of these objects and their
statements on `𝔤^c` are guarded in `CoreUnitAverageReal.lean`, the fixed point `D̃` in
`CoreUnitFixedPoint.lean`, and the bridge to upstream's `BondHyp`, `Ct`, `qc` and `Dt` in
`CoreUnitBondBridge.lean`.  The guards are grouped by the module which declares the result; each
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

/--
info: 'CoreLean.WilsonLoop.analyticAt_unitAvgLog_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.analyticAt_unitAvgLog_apply_zero

/--
info: 'CoreLean.WilsonLoop.differentiableAt_unitAvgLog_apply_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableAt_unitAvgLog_apply_zero

/-! ### `Core.UnitAverage` -/

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eq_zero_iff

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eq_add

/--
info: 'CoreLean.WilsonLoop.unitProj_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_apply

/--
info: 'CoreLean.WilsonLoop.unitH_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_congr

/--
info: 'CoreLean.WilsonLoop.unitProj_unitH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_unitH

/--
info: 'CoreLean.WilsonLoop.unitProj_eq_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_eq_self

/--
info: 'CoreLean.WilsonLoop.eq_unitH_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eq_unitH_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitProj_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_congr

/--
info: 'CoreLean.WilsonLoop.fderiv_unitAvgLog_zero_comp_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fderiv_unitAvgLog_zero_comp_single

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
info: 'CoreLean.RelativeAverage.Qpl_eq_smul_fderiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.Qpl_eq_smul_fderiv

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

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eq_unitLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eq_unitLog

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_apply_eventuallyEq_unitLog' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_apply_eventuallyEq_unitLog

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

/--
info: 'CoreLean.WilsonLoop.unitH_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_congr_config

/--
info: 'CoreLean.WilsonLoop.unitProj_congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_congr_config

/--
info: 'CoreLean.RelativeAverage.AdFCLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdFCLE

/--
info: 'CoreLean.RelativeAverage.AdFCLE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdFCLE_apply

/--
info: 'CoreLean.RelativeAverage.AdFCLE_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdFCLE_symm_apply

/--
info: 'CoreLean.AdCLE_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AdCLE_apply

/--
info: 'CoreLean.AdCLE_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AdCLE_symm_apply

/--
info: 'CoreLean.coe_AdCLE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.coe_AdCLE

/--
info: 'CoreLean.RelativeAverage.AdF_eq_AdF1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdF_eq_AdF1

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

/--
info: 'CoreLean.WilsonLoop.eval_comp_smul_unitQ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.eval_comp_smul_unitQ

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

/--
info: 'CoreLean.RelativeAverage.AdF_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.AdF_zero
