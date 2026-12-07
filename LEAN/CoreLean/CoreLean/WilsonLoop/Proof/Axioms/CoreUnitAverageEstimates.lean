import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.WilsonLoop.Core.UnitAverageNearTrivial
import CoreLean.WilsonLoop.Core.UnitAverageTrivial

/-!
# Axiom guards: the estimates of the average on the unit lattice at one bond

The guards of `lem:unit-average-bond` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) near
the trivial field: the numbers, the norm `‖·‖_c` and the hypothesis of the lemma
(`Core/UnitAverageNearTrivial.lean`), the value `q_c = L⁻⁴` at the trivial field
(`Core/UnitAverageTrivial.lean`), and the parts (i), (ii), (iv) of the lemma on `q_c` and `C̃`
(`Core/UnitAverageEstimates.lean`).  The rest of the average on the unit lattice is guarded in
`CoreUnitAverage.lean`.  The guards are grouped by the module which declares the result; each
fails the build if the list of axioms of the declaration changes.
-/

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

/--
info: 'CoreLean.WilsonLoop.two_mul_unitNearRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.two_mul_unitNearRadius_le

/--
info: 'CoreLean.WilsonLoop.natCast_mul_unitNearRadius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.natCast_mul_unitNearRadius_le

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_le_div_64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_le_div_64

/--
info: 'CoreLean.WilsonLoop.three_mul_unitFixedRadius_le_unitNearRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.three_mul_unitFixedRadius_le_unitNearRadius

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.congr_config' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.congr_config

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.mono

/--
info: 'CoreLean.WilsonLoop.IsNearTrivialWith.move' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsNearTrivialWith.move

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_nonneg

/--
info: 'CoreLean.WilsonLoop.unitNearRadius_le_two_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitNearRadius_le_two_mul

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

/--
info: 'CoreLean.RelativeAverage.hasFDerivAt_unitLog_oneC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RelativeAverage.hasFDerivAt_unitLog_oneC
