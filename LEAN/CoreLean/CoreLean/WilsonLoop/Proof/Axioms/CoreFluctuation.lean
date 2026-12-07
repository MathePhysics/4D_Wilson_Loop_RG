import CoreLean.WilsonLoop.Core.CentralJacobian
import CoreLean.WilsonLoop.Core.CoordinateSetting
import CoreLean.WilsonLoop.Core.FluctuationChart
import CoreLean.WilsonLoop.Core.FluctuationCoordinates
import CoreLean.WilsonLoop.Core.FluctuationJacobian
import CoreLean.WilsonLoop.Core.LieForm
import CoreLean.WilsonLoop.Core.StepWeights

/-!
# Axiom guards: the fluctuation field of a step

The results on the fluctuation field of a step of the Core (`sec:fluctuation-field`): the setting of
the coordinates and the linearising transformation (`def:coordinate-setting`,
`prop:unit-linearising`), the functions on sets of bonds with values in `𝔤` (`Core/LieForm.lean`),
the coordinates of the fluctuation (`thm:fluctuation-coordinates`(i), (ii)) and their Jacobian
(`thm:fluctuation-coordinates`(iii), with the factor `det(I - q⁻¹K_c)` of the central bonds,
`Core/CentralJacobian.lean`, `Core/FluctuationJacobian.lean`), and the gauge fixing in the
blocks (`def:gauge-fixing`, `lem:gauge-fixing`, the weights of `def:step-weights`).  The results
resting on the parts of `lem:unit-average-bond` stated with a `sorry` in
`Core/UnitAverageEstimates.lean` and `Core/UnitAverageFixedPoint.lean` record `sorryAx`.  The
density of the Haar measure (`lem:haar-density`) is guarded with the gauge group, in
`Proof/Axioms/GaugeGroupHaar.lean`.  The guards are grouped by the module which declares the result;
each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.CentralJacobian` -/

/--
info: 'CoreLean.WilsonLoop.unitCentralDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralDeriv_apply

/--
info: 'CoreLean.WilsonLoop.fderiv_unitD_apply_single_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fderiv_unitD_apply_single_of_ne

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.hasFDerivAt_unitH_unitD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.hasFDerivAt_unitH_unitD

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.differentiableAt_unitAvgLog_unitLinearising' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.differentiableAt_unitAvgLog_unitLinearising

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.fderiv_unitAvgLog_comp_id_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.fderiv_unitAvgLog_comp_id_sub

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitCentralDeriv_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitCentralDeriv_apply_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_inverse_unitQc_unitCentralDeriv_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_inverse_unitQc_unitCentralDeriv_apply_le

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_proj_comp_add_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_proj_comp_add_single

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_proj_unitAvgLog_single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_proj_unitAvgLog_single_zero

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.mapsTo_unitCentralDeriv_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.mapsTo_unitCentralDeriv_lie

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.mapsTo_inverse_unitQc_unitCentralDeriv_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.mapsTo_inverse_unitQc_unitCentralDeriv_lie

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.centralLinearisingDet_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.centralLinearisingDet_pos

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.det_compress_mul_centralLinearisingDet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.det_compress_mul_centralLinearisingDet

/-! ### `Core.CoordinateSetting` -/

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_starBonds

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.starBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.starBonds_subset

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_fine_or_mem_fixedBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_fine_or_mem_fixedBonds

/--
info: 'CoreLean.WilsonLoop.unitH_apply_of_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_of_mem_bondsIn

/--
info: 'CoreLean.WilsonLoop.unitC_sub_unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_sub_unitH_apply

/--
info: 'CoreLean.WilsonLoop.unitD_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitLinearising_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitLinearising_apply

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitQ_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitQ_apply_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_unitC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le_unitFixedRadius' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le_unitFixedRadius

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitD_apply_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_of_unitC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitD_apply_eq_of_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.differentiableOn_unitD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.differentiableOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitH_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitH_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitQ_unitLinearising_add_unitC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitQ_unitLinearising_add_unitC

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.injOn_unitLinearising' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.injOn_unitLinearising

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.exists_unitLinearising_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.exists_unitLinearising_eq

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.bondEquiv_inl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.bondEquiv_inl

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.bondEquiv_inr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.bondEquiv_inr

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.bondSplit_apply_fst' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.bondSplit_apply_fst

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.bondSplit_apply_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.bondSplit_apply_snd

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.bondSplit_symm_apply_bondEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.bondSplit_symm_apply_bondEquiv

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.isUnit_unitQc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.isUnit_unitQc

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitProj_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitProj_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_sub_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_sub_le_div_six' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_sub_le_div_six

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitLinearising_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.eq_unitLinearising_add_unitH_unitC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.eq_unitLinearising_add_unitH_unitC

/-! ### `Core.FluctuationChart` -/

/--
info: 'CoreLean.WilsonLoop.proj_comp_averageChartDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.proj_comp_averageChartDeriv

/--
info: 'CoreLean.WilsonLoop.continuousAt_averageChartDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_averageChartDeriv

/--
info: 'CoreLean.WilsonLoop.continuousAt_glueAverage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousAt_glueAverage

/--
info: 'CoreLean.WilsonLoop.avgLoopsLtAt_glue_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.avgLoopsLtAt_glue_fluctCoord

/--
info: 'CoreLean.WilsonLoop.continuousOn_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.continuousOn_fluctCoord

/--
info: 'CoreLean.WilsonLoop.det_kappaBlock_averageChartDeriv_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.det_kappaBlock_averageChartDeriv_ne_zero

/--
info: 'CoreLean.WilsonLoop.isAdaptedChart_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isAdaptedChart_fluctCoord

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_glueAverage_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_glueAverage_chart

/--
info: 'CoreLean.WilsonLoop.kappaBlock_averageChartDeriv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.kappaBlock_averageChartDeriv_apply

/--
info: 'CoreLean.WilsonLoop.kappaBlock_averageChartDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.kappaBlock_averageChartDeriv

/--
info: 'CoreLean.WilsonLoop.det_kappaBlock_averageChartDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.det_kappaBlock_averageChartDeriv

/--
info: 'CoreLean.WilsonLoop.isRealUnitAverage_glue_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isRealUnitAverage_glue_fluctCoord

/-! ### `Core.FluctuationCoordinates` -/

/--
info: 'CoreLean.WilsonLoop.fluctCoord_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctCoord_apply

/--
info: 'CoreLean.WilsonLoop.linearisedForm_apply_of_mem_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.linearisedForm_apply_of_mem_starBonds

/--
info: 'CoreLean.WilsonLoop.linearisedField_apply_of_mem_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.linearisedField_apply_of_mem_starBonds

/--
info: 'CoreLean.WilsonLoop.fluctCoord_apply_of_mem_starBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.fluctCoord_apply_of_mem_starBonds

/--
info: 'CoreLean.WilsonLoop.coarseAverage_glue_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.coarseAverage_glue_fluctCoord

/--
info: 'CoreLean.WilsonLoop.injOn_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.injOn_fluctCoord

/--
info: 'CoreLean.WilsonLoop.exists_fluctCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_fluctCoord_eq

/--
info: 'CoreLean.WilsonLoop.linearisedForm_apply_of_notMem_fine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.linearisedForm_apply_of_notMem_fine

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.norm_linearisedForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.norm_linearisedForm_le

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitAvgLog_linearisedForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitAvgLog_linearisedForm

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.blockAverage_glue_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.blockAverage_glue_eq_iff

/--
info: 'CoreLean.WilsonLoop.linearisedField_eq_lieRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.linearisedField_eq_lieRestrict

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitAvgLog_unitLinearising' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitAvgLog_unitLinearising

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.unitProj_lieForm_lieRestrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.unitProj_lieForm_lieRestrict

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.linearisedForm_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.linearisedForm_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.lieForm_linearisedField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.lieForm_linearisedField

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.norm_lieForm_linearisedField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.norm_lieForm_linearisedField_le

/--
info: 'CoreLean.WilsonLoop.IsRealCoordinateSetting.add_unitH_unitC_apply_mem_lie' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsRealCoordinateSetting.add_unitH_unitC_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.toConfig_glue_apply_eq_moveC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.toConfig_glue_apply_eq_moveC

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.norm_lieForm_linearisedField_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.norm_lieForm_linearisedField_le

/--
info: 'CoreLean.WilsonLoop.GField.toConfig_glue_expChartAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.GField.toConfig_glue_expChartAt

/--
info: 'CoreLean.WilsonLoop.lt_log_two_of_mul_le_unitFixedRadius' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lt_log_two_of_mul_le_unitFixedRadius

/-! ### `Core.FluctuationJacobian` -/

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.prod_fine_eq_prod_starBonds_mul_prod_coarse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.prod_fine_eq_prod_starBonds_mul_prod_coarse

/--
info: 'CoreLean.WilsonLoop.IsCoordinateSetting.linearisingDet_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsCoordinateSetting.linearisingDet_eq_prod

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.linearisedField_mem_chartBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.linearisedField_mem_chartBall

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.centralLinearisingDet_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.centralLinearisingDet_pos

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.eventuallyEq_proj_unitAvgLog_comp_chartMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.eventuallyEq_proj_unitAvgLog_comp_chartMul

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.unitQcLie_glue_fluctCoord_eq_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.unitQcLie_glue_fluctCoord_eq_comp

/--
info: 'CoreLean.WilsonLoop.IsReferenceFamily.abs_det_unitQcLie_glue_fluctCoord_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.IsReferenceFamily.abs_det_unitQcLie_glue_fluctCoord_mul

/--
info: 'CoreLean.WilsonLoop.chartJacobian_eq_fluctJacobian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.chartJacobian_eq_fluctJacobian

/--
info: 'CoreLean.WilsonLoop.integral_eq_integral_fluctCoord' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.integral_eq_integral_fluctCoord

/-! ### `Core.LieForm` -/

/--
info: 'CoreLean.WilsonLoop.lieForm_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_apply_of_mem

/--
info: 'CoreLean.WilsonLoop.lieForm_apply_of_notMem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_apply_of_notMem

/--
info: 'CoreLean.WilsonLoop.lieForm_apply_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_apply_mem

/--
info: 'CoreLean.WilsonLoop.norm_val_le_norm_lieForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_val_le_norm_lieForm

/--
info: 'CoreLean.WilsonLoop.norm_lieForm_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_lieForm_le_iff

/--
info: 'CoreLean.WilsonLoop.lieForm_eq_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_eq_sum

/--
info: 'CoreLean.WilsonLoop.lieForm_bondSplit_symm_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_bondSplit_symm_zero

/--
info: 'CoreLean.WilsonLoop.unitProj_lieForm_apply_of_notMem_fine' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_lieForm_apply_of_notMem_fine

/--
info: 'CoreLean.WilsonLoop.lieRestrict_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieRestrict_apply

/--
info: 'CoreLean.WilsonLoop.val_lieRestrict_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.val_lieRestrict_apply_of_mem

/--
info: 'CoreLean.WilsonLoop.lieRestrict_lieForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieRestrict_lieForm

/--
info: 'CoreLean.WilsonLoop.lieForm_lieRestrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_lieRestrict

/--
info: 'CoreLean.WilsonLoop.lieRestrict_unitProj_lieForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieRestrict_unitProj_lieForm

/--
info: 'CoreLean.WilsonLoop.compressForms_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.compressForms_apply

/--
info: 'CoreLean.WilsonLoop.val_compressForms_apply_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.val_compressForms_apply_of_mem

/--
info: 'CoreLean.WilsonLoop.lieForm_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_single

/--
info: 'CoreLean.WilsonLoop.lieForm_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_injective

/--
info: 'CoreLean.WilsonLoop.lieAd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieAd

/--
info: 'CoreLean.WilsonLoop.lieAd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieAd_apply

/--
info: 'CoreLean.WilsonLoop.val_lieAd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.val_lieAd_apply

/--
info: 'CoreLean.WilsonLoop.lieForm_lieAd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.lieForm_lieAd

/-! ### `Core.StepWeights` -/

/--
info: 'CoreLean.WilsonLoop.Scales.mem_offCentrePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_offCentrePoints

/--
info: 'CoreLean.WilsonLoop.Scales.mem_offCentrePoints_iff_mem_refine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_offCentrePoints_iff_mem_refine

/--
info: 'CoreLean.WilsonLoop.Scales.blockCentre_notMem_offCentrePoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.blockCentre_notMem_offCentrePoints

/--
info: 'CoreLean.WilsonLoop.Scales.offCentrePoints_eq_biUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.offCentrePoints_eq_biUnion

/--
info: 'CoreLean.WilsonLoop.Scales.card_offCentrePoints' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.card_offCentrePoints

/--
info: 'CoreLean.WilsonLoop.Scales.extendOne_apply_coe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.extendOne_apply_coe

/--
info: 'CoreLean.WilsonLoop.Scales.extendOne_blockCentre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.extendOne_blockCentre

/--
info: 'CoreLean.WilsonLoop.TransportRule.transport_gauge_extendOne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.transport_gauge_extendOne

/--
info: 'CoreLean.WilsonLoop.TransportRule.integral_axialCutoff_mul_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.TransportRule.integral_axialCutoff_mul_exp
