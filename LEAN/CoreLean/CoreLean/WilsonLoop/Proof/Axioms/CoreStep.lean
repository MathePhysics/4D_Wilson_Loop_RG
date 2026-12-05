import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Core.StepSetting
import CoreLean.WilsonLoop.Core.UnitAverage
import CoreLean.WilsonLoop.Core.UnitAverageBridge
import CoreLean.WilsonLoop.Core.UnitAverageEstimates
import CoreLean.WilsonLoop.Core.UnitAverageLoops

/-!
# Axiom guards: CoreStep

The guards of the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`): the central bonds and the bonds `𝖻^*(𝒪)` (`Core/StepSetting.lean`), and the
average on the unit lattice `Q̃`, `C̃`, `q_c`, `h`, `C` with their algebraic identities
(`Core/UnitAverage.lean`), the block average as upstream's `avgM` and `Q̃ = Q^{pl}(V)`
(`Core/UnitAverageBridge.lean`), the loops of a bond of a field near a gauge transform of the
trivial field (`Core/UnitAverageLoops.lean`), the fixed point `D̃` and the parts of
`lem:unit-average-bond`, stated with a `sorry`, whose guards record `sorryAx` (directly or through
the results they are proved from) (`Core/UnitAverageEstimates.lean`), and the field `V^{(n)}` about
which a step expands (`Core/StepBackground.lean`).  The guards are grouped by the module which
declares the result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.StepBackground` -/

/--
info: 'CoreLean.WilsonLoop.isGaugeField_evaluationConfig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isGaugeField_evaluationConfig

/--
info: 'CoreLean.WilsonLoop.measurable_evaluationField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.measurable_evaluationField

/-! ### `Core.StepSetting` -/

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_eq' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_eq

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_apply' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_apply

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockIdx_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_injective

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_injective

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_snd

/--
info: 'CoreLean.WilsonLoop.Scales.fineBond_centralBondAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.fineBond_centralBondAt

/--
info: 'CoreLean.WilsonLoop.Scales.mem_stepStarBonds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.mem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_subset

/--
info: 'CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.centralBondAt_notMem_stepStarBonds

/--
info: 'CoreLean.WilsonLoop.Scales.stepStarBonds_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.stepStarBonds_empty

/--
info: 'CoreLean.WilsonLoop.Scales.starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.starBonds_succ

/--
info: 'CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.Scales.preimage_fineBond_starBonds_succ

/-! ### `Core.UnitAverage` -/

/--
info: 'CoreLean.AverageHolo.moveC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AverageHolo.moveC_zero

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_eq_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_eq_add

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_zero

/--
info: 'CoreLean.WilsonLoop.unitC_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_zero

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitC_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitC_apply

/--
info: 'CoreLean.WilsonLoop.unitC2_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2_smul

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_congr

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_eq_zero

/--
info: 'CoreLean.WilsonLoop.not_blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.not_blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_single_unitCentralBond_of_ne

/--
info: 'CoreLean.WilsonLoop.unitH_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply

/--
info: 'CoreLean.WilsonLoop.unitH_apply_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.unitH_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitH_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_unitH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitH

/--
info: 'CoreLean.WilsonLoop.unitQ_unitProj' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_unitProj

/--
info: 'CoreLean.WilsonLoop.unitProj_apply_of_forall_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitProj_apply_of_forall_ne

/--
info: 'CoreLean.WilsonLoop.unitQ_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitC_apply_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_congr

/--
info: 'CoreLean.WilsonLoop.unitAvgLog_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitAvgLog_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitQ_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQ_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitC_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_restrictOn

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_snd_add_nsmul

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond

/--
info: 'CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockPair_unitCentralBond_add_unit

/--
info: 'CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitCentralBond_mem_bondsIn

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

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_of_forall

/-! ### `Core.UnitAverageEstimates` -/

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
info: 'CoreLean.WilsonLoop.unitFixedMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap

/--
info: 'CoreLean.WilsonLoop.unitD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD

/--
info: 'CoreLean.WilsonLoop.unitD_apply_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_spec

/--
info: 'CoreLean.WilsonLoop.unitD_apply_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_eq

/--
info: 'CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_blockAverage_mul_inv_sub_one_le

/--
info: 'CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_one' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_one

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitAvgLog_apply_gauge

/--
info: 'CoreLean.WilsonLoop.exists_unitQc_eq' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_unitQc_eq

/--
info: 'CoreLean.WilsonLoop.isUnit_unitQc' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.isUnit_unitQc

/--
info: 'CoreLean.WilsonLoop.norm_inverse_unitQc_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_inverse_unitQc_le

/--
info: 'CoreLean.WilsonLoop.norm_unitQ_apply_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitQ_apply_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_sub_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_sub_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC2_apply_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC2_apply_le

/--
info: 'CoreLean.WilsonLoop.existsUnique_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.existsUnique_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.norm_le_of_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_le_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_spec_of_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_spec_of_le

/--
info: 'CoreLean.WilsonLoop.unitD_apply_eq_of_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_eq_of_le

/--
info: 'CoreLean.WilsonLoop.norm_unitD_apply_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitD_apply_le

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitD_apply_gauge

/--
info: 'CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.iteratedFDeriv_two_unitD_apply

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo_lie' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo_lie

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem_lie' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lie_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lie' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lie

/--
info: 'CoreLean.WilsonLoop.unitQc_mapsTo_lieC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitQc_mapsTo_lieC

/--
info: 'CoreLean.WilsonLoop.unitC_apply_mem_lieC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC_apply_mem_lieC

/--
info: 'CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.mem_lieC_of_unitFixedPoint

/--
info: 'CoreLean.WilsonLoop.unitD_apply_mem_lieC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitD_apply_mem_lieC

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
info: 'CoreLean.WilsonLoop.exists_inverse_unitQc' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_inverse_unitQc

/--
info: 'CoreLean.WilsonLoop.norm_single_inverse_unitQc_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_single_inverse_unitQc_le

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitC_apply' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitC_apply

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_two' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_two

/--
info: 'CoreLean.WilsonLoop.hasFDerivAt_unitC_apply_zero' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.hasFDerivAt_unitC_apply_zero

/--
info: 'CoreLean.WilsonLoop.blockNorm_lt_of_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.blockNorm_lt_of_mem_ball

/--
info: 'CoreLean.WilsonLoop.differentiableOn_unitC_apply_ball' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.differentiableOn_unitC_apply_ball

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_of_lt' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_of_lt

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_le_of_norm_le' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_le_of_norm_le

/--
info: 'CoreLean.WilsonLoop.norm_unitC_apply_sub_le_of_norm_le' depends on axioms: [propext,
 sorryAx,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitC_apply_sub_le_of_norm_le

/--
info: 'CoreLean.WilsonLoop.unitFixedMap_eq_restrictOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFixedMap_eq_restrictOn

/--
info: 'CoreLean.WilsonLoop.exists_unitQc_eq_of_lieC' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.exists_unitQc_eq_of_lieC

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
info: 'CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_half' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_unitAvgLog_apply_le_half

/-! ### `Core.UnitAverageLoops` -/

/--
info: 'CoreLean.WilsonLoop.norm_expU_mul_expU_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.norm_expU_mul_expU_sub_one_le

/--
info: 'CoreLean.WilsonLoop.length_lpathZ_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.length_lpathZ_le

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
