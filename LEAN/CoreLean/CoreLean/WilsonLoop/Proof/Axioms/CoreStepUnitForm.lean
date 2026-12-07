import CoreLean.RetainedAxialSmallness
import CoreLean.RetainedCentralJacobian
import CoreLean.RetainedFluctuationPropagatorRealLayer
import CoreLean.RetainedStepSetting
import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.CoordSettingStepAt
import CoreLean.WilsonLoop.Core.StepDataBridge
import CoreLean.WilsonLoop.Core.StepUnitFormBridge
import CoreLean.WilsonLoop.Core.StepUnitFormSetting
import CoreLean.WilsonLoop.Core.UnitFormLie
import CoreLean.WilsonLoop.Core.UnitFormLieLayer
import CoreLean.WilsonLoop.Core.UnitFormLieLocal

/-!
# Axiom guards: CoreStepUnitForm

The guards of our form of the unit lattice of a step as upstream's (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:unit-form`, `eq:unit-form`,
`prop:unit-linearising`(iv)): the data and the sets of the coordinates of a step as upstream's
(`Core/StepUnitFormBridge.lean`), upstream's settings of a step as coordinate settings of our data
and our form at a field of `𝔘(α)` and at the background of a step
(`Core/StepUnitFormSetting.lean`), and our setting of a step as upstream's, with upstream's data of
a step for the mean rule and the setting of the coordinates of upstream's step at every field of
`𝔘(α)` (`Core/StepDataBridge.lean`, `RetainedUnitLinearisingStep.lean`), the setting of the step
at a field in upstream's terms (`Core/CoordSettingStepAt.lean`), and the operators of upstream's
form of the unit lattice of a step preserving `𝔤` (`Core/UnitFormLieLocal.lean`,
`Core/UnitFormLie.lean`, and `Core/UnitFormLieLayer.lean`), with the upstream lemmas they use.
The guards are grouped by the module which declares the result; each fails the build if the list
of axioms of the declaration changes.
-/

/-! ### `Core.CoordSettingStepAt` -/

/--
info: 'CoreLean.RetainedUnit.CoordSetting.Qt_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.Qt_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.Ct_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.Ct_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.Ct2_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.Ct2_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.q_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.q_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.qinv_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.qinv_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.hmap_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.hmap_congr

/--
info: 'CoreLean.RetainedUnit.unitForm_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitForm_congr

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.cset_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.cset_eq

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.Vref_eq_Vref' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.Vref_eq_Vref

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.Qt_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.Qt_eq

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_eq

/--
info: 'CoreLean.RetainedUnit.exists_isStepAt_of_regularField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_isStepAt_of_regularField

/-! ### `Core.StepDataBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isStepSequence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isStepSequence

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.regularField_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.regularField_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.layerData_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.layerData_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.criticalField_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.criticalField_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.minimalField_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.minimalField_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.meanChains_stepBackgroundField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.meanChains_stepBackgroundField

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.axialOnBlock_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.axialOnBlock_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_V' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_V

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_ε₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_ε₁

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_U' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.toStepData_U

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eventually_meanChains_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eventually_meanChains_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eventually_axialOnBlock_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eventually_axialOnBlock_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.eventually_exists_stepData_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.eventually_exists_stepData_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isStepSequence_toSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isStepSequence_toSeqDom

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_of_mem_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_of_mem_regularFields

/-! ### `Core.StepUnitFormBridge` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cast_mem_cO_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cast_mem_cO_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cast_mem_bO_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cast_mem_bO_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.map_layer_eq_stepLayerSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.map_layer_eq_stepLayerSites

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_coarse_cast_stepCoordinateSets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_coarse_cast_stepCoordinateSets

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepData_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepData_cast

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cast_mem_bondsMeeting_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cast_mem_bondsMeeting_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitQ_stepData_cast_eq_Qt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitQ_stepData_cast_eq_Qt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cast_centralBondAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cast_centralBondAt

/--
info: 'CoreLean.WilsonLoop.DomainSeq.centralBondAt_mem_bondsMeeting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.centralBondAt_mem_bondsMeeting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.fine_stepCoordinateSets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.fine_stepCoordinateSets

/--
info: 'CoreLean.WilsonLoop.DomainSeq.cast_mem_fine_stepCoordinateSets_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.cast_mem_fine_stepCoordinateSets_iff

/--
info: 'CoreLean.WilsonLoop.DomainSeq.mem_fine_cast_stepCoordinateSets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.mem_fine_cast_stepCoordinateSets

/--
info: 'CoreLean.WilsonLoop.DomainSeq.exists_lieForm_fine_stepCoordinateSets_eq_cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_lieForm_fine_stepCoordinateSets_eq_cast

/-! ### `Core.StepUnitFormSetting` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isUnitFormSetting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isUnitFormSetting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.stepBackground_agrees_and_isUnitFormSetting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.stepBackground_agrees_and_isUnitFormSetting

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepBackgroundData_eq_unitBil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepBackgroundData_eq_unitBil

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepBackgroundData_eq_unitForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepBackgroundData_eq_unitForm

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_stepBackground_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_stepBackground_of_le

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Mpow_eq_averaged_of_inBc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Mpow_eq_averaged_of_inBc

/--
info: 'CoreLean.WilsonLoop.DomainSeq.Mpow_eq_averaged_of_bm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.Mpow_eq_averaged_of_bm

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_hasSmallPlaquettes

/--
info: 'CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_mem_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.isUnitFormSetting_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil_of_mem_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil_of_mem_regularFields

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm_of_mem_regularFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm_of_mem_regularFields

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.isUnitFormSetting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.isUnitFormSetting

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitQ_stepData_eq_Qt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitQ_stepData_eq_Qt

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_stepData_eq_unitBil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_stepData_eq_unitBil

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_stepData_eq_unitForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsStepAt.unitForm_stepData_eq_unitForm

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitBil_of_hasSmallPlaquettes

/--
info: 'CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.unitForm_stepData_cast_eq_unitForm_of_hasSmallPlaquettes

/-! ### `Core.UnitFormLie` -/

/--
info: 'CoreLean.RetainedUnit.exists_hmap_Ct2_mem_of_isStepAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_hmap_Ct2_mem_of_isStepAt

/--
info: 'CoreLean.RetainedUnit.exists_Btil_mem_of_regularField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_Btil_mem_of_regularField

/-! ### `Core.UnitFormLieLayer` -/

/--
info: 'CoreLean.RetainedUnit.exists_layerInverse_H1_mem_lie_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_layerInverse_H1_mem_lie_of_regularField

/--
info: 'CoreLean.RetainedUnit.exists_Qseq_oldSeq_mem_lie_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_Qseq_oldSeq_mem_lie_of_regularField

/--
info: 'CoreLean.RetainedUnit.exists_dirichletG1_oldSeq_mem_real_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_dirichletG1_oldSeq_mem_real_of_regularField

/--
info: 'CoreLean.RetainedUnit.exists_retainedLandauRealAt_oldSeq_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_retainedLandauRealAt_oldSeq_of_regularField

/-! ### `Core.UnitFormLieLocal` -/

/--
info: 'CoreLean.RetainedUnit.eventually_normC_ofReal_smul_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.eventually_normC_ofReal_smul_lt

/--
info: 'CoreLean.RetainedUnit.Ct2_mem_lie_of_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.Ct2_mem_lie_of_ray

/--
info: 'CoreLean.RetainedUnit.Btil_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.Btil_congr

/--
info: 'CoreLean.RetainedUnit.secondPart_mem_of_eventually_ofReal_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.secondPart_mem_of_eventually_ofReal_smul

/-! ### `CoreLean.RetainedAxialSmallness` -/

/--
info: 'CoreLean.RetainedAxialSmallness.twoBlocks_eq_boxR' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedAxialSmallness.twoBlocks_eq_boxR

/-! ### `CoreLean.RetainedCentralJacobian` -/

/--
info: 'CoreLean.RetainedUnit.CoordSetting.hmap_mem_lie_of_qinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.hmap_mem_lie_of_qinv

/-! ### `CoreLean.RetainedFluctuationPropagatorRealLayer` -/

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_eq_zero_of_not_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_eq_zero_of_not_isUnit

/--
info: 'CoreLean.WalkLocal.piF1_QseqStar_mem_retainedRealForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.piF1_QseqStar_mem_retainedRealForms

/--
info: 'CoreLean.WalkLocal.retainedLayer_map_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayer_map_mem_lie

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_mem_lie' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_mem_lie

/--
info: 'CoreLean.WalkLocal.dirichletH1_mem_retainedRealForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletH1_mem_retainedRealForms

/-! ### `CoreLean.RetainedStepSetting` -/

/--
info: 'CoreLean.RetainedUnit.IsStepSequence.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.IsStepSequence.mono

/--
info: 'CoreLean.RetainedUnit.IsStepSequence.four_mul_L_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.IsStepSequence.four_mul_L_le

/-! ### `CoreLean.RetainedUnitLinearisingStep` -/

/--
info: 'CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField

/--
info: 'CoreLean.RetainedUnit.exists_step_bond_data_of_regularField' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.exists_step_bond_data_of_regularField

/--
info: 'CoreLean.RetainedUnit.plaqBoundHS_gExt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.plaqBoundHS_gExt
