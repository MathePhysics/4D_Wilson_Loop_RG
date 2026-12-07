import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.CompressedInverseRetract
import CoreLean.WilsonLoop.Core.DirichletTorus
import CoreLean.WilsonLoop.Core.RetainedLayerInverse
import CoreLean.WilsonLoop.Core.RetainedUnitFormTorus
import CoreLean.WilsonLoop.Core.StepDataBridge
import CoreLean.WilsonLoop.Core.StepUnitFormBridge
import CoreLean.WilsonLoop.Core.StepUnitFormSetting
import CoreLean.WilsonLoop.Core.UnitFormBridge
import CoreLean.WilsonLoop.Core.UnitFormDataCast

/-!
# Axiom guards: CoreRetainedOperators

The guards of the identification of upstream's two formalisations of the operators of
`def:landau-operators` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`): the compressed inverse
through a model of the range of the projection (`Core/CompressedInverseRetract.lean`), the retained
layer inverse as a compressed inverse (`Core/RetainedLayerInverse.lean`), the Dirichlet operators
through the compressed inverse and, on the torus, as the concrete ones (`Core/DirichletTorus.lean`),
upstream's form of the unit lattice on the torus in the concrete operators
(`Core/RetainedUnitFormTorus.lean`), our form of the unit lattice as upstream's, term by term
(`Core/UnitFormBridge.lean`), along the transport of the block lattice
(`Core/UnitFormDataCast.lean`) and at the data and the background of a step
(`Core/StepUnitFormBridge.lean`, `Core/StepUnitFormSetting.lean`), and our setting of a step as
upstream's, with upstream's data of a step for the mean rule and the setting of the coordinates
of upstream's step at the background (`Core/StepDataBridge.lean`,
`RetainedUnitLinearisingStep.lean`).  The guards are grouped by the module which declares the
result; each fails the build if the list of axioms of the declaration changes.
-/

/-! ### `Core.CompressedInverseRetract` -/

/--
info: 'CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp_of_eq

/--
info: 'CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp_of_eq

/--
info: 'CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.isUnit_ckern_iff_isUnit_comp

/--
info: 'CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.CompressedInverse.cinv_eq_comp_ringInverse_comp

/-! ### `Core.DirichletTorus` -/

/--
info: 'CoreLean.WalkLocal.retainedFunctionalData_ΩD_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedFunctionalData_ΩD_univ

/--
info: 'CoreLean.WalkLocal.dirichletHpi_eq_hop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletHpi_eq_hop

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_dirichletG1_eq_cinv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_dirichletG1_eq_cinv

/--
info: 'CoreLean.WalkLocal.dirichletH1_eq_hop' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletH1_eq_hop

/--
info: 'CoreLean.WalkLocal.dirichletPcal_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletPcal_torus

/--
info: 'CoreLean.WalkLocal.dirichletPcalT_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletPcalT_torus

/--
info: 'CoreLean.WalkLocal.dirichletHpi_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletHpi_torus

/--
info: 'CoreLean.WalkLocal.dirichletHpiTransposeCurrent_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletHpiTransposeCurrent_torus

/--
info: 'CoreLean.WalkLocal.dirichletDelta2_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletDelta2_torus

/--
info: 'CoreLean.WalkLocal.dirichletDelta2pi_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletDelta2pi_torus

/--
info: 'CoreLean.WalkLocal.dirichletG1Operator_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletG1Operator_torus

/--
info: 'CoreLean.WalkLocal.dirichletG1_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletG1_torus

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_dirichletG1_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_dirichletG1_torus

/--
info: 'CoreLean.WalkLocal.dirichletH1_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.dirichletH1_torus

/-! ### `Core.RetainedLayerInverse` -/

/--
info: 'CoreLean.SequenceOperators.piFunOn_idem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_idem

/--
info: 'CoreLean.SequenceOperators.piFunOn_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_univ

/--
info: 'CoreLean.SequenceOperators.piF0_eq_piFunOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piF0_eq_piFunOn

/--
info: 'CoreLean.SequenceOperators.piFunOn_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SequenceOperators.piFunOn_symm

/--
info: 'CoreLean.SFBounds.piB_eq_piFunOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.SFBounds.piB_eq_piFunOn

/--
info: 'CoreLean.BlockFormDirichlet.retainedLayerBonds_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.BlockFormDirichlet.retainedLayerBonds_univ

/--
info: 'CoreLean.WalkLocal.retainedLayerExtendL_eq_extendLayerData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerExtendL_eq_extendLayerData

/--
info: 'CoreLean.WalkLocal.kerLin_retainedLayerGreenKernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.kerLin_retainedLayerGreenKernel

/--
info: 'CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_iff

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_eq_cinv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_eq_cinv

/--
info: 'CoreLean.WalkLocal.retainedLayerInverseL_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.retainedLayerInverseL_univ

/--
info: 'CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_univ_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WalkLocal.isUnit_kerLin_retainedLayerGreenKernel_univ_iff

/-! ### `Core.RetainedUnitFormTorus` -/

/--
info: 'CoreLean.RetainedUnit.firstOp_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.firstOp_univ

/--
info: 'CoreLean.RetainedUnit.dirichletH1_oldSeq_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.dirichletH1_oldSeq_univ

/--
info: 'CoreLean.RetainedUnit.unitBil_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitBil_univ

/--
info: 'CoreLean.RetainedUnit.unitForm_univ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.unitForm_univ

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
info: 'CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_unitForm_stepBackgroundData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_unitForm_stepBackgroundData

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

/-! ### `Core.StepUnitFormSetting` -/

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.agreeCone_stepBackground

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.Mpow_eq_averaged_of_inBc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.Mpow_eq_averaged_of_inBc

/--
info: 'CoreLean.WilsonLoop.DomainSeq.IsStepSetting.Mpow_eq_averaged_of_bm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.DomainSeq.IsStepSetting.Mpow_eq_averaged_of_bm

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

/-! ### `Core.UnitFormBridge` -/

/--
info: 'CoreLean.RetainedUnit.Btil_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.Btil_cast

/--
info: 'CoreLean.RetainedUnit.Ct2bil_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.Ct2bil_cast

/--
info: 'CoreLean.RetainedUnit.iotaC_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.iotaC_cast

/--
info: 'CoreLean.AxialReference.bm_cast_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.AxialReference.bm_cast_iff

/--
info: 'CoreLean.RetainedUnit.inBc_cast_iff' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.inBc_cast_iff

/--
info: 'CoreLean.Config.cast_apply_eq_of_bondsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Config.cast_apply_eq_of_bondsIn

/--
info: 'CoreLean.RetainedUnit.BondHyp.cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.BondHyp.cast

/--
info: 'CoreLean.Lattices.SeqDom.nn_eq_L_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.Lattices.SeqDom.nn_eq_L_mul

/--
info: 'CoreLean.RetainedUnit.scaleSite_eq_cast_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.scaleSite_eq_cast_up

/--
info: 'CoreLean.RetainedUnit.inBc_cm_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.inBc_cm_cast_iff

/--
info: 'CoreLean.RetainedUnit.bm_up_cast_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.bm_up_cast_iff

/--
info: 'CoreLean.RetainedUnit.mem_stepLayerSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.mem_stepLayerSites

/--
info: 'CoreLean.WilsonLoop.unitTransportLin_eq_Btil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitTransportLin_eq_Btil

/--
info: 'CoreLean.WilsonLoop.unitC2Bilin_apply_eq_Ct2bil' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitC2Bilin_apply_eq_Ct2bil

/--
info: 'CoreLean.WilsonLoop.sum_filter_offP_ne_zero_eq_sum_blockPtsNonCentre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.sum_filter_offP_ne_zero_eq_sum_blockPtsNonCentre

/--
info: 'CoreLean.RetainedUnit.embB_eq_layerEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.embB_eq_layerEmbed

/--
info: 'CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.of_r0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.CoordSetting.IsUnitFormSetting.of_r0

/--
info: 'CoreLean.RetainedUnit.cast_apply_eq_of_inBc_cm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.cast_apply_eq_of_inBc_cm

/--
info: 'CoreLean.RetainedUnit.cast_apply_eq_of_bm_up' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.cast_apply_eq_of_bm_up

/--
info: 'CoreLean.RetainedUnit.cast_hmap_eq_unitH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.cast_hmap_eq_unitH

/--
info: 'CoreLean.RetainedUnit.cast_hmap_Ct2bil_eq_unitH_unitC2Bilin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.cast_hmap_Ct2bil_eq_unitH_unitC2Bilin

/--
info: 'CoreLean.RetainedUnit.G2bil_eq_unitGaugeForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.G2bil_eq_unitGaugeForm

/--
info: 'CoreLean.RetainedUnit.G2_eq_unitGaugeForm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.G2_eq_unitGaugeForm

/--
info: 'CoreLean.WilsonLoop.unitFormBlock_ofSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormBlock_ofSeqDom

/--
info: 'CoreLean.WilsonLoop.unitFormCurrent_ofSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormCurrent_ofSeqDom

/--
info: 'CoreLean.WilsonLoop.unitGaugeForm_ofSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitGaugeForm_ofSeqDom

/--
info: 'CoreLean.WilsonLoop.unitFormSum_ofSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormSum_ofSeqDom

/--
info: 'CoreLean.WilsonLoop.unitForm_ofSeqDom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_ofSeqDom

/--
info: 'CoreLean.WilsonLoop.unitForm_ofSeqDom_self' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_ofSeqDom_self

/--
info: 'CoreLean.WilsonLoop.unitForm_ofSeqDom_of_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_ofSeqDom_of_comm

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitFormSum_ofSeqDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitFormSum_ofSeqDom

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom_self

/--
info: 'CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom_of_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.PairConcrete.Data.AgreesWithHolomorphic.unitForm_ofSeqDom_of_comm

/-! ### `Core.UnitFormDataCast` -/

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_coarse_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_coarse_cast

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.mem_fine_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.mem_fine_cast

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.cast_rfl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.cast_rfl

/--
info: 'CoreLean.WilsonLoop.CoordinateSets.cast_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.CoordinateSets.cast_cast

/--
info: 'CoreLean.WilsonLoop.UnitFormData.mem_cast_gaugeSites' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.mem_cast_gaugeSites

/--
info: 'CoreLean.WilsonLoop.UnitFormData.cast_rfl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.cast_rfl

/--
info: 'CoreLean.WilsonLoop.UnitFormData.cast_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.cast_cast

/--
info: 'CoreLean.WilsonLoop.UnitFormData.config_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.config_cast

/--
info: 'CoreLean.WilsonLoop.UnitFormData.embed_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.UnitFormData.embed_cast

/--
info: 'CoreLean.WilsonLoop.unitFormSum_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitFormSum_cast

/--
info: 'CoreLean.WilsonLoop.unitForm_cast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.WilsonLoop.unitForm_cast

/-! ### `CoreLean.RetainedUnitLinearisingStep` -/

/--
info: 'CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CoreLean.RetainedUnit.retained_unit_linearising_step_of_regularField
