module

import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsStageRoom
import CoreLean.WilsonLoop.Proof.LatticeRecord
import CoreLean.WilsonLoop.Proof.RawOperationLaw
import CoreLean.WilsonLoop.Proof.RetainedOperationCore
import CoreLean.WilsonLoop.Proof.RetainedOperationLaw
import CoreLean.WilsonLoop.Proof.RetainedOperationState

/-!
# Inputs of the summed loop — Core `lem:r-term`, `thm:r-operation`(i), (v)

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the block field, the live data and
the outer variables of the terms after an operation, as one function of those of the old term and of
the new field `V_n`, and the law of these fields.  The groups are cited in
`exists_isFullyDressedLoop_newLoop_inputs_joint_law`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

open DensityTerm.ComponentForm.ROperationData

/-- Core `thm:r-operation`(i), (v), `def:r-operation`, `lem:step-term`. The retained state of a part
of the operation is one measurable function of the retained state of the old term and of the new
field `V_n`, whether the old fields of the first class are kept or integrated out. For the terms of
a run it is the same for all the old fields over one field of the new term. The laws of these states
are in `exists_isFullyDressedLoop_newLoop_inputs_retained_operation_law`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_operation : True := by
  -- The cut of the record before a step, and after an operation.
  have _ := @Label.outerFluct_step_outerFluct
  have _ := @Label.outerFluct_rLabel_congr
  have _ := @Label.outerFluct_rLabel_outerFluct
  -- The live data after an operation.
  have _ := @Label.liveData_rLabel_newData_congr
  -- The retained state of the parts.
  have _ := @Label.RChoice.measurable_operationState
  have _ := @Density.retainedState_rOperationMean
  have _ := @Density.retainedState_rCoreMeanOn
  have _ := @DensityTerm.ComponentForm.ROperationData.retainedState_rNewTerm
  have _ := @DensityTerm.ComponentForm.ROperationData.label_rCoreTerm_eq
  have _ := @DensityTerm.ComponentForm.ROperationData.data_fluct_rCoreTerm_eq
  have _ := @DensityTerm.ComponentForm.ROperationData.blockBackground_rCoreTerm_eq
  -- All the old fields over a field of the new term.
  have _ := @DensityTerm.ComponentForm.ROperationData.liveData_oldPoint
  have _ := @DensityTerm.ComponentForm.ROperationData.latticeForm_outerFluct_oldPoint
  have _ := @Label.outerFluct_outerFluct
  have _ := @DensityTerm.ComponentForm.ROperationData.operationState_oldPoint
  have _ := @ParameterConstants.TubeSetting.hasLatticeRecord_historyDensity
  have _ := @ParameterConstants.TubeSetting.hasLatticeRecord_fresh_historyDensity
  trivial

/-- Core `lem:r-term`, `eq:r-term`, `thm:r-operation`(i), (v). One part of the operation takes the
law of the retained state of the old term to that of the new term by one kernel, whether the old
fields of the first class are kept or integrated out. Of the old term the kernel reads the label
only; it depends on the part and on the numbers of the operation too.
The statements are for one part with the integrals of the construction. The sum over the parts is in
`exists_isFullyDressedLoop_newLoop_inputs_retained_operation_key_law`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_operation_law : True := by
  -- The two forms of a part have the same law of the retained state.
  have _ := @IsConstruction.integral_retainedState_rCoreTerm_eq.{0}
  have _ :=
    @IsConstruction.integral_weighted_retainedState_rCoreTerm_eq
  -- The law through the kernel of the part.
  have _ := @Label.measurable_operationKernel
  have _ := @Label.exists_norm_operationKernel_le
  have _ := @CoreTerm.integral_retainedState_rOperationCoreTerm_eq_operationKernel
  have _ :=
    @IsConstruction.integral_retainedState_rCoreTerm_eq_operationKernel
  -- The factors of the boxes are Borel for the numbers of a run.
  have _ := @RunData.HasCoreNumbers.isBoxMeasurable
  -- The room of the stages, for the masses of the new terms.
  have _ := exists_isFullyDressedLoop_newLoop_inputs_stage_room
  trivial

/-- Core `def:r-operation`, `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`. The law
of the key and the retained state of the terms of a history after the operation is the image of the
law before it under one map of tests. The map depends on the numbers of the operation only: its
parameters, the numbers of the stages at the couplings of the history, and the smallness of the
boxes. It does not depend on the density. The same formula for the run in which the parts with one
key are summed is in
`exists_isFullyDressedLoop_newLoop_inputs_retained_operation_core`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_operation_key_law : True := by
  -- The key of a part, and the sum over the parts of a density.
  have _ := @MarkedDensity.key_rCoreMeanOn
  have _ := @MarkedDensity.retainedIntegral_rCoreMeanOn
  have _ := @MarkedDensity.sameRetainedLaw_iff
  -- The operations of a history, with the regular histories and at the inactive orders.
  have _ := @isKeyTest_operationKeyKernel
  have _ := @retainedIntegral_markedHistory_succ
  have _ := @retainedIntegral_markedHistory_succ_of_not_isActive
  trivial

/-- Core `thm:r-operation`(i), (iii), (iv), (v), `eq:r-exponentiation`, the induction in the proof
of `thm:inductive`. The operation keeps the equality of the laws of the key and the retained state
of a history and of a run of the Core with the same numbers. The identity of the operation of the
run for functions of the retained state is a hypothesis of these statements. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_operation_core : True := by
  -- The parts with one key, and the law of the run through the map of tests of the history.
  have _ := @StepFrame.IsOperationOf.key_termOfPart
  have _ := @StepFrame.HasRetainedOperationIdentity.retainedIntegral_eq
  have _ := @HistoryRun.IsWL.operationKeyKernel_eq
  have _ := @HistoryRun.retainedIntegral_density_succ
  -- The comparison of the two, with the regular histories and at the inactive orders.
  have _ := @HistoryRun.IsWL.sameRetainedLaw_succ
  have _ := @HistoryRun.IsWL.sameRetainedLaw_succ_of_not_isActive
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
