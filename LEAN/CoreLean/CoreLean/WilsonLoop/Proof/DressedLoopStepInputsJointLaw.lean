module

import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFreshKernel
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRetainedOperation
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsRetainedStep
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsSummedRoute
import CoreLean.WilsonLoop.Proof.FlatSumJointLaw
import CoreLean.WilsonLoop.Proof.HistoryCoreRunLaw
import CoreLean.WilsonLoop.Proof.HistoryJointLaw
import CoreLean.WilsonLoop.Proof.JointLawMasses
import CoreLean.WilsonLoop.Proof.LabelMassFibres
import CoreLean.WilsonLoop.Proof.OperationLabelMass
import CoreLean.WilsonLoop.Proof.SummedLoopVersion
import CoreLean.WilsonLoop.Proof.RetainedMarksFlat
import CoreLean.WilsonLoop.Proof.OuterReading
import CoreLean.WilsonLoop.Proof.MatchedRun
import CoreLean.WilsonLoop.Proof.OperationFactorBackground
import CoreLean.WilsonLoop.Proof.PendingLaw
import CoreLean.WilsonLoop.Proof.RetainedOperationFactors
import CoreLean.WilsonLoop.Proof.RetainedState

/-!
# Inputs of the summed loop — Supplement `prop:ensemble-operation`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the comparison of two loops on
sums of terms, tested on the key of a term, its block field and its background. The group is cited
in `exists_isFullyDressedLoop_newLoop_inputs_retained_marks`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Supplement `prop:ensemble-operation`, Core `thm:step-density`, `def:density`(i). The joint law
of a loop with the key, the block field and the background, key by key; the background determines
the live data and the block field on the terms of a run, before and after the operation; the
densities of order `0` agree. The route uses the transport statements for the step and the
operation, of which the second is open. Where the integrand of a term does not vanish, the products
of the operation (Core `eq:operation-factors`) are functions of its background and its outer
variables, and the outer variables of the terms of a run are `0`. At every field these products, and
the factor of Core `lem:r-decomposition`, are functions of the label, the live data and the outer
variables on the outer bonds, where the factors of the boxes are Borel. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_joint_law : True := by
  have _ := @TermExpansion.sameKeyLaw_iff.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.isSummedLoop_iff_sameKeyLaw.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.refl.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.symm.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.trans.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @TermExpansion.SameKeyLaw.comp_obs.{0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @CoreTerm.measurable_blockBackground
  have _ := @MarkedDensity.SameJointLaw.sameLabelMasses
  have _ := @MarkedDensity.not_sameJointLaw_one_zero
  -- Core `eq:r-exponentiation`. Compare the runs with the fluctuations recorded.
  have _ := @isMatchedRun_of_step
  have _ := @IsMatchedRun.sameLabelMasses
  -- [WL] `prop:large-field-weight` uses the masses with the histories by descent.
  have _ := @HasJointLaws.sameHistoryMasses
  -- Core `eq:r-exponentiation`. The masses along a map of terms which keeps the labels and sums
  -- the masses over its fibres, and along one operation.
  have _ := @DensityExpansion.sameLabelMasses_of_fibres
  have _ := @StepFrame.IsStepOf.isFresh_indexing
  have _ := @StepFrame.IsOperationOf.sameLabelMasses
  -- The live data and the block field from the background, and the converse.
  have _ := @Label.measurable_liveData
  have _ := @CoreTerm.BackgroundHasData.liveData_averages
  have _ := @CoreTerm.BackgroundHasData.fieldAverage_eq
  have _ := @CoreTerm.backgroundField_eq_liveData
  have _ := @RunData.backgroundHasData_fresh
  have _ := @backgroundHasData_historyDensity_of_lt
  have _ := @backgroundHasData_historyDensity_of_isTestedOperationNumbers
  -- [WL] `eq:flat-value-ratio`. Flat terms over one block field share a key and a background.
  have _ := @RunData.retainedKey_eq_of_label_eq_top
  have _ := @ChainRunSetting.backgroundField_flatField_eq_of_flatIndex
  -- [WL] `eq:flat-value-ratio`. The denominator exists, from a run with the same joint laws.
  have _ := @IsHistoryCoreRun.hasContinuousFlatSum
  have _ := @HasContinuousFlatSum.exists_hasLabelValue_pos
  -- [WL] `sec:collar-groups`. The terms themselves carry the outer fields.
  have _ := @ChainRunSetting.readingTerm_eq
  have _ := @RunData.outerReading_eq_zero
  have _ := @CoreTerm.outerVariables_withFluct
  have _ := @FullDressedLoopForm.onTerm_onTerm.{0}
  have _ := @DressedLoopForm.value_onTerm_congr.{0}
  -- The start of the two runs.
  have _ := @key_markedHistory
  have _ := @density_markedHistory
  have _ := @HistoryRun.IsWL.markedHistory_zero
  -- Core `thm:step-density`, `eq:r-exponentiation`. Compare the retained states at each key.
  have _ := @TermExpansion.SameKeyLaw.of_kernel.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @CoreTerm.measurable_retainedState
  have _ := @MarkedDensity.SameRetainedLaw.symm
  have _ := @MarkedDensity.SameRetainedLaw.trans
  have _ := @IsHistoryCoreRun.background_eq
  have _ := @HistoryRun.IsWL.sameRetainedLaw_zero
  have _ := @HistoryRun.hasJointLaws_of_sameRetainedLaw
  -- Core `thm:inductive`. The induction on the order, for a run with its identities.
  have _ := @hasRetainedLaws_of_step
  have _ := @HistoryRun.IsWL.hasRetainedLaws
  have _ := @HistoryRun.IsWL.hasJointLaws
  -- Core `thm:r-operation`(v). The laws with the pending family carry a loop to the run.
  have _ := @HasPendingLaws.hasJointLaws
  have _ := @HasPendingLaws.exists_sameKeyLaw
  have _ := @HistoryRun.IsWL.hasPendingLaws_of_k_eq_zero
  have _ := @MarkedDensity.SamePendingLaw.symm
  have _ := @MarkedDensity.SamePendingLaw.trans
  -- Supplement `prop:ensemble-operation`(ii), the conditional version on each summed term.
  have _ := @TermExpansion.exists_isSummedLoop_factorsThrough.{0, 0, 0, 0, 0}
  have _ := @TermExpansion.IsSummedLoop.ae_eq_of_factorsThrough.{0, 0, 0, 0, 0}
  -- The step as a kernel on one old term.
  have _ := exists_isFullyDressedLoop_newLoop_inputs_fresh_kernel
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_summed_route
  -- The products of the operation from the background and the outer variables.
  have _ := @CoreTerm.operationFactor_eq_background
  have _ := @CoreTerm.operationGaugeFactor_eq_background
  have _ := @CoreTerm.operationAverageFactor_eq_background
  have _ := @RunData.operationFactor_fresh_eq_background
  have _ := @RunData.operationFactor_run_eq_background
  have _ := @Label.stageOuterTest_zero_eq_one_and_eq_zero
  -- Core `lem:r-decomposition`. The products as functions of the label and the retained fields.
  have _ := @Label.IsSmallOld.operationGaugeProduct_eq_of_retained
  have _ := @Label.IsSmallOld.operationAverageProduct_eq_of_retained
  have _ := @Label.measurable_rDecompositionWeight
  have _ := @CoreTerm.operationFactor_eq_of_retained
  have _ := @CoreTerm.rDecompositionWeight_eq_of_retained
  -- The block field, the live data and the outer variables after an operation.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_operation
  -- The step as a kernel on them.
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_step
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_operation_law
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_operation_key_law
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_retained_operation_core
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
