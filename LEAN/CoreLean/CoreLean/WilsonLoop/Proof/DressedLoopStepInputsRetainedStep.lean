module

import CoreLean.WilsonLoop.Proof.RetainedStepLaw
import CoreLean.WilsonLoop.Proof.StepLabelKernel

/-!
# Inputs of the summed loop — Core `lem:step-term`, `thm:step-density`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the block field, the live data and
the outer variables of the terms of a step, whose law is a kernel on those of the old term.  The
group is cited in `exists_isFullyDressedLoop_newLoop_inputs_joint_law`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Core `lem:step-term`, `thm:step-density`, [WL] `def:construction`. A new term of a step, with
the factor of a history and its outer variable recorded, tested against its retained state,
integrates to a kernel on the retained state of the old term. The kernel is a function of the label
of the old term. If the step of a run of the Core satisfies its identity for functions of the
retained state, the kernel serves the history and the run, and the step keeps the equality of the
laws of their retained states. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_retained_step : True := by
  -- The outer variable of the step as the solution of its reading.
  have _ := @HistoryTests.StepIdentitySetting.reads_spec
  have _ := @HistoryTests.StepIdentitySetting.reads_unique
  -- The outer variable as a Borel function of the old block field.
  have _ := @HistoryTests.BoundaryChangeStep.exists_measurable_outerVariable
  have _ := @HistoryTests.StepIdentitySetting.exists_measurable_stepOuterAt
  -- The kernel of one new term.
  have _ := @HistoryTests.stepState_restrict_stepAverage
  have _ := @HistoryTests.StepIdentitySetting.measurable_stepRetainedKernel
  have _ := @HistoryTests.StepIdentitySetting.exists_norm_stepRetainedKernel_le
  have _ := @HistoryTests.StepIdentitySetting.stepRetainedKernel_eq_of_readsStepOuter
  -- The term of Core `thm:step-density` and that of the raw step.
  have _ := @CoreTerm.retainedState_stepNewTerm_eq
  have _ := @CoreTerm.weighted_mulFactor_withFluct
  have _ := @Density.term_stepOptWithFluct
  -- The kernel identity, and the component forms.
  have _ := @CoreTerm.StepFactorHyp.integral_recordedStepTerm_retained
  have _ := @CoreTerm.StepFactorHyp.integral_recordedStepTerm_mulFactor_retained
  have _ := @CoreTerm.StepFactorHyp.integral_recordedStepTerm_retained_eq
  have _ := @CoreTerm.retainedState_recordedStepTerm_eq_of_Z_eq_empty
  -- One kernel for all the terms with one label.
  have _ := @Density.StepData.measurable_retainedKernel
  have _ := @Density.StepData.exists_norm_retainedKernel_le
  have _ := @Density.StepData.IsConstruction.integral_recordedStepTerm_retainedKernel
  have _ := @integral_recordedStepTerm_retainedKernel_historyDensity
  -- The step of the induction on the laws of the retained states, and the supports of its setting.
  have _ := @Label.regionSupport_sites_eq_stepSupport
  have _ := @HistoryRun.IsWL.sameRetainedLaw_fresh
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
