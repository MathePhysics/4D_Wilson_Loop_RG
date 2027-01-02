module

import CoreLean.WilsonLoop.Proof.FreshKernel

/-!
# Inputs of the summed loop — Supplement `prop:ensemble-operation`, Core `thm:step-density`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): the step of the density as a
kernel on one old term, tested on the block field and the background of the new terms. The group is
cited in `exists_isFullyDressedLoop_newLoop_inputs_joint_law`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Core `thm:step-density`, `lem:step-term`, [WL] `eq:carried-step`. The new terms above one old
term, with the factor which the step carries, integrate against a test of their block field and
background to an explicit kernel of the test times the old factor on the old term. Nothing is
claimed here on how the kernels of two runs compare. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_fresh_kernel : True := by
  -- The coordinates and weight of a region at a field `V_n`.
  have _ := @HistoryTests.StepIdentitySetting.measurable_stepCoarseAt.{0}
  have _ := @Label.measurable_glue_stepOutBonds.{0}
  have _ := @HistoryTests.StepIdentitySetting.measurableSet_mem_stepImage_withData.{0}
  have _ := @HistoryTests.StepIdentitySetting.exists_measurable_stepFluctAt_withData.{0}
  have _ := @HistoryTests.StepIdentitySetting.sum_stepPreimageWeight_le
  have _ :=
    @HistoryTests.StepIdentitySetting.integral_stepTermIntegrand_eq_integral_stepPreimageWeight
  -- The kernel of one term.
  have _ := @CoreTerm.measurable_stepKernel
  have _ := @CoreTerm.exists_norm_stepKernel_le
  have _ := @CoreTerm.StepFactorHyp.sum_integral_newStepIntegrandMul
  have _ := @CoreTerm.blockBackground_newStepTerm
  -- The terms of a density and of the run of a history.
  have _ := @Density.sum_integral_stepFactor_mul
  have _ := @Density.sum_integral_stepFactor_mulFactor
  have _ := @sum_integral_stepFactor_historyDensity
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
