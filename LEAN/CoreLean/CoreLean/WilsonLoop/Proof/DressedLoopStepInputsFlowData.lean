module

import CoreLean.WilsonLoop.Proof.FluctDifferenceTerms
import CoreLean.WilsonLoop.Proof.FluctKernelDecay
import CoreLean.WilsonLoop.Proof.FluctLevelFamilies
import CoreLean.WilsonLoop.Proof.FluctStepChoice
import CoreLean.WilsonLoop.Proof.FluctThreshold
import CoreLean.WilsonLoop.Proof.FluctDifferenceFamily
import CoreLean.WilsonLoop.Proof.HistoryFlowData
import CoreLean.WilsonLoop.Proof.LevelKernelBound

/-!
# Inputs for the coupling flow of the dressed loop construction

The flow in [WL] `def:construction` uses the sum of the two coefficients in
`eq:beta-definition`. The estimates in `prop:coefficients` and the one-loop window
are the inputs to `thm:coupling-flow`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `def:construction`, supply the flow constants and the coefficient identity
in `FlowData.isWLConstruction_rgConstructionOfSteps`. The finite fluctuation estimate
of `prop:coefficients`(i) follows from the first family. The window of `thm:one-loop-window`
and the properties of the collected coefficient in `prop:coefficients` are assumed here.
The run still has to realise this coefficient and satisfy the step identities. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flow_data : True := by
  -- [WL] `prop:coefficients`(i) uses the fluctuation bound after `eq:beta-split`.
  have _ := @exists_fluct_difference_terms
  -- For [WL] `eq:beta-split`, take both totals and the small difference from one step.
  have _ := @ZeroCouplingSetting.eventually_exists_fluct_triple
  -- [WL] `prop:coefficients`(i) uses a uniform C₁₁ for the fluctuation term of the first family.
  have _ := @ZeroCouplingSetting.IsLevelStep.exists_fluctStep_le
  -- Core `thm:small-field-step` with the same threshold bound at every level.
  have _ := @ZeroCouplingSetting.exists_fluct_steps
  -- [WL] `eq:beta-split`, `prop:coefficients`(i). Keep the fluctuation bound on each torus.
  have _ := @ZeroCouplingSetting.exists_isFamilyOf_fluct_difference
  -- [WL] `prop:coefficients`(i) needs decay linear in the bound of the fluctuation terms.
  have _ := @ZeroCouplingSetting.exists_linear_kernel_bound_level
  -- Core `prop:polarisation`(i) for the fluctuation part of [WL] `eq:beta-split`.
  have _ := @ZeroCouplingSetting.eventually_exists_fluctKernelBound
  have _ := @ZeroCouplingSetting.eventually_exists_flowData_of_fluctMoment_bound
  -- [WL] `thm:coupling-flow` with the fluctuation estimate supplied on histories.
  have _ := @ZeroCouplingSetting.eventually_exists_flowData_of_isCollectedCoeff
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
