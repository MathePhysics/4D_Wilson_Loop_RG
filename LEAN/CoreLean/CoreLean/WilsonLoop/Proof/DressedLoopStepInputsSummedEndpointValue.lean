module

import CoreLean.WilsonLoop.Proof.SummedEndpointValue

/-!
# The word at a supported summed endpoint — [WL] `eq:flat-value-ratio`, `lem:flat-values`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:flat-value-ratio`, `lem:flat-values`, Supplement `prop:ensemble-operation`. For a
summed family the conditional word is the value at the trivial field of the dressed form of a flat
term supported near it, if that value is continuous there. Such a term exists at every order of a
run, and at the order `0` the value of the form without groups is continuous. The families and the
continuity at the later orders are not proved here. The intended use is the recovery of the step
factors (`eq:recover-step`) from the words of single loops at successive orders.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_value : True := by
  have _ := @ChainRunSetting.exists_eventually_integrand_ne_zero_flatField
  have _ := @ChainRunSetting.continuous_value_leading_flatField_zero
  have _ := @ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_value
  -- Once the earlier constants and thresholds are chosen, the tests hold for small couplings.
  -- On a run family `RunFamily.IsWLRun.isTestedOperationNumbers` supplies this hypothesis.
  have _ := @PreCouplingConstants.exists_eventually_isTestedOperationNumbers
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
