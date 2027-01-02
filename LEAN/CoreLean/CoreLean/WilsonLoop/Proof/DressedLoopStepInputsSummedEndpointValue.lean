module

import CoreLean.WilsonLoop.Proof.StepDensitiesFlatSum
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
run, and at the order `0` the value of the form without groups is continuous. The density of the
flat part is continuous there (`TubeSetting.HasContinuousFlatSum`) on a run with the densities of
`thm:densities` (`ChainRunSetting.HasStepDensities`), and on every torus with the data of a
construction (`ChainRunSetting.HasDataOn`). The families and the continuity of the value
at the later orders are not proved here. The intended use is the recovery of the
step factors (`eq:recover-step`) from the words of single loops at successive orders.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_value : True := by
  have _ := @ChainRunSetting.exists_eventually_integrand_ne_zero_flatField
  have _ := @ChainRunSetting.continuous_value_leading_flatField_zero
  have _ := @ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_value
  -- The density of the flat part is continuous on a run with the densities of `thm:densities`.
  have _ := @ChainRunSetting.HasStepDensities.hasContinuousFlatSum
  have _ := @ChainRunSetting.HasDataOn.hasContinuousFlatSum
  have _ :=
    @ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_summedLoop_of_hasStepDensities
  -- Once the earlier constants and thresholds are chosen, the conditions of `lem:operation-tests`
  -- hold for small couplings.
  have _ := @PreCouplingConstants.exists_eventually_isTestedOperationNumbers
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
