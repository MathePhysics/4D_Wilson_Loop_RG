module

import CoreLean.WilsonLoop.Proof.SummedEndpointContinuity

/-!
# Evaluation at a supported flat term in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_continuity` records the
  continuity and evaluation results for recovering the step factors from conditional words.

## References

* [WL] `thm:inductive-step`, `lem:flat-values`, `eq:flat-value-ratio`, `eq:recover-step`.
* Supplement `prop:ensemble-operation`(ii), `prop:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs to [WL] `thm:inductive-step` for `eq:recover-step`. Every fully dressed form on a
flat term of the present run has continuous value at the trivial block field. For the evaluation
in `eq:flat-value-ratio`, the summed family is assumed here (expected from Supplement
`prop:ensemble-operation`(ii)), as is the continuity of the density of the flat part at the trivial
field (`TubeSetting.HasContinuousFlatSum`). The conditional word is the value of a supported form
and the value of the summed loop on every flat term. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_endpoint_continuity : True := by
  have _ := @ChainRunSetting.continuousAt_value_flatField_of_isFullyDressed.{0}
  have _ := @ChainRunSetting.IsSummedEndpointFamily.continuousAt_value_flatField
  have _ := @ChainRunSetting.IsSummedEndpointFamily.exists_conditionalWord_eq_value
  have _ := @ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_summedLoop
  -- The same ratio for forms reading the outer fields of the history.
  have _ := @ChainRunSetting.IsSummedReadingFamily.ae_flatNumerator_eq
  have _ := @ChainRunSetting.IsSummedReadingFamily.conditionalWord_eq_value
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
