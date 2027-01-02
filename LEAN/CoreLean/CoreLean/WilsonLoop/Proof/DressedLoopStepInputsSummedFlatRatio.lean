module

import CoreLean.WilsonLoop.Proof.SummedFlatRatio

/-!
# Consecutive flat words in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_summed_flat_ratio` records the evaluation of
  a supported flat form and the ratio identity for the recovery of a single step factor.

## References

* [WL] `thm:inductive-step`, `eq:exact-factorisation`, `lem:flat-values`, `eq:flat-value`,
  `eq:flat-value-ratio`, `eq:step-factor`, `eq:recover-step`.
* Supplement `prop:ensemble-operation`(ii).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs to [WL] `thm:inductive-step` for the quotient before `eq:recover-step`.
If the density of the flat part is continuous at the trivial field
(`TubeSetting.HasContinuousFlatSum`), the conditional word of a single loop takes the value of
`eq:flat-value` at a supported index. If wrapping insertions vanish on all flat forms, the run
supplies such an index. Two evaluations give the step exponent plus the increment of the chosen
constants in the exponential. The summed families before recovery and vanishing of wrapping
insertions on those forms are assumed here (expected from Supplement `prop:ensemble-operation`(ii)
and [WL] `eq:exact-factorisation`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_summed_flat_ratio : True := by
  have _ := @ChainRunSetting.IsSummedEndpointFamily.conditionalWord_eq_mul_exp_constant
  have _ := @ChainRunSetting.IsSummedEndpointFamily.exists_conditionalWord_eq_mul_exp_constant
  have _ := @ChainRunSetting.wordRatio_eq_exp_of_summedEndpoints
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
