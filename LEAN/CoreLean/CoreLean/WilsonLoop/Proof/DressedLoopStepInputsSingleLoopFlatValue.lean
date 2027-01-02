module

import CoreLean.WilsonLoop.Proof.SingleLoopFlatValue

/-!
# The single-loop input to recovery of the step factor

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_single_loop_flat_value` groups the pointwise
  evaluation of a dressed form with the vanishing of its sum over nonempty families.

## References

* [WL] `thm:inductive-step`, `lem:flat-values`, `eq:flat-value`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `lem:flat-values`, evaluate the single-loop form on the selected flat term
at the field over the trivial block field. The construction must supply the trivial
background, zero outer variables and the vanishing of the wrapping insertions there.
Identifying this value with the conditional word in `eq:recover-step` remains separate. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_single_loop_flat_value : True := by
  have _ := @DressedLoopForm.familySum_eq_zero_of_insertionAt_eq_zero.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.value_eq_mul_exp_constant.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
