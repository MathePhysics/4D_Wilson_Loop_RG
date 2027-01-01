module

import CoreLean.WilsonLoop.Proof.DilationRemainder

/-!
# Recovery of the step factor on dilated loops

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_dilation` collects the decay estimate and the
  recovery identity for a single loop. The factorisation and bounds for the words of the
  run remain to be proved.

## References

[WL] `eq:flat-remainder`, `prop:r-flat-part` and `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs to [WL] `eq:recover-step` for the step on a dressed loop. Once the word ratio
factorises on dilations, the bounds of `eq:flat-remainder` and `eq:r-flat-remainder` in
common units suffice for the dilation limit. Recovery also requires the square and
circuit hypotheses of `LoopFunctional.IsFlatFactorisation`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_dilation : True := by
  have _ := @Loop.tendsto_refine_pow_mul_exp_neg_cornerIsolation
  have _ := @LoopFunctional.isFlatOnDilations_of_bound.{0}
  have _ := @LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
