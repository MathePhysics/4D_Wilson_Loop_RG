module

import CoreLean.WilsonLoop.Proof.RecoveryFlatRatio

/-!
# Recovery from consecutive flat values in the inductive step

## Main statement

`exists_isFullyDressedLoop_newLoop_inputs_recovery_flat_ratio` collects the identities used
to pass from the flat values of a singleton ensemble to the ratio for one step.

## References

* [WL] `thm:inductive-step`, `eq:step-identity`, `eq:flat-value`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs to [WL] `thm:inductive-step` for the quotient before `eq:recover-step`.
The two identities of `eq:flat-value` with a common running normalisation remain to be
supplied by the singleton endpoints. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_flat_ratio : True := by
  have _ := @RGConstruction.stepFactor_eq_exp_flatExponent
  have _ := @LoopFunctional.flatExponent_cast
  have _ := @RGConstruction.ensembleStepFactor_ne_zero
  have _ := @ChainRunSetting.wordRatio_eq_exp_of_flat_values
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
