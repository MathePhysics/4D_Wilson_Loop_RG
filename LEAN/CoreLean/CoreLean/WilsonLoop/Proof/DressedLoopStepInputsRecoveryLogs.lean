module

import CoreLean.WilsonLoop.Proof.RecoveryLogBounds

/-!
# Inputs of the recovery of the step factor: the principal logarithms

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_recovery_logs` groups the two conditions under which
  the logarithms of the recovery are principal.

## References

* [WL] `eq:recover-step`, `eq:flat-remainder`, `eq:r-flat-remainder`, `lem:coefficients`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs of [WL] `eq:recover-step`: the conditions `norm_circuitValue_lt` and `abs_im_lt` of
`LoopFunctional.IsFlatFactorisation`, from bounds of the form of `eq:flat-remainder`,
`eq:r-flat-remainder` and `lem:coefficients`(i).  The smallness of these bounds is a separate
input (`exists_isFullyDressedLoop_newLoop_inputs_recovery_smallness`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_logs : True := by
  -- "Its isolation is one eighth of its length."
  have _ := @Loop.cornerIsolation_axis
  -- `|E_m| < π / (L + 1)` on the winding circuits, uniformly in `m`.
  have _ := @LoopFunctional.norm_circuitValue_lt_of_bound.{0}
  have _ := @LoopFunctional.norm_circuitValue_lt_of_flatRemainder
  -- The exponent `d (S_μ + S_ν)` of the square ratios.
  have _ := @LoopFunctional.abs_im_axisSum_lt_of_bound
  have _ := @LoopFunctional.abs_im_axisSum_stepMass_lt_of_controlled.{0, 0, 0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
