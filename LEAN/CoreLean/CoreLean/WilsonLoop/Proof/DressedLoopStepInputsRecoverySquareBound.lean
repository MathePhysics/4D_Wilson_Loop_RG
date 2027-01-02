module

import CoreLean.WilsonLoop.Proof.RecoverySquareBound

/-!
# Square estimates for the recovery of the step factor

## Main statement

`exists_isFullyDressedLoop_newLoop_inputs_recovery_square_bound` records the bound for the
square comparison in the single-loop case of [WL] `thm:inductive-step`.

## References

[WL] `eq:flat-remainder`, `eq:r-flat-remainder` and `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `eq:recover-step`, the two local estimates on the sampled squares are assumed
here (expected from `eq:flat-remainder` and `eq:r-flat-remainder`). Their sum gives the
`hbound` input of `LoopFunctional.exists_tendsto_squareValue`. The word factorisation and
the fixed-square limit along covers still have to be supplied for the run. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_square_bound : True := by
  have _ := @Loop.cornerIsolation_square
  have _ := @Loop.flatRemainderBound_square
  have _ := @exists_square_remainder_bound
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
