module

import CoreLean.WilsonLoop.Proof.RecoverySquareBound

/-!
# The remainder on the squares in the recovery of the step factor — [WL] `eq:recover-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For the square limits of [WL] `eq:recover-step`, the combined estimate on squares of
side `(m + 1) d` gives decay of the limiting remainder. For the word ratios of a run it
remains to derive this estimate from `eq:flat-remainder` and `eq:r-flat-remainder`, prove
factorisation, and construct the controlled reference gases on each fixed square for the
limit along covers (`prop:torus-consistency`(ii), `eq:allocation`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_square_remainder : True := by
  have _ := @TorusGasSequence.Controlled.tendsto_sum_density_sub.{0, 0, 0}
  have _ := @TorusGasSequence.Controlled.exists_tendsto_of_eventually_eq.{0, 0, 0, 0, 0, 0}
  have _ := @LoopFunctional.exists_tendsto_squareValue
  have _ := @LoopFunctional.exists_tendsto_squareValue_of_bound
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
