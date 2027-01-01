module

import CoreLean.WilsonLoop.Proof.SquareRemainder

/-!
# The remainder on the squares in the recovery of the step factor — [WL] `eq:recover-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:recover-step`, the square limits: the remainder on a fixed square converges along the
covers (`prop:torus-consistency`(ii), `eq:allocation`), and these limits tend to `0` with the side
by `eq:flat-remainder` and `eq:r-flat-remainder`. Still to do for the word ratios of a run: the
controlled reference gases on the traversals of a fixed square, with the clusters that do not embed
and the long arcs, and the translation of the two bounds to squares of side `(m + 1) d`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_square_remainder : True := by
  have _ := @TorusGasSequence.Controlled.tendsto_sum_density_sub.{0, 0, 0}
  have _ := @TorusGasSequence.Controlled.exists_tendsto_of_eventually_eq.{0, 0, 0, 0, 0, 0}
  have _ := @LoopFunctional.exists_tendsto_squareValue
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
