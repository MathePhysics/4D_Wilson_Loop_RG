module

import CoreLean.WilsonLoop.Proof.CoverAllocation
import CoreLean.WilsonLoop.Proof.SquareRemainder

/-!
# The allocation of a fixed square along the covers — [WL] `eq:allocation`, `eq:recover-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:allocation` on a fixed square along the covers, for the inner limit in the paragraph
before `eq:recover-step`: the densities at the traversals converge if the clusters at the roots on
consecutive covers match with summable errors and tails, without common keys for the clusters. The
second result applies to the ordinary clusters and to those of the `𝐑`-operation
(`prop:r-flat-part`) separately, and the sum of the two limits is the hypothesis on the inner limit
in `LoopFunctional.exists_tendsto_squareValue`. Still to do for the word ratios of a run: the
matches (`lem:locality`, `prop:torus-consistency`(i)), with the long arcs, and the summability. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cover_allocation : True := by
  have _ := @ClusterGas.exists_tendsto_density_of_rootMatch.{0, 0, 0}
  have _ := @ClusterGas.exists_tendsto_sum_density_sub_of_rootMatch.{0, 0, 0}
  have _ := @LoopFunctional.exists_tendsto_squareValue
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
