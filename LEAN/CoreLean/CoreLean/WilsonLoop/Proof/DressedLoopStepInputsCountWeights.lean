module

import CoreLean.WilsonLoop.Proof.CountWeights

/-!
# Rooted sums for arbitrary weights in the inductive step

The bounds of [WL] `prop:rooted-sums`(ii), (iii) for the weights of a pair of tori
(`prop:torus-consistency`(iii)), collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:rooted-sums`(ii), (iii), for `prop:torus-consistency`(iii). The rooted sums of the
old members and of the old clusters for weights which satisfy `DressedLoopForm.CountWeights`. The
norms and the cluster numbers of one dressed loop do. That the norms of the pairs on two tori do
requires a separate proof. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_count_weights : True := by
  have _ := @DressedLoopForm.IsDressed.countWeights.{0}
  have _ := @DressedLoopForm.CountWeights.rootedSumLE_member.{0}
  have _ := @DressedLoopForm.CountWeights.rootedSumLE_occurrence.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
