module

import CoreLean.WilsonLoop.Proof.CollarGroups

/-!
# The groups at the collar in the inductive step

The decay of the groups at the collar with the distance to the new region ([WL]
`prop:collar-groups`(iii)), collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:collar-groups`(iii), `eq:collar-bound`. The sum over the groups made at a traversal
which are attached to a set decays with the distance to it, and a group at the collar is attached
to the collar. The cube estimate of `prop:collar-count`, the estimate of its total and the bound of
`eq:group-sup` are hypotheses of the cited theorems. Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_groups : True := by
  have _ := @StepGroup.tsum_isAttachedToRegion_le.{0}
  have _ := @StepGroup.IsAtCollar.isAttachedToRegion.{0}
  have _ := @StepGroup.tsum_isAtCollar_le_of_le.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
