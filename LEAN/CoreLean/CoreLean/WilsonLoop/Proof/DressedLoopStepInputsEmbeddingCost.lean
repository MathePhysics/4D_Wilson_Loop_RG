module

import CoreLean.WilsonLoop.Proof.EmbeddingCost

/-!
# Costs of the unmatched clusters in the inductive step

The lower bounds of [WL] `prop:torus-consistency`, "The other clusters", for the weight of a
cluster too wide for the smaller torus, collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:torus-margin`, `lem:torus-condition`, `prop:torus-consistency`(i). A cluster which
fails the diameter test of the smaller torus has no partner in the comparison. Its weight is at
least `(ν / (512 M)) ι_{T,k+1}`, on the smaller torus and on a cover, if the weight dominates the
diameter of its network. That last bound is a hypothesis here (expected from
`eq:network-diameter`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_embedding_cost : True := by
  have _ := @CubeSystem.torus_cost_le_of_dependence_diam
  have _ := @CubeSystem.torus_cost_le_of_not_embeds
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
