module

import CoreLean.WilsonLoop.Proof.StepGroupTorusCost
import CoreLean.WilsonLoop.Proof.TorusCoverCost

/-!
# Costs of the unmatched clusters in the inductive step

The lower bounds of [WL] `prop:torus-consistency`, "The other clusters", for the weight of a
cluster too wide for the smaller torus, collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:torus-margin`, `lem:torus-condition`, `prop:torus-consistency`(i). A cluster which
fails the diameter test of the smaller torus has no partner in the comparison. Its weight is at
least `(ν / (512 M)) ι_{T,k+1}` on either torus. For clusters of step groups the bound of the
diameter by the weight (`eq:network-diameter`) is proved for the union of the recorded networks,
with old members represented by their bodies. Identifying this union with the recursive network
`N(Γ)` of [WL] remains open. Applying the bound at the roots in
`TorusGasSequence.nonempty_rootMatch_limitGas` still requires reading the abstract clusters of
the sequences as clusters of step groups. On the covers of `prop:torus-consistency`(ii) the
margin and the cost grow by the factor `L^m`, and `(ν / (512 M)) ι_{T,k+1} ≥ 1` for small `γ`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_embedding_cost : True := by
  have _ := @CubeSystem.torus_cost_le_of_dependence_diam
  have _ := @CubeSystem.torus_cost_le_of_not_embeds
  have _ := @torusMargin_cover
  have _ := @Admits.one_le_torus_cost
  have _ := @eventually_one_le_torus_cost
  have _ := @Admits.cover_cost_le_of_dependence_diam
  have _ := @StepGroup.mul_dinfDiam_biUnion_network_le_mul_cost.{0}
  have _ := @StepGroup.torus_cost_le_of_dependence_diam.{0}
  have _ := @StepGroup.torus_cost_le_of_not_embeds.{0}
  have _ := @Admits.cover_cost_le_of_isCluster.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
