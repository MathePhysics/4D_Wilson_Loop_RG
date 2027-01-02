module

import CoreLean.WilsonLoop.Proof.StepGroupNetwork

/-!
# The network diameter in the inductive step and the corner coefficient

The geometry for [WL] `eq:network-diameter` and `eq:cluster-tail`, collected by
`dressedLoopStepInputs_groups` and `coreAttachments`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:group-covering`(iv)–(v), `eq:network-diameter`, `eq:cluster-tail`.
The recorded network equals the whole domain in fine sites, with old members represented
by their bodies. The cluster bound gives the cost estimate for the tail. For the matching
in `lem:coefficients`(ii), this is the estimate for step groups corresponding to the cost
hypotheses of `TorusGasSequence.nonempty_rootMatch_limitGas`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_network : True := by
  have _ := @StepGroup.mem_network.{0}
  have _ := @StepGroup.ends_subset_network.{0}
  have _ := @StepGroup.network_subset.{0}
  have _ := @StepGroup.dinfDiam_domain_le.{0}
  have _ := @StepGroup.dinfDiam_biUnion_domain_le_of_isCluster.{0}
  have _ := @StepGroup.dinfDiam_biUnion_network_le_of_isCluster.{0}
  have _ := @StepGroup.mul_dinfDiam_biUnion_network_le_cost.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
