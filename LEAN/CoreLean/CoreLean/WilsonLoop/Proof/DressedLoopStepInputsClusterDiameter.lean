module

import CoreLean.WilsonLoop.Proof.ClusterDiameter
import CoreLean.WilsonLoop.Proof.DressedClusterDiameter

/-!
# Diameter of the cluster networks in the inductive step

The inputs from [WL] `eq:network-diameter` for the tail of the clusters of the reference gas,
collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:root-bound`, `eq:network-diameter`, `eq:cluster-tail`.
The size of a cluster bounds the diameter of its network, so that the weight `a°(Γ)` pays for the
clusters of large diameter: those of `eq:cluster-tail`, and those which do not embed in the torus
in `prop:torus-consistency`. In `lem:coefficients`(ii) the bound enters as the hypotheses `hD`
and `hD'` of `TorusGasSequence.nonempty_rootMatch_limitGas`, with network diameter as the size.
Only the argument assuming agreement on whole rays uses `ClusterGas.CrossingCost`.

For the groups of a dressed form and the union of their domains `X_W` the bound is proved, with
the geometric count `#_j(X_W) + n_j(W)/M` as the size. We still need the inclusion in `X_W`
of the network `N(W)` of a group with its merged clusters, the clauses `isConnected_domain`
and `domains_meet` of `DressedLoopForm.IsDressed` for the step `k + 1`, and the bounds `hD`
and `hD'` for the line and bent-path gases of `lem:coefficients`(ii). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_diameter : True := by
  have _ := @HardCoreGas.IsCluster.dinfDiam_biUnion_le.{0}
  have _ := @HardCoreGas.IsCluster.dinfDiam_le_mul_sum.{0}
  have _ := @DressedLoopForm.IsDressed.dinfDiam_biUnion_domain_le.{0}
  have _ := @DressedLoopForm.IsDressed.dinfDiam_biUnion_domain_le_of_isReferenceCluster.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
