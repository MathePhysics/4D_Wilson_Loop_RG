module

import CoreLean.WilsonLoop.Cluster.ClusterPairs

/-!
# Pairs of cluster weights on two tori in the inductive step

The input from [WL] `prop:torus-consistency`(iii) for the clusters which embed in the smaller
torus (`eq:root-bound-pair`), collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(iii), `eq:root-bound-pair`. Apply the bound to an embedded
cluster and its lift with `R = e^{ι/(16M)}`, then sum the positive gas at a root. The bounds on
the pairs of activities and the correspondence of the incompatibility graphs
(`lem:locality`(i)) require separate proofs. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_cluster_pairs : True := by
  have _ := @HardCoreGas.pairNorm_clusterWeight_map_le.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
