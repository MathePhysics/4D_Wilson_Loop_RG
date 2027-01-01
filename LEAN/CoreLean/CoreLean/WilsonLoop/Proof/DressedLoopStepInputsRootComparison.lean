module

import CoreLean.WilsonLoop.Proof.RootComparison

/-!
# The weights of the clusters on two tori — [WL] `eq:torus-comparison`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(i), `eq:root-bound-pair`, `eq:torus-comparison`: the sum over the
clusters at a traversal of the differences of their weights on two tori, from a bound on the pairs
of weights of the clusters which embed and the tails of the others. The common index set of the
clusters, the root bounds, the domination of the pairs and the costs of the clusters which do not
embed are hypotheses of these results.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_root_comparison : True := by
  -- `eq:root-bound-pair`, with and without the factor `e^{a°(Γ)}`: the pairs are dominated by the
  -- clusters of one gas, through a map which is injective on the compared clusters at the root.
  have _ := @ClusterGas.exists_hasSum_pairNorm_mul_exp_of_rootBounded.{0, 0, 0, 0, 0, 0, 0}
  have _ := @ClusterGas.exists_hasSum_pairNorm_of_rootBounded.{0, 0, 0, 0, 0, 0, 0}
  -- `eq:torus-comparison`: the compared clusters and the two tails of `eq:cluster-tail`.
  have _ := @ClusterGas.tsum_rootNorm_sub_le_of_pair.{0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
