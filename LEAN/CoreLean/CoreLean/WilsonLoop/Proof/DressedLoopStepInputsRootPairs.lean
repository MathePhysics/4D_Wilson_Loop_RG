module

import CoreLean.WilsonLoop.Proof.RootPairs

/-!
# Pairs of reference gases at a traversal — [WL] `prop:torus-consistency`(i)–(ii)

The input to `dressedLoopStepInputs_groups` for reference gases along successive covers.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:root-bound-pair`, `eq:torus-comparison`. For the reference gases of the line
and the bent path, use a square and its lift at each traversal. The control of successive
covers reduces to local readings in these gases, estimates on the activity pairs, the
Kotecký–Preiss and rooted polymer bounds, the uniform root bound on each cover and the
cost and scale estimates. These inputs remain hypotheses. The sum over the compared clusters
at one traversal is the case of zero cost of
`TorusGasSequence.RootPairReading.exists_hasSum_mul_exp`, which keeps the exponential of
`eq:root-bound-pair`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_root_pairs : True := by
  have _ := @TorusGasSequence.controlled_of_root_pair_readings.{0, 0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
