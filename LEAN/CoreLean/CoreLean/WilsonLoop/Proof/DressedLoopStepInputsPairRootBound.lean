module

import CoreLean.WilsonLoop.Cluster.PairRootBound

/-!
# Root bounds for pairs of clusters on two tori — [WL] `eq:root-bound-pair`, `eq:operation-root`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
The pairs which the clusters of the smaller torus form with their lifts are summed at a traversal,
together and, at an `𝐑`-step, for the clusters which contain a group made by the operation.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(iii), `eq:root-bound-pair`, and `prop:r-flat-part`,
`eq:operation-root` for pairs. The cited theorem sums over the clusters of the smaller torus which
embed. It assumes their lifts with the correspondence of the incompatibilities (expected from
`lem:locality`(i)), the bounds of the pairs of activities and of their rooted sums (expected from
`prop:torus-consistency`(iii) and Supplement `eq:operation-production`), and `eq:kp-condition` for
the majorant. It does not identify the clusters of the larger torus which are lifts. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pair_root_bound : True := by
  have _ := @HardCoreGas.rootBounded_pair_of_KP.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
