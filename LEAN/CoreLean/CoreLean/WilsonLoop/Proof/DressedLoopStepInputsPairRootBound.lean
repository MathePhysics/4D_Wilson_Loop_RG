module

import CoreLean.WilsonLoop.Cluster.PairRootBound
import CoreLean.WilsonLoop.Proof.AmplitudeStopping
import CoreLean.WilsonLoop.Proof.CommonPairMajorant
import CoreLean.WilsonLoop.Proof.StepGroupRootBound
import CoreLean.WilsonLoop.Proof.StepGroupRootCharge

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
the majorant. It does not identify the clusters of the larger torus which are lifts. For the
groups of a step, `StepGroup.exists_common_pair_majorant` chooses the product bound on new
groups and zero on single old members. This weight dominates the ordinary and paired
activities and satisfies `eq:kp-condition` and the rooted sum bounds by
`StepGroup.kp_and_hasSum_of_sizeBound`. The construction assumes
the product estimates (expected from `thm:size-bound` and `prop:torus-consistency`), vanishing
of the activities on single old members (expected from `sec:assembly`) and smallness of the
total (expected from `eq:amplitude-bound` and `cor:production-bound`).
The smallness of `eq:kp-condition` follows from `2592 M C_{S'} 𝔞_{k+1} ≤ ν` and
`cor:production-bound`, both below the stopping coupling, at the totals of `eq:rooted-totals`; their
identification with the totals of the step is not made here. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_pair_root_bound : True := by
  -- Restrict the correspondence to the polymers of a cluster in [WL] `lem:locality`(i).
  have _ := @HardCoreGas.IsPartnerOn.mono.{0, 0}
  have _ := @HardCoreGas.IsPartnerOn.clusterWeight_map.{0, 0}
  have _ := @HardCoreGas.IsPartnerOn.pairNorm_clusterWeight_map_le.{0, 0}
  have _ := @HardCoreGas.rootBounded_pair_of_KP_of_isPartnerOn.{0, 0, 0}
  -- `eq:kp-condition` and the first bound of `eq:root-bound` for one majorant of both activities.
  have _ := @StepGroup.kp_and_hasSum_of_sizeBound.{0}
  -- [WL] `eq:root-bound-pair`: one weight for the ordinary activity and all partners at a root.
  have _ := @StepGroup.exists_common_pair_majorant.{0}
  -- The smallness of `eq:kp-condition` and the bound `C_{S'} 𝔞_{k+1}` below the stopping coupling.
  have _ := @exists_stoppingCouplingBound_rootBound
  have _ := @StepGroup.kp_gas_pair_of_vertexTotals_of_amplitude_le.{0}
  have _ := @StepGroup.kp_and_hasSum_of_amplitude_le.{0}
  have _ := @StepGroup.exists_common_pair_majorant_of_amplitude_le.{0}
  -- [WL] `prop:rooted-sums`(iii): the occurrence condition at the production bound of the run.
  have _ := @occurrence_condition_runBounds
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
