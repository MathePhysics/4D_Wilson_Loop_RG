module

import CoreLean.WilsonLoop.Proof.ClusterValueBox
import CoreLean.WilsonLoop.Proof.CollarPairWeight

/-!
# The counts at a new region for pairs in the inductive step

The counts of [WL] `prop:collar-count` and `prop:collar-groups`(iii) for
`prop:torus-consistency`(iii), collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:collar-total` and `eq:collar-bound` in `prop:torus-consistency`(iii). The first result
gives the rooted totals with the amplitude of the polymers at the collar, for arbitrary weights of
the old members and occurrences (for pairs, `DressedLoopForm.countWeights_pairNorm`). The second
sums arbitrary sizes of the groups at the collar, with the decay in the distance to it. The third
combines them with the old pair weights and the doubled polymer cost on a term without large
fields. The bound of the marked activities for pairs (`prop:marked-size`, `prop:collar-size`,
`eq:vacuum-factor-pair`), the sums over the groups with one vertex set (`lem:group-weight`) and the
bound of the pair norms by the group products (`eq:group-sup`, `lem:pair-norm`) are hypotheses.
The fourth proves the weighted cluster bound of the third from one activity `Hm` with the vacuum
bound `eq:vacuum-activity-bound` (assumed; expected from Core `lem:activity-sum`(i) via
[WL] `sec:marked-polymers`, with `Hm` the supremum `H̄` of Core `lem:fluctuation-kp`(iv)).

The remaining results need no such `Hm`: the explicit right side of `eq:vacuum-activity-bound`, the
vacuum majorant, satisfies that bound and dominates every activity which does. Its rate condition
follows from `κ ≥ 10 κ₂`, at which Core `cor:step-kp` gives the vacuum bound. With it the common
product of `lem:group-weight` needs only the vacuum bound of each activity, and `eq:group-sup`
bounds each presentation with vacuum-bounded activities by the product of the box. The collar sum
for pairs then has its sums over the groups with one vertex set proved, next with the constant
`8 e^{2ν} E'_α / ν` of `eq:collar-bound` (without its factor `3⁴`), whose smallness conditions hold
below a stopping coupling. The vacuum bound of the reference activity is assumed (expected from Core
`cor:step-kp`), and so is the domination of the pair norms by the product of the box (expected from
`eq:group-sup` and `lem:pair-norm`(ii)). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_count_pair : True := by
  have _ := @DressedLoopForm.CountWeights.exists_vertexTotals_collar.{0}
  have _ := @StepGroup.tsum_isAtCollar_le_of_vertexTotals.{0}
  have _ := @StepGroup.tsum_isAtCollar_le_pairNorm.{0, 0}
  have _ := @StepGroup.tsum_isAtCollar_le_pairNorm_of_isVacuumBounded.{0, 0}
  have _ := @CubeGrid.isVacuumBounded_vacuumMajorant
  have _ := @two_pow_nine_mul_le_ten_kappa2
  have _ := @StepGroup.exists_common_groupProduct_of_forall_isVacuumBounded.{0, 0}
  have _ := @StepGroup.groupProduct_weightProduct_le_of_isVacuumBounded.{0, 0}
  have _ := @StepGroup.tsum_isAtCollar_le_pairNorm_of_clusterValueBox.{0, 0}
  have _ := @StepGroup.tsum_isAtCollar_le_pairNorm_of_le.{0, 0}
  have _ := @exists_stoppingCouplingBound_collarTotals_pair
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
