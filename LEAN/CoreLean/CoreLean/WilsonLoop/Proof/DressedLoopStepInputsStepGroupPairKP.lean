module

import CoreLean.WilsonLoop.Proof.ClusterValueBox
import CoreLean.WilsonLoop.Proof.PairSizeBound
import CoreLean.WilsonLoop.Proof.StepGroupPairKP
import CoreLean.WilsonLoop.Proof.TransportStopping

/-!
# Production and the Kotecký–Preiss condition for pairs in the dressed loop step

The group estimates for [WL] `prop:torus-consistency`(iii), collected by
`dressedLoopStepInputs_groups` and `stepFactorRecoveryInputs`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `cor:production-bound`, `lem:root-bound`, `eq:kp-condition`, `eq:root-bound-pair`.
For `TorusGasSequence.controlled_of_root_pairs`, take the pair norm of the flat activities
as majorant on each cover. The forms with two rates keep an extra weight `exp (y σ)`, as in
`eq:root-bound-pair`, where it is `exp a°`. The rooted totals, product estimates, vanishing on
single members and smallness remain inputs. To use the resulting gas and rooted bounds one must
also match the second activity to the partner on every compared cluster. On the box of cluster
values bounded by `φ̄` (`lem:group-weight`) the cluster bounds reduce to the vacuum bound and the
smallness, which follow from one activity with the vacuum bound of Core `lem:fluctuation-kp`. For
the pair weights this bound also gives the charged vertex totals, so the size bound of
`thm:size-bound` holds with a total that depends on the constants of the step only; the bound of
the marked factors before the charges remains an input. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_pair_kp : True := by
  -- [WL] `prop:torus-consistency`(iii), count one product before choosing the partner.
  have _ := @StepGroup.exists_common_groupProduct.{0, 0, 0}
  -- [WL] `lem:group-weight`: every use of the cluster bounds factors through the box of values
  -- bounded by `φ̄`; there they follow from the vacuum bound of a dominating activity.
  have _ := @StepGroup.clusterBounds_iff_clusterValueBox.{0}
  have _ := @StepGroup.exists_common_groupProduct_clusterValueBox.{0, 0}
  have _ := @StepGroup.exists_common_groupProduct_of_isVacuumBounded.{0, 0}
  -- [WL] `thm:size-bound` for the pair weights: the charged vertex totals are proved at the doubled
  -- cost of `eq:vacuum-factor-pair`. This gives one size bound, the common majorant and the gas.
  have _ := @StepGroup.clusterBounds_clusterValueBox_of_isVacuumBounded
  have _ := @DressedLoopForm.CountWeights.exists_vertexTotals_of_isVacuumBounded.{0}
  have _ := @StepGroup.exists_common_groupProduct_pairNorm.{0, 0, 0}
  have _ := @StepGroup.exists_common_pair_majorant_pairNorm.{0, 0}
  have _ := @StepGroup.kp_gas_pair_pairNorm.{0, 0}
  -- The transport restriction `τ ≤ ν / M` of these products, with `τ = c'_𝒞 √ĝ_{n+1}`, holds
  -- below the stopping coupling (`lem:group-weight`, `sec:assembly`).
  have _ := @exists_stoppingCouplingBound_transport
  have _ := @StepGroup.tsum_weightedSize_le_of_vertexTotals.{0}
  have _ := @StepGroup.kp_gas_of_weightedSize_le_of_add_le.{0}
  have _ := @StepGroup.kp_gas_of_weightedSize_le.{0}
  have _ := @StepGroup.kp_gas_pair_of_vertexTotals_of_add_le.{0}
  have _ := @StepGroup.kp_gas_pair_of_vertexTotals.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
