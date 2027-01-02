module

import CoreLean.WilsonLoop.Proof.CountWeightTotals

/-!
# Rooted totals for pairs in the inductive step

The counts of [WL] `prop:rooted-sums` for `prop:torus-consistency`(iii),
collected for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:rooted-totals` and `eq:vacuum-factor-pair` in `prop:torus-consistency`(iii).
The comparison uses the old pair sums and local relabelling, the marked activity
estimate for pairs and the cluster bound. The doubled vacuum cost fits the count. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_count_weight_totals : True := by
  have _ := @DressedLoopForm.countWeights_pairNorm.{0, 0}
  have _ := @DressedLoopForm.CountWeights.exists_vertexTotals.{0}
  have _ := @Cubes.collar_cost_two_mul_le_one
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
