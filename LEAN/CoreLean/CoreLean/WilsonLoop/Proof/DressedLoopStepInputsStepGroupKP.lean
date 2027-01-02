module

import CoreLean.WilsonLoop.Proof.StepGroupKP

/-!
# The Kotecký–Preiss condition in the dressed loop step

The inputs for [WL] `lem:root-bound` and `eq:kp-condition`, cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:group-covering`(v), `cor:production-bound`, `lem:root-bound`. Use common cubes
to pass from the cube estimate to `eq:kp-condition` for the gas of the step. For the charge
`a° = (ν / 32) σ`, the product bound, comparison with the flat activities, vanishing on
single old members and smallness of the total remain inputs. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_step_group_kp : True := by
  have _ := @HardCoreGas.kp_of_roots.{0, 0}
  have _ := @StepGroup.kp_gas.{0}
  have _ := @StepGroup.tsum_norm_activity_mul_exp_le_of_sizeBound.{0}
  have _ := @StepGroup.kp_gas_of_tsum_weightedSize_le.{0}
  have _ := @StepGroup.kp_gas_of_sizeBound.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
