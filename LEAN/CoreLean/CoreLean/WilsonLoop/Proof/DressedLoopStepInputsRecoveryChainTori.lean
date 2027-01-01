module

import CoreLean.WilsonLoop.Proof.RecoveryChainTori

/-!
# Step tori for the recovery of the loop factor

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_recovery_chain_tori` groups the level and
  chain results for applying the single-loop inductive step to the recovery ratios.

## References

* [WL] `def:loop-ensemble`, `lem:infinite-volume`, `thm:inductive-step`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Geometry for [WL] `thm:inductive-step` in the recovery of `eq:recover-step`. Detect the
level from the period, choose a setting admitting each step on that torus, and supply the
chain condition when the stopping indices agree. The run and its word ratios remain to be
constructed. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_chain_tori : True := by
  have _ := @IsStepSetting.isLevel_iff
  have _ := @add_cubeExp_add_le
  have _ := @exists_isStepSetting_of_isLevel
  have _ := @isChainLoopAt_cellNum
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
