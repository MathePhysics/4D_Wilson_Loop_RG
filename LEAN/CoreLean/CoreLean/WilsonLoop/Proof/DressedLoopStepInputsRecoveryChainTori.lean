module

import CoreLean.WilsonLoop.Proof.HistoryFluctBound
import CoreLean.WilsonLoop.Proof.RecoveryChainTori
import CoreLean.WilsonLoop.Proof.HistoryMomentCovers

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
  -- [WL] `prop:coefficients`(i) for `def:construction`. Given kernel decay, bound the
  -- finite fluctuation moment on every history before choosing the coupling flow.
  have _ := @ZeroCouplingSetting.eventually_hasHistoryFluctBound
  have _ := @IsStepSetting.isLevel_iff
  have _ := @add_cubeExp_add_le
  have _ := @exists_isStepSetting_of_isLevel
  have _ := @isChainLoopAt_cellNum
  have _ := @isLevelChainLoopAt_cellNum
  -- Before choosing the flow of [WL] `def:construction`, get continuity and the bound
  -- of `prop:coefficients` for the same βc as in the Core runs on the covers.
  have _ := @ParameterConstants.RunFamily.HasMomentCovers.isCollectedCoeff
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
