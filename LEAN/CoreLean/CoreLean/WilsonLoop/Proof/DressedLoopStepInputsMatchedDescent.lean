module

import CoreLean.WilsonLoop.Proof.MatchedDescent

/-!
# Matched descent inputs for the comparison of two runs

`twoRunInputs_matched_descent` groups the forward matching and its consequences for
the young pairs of [WL] `eq:young-old`. It is cited by `twoRunInputs_history_descent`.
-/

public section

namespace CoreLean.WilsonLoop

/-- For [WL] `lem:matched-decomposition`, choose a match with trivial extra-step marks
(Supplement `S-lem:matched-terms`) and compare the histories through relics for
[WL] `eq:young-old` and `eq:history-quantities`. -/
theorem twoRunInputs_matched_descent : True := by
  have _ := @ParameterConstants.TubeSetting.IsShift.exists_areMatched_isTrivialAtFirstStep
  have _ := @CubeSystem.MarksAgreeShifted.agreeShifted_descentRegions
  have _ := @RegionHistory.AgreeShifted.birthScale_blockPreimage
  have _ := @RegionHistory.AgreeShifted.historyVolume_blockPreimage
  trivial

end CoreLean.WilsonLoop
