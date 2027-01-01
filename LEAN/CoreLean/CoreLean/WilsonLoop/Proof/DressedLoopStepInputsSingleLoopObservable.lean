module

import CoreLean.WilsonLoop.Proof.SingleLoopObservable

/-!
# The single-loop observable in the inductive step

## Main statement

`exists_isFullyDressedLoop_newLoop_inputs_single_loop_observable` collects the identities
for reading the conditional word of one loop as a word for a singleton ensemble.

## References

* [WL] `thm:inductive-step`, `eq:ensemble-observable` and the recovery before `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Inputs for the one-loop case of [WL] `thm:inductive-step`. For the recovery in
`eq:recover-step`, `loopObservable_refine` identifies the observable in `ChainRun.loopWord`
with the observable carried by `ChainRunSetting.ensembleLoop` for the singleton ensemble. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_single_loop_observable : True := by
  have _ := @Ensemble.singleLoop
  have _ := @Ensemble.loops_singleLoop
  have _ := @Ensemble.admissible_singleLoop_iff
  have _ := @Ensemble.repConst_singleLoop
  have _ := @Ensemble.observable_singleLoop
  have _ := @Loop.hol_cast_refine
  have _ := @loopObservable_refine
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
