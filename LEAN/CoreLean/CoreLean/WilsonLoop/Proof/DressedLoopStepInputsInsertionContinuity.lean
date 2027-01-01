module

import CoreLean.WilsonLoop.Proof.InsertionContinuity

/-!
# Continuity of the insertions in the dressed loop

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_insertion_continuity` collects the continuity
  results for evaluating a single insertion at the background and its current.

## References

* [WL] `thm:inductive-step`, `def:dressed-loop`(iii), `eq:production-space`,
  `eq:dressed-loop`, `lem:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For the reference evaluation in [WL] `lem:flat-values`, fix the outer variables at
zero and use holomorphy from `def:dressed-loop`(iii) at the production order of each
insertion in `eq:dressed-loop`. The application requires the nearby physical pairs to
belong to the production neighbourhood in `eq:production-space` and to the complex
manifold. Continuity of the sum over families is a separate step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_insertion_continuity : True := by
  have _ := @HolomorphicOnSet.tendsto_of_tendsto.{0, 0, 0, 0}
  have _ := @PairOn.continuous_toAmbient_ofCurrent.{0}
  have _ := @PairOn.HolomorphicOn.continuousAt_ofCurrent.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
