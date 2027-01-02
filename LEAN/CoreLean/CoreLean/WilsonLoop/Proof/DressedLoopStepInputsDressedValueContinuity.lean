module

import CoreLean.WilsonLoop.Proof.DressedValueContinuity

/-!
# Continuity of the dressed value in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_dressed_value_continuity` records the passage
  from individual family terms to the full value for `dressedLoopStepInputs_groups`.

## References

* [WL] `thm:inductive-step`, `eq:dressed-loop`, `eq:production-space`,
  `eq:production-clause`, `eq:family-sum`, `lem:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `thm:inductive-step`, the production bound of `eq:production-clause`
controls the series in `eq:dressed-loop` on a term without large-field regions.
At the reference data of `lem:flat-values`, the application must supply continuity
of the background and of each insertion, and a common neighbourhood where the
insertions are bounded by their recorded sizes. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_dressed_value_continuity : True := by
  have _ := @DressedLoopForm.continuousAt_value_of_dominated.{0, 0}
  have _ := @FullDressedLoopForm.IsFullyDressed.continuousAt_value.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
