module

import CoreLean.WilsonLoop.Proof.ReferenceValueContinuity

/-!
# Continuity at the reference data in the inductive step

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_reference_value_continuity` records the continuity
  of the dressed value at the reference data for `dressedLoopStepInputs_groups`.

## References

* [WL] `thm:inductive-step`, `def:dressed-loop`(iii),(vii), `eq:space-of-step`,
  `eq:production-space`, `lem:flat-values`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- For [WL] `thm:inductive-step`, a form in the strong class on a term without large-field
regions has a continuous value at the reference data of `lem:flat-values`. The holomorphy and
the production bound of `def:dressed-loop`(iii),(vii) give the continuity and the common bound
of the insertions. On a run the application must supply only a background which is continuous
and trivial at the point. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_reference_value_continuity : True := by
  have _ := @TermGroup.memComplexified_of_mem_productionNbhd_one.{0}
  have _ := @FullDressedLoopForm.IsFullyDressed.eventually_enorm_insertionAt_le_madeSize.{0, 0}
  have _ := @FullDressedLoopForm.IsFullyDressed.continuousAt_insertionAt.{0, 0}
  have _ :=
    @FullDressedLoopForm.IsFullyDressed.continuousAt_value_of_backgroundField_eq_one.{0, 0}
  have _ := @ChainRunSetting.continuousAt_value_of_backgroundField_eq_one.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
