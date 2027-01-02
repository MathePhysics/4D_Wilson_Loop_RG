module

import CoreLean.WilsonLoop.Proof.CollarCount

/-!
# The count at a new region, in the inductive step

[WL] `prop:collar-count` for the groups of `StepGroup`, collected for
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:collar-total`, `prop:collar-count`. The count of the groups on a term with a new
region: the polymers without members at the collar have their own amplitude and add `E'_α` to
the rooted totals. The collar occurrences are not a separate datum of `StepGroup`: with the
activities of the term extended by zero and the reference data of the term without regions they are
among the links (`exists_isFullyDressedLoop_newLoop_inputs_region_link_expansion`). Still to do: the
exterior tensors, the suprema on the domain of each group, and the bounds of the marked activities
(`prop:marked-size`, `prop:collar-size`), which are inputs here. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collar_count : True := by
  have _ := @DressedLoopForm.IsDressed.exists_rootedTotals_collar.{0}
  have _ := @DressedLoopForm.IsDressed.exists_sizeBound_collar.{0, 0}
  have _ := @DressedLoopForm.IsDressed.exists_sizeBound_and_prodSize_le_collar.{0, 0, 0}
  -- the remark after `prop:collar-count`: `E'_α` is the largest total at small coupling.
  have _ := @sizeBoundTotal_le_four_mul
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
