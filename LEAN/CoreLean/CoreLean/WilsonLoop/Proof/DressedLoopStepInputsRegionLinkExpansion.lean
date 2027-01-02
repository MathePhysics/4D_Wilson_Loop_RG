module

import CoreLean.WilsonLoop.Proof.RegionLinkExpansion

/-!
# The expansion on a term with a new region — [WL] `sec:new-region`, `eq:link-expansion`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `sec:new-region`, `eq:collar-occurrences`, `eq:link-expansion`, `prop:regrouping`. On a
term with a new region the soft interactions are expanded once, at the reference data of the term
without large-field regions; the links contain the collar occurrences. The numerical factor of an
interior group is then that of the term without regions (`lem:interior-constituents`(iii)). The
sums over the terms and over the sets of compatible groups are equal, for a word which is zero at
the marked polymers that do not occur on the term with the region. This is for
`prop:collar-groups`(i), which also needs the exterior tensors: they are not represented here.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_region_link_expansion : True := by
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkExpansion_of_subset
  have _ := @StepGroup.IsInterior.numericalFactor_extendActivity.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_preGrouping_of_subset.{0, 0}
  have _ := @DressedLoopForm.IsDressed.hasSum_regrouping_of_subset.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
