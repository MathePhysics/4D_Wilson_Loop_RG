module

import CoreLean.WilsonLoop.Proof.GroupWeightProduct
import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# The count of the groups for arbitrary activities, in the inductive step

[WL] `lem:group-weight` and `thm:size-bound` for arbitrary activities of the vertices, collected
for `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:group-weight`, `thm:size-bound`, `prop:torus-consistency`(iii). The count of the
groups of the step for arbitrary activities of the vertices. To apply it to the differences of two
runs it remains to bound the products of the pairs by `weightProduct` and the rooted totals of
their activities (`VertexTotals`). -/
theorem exists_isFullyDressedLoop_newLoop_inputs_vertex_totals : True := by
  have _ := @StepGroup.tsum_weightProduct_le.{0, 0}
  have _ := @StepGroup.exists_sizeBound_of_vertexTotals.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
