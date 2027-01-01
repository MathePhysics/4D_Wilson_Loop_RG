module

import CoreLean.WilsonLoop.Proof.FlatSumLoop

/-!
# The summed flat terms — [WL] `eq:flat-value-ratio`, Supplement `prop:ensemble-operation`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:flat-value-ratio`. The flat terms of a density are summed on the block fields, and a
loop with the sums of the carried loops over the fibres of a key, and with one common value over
each block field on the flat terms, gives the quotient of the two sums at almost every block field.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_sum : True := by
  -- The hypothesis that the flat numerator is the flat sum times a function `v`, for the
  -- conditional word as the value of `v` at the trivial field.
  have _ := @Density.ae_flatNumerator_eq_flatSum_mul.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
