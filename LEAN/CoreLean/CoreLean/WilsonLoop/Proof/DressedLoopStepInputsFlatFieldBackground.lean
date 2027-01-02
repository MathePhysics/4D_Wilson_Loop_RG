module

import CoreLean.WilsonLoop.Proof.FlatFieldBackground

/-!
# The background of a flat term near the trivial block field — [WL] `lem:flat-values`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:flat-values`, `lem:background-averages`, `sec:reference-gas`. At every order of a
chain run the background of a flat term is trivial over the trivial block field, and is continuous
there in the block field. The continuity concerns the background only, not the integrand, the
density or the value of a dressed form. The intended use is the evaluation of the dressed forms of
flat terms at the reference data, in [WL] `eq:flat-value-ratio` at the orders `n ≥ 1`.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_flat_field_background : True := by
  have _ := @ChainRunSetting.backgroundField_flatField_one
  have _ := @ChainRunSetting.continuousAt_backgroundField_flatField
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
