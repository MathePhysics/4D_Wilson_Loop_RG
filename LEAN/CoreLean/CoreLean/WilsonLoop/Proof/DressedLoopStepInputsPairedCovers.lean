module

import CoreLean.WilsonLoop.Proof.PairedCovers

/-!
# Successive covers and the common limit of the weights — [WL] `prop:torus-consistency`(ii)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `prop:torus-consistency`(ii), `eq:torus-comparison`, `eq:torus-limit`: the control of the
reference gases along successive covers, which `StepReferenceGases.lineCoefficient_spec`,
`StepReferenceGases.cornerCoefficient_spec` and, on a fixed square,
`TorusGasSequence.Controlled.exists_tendsto_of_eventually_eq` take as a hypothesis, and the
independence of the limit weights from the covers. The root bounds, the bounds on the pairs, the
costs of the clusters which are not compared and the comparison on common covers are hypotheses of
these results.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_paired_covers : True := by
  have _ := @TorusGasSequence.controlled_of_pair_bounds.{0, 0, 0}
  have _ := @TorusGasSequence.TorusConsistent.limitWeight_eq_of_common_covers.{0, 0, 0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
