module

import CoreLean.WilsonLoop.Proof.PairedCovers
import CoreLean.WilsonLoop.Proof.TubeSettingTorusControl
import CoreLean.WilsonLoop.Proof.WeightedCoverComparison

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
independence of the limit weights from the covers. In `controlled_of_weighted_readings` the
ordinary root bound and the comparison follow from a single weighted polymer estimate. The
readings, the common majorant, its weighted bounds and the cost outside the comparison are
assumed there. At the scales of a tube setting the rate is `c^Z ι_{T_m,k+1}`, and
`Admits.controlled_of_weighted_readings` derives `c^Z ι_{T,k+1} ≥ 1` from
`eq:torus-margin-bound` under the assumption `log ĝ_{k+1}⁻² ≥ 512 / ν`. Independence
requires the comparison on common covers.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_paired_covers : True := by
  have _ := @TorusGasSequence.controlled_of_pair_bounds.{0, 0, 0}
  have _ := @TorusGasSequence.controlled_of_weighted_readings.{0, 0, 0, 0, 0}
  have _ := @Admits.controlled_of_weighted_readings.{0, 0, 0, 0, 0}
  have _ := @torus_cost_le_torusMargin_div
  have _ := @TorusGasSequence.TorusConsistent.limitWeight_eq_of_common_covers.{0, 0, 0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
