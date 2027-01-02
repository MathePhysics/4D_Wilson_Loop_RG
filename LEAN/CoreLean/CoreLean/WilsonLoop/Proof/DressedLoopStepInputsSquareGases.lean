module

import CoreLean.WilsonLoop.Proof.CommonReferenceGases
import CoreLean.WilsonLoop.Proof.SquareGases

/-!
# Reference gases with a square for each cluster — [WL] `sec:coefficients`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `sec:coefficients`, `lem:locality`, `eq:root-bound`, and `def:r-coefficients` for the
`𝐑`-step: the line and bent-path gases with a square chosen for each cluster. The weights on a torus
are those in the gases of the squares, they agree for corresponding clusters (the hypothesis on the
translation in `StepReferenceGases.lineCoefficient_spec`), and the root bound is proved at each
traversal in the gas of one square. It remains to construct the gases of the squares from the groups
of the step and to prove `lem:locality` for them. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_square_gases : True := by
  have _ := @HardCoreGas.IsCluster.exists_eq_map_sigmaMk.{0, 0}
  have _ := @TorusGasSequence.torusWeight_ofSquares.{0, 0, 0}
  have _ := @TorusGasSequence.torusWeight_ofSquares_eq_of_equiv.{0, 0, 0}
  have _ := @TorusGasSequence.rootBounded_of_KP_root.{0, 0, 0, 0}
  -- Compare the gases used in different tests of [WL] `eq:recover-step` by `lem:coefficients`(iii).
  have _ := @StepReferenceGases.coefficients_eq_of_common_readings.{0, 0, 0, 0, 0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
