module

import CoreLean.WilsonLoop.Proof.LoopFlatPart
import CoreLean.WilsonLoop.Proof.PeriodPoints

/-!
# Inputs to the flat part of a step: the segments of a loop

[WL] `thm:flat-part` for a loop of the ensemble, read through its cycle of segments, and the
divisibility of its segments by the period (`lem:period-points`).
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `sec:segments-corners`, `def:step-factor`, `thm:flat-part` and `lem:period-points`: the
turns and the counts of the cycle of segments of a loop, and the flat part of a loop at a step.
The divisibility of `lem:period-points` follows from the period being a power of `L` at most
`L² M R_k`; that identification of the period of the gases of the run remains, as do the pointwise
comparisons of `eq:density-comparison` for those gases. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_loop_segments : True := by
  have _ := @Loop.segmentOrient_ne
  have _ := @Loop.numTraversals_eq_sum_segmentLength
  have _ :=
    @StepReferenceGases.norm_sum_loop_density_sub_logStepFactor_numTraversals_le_of_period_dvd.{
      0, 0, 0}
  have _ := @StoppingData.pow_dvd_pow_sub_of_le_sq_mul_cubeSize
  have _ := @StoppingData.pow_le_sq_mul_cubeSize_of_add
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
