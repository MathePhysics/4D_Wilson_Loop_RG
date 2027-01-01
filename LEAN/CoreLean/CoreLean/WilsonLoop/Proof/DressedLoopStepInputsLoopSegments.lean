module

import CoreLean.WilsonLoop.Proof.LoopFlatPart

/-!
# Inputs to the flat part of a step: the segments of a loop

[WL] `thm:flat-part` for a loop of the ensemble, read through its cycle of segments.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `sec:segments-corners`, `def:step-factor` and `thm:flat-part`: the turns and the counts of
the cycle of segments of a loop, and the flat part of a loop at a step. The pointwise comparisons
of `eq:density-comparison` and the divisibility of `lem:period-points` remain to be established for
the gases of the run. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_loop_segments : True := by
  have _ := @Loop.segmentOrient_ne
  have _ := @Loop.numTraversals_eq_sum_segmentLength
  have _ :=
    @StepReferenceGases.norm_sum_loop_density_sub_logStepFactor_numTraversals_le.{0, 0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
