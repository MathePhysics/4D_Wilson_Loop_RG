module

import CoreLean.WilsonLoop.Proof.RecoveryRefinement

/-!
# The test loops of the recovery as refined loops — [WL] `eq:recover-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments), cited by
`dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:recover-step`, the test loops: the squares and the axis circuits of a finer lattice are
refinements of those of a coarser one, and a dilation of a refined loop is the refinement of the
dilated loop.  These, with the choice of the level, put the tests of the recovery among the loops at
a level of `thm:inductive-step`.  The chord–arc constants of the squares and circuits are
`Loop.square_geometry` and `Loop.chordArcLE_axis`.  Still to do for the word ratios of a run: to
apply the step, with these constants, to the refined loops on the covers. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_refinement : True := by
  have _ := @Loop.eq_of_base_eq_of_orients_eq
  have _ := @Loop.refine_square
  have _ := @Loop.refine_axis
  have _ := @Loop.cast_refine_square
  have _ := @Loop.cast_square
  have _ := @Loop.cast_axis
  have _ := @Loop.refine_refine_cast
  have _ := @Loop.cast_refine_refine_comm
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
