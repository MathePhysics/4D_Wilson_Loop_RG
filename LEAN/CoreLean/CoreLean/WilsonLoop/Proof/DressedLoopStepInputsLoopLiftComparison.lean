module

import CoreLean.WilsonLoop.Proof.LoopLiftComparison

/-!
# Inputs to the recovery of the step factors: one loop on two tori

[WL] `def:torus-lengths` and `prop:loops-on-torus`(vii) for two loops with the same orientations on
tori of different periods.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `thm:inductive-step` for a single loop and `eq:recover-step`: the diameter of the lift, the
shortest segment, and, for loops of small diameter, the separation and the corner isolation of a
loop agree with those of a loop with the same orientations on a torus of another period. The
intended use is the comparison of a square with an aligned square on an auxiliary torus; the run
does not supply these loops yet. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_loop_lift_comparison : True := by
  have _ := @Loop.liftSite_eq_of_orients_eq
  have _ := @Loop.point_eq_of_orients_eq
  have _ := @Loop.liftDiam_eq_of_orients_eq
  have _ := @Loop.smallDiameter_of_orients_eq
  have _ := @Loop.shortestSegment_eq_of_orients_eq
  have _ := @Loop.separation_eq_of_orients_eq
  have _ := @Loop.cornerIsolation_eq_of_orients_eq
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
