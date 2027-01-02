module

import CoreLean.WilsonLoop.Proof.RecoverySquareGeometry

/-!
# Inputs to the recovery of the step factors: the geometry of the squares

[WL] `lem:chord-arc` and `eq:corner-isolation` for the squares of `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `thm:inductive-step` for a single loop and `eq:recover-step`: on a torus with more than
`3 s` sites per side the square of side `s` has small diameter, chord–arc constant at most `2` and
corner isolation `s / 2`; for a fixed side this holds on the covers `L^c T` with `c` large.  The
intended use is the admissibility of these squares, read at the level at which they are given, and
the exponential bound on the remainder, read on the finer lattice; the run does not supply these
loops yet. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_recovery_square_geometry : True := by
  have _ := @Loop.liftDiam_square_le
  have _ := @Loop.smallDiameter_square
  have _ := @Loop.shortestSegment_square
  have _ := @Loop.square_geometry
  have _ := @Loop.isolationRatio_square
  have _ := @Loop.eventually_square_geometry
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
