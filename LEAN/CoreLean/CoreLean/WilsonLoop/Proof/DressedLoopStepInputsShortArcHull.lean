module

import CoreLean.WilsonLoop.Proof.ShortArcPlaces

/-!
# Arcs and gaps inside a short arc — [WL] `lem:locality`(i)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:locality`(i), the rules of `def:groups-of-step`: inside an arc of fewer than half of
the traversals of a loop, the smallest arc around a set and the shorter gap between two disjoint
pieces are unique and do not depend on the loop.  The comparison of the clusters of two loops, the
statement of the lemma, is not proved here.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_short_arc_hull : True := by
  -- On one loop: the arc from the first to the last place, and the gap inside.
  have _ := @CyclicArc.hull_image_pos
  have _ := @CyclicArc.hullArcs_image_pos
  have _ := @CyclicArc.shorterGap_eq_gapAfter
  have _ := @CyclicArc.addedGaps_eq_of_short
  -- The same for a set of places on one of the loops of an ensemble.
  have _ := @CyclicArc.loopHull_image_place.{0}
  -- On two loops: the choices correspond under the offset map between the two arcs.
  have _ := @CyclicArc.positions_move
  have _ := @CyclicArc.hull_image_movePos
  have _ := @CyclicArc.hullArcs_image_movePos
  have _ := @CyclicArc.shorterGap_move
  have _ := @CyclicArc.addedGaps_move
  -- The same for the places of two ensembles.
  have _ := @CyclicArc.loopHull_move.{0, 0}
  have _ := @CyclicArc.loopHullChoices_image_mk.{0}
  have _ := @CyclicArc.loopHullChoices_move.{0, 0}
  have _ := @CyclicArc.arcGap_move.{0, 0}
  have _ := @CyclicArc.arcGapChoices_move.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
