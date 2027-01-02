module

import CoreLean.WilsonLoop.Proof.CarriedPointwise

/-!
# The pointwise bound of the carried groups — [WL] `prop:carried-sup`, `eq:carried-pointwise`

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `eq:carried-pointwise` and `prop:torus-consistency`(iii): the three parts of
`prop:one-carried` joined into the bound of one carried group, for one insertion and for the pair of
insertions on two tori in the norms `N` and `𝒩` of `eq:pair-norm`. The supremum over the points of
the step is the hypothesis `hstep` of `DressedLoopForm.tsum_carried_le_of_sizes`, and the last
result is `eq:carried-sup` for pairs. The identification of the insertions as functions on the same
space of pairs (expected from the proof of `prop:torus-consistency`(iii); arguments of the larger
torus which are not lifts are not covered), the position of the points (expected from
`lem:space-inclusion`), the production bound of the pairs (expected from `cor:production-bound` for
the pairs) and the sum over the real pairs (expected from `eq:tail-clause`) are assumed there.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_carried_pointwise : True := by
  -- `eq:excess-covariant` for the pair, and the three cases at one point.
  have _ := @TermGroup.pairNorm_insertion_le_two_mul.{0}
  have _ := @TermGroup.pairNorm_insertion_le_excessFactor.{0}
  have _ := @TermGroup.norm_insertion_le_excessFactor.{0}
  -- the suprema over the points of the step, and the insertion of a form.
  have _ := @TermGroup.pairSup_insertion_le.{0}
  have _ := @iSup_ofReal_pairNorm_le_pairSup.{0, 0, 0}
  -- For the real backgrounds in `eq:tail-clause`, pass from pointwise bounds to `𝒩`.
  have _ := @pairSup_le_two_mul_iSup_ofReal_pairNorm.{0, 0, 0}
  have _ := @TermGroup.iSup_enorm_insertion_le.{0}
  have _ := @FullDressedLoopForm.iSup_enorm_insertion_le.{0}
  -- the radii of the run in the conditions on the points.
  have _ := @carriedPoints_runBounds
  -- `eq:carried-sup` for the pairs; for one torus the real part is bounded by the levels.
  have _ := @DressedLoopForm.tsum_pairSup_insertion_le.{0}
  have _ := @DressedLoopForm.tsum_supMultiplier_le_of_perInsertion.{0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
