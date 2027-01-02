module

import CoreLean.WilsonLoop.Proof.CornerComparison
import CoreLean.WilsonLoop.Proof.CornerMatch

/-!
# The corner coefficient from matches of short clusters — [WL] `lem:coefficients`(ii)

Inputs of the inductive step (have-attachments), cited by `dressedLoopStepInputs_groups`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- [WL] `lem:coefficients`(ii) and `eq:corner-coefficient-bound`: the density of the bent path
against those of its two lines, and the bound on the corner coefficient. The correspondence of the
clusters with a short network (expected from `lem:locality`(i)) and the cost of the others (expected
from `eq:network-diameter`) are hypotheses of these results.

Cited by `dressedLoopStepInputs_groups`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_corner_match : True := by
  -- The clusters of short network, with equal weights on large tori, match the limit gases.
  have _ := @TorusGasSequence.nonempty_rootMatch_limitGas.{0, 0, 0, 0, 0, 0}
  -- The decay of `a_{v,w} - k_{v,w}` and the bound on `ζ_{v,w}` from these matches.
  have _ := @ClusterGas.norm_cornerExcess_le_of_rootMatch.{0, 0, 0, 0}
  have _ := @StepReferenceGases.cornerCoefficient_spec_of_rootMatch.{0, 0, 0, 0}
  -- The same from the short clusters, each pair compared on covers of its own.
  have _ := @StepReferenceGases.cornerCoefficient_spec_of_short_comparisons.{0, 0, 0, 0}
  have _ := @TorusGasSequence.MatchesShort.refl.{0, 0}
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
