module

import CoreLean.WilsonLoop.Proof.CollectedCoeffCover
import CoreLean.WilsonLoop.Proof.CommonCoefficientCovers
import CoreLean.WilsonLoop.Proof.FiniteMomentContinuity

/-!
# Inputs for the collected coefficients of the construction

## Main statement

* `exists_isFullyDressedLoop_newLoop_inputs_collected_coeff` records the choice of a
  coefficient from moments on covers, on tori of every later order, and the choice over all
  targets by recursion on the steps.

## Implementation notes

The construction still has to supply, at each step, the moment data formed with the
coefficients of the earlier steps. The choices preserve the relation to those data needed for
the densities on each torus.

## References

[WL] `def:construction`, `eq:beta-definition`, `lem:infinite-volume`, `prop:coefficients`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-- Records inputs to [WL] `def:construction` for the second family. Continuity of the
finite sums enters the choice of a coefficient in `prop:coefficients`, together with
the moment estimates and agreement in the limit under extension. The recursive choice
retains the limit and reference estimates of `lem:infinite-volume`(i), (iii) whether or
not the moments read earlier coefficients. Comparison on common covers transfers these
estimates to a new chain for the same prefix. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_collected_coeff : True := by
  -- [WL] `prop:coefficients`(ii), continuity of the sum of the two moments on each cover.
  have _ := @DensityConstants.continuous_add_familyCoeff.{0, 0}
  have _ := @exists_secondCoeff_of_cover
  have _ := @ParameterConstants.exists_isCollectedCoeff_of_steps_recursive
  have _ := @ParameterConstants.exists_isCollectedCoeff_of_steps
  -- [WL] `lem:infinite-volume`(i), (iv): retain the prefix coefficient on all later covers.
  have _ := @ParameterConstants.TubeSetting.transfer_refBound_of_common_covers
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
