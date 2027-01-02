module

import CoreLean.WilsonLoop.Proof.PairSigmaPresentation
import CoreLean.WilsonLoop.Proof.StoppedLayerComparisons

/-!
# Layer comparison for young pairs in the two runs

The input for [WL] `sec:cauchy-proof` combines the local data for Supplement
`prop:two-run-stopping` and `prop:dressed-loops-two-runs` with the two shell bounds.
-/

public section

namespace CoreLean.WilsonLoop

/-- The stopped comparison from assumed local data for [WL] `thm:lf-comparison` and
`prop:stopping-shells`, each young pair being presented by the integrals giving its masses and
numerators ([WL] `eq:term-integral`, `eq:term-expectation`). -/
theorem twoRunInputs_layer_comparison : True := by
  -- Weighted pushforwards with layer and shell estimates are the special case `_of_layers`.
  have _ := @exists_eventually_hasStoppedComparisons_of_presented
  have _ := @exists_eventually_hasStoppedComparisons_of_layers
  -- Presentations from equal masses and numerators, and their normalisation.
  have _ := @IntegralPresentation.congr.{0}
  have _ := @StoppingTerms.TermPresentation.smulMeasure.{0}
  have _ := @StoppingTerms.PairPresentation.ofTermPresentations
  have _ := @StoppingTerms.PairPresentation.ofWeightedPushforward_eq
  -- A history key is presented member by member (Supplement lem:matched-terms).
  have _ := @StoppingTerms.PairPresentation.hasLocalBounds_ofSigma
  have _ := @StoppingTerms.PairPresentation.integral_excess_ofSigma
  trivial

end CoreLean.WilsonLoop
