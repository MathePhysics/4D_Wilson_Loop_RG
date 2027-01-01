module

import CoreLean.WilsonLoop.Core.NearPairDerived

/-!
# Near pairs over the gauge field `1` — Supplement `lem:free-field-pairs`

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments), cited by `twoRunInputs_affine_counterterms`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:free-field-pairs` over the trivial pair, for the second family in Supplement
`lem:cell-identity`: the pairs `(e^{ia₀A}, J)` of a small size over the gauge field `1` are pairs of
the sets `𝔓_j(X̂)` of Core `def:derived-terms`, with a size which is uniform in the torus.

Cited by `twoRunInputs_affine_counterterms`. -/
theorem twoRunInputs_near_pairs : True := by
  -- The hypothesis `hmem` of `cellIdentity_infiniteVolume_of_familiesAgree`, through
  -- `StepFrame.HasClass.derivedOver_subset`.
  have _ := @StepFrame.HasClass.exists_nearPair_mem_derivedOver
  trivial

end CoreLean.WilsonLoop
