module

import CoreLean.WilsonLoop.Core.GradientProductGauge
import CoreLean.WilsonLoop.Core.TensorDivergenceNear
import CoreLean.WilsonLoop.Core.TwoRunCurlDefect
import CoreLean.WilsonLoop.Core.TwoRunCurlPairing
import CoreLean.WilsonLoop.Core.TwoRunGradientDefectSum
import CoreLean.WilsonLoop.Core.TwoRunScalarPairing
import CoreLean.WilsonLoop.Core.TwoRunValuePairing

/-!
# Inputs for the gradient difference of two runs

## Main statement

* `twoRunInputs_gradient_defect` groups the lift in a flat gauge, the tensor divergence,
  the curl defect, the curl, scalar and value pairings, the local divergence comparison and the
  addition of the two supported sources.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`, `lem:form-lift`(iv),
  `lem:tensor-divergence`(i).
-/

public section

namespace CoreLean.WilsonLoop

/-- Inputs for the first entry, local products, pairings and final addition in Supplement
`prop:two-run-gradients`, `eq:two-run-gradient-triple`. -/
theorem twoRunInputs_gradient_defect : True := by
  have _ := @Lattices.SeqDom.IsLocalShift.firstFormLiftT_eq
  have _ := @TwoRunStep.exists_torusLiftT_gauge_of_isFlatGauge
  have _ := @TwoRunStep.exists_source_of_isTensorFormNear
  have _ := @TwoRunStep.exists_source_of_isTensorFormNear_of_largeRadius
  have _ := @TwoRunStep.exists_curl_defect
  have _ := @TwoRunStep.exists_pair_curl_sub_le
  have _ := @TwoRunStep.exists_pair_scalar_sub_le
  have _ := @TwoRunStep.exists_pair_value_sub_le
  have _ := @TwoRunStep.hasGradientDefect_of_split
  have _ := @TwoRunStep.Ds2_eq_of_eqOn_plaquettes
  trivial

end CoreLean.WilsonLoop
