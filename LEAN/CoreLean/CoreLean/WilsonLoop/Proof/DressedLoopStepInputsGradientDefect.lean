module

import CoreLean.WilsonLoop.Core.GradientProductGauge
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TensorDivergenceNear
import CoreLean.WilsonLoop.Core.TwoRunCubicColumn
import CoreLean.WilsonLoop.Core.TwoRunCubicTranspose
import CoreLean.WilsonLoop.Core.TwoRunCurlDefect
import CoreLean.WilsonLoop.Core.TwoRunCurlPairing
import CoreLean.WilsonLoop.Core.TwoRunCurrentPairing
import CoreLean.WilsonLoop.Core.TwoRunCurvatureDefect
import CoreLean.WilsonLoop.Core.TwoRunGradientDefectSum
import CoreLean.WilsonLoop.Core.TwoRunScalarPairing
import CoreLean.WilsonLoop.Core.TwoRunTransposeArgPairing
import CoreLean.WilsonLoop.Core.TwoRunTransposeTerms
import CoreLean.WilsonLoop.Core.TwoRunValueDefect
import CoreLean.WilsonLoop.Core.TwoRunValuePairing

/-!
# Inputs for the gradient difference of two runs

## Main statement

* `twoRunInputs_gradient_defect` groups the lift in a flat gauge, the tensor divergence,
  the curl and curvature defects, the curl, scalar and value pairings, the local divergence
  comparison, the transposed terms, the small value entry and the sum of the supported sources.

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
  have _ := @Lattices.SeqDom.IsLocalShift.mul_dist_fine_ef_le_of_mul_dinf_up_le
  have _ := @TwoRunStep.exists_curl_defect
  have _ := @TwoRunStep.exists_curvDefect_le_sq_of_unshift
  have _ := @TwoRunStep.exists_curvDefect_le_of_unshift
  have _ := @TwoRunStep.exists_curvDefect_le_a0_div_spacing
  have _ := @TwoRunStep.exists_curvDefect_le
  have _ := @TwoRunStep.exists_pair_curl_sub_le
  have _ := @TwoRunStep.exists_pair_scalar_sub_le
  have _ := @TwoRunStep.exists_pair_value_sub_le
  have _ := @TwoRunStep.exists_pair_current_sub_le
  have _ := @TwoRunStep.exists_weightedNormB_lift_single_le
  have _ := @TwoRunStep.plaqThreshold_bounds
  have _ := @fderiv_retainedTripleSetQuadratic_lieProjection
  have _ := @TwoRunStep.exists_sum_norm_fderiv_quadratic_sub_le
  have _ := @TwoRunStep.exists_constraintTranspose_lineariseCubic_sub_le
  have _ := @ParameterFamilies.gradientValue_eq_firstTransposeArg
  have _ := @TwoRunStep.exists_pair_transposeArg_sub_le
  have _ := @TwoRunStep.exists_pair_transposeArgs_sub_le
  have _ := @TwoRunStep.constraintTranspose_eq_zero_of_far
  have _ := @TwoRunStep.exists_transposeTerms_sub_le
  have _ := @TwoRunStep.exists_norm_firstFormLiftT_apply_le_of_near
  have _ := @TwoRunStep.exists_value_defect
  have _ := @TwoRunStep.hasGradientDefect_of_split
  have _ := @TwoRunStep.Ds2_eq_of_eqOn_plaquettes
  -- The representations and the bounds of the sources, near `Z(σ)`.
  have _ := @TwoRunStep.HasGradientSources.runA_of_dist
  have _ := @TwoRunStep.HasGradientBounds.sourceB
  have _ := @TwoRunStep.HasGradientBounds.runA_of_mem_enlargement
  trivial

end CoreLean.WilsonLoop
