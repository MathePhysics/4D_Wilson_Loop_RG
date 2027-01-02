module

import CoreLean.WilsonLoop.Core.QuadraticTransposeBound
import CoreLean.WilsonLoop.Core.TwoRunCurrentTranspose
import CoreLean.WilsonLoop.Core.TwoRunGradientBounds
import CoreLean.WilsonLoop.Core.TwoRunLiftTransposeSupport
import CoreLean.WilsonLoop.Core.TwoRunQuadraticDefect
import CoreLean.WilsonLoop.Core.TwoRunQuadraticRows
import CoreLean.WilsonLoop.Core.TwoRunQuadraticSingle

/-!
# Inputs for the gradients and the quadratic terms of two runs

## Main statements

* `twoRunInputs_two_run_gradients` groups the four bounds of the sources `(K^X, 0, p^X)` of the
  gradients of the two runs, which `TwoRunStep.exists_hasGradientBounds` combines.
* `twoRunInputs_quadratic` groups the inputs for the comparison of the quadratic terms of the two
  runs in `eq:parameter-residual`.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradients`.
* Supplement `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Inputs for Supplement `prop:two-run-gradients`, `eq:two-run-gradients`. -/
theorem twoRunInputs_two_run_gradients : True := by
  have _ := @TwoRunStep.exists_curlB_le
  have _ := @TwoRunStep.exists_valueB_le
  have _ := @TwoRunStep.exists_curlA_le
  have _ := @TwoRunStep.exists_valueA_le
  trivial

/-- Inputs for the quadratic terms of Supplement `prop:two-run-parameter-fields`,
`eq:parameter-residual`. -/
theorem twoRunInputs_quadratic : True := by
  have _ := @TwoRunStep.exists_layerOrderThreeNorm_liftTranspose_current_le
  -- `lem:moved-average`(ii), polarised, at the rows of run A in `Z(σ)`.
  have _ := @TwoRunStep.exists_rowsA_quadratic_eq
  -- Core `eq:remainder-transposes` at a difference of row currents and at `HᵀJ`.
  have _ := @ParameterFamilies.exists_constraintTranspose_quadratic_le
  have _ := @ParameterFamilies.exists_retainedTripleSetQuadraticOperator_le
  -- `𝓛ᵀ` on the transposes from the rows of `Z(σ)`, where the curvature is bounded in `Y` only.
  have _ := @TwoRunStep.exists_landauValueNorm_firstFormLiftT_le_of_support
  have _ := @TwoRunStep.exists_dist_le_of_quadraticTranspose_ne
  -- One column of the difference of the quadratic forms, in the sum of the norms of the rows.
  have _ := @TwoRunStep.exists_tsum_norm_rowsA_quadratic_sub_le
  -- `𝓛ᵀΔ^{(2)B}X - Δ^{(2)A}Q₁X`, from the comparison of the two currents at one row.
  have _ := @TwoRunStep.exists_quadratic_defect_le_of_pair
  trivial

end CoreLean.WilsonLoop
