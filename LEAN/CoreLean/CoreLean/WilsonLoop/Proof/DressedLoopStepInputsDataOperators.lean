module

import CoreLean.WilsonLoop.Core.DataDefectBound
import CoreLean.WilsonLoop.Core.DataKernelComparison
import CoreLean.WilsonLoop.Core.TwoRunDataOperators
import CoreLean.WilsonLoop.Core.TwoRunScalarGalerkin

/-!
# Data operators on two local sequences

## Main statements

* `twoRunInputs_data_kernels` collects the numerical kernels, the identities for the two
  data operators and their inverses, the kernel bounds on the local cubes with their input,
  the scalar Galerkin estimate, and the bound of the data defect.

## References

Supplement `prop:data-operators`, `eq:scalar-galerkin-bound`, `eq:delta-k-core`,
`eq:data-identity-core`, `eq:data-defect-core`.
-/

public section

namespace CoreLean.WilsonLoop

open Lattices.SeqDom.IsLocalShift

/-- Kernels and mixed block of Supplement `prop:data-operators`(ii), (iii). -/
theorem twoRunInputs_data_kernels : True := by
  have _ := @HasDataKernelBounds
  have _ := @data_kernelBounds
  have _ := @norm_scalarGalerkinError_le
  have _ := @norm_blockSiteInverse_coarse_le
  have _ := @norm_blockSiteInverse_fine_le
  have _ := @exists_dataKernelInputs
  have _ := @dataSites_subset
  have _ := @dataGreen_mono
  have _ := @dataMixed_mono
  have _ := @blockSiteOp_sub_eq
  have _ := @blockSiteInverse_extendData_sub
  -- part (i) on the cubes of `exists_hasDataKernelBounds`, which assumes this bound
  have _ := @exists_scalarGalerkin_bound_of_le_four
  -- consumed by the kernel bounds of the data operators of two runs
  have _ := @exists_hasDataKernelBounds
  -- `eq:data-defect-core` on the cubes with enlargements, for the residuals of `prop:form-defect`
  have _ := @exists_hasDataDefectBound
  -- parts (i), (iii) on the local sequences of `def:two-local-sequences`
  have _ := @exists_two_run_data_bounds
  trivial

end CoreLean.WilsonLoop
