module

import CoreLean.WilsonLoop.Core.BlockLiftOscillation
import CoreLean.WilsonLoop.Core.FormShellNorm
import CoreLean.WilsonLoop.Core.OneRunForm
import CoreLean.WilsonLoop.Core.OneRunScalar
import CoreLean.WilsonLoop.Core.OneRunTransfer
import CoreLean.WilsonLoop.Core.ResidualBounds
import CoreLean.WilsonLoop.Core.ResidualDefect
import CoreLean.WilsonLoop.Core.ResidualDifference
import CoreLean.WilsonLoop.Core.ResidualLift
import CoreLean.WilsonLoop.Core.SmallFieldShellNorm

/-!
# Inputs of the kernel estimates of two runs: the bounds of one run

The uniform bounds of the scalar, data and one-form operators of a single run near a wide
Dirichlet domain and the shell norms of the scalar and one-form propagators, which the kernel
estimates of two runs apply to each run on the local cubes, and the gauge-fixing residual of each
run alone, with the covariant difference of that of run A and the defect of the two residuals.

## References

* [WL] `eq:shell-norm`.
* Supplement `prop:data-operators`, “The bounds of one run”, `prop:form-galerkin`,
  `prop:form-defect`.
* Core `thm:propagators`(i), (iii), (iv), (v), (vii), (viii), `lem:cube-small-field`.
-/

public section

namespace CoreLean.WilsonLoop

/-- The bounds of one run in the proof of Supplement `prop:data-operators`, for the estimates
`exists_scalarPropagator_bounds` and `exists_formGalerkin_estimates` on the local cubes.

Cited by `twoRunInputs_data_operators`. -/
theorem twoRunInputs_one_run_bounds : True := by
  have _ := @exists_hasScalarRunBounds
  have _ := @exists_hasFormRunBounds
  have _ := @exists_shellNorm_Gp_le
  have _ := @exists_localFormNorm_GsD_le
  -- The reduction of a local and covariant estimate to a regular exponential field.
  have _ := @exists_forall_isLocalCovariant_of_isSmallNear
  have _ := @IsSmallNear.exists_regular_gauge
  trivial

/-- The bounds of each run alone in the gauge-fixing part of Supplement `prop:form-defect`. The
comparison of the two residuals in `eq:projection-defect-core` starts from them, and the
gauge-fixing sources follow from it (`exists_formDefect_gaugeFixing_sources`). The covariant
difference of the residual of run A is one of the bounds of `r_A` in that proof, and the defect of
the two residuals is the bound `eq:projection-defect-core-bound` itself. All these bounds are proved
on the local cubes.

Cited by `twoRunInputs_scalar_defect_sources`. -/
theorem twoRunInputs_one_run_residuals : True := by
  have _ := @exists_hasOneRunResidualBounds
  -- One constant and one rate for these bounds and those of the comparison.
  have _ := @Lattices.SeqDom.IsLocalShift.HasOneRunResidualBounds.mono
  -- The oscillation of the divergence of run B over the blocks of a site of run A and its
  -- neighbours.
  have _ := @exists_hasDivergenceBounds
  -- The source `s₂` of `eq:gauge-fixing-split-core`, and the oscillation over a block.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_norm_firstLift_coarseResidual_sub_le
  have _ := @SequenceOperators.norm_sub_blockLift_QpStep_le
  -- The bound of `a₀ D_Ũ r_A`.
  have _ := @exists_hasResidualDifference
  -- The defect `r_A - Q'₁r_B`, from that of the scalar projections with the operators of both runs.
  have _ := @exists_hasResidualDefect
  trivial

end CoreLean.WilsonLoop
