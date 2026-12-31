module

public import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.CellCancellation
import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
public import CoreLean.WilsonLoop.Core.ChartSourceUniform
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
import CoreLean.WilsonLoop.Core.CurvatureReader
import CoreLean.WilsonLoop.Core.DataOperatorKernels
import CoreLean.WilsonLoop.Core.DataOperatorTranspose
import CoreLean.WilsonLoop.Core.DataShellGeometry
import CoreLean.WilsonLoop.Core.HolderLandauApriori
import CoreLean.WilsonLoop.Core.RegularAverages
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
public import CoreLean.WilsonLoop.Core.ScaledActivities
import CoreLean.WilsonLoop.Core.ShellReduction
import CoreLean.WilsonLoop.Core.SquareAverageRows
import CoreLean.WilsonLoop.Core.ThreeKernelShell
public import CoreLean.WilsonLoop.Core.StraightFaceLift
import CoreLean.WilsonLoop.Core.StraightLiftBounds
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
import CoreLean.WilsonLoop.Core.TorusMeanDivergence
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.TwoRunDataOperators
import CoreLean.WilsonLoop.Core.TwoRunFixedPoint
import CoreLean.WilsonLoop.Core.TwoRunLinearising
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
import CoreLean.WilsonLoop.Core.TwoRunRemainderAbstract
public import CoreLean.WilsonLoop.Core.TwoRunWalkProducts
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzMixed
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MulExpNeg
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.LogAsymptotics
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DataOperatorDefect
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.TestDifference
import CoreLean.WilsonLoop.Proof.AffineTwoRuns
import CoreLean.WilsonLoop.Proof.AffineTwoRunsSecond
import CoreLean.WilsonLoop.Proof.YoungLoopRate
import CoreLean.WilsonLoop.Proof.LoopWindow
import CoreLean.WilsonLoop.Proof.BoxTestComparison
import CoreLean.WilsonLoop.Proof.ExcessInterpolation

/-!
# Comparison of two runs — Supplement `def:two-run-step`

Inputs of `exists_isFullyDressedLoop_newLoop` (have-attachments): add new
`have _ := @…` lines here, in the group of their source label.
Cite new groups in `dressedLoopStepInputs_two_runs` at the end of the file.
The `twoRunInputs_*` groups are shared with the pair estimates of [WL] `thm:lf-comparison`.
Put inputs used only in the inductive step in the `ParameterConstants.TubeSetting` section.
Inputs used only in the pair estimates belong in `Proof/TwoRunTermSteps.lean`.
-/

public section

namespace CoreLean.WilsonLoop

/-! ## Inputs shared by the inductive step and the pair estimates -/

/-- Supplement `lem:curvature-term`, the gradient and value tests for the commutator sources.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_curvature_tests : True := by
  have _ := @MultiscaleAverages.norm_valKernel_single_le
  have _ := @MultiscaleAverages.valDiff_eq_valKernel_add_valRem
  have _ := @MultiscaleAverages.exists_norm_valRem_le
  trivial

/-- Supplement `lem:moved-average`(iii), the differences, for `lem:two-run-linearising`
and `lem:artefact-increment`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_moved_remainder : True := by
  have _ := @MultiscaleAverages.exists_norm_grad_firstRemainder_le
  have _ := @MultiscaleAverages.exists_holder1_firstRemainder_le
  trivial

/-- S-lem:tensor-divergence for S-prop:two-run-gradients, with the divergence between the two
means of S-lem:two-lattice-products on the torus.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_tensor_divergence : True := by
  have _ := @exists_divergenceForms_of_bounded.{0}
  have _ := @TensorDivergence.exists_covariantForms_of_tensor
  have _ := @TensorDivergence.norm_pairing_le
  have _ := @TensorDivergence.exists_cellForms_of_tensorFrame
  have _ := @exists_forms_of_tensorDivergence
  have _ := @SecondEntryForms.IsFormFrom.isFormOf
  -- Supplement `lem:two-lattice-products` (the two means), for `prop:two-run-gradients`.
  have _ := @MultiscaleAverages.exists_Q2step_one_rows
  have _ := @exists_torus_divergence_of_sum_eq
  trivial

/-- P-lem:shell-reduction for S-prop:data-operators(i), S-prop:form-galerkin.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_shell_reduction : True := by
  have _ := @IsShellDist.sum_mul_defect_le.{0}
  trivial

/-- Supplement `prop:data-operators`(i) uses `P-lem:shell-reduction`.
Compose the lifted propagator with each source operator in the block estimate.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_block_kernels : True := by
  have _ := @HasBlockKernelBound.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_row_sum.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_lift_neighbors.{0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_lift_tails.{0, 0, 0, 0, 0}
  have _ := @HasBlockKernelBound.of_value_bound.{0, 0, 0, 0, 0}
  -- Supplement `eq:projection-defect-core-bound` (`prop:form-defect`): the three-kernel terms.
  have _ := @HasBlockKernelBound.norm_comp_three_le_weightedShellNorm.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @le_weightedShellNorm.{0}
  have _ := @weightedShellNorm_le.{0}
  have _ := @shell_reduction.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  trivial

/-- Supplement `lem:difference-near-function` (ii) uses (i) for jet cancellation.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_cell_cancellation : True := by
  have _ := @RetainedNear.exists_cellJetCancellationBound.{0, 0}
  trivial

/-- S-prop:data-operators(ii), (iii).

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_data_operators : True := by
  have _ := @LinearMap.comp_sq_sub_eq_defect.{0, 0, 0, 0}
  have _ := @LinearMap.fst_comp_inl_sub_eq.{0, 0, 0}
  have _ := @DataShell.data_defect_le.{0}
  trivial

/-- S-prop:scalar-defect, the differences.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_scalar_defect_bounds : True := by
  have _ := @SequenceOperators.pairForm1_D0_indicator_firstQp_sub
  have _ := @SequenceOperators.norm_scalarBoundarySource_le
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_interior
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_holder
  trivial

/-- S-lem:localised-artefact for S-prop:two-run-remainder and S-prop:two-minima.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_localised_artefact : True := by
  have _ := @exists_norm_localised_artefact_le
  have _ := @exists_norm_action_average_sub_le_of_isMinimal
  trivial

/-- S-prop:scalar-defect for P-prop:local-defect.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_scalar_defect_sources : True := by
  have _ := @Lattices.SeqDom.IsLocalShift.averagingDefect_eq
  have _ := @SequenceOperators.norm_averagingSource_le
  have _ := @exists_scalarDefect_sources
  trivial

/-- Supplement `lem:two-run-linearising`, to apply after `lem:two-run-parameter-operators`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_linearising : True := by
  have _ := @Linearising.twoRunRadius_pos.{0, 0, 0}
  have _ := @Linearising.Data.twoRun_T_eq_and_fix_eq_of_norm_le.{0, 0, 0}
  have _ := @Linearising.norm_twoRunShift_le.{0, 0, 0}
  have _ := @Linearising.norm_fderiv_twoRunShift_le.{0, 0, 0}
  trivial

/-- Supplement `prop:two-run-parameter-fields`, the residual and the shifted source.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_parameter_fields : True := by
  have _ := @parameterResidual_eq.{0, 0, 0, 0, 0, 0, 0}
  have _ := @fixedPoint_sub_source.{0, 0}
  have _ := @WalkLocal.RetainedTripleFixedPointsForAtD.response_le_of_residual
  trivial

/-- Supplement `prop:two-run-remainder`(iii)–(iv), continuation and parameter expansion.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_remainder : True := by
  have _ := @norm_sub_le_rpow_mul_rpow_of_prod_ball.{0, 0, 0}
  have _ := @parameter_expansion_sub.{0, 0}
  have _ := @norm_coeff_sub_le_of_prod_ball.{0, 0, 0}
  trivial

/-- Supplement `prop:two-run-fluctuation-integrals` and `prop:two-run-second-step`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_integrals : True := by
  have _ := @Complex.norm_sub_le_two_mul_min_inv.{0}
  have _ := @Complex.norm_sub_le_two_mul_div_of_norm_one_le.{0}
  have _ := @Complex.norm_mixedDiff_le.{0}
  have _ := @Complex.norm_sub_le_of_affine_bound.{0}
  -- Supplement `sec:two-run-density-operation`, the outer box test before `eq:box-aligned`:
  -- one-sided comparison of the box cutoffs on the excess of `eq:excess-tests`.
  have _ := @CubeTestParams.posPart_boxTestFactor_sub_le
  -- `sec:two-run-density-operation`, the integration on the excess (`eq:excess-tests`), for
  -- `prop:two-run-density-operation` and `prop:two-run-stopping`: the failure and shell bounds
  -- on the excess part `(P_B - P_A)⁺` combine with a linear gauge allowance, and the threshold
  -- `p_⋆ > 4r + 1` absorbs the logarithmic cost.
  have _ := @integral_le_of_failure_and_shell.{0}
  have _ := @Real.eventually_mul_rpow_mul_one_add_log_le
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests`: the change of the
  -- normalised gauge densities costs `D` times the failure probability `1 - θ̄_j^A`, and the
  -- displaced sharp tests the shell `δ'_j ≤ ‖P_j^A‖ ≤ δ'_j + η`; this bounds the excess part.
  have _ := @MeasureTheory.posPart_setIntegral_sub_le_shell.{0}
  trivial

/-- Supplement `lem:cell-identity` and `lem:affine-two-runs` for the affine counterterms.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_affine_counterterms : True := by
  have _ := @RegularFamily.exists_sum_norm_mixedAffineForm_le
  have _ := @affineActionHessian_eq
  have _ := @cellIdentity_infiniteVolume
  have _ := @RegularFamily.IsRegularAlong.sum_norm_mixedAffineForm_le
  have _ := @cellIdentity_infiniteVolume_of_isRegularAlong
  have _ := @exists_unit_curvature
  have _ := @abs_beta_sub_le
  trivial

/-- S-lem:form-lift for S-prop:form-galerkin, S-lem:two-lattice-products.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_straight_lift : True := by
  have _ := @MultiscaleAverages.exists_norm_faceN_sub_le_of_gauge
  have _ := @MultiscaleAverages.exists_straightLift_mem_lieC
  have _ := @MultiscaleAverages.pairForm1_straightLiftT
  have _ := @MultiscaleAverages.Qstep_straightStepT_one_apply
  trivial

/-- Supplement `lem:change-of-base` at the real points of `lem:regular-real-points`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_change_of_base : True := by
  have _ := @exists_changeOfBase
  have _ := @exists_changeOfBase_forms
  trivial

/-- Supplement `prop:dressed-loops-two-runs`, the sum of `eq:attached-distance` at a young birth.

Cited by `exists_isFullyDressedLoop_newLoop`; its use is the bound of the stopped words in
`exists_eventually_hasPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_stopped_word : True := by
  have _ := @ComparisonScales.eventually_sum_le_loopNumber
  trivial

/-- Supplement `eq:loop-windows` for the constant exponents and the recent cross and wrapping
orders of `prop:dressed-loops-two-runs`: the terms `(1 + log K)^4` and `(K + 2)^{-2}` of
`eq:loop-numbers`.

Cited by `exists_isFullyDressedLoop_newLoop`; for the pair estimates
`exists_eventually_hasPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_loop_windows : True := by
  have _ := @exists_loopWindow_bounds
  trivial

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-! ## Fields and operators used only in the inductive step -/

/-- Supplement `lem:two-run-calculus`(i) for `prop:two-run-families`: telescope the
restricted products and average the mixed bounds without increasing (W3).
The family comparison enters the pair estimates of [WL] `thm:lf-comparison`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_two_run_calculus : True := by
  have _ := @chainComp_sub_eq_sum
  have _ := @chainComp_sub_le.{0}
  have _ := @HasFibreMajorant.mixedProduct.{0, 0, 0}
  trivial

/-- Supplement `lem:curvature-term` for the action part of `prop:form-defect`.
Split off the commutators and use the real plaquette sources on the enlarged cube. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_curvature_term : True := by
  have _ := @hessBil_eq_realPart_add
  have _ := @MultiscaleAverages.hessBil_realPart_defect_on_eq
  have _ := @MultiscaleAverages.exists_realSourceOn_shell_bound
  trivial

/-- Supplement `lem:moved-average` for `lem:two-run-linearising` and `prop:two-run-gradients`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_moved_average : True := by
  have _ := @MultiscaleAverages.exists_movedAverageAt
  have _ := @MultiscaleAverages.MovedAverageAt.norm_le_sq
  have _ := @MultiscaleAverages.norm_fderiv_firstRemainder
  have _ := @PairConcrete.Bseq_succ_firstAverage
  have _ := @PairConcrete.levelRelativeAverage_succ_firstAverage
  have _ := @PairConcrete.levelRemainder_succ_firstAverage
  have _ := @PairConcrete.C2_eq_levelC2
  have _ := @PairConcrete.levelC2_succ_firstAverage
  -- Compare estimates at a common exponential decay rate.
  have _ := @Real.exp_neg_mul_le_exp_neg_mul
  trivial

/-- Supplement `prop:two-run-fluctuation-integrals` uses the activities of run B
at the scaled endpoint of `def:interpolated-data`, also with a mean. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_scaled_activities : True := by
  have _ := @FluctuationData.activity_scaled_eq.{0, 0, 0, 0, 0, 0, 0, 0}
  trivial

/-- Supplement `prop:data-operators`(i), (iii) on the two local sequences. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_local_data_operators : True := by
  have _ := @HasBlockKernelBound.delta.{0}
  have _ := @WalkLocal.LocalSpec.data_separation
  have _ := @Lattices.SeqDom.data_defect_sum_le
  have _ := @exists_two_run_data_bounds
  trivial

/-! ## Lifts and defects -/

/-- Supplement `lem:form-lift` for `prop:form-galerkin` and `def:two-run-families`:
correct the straight transpose on crossings at the extra step. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_form_lift : True := by
  have _ := @MultiscaleAverages.four_mul_add_four_le_nn_of_two_le
  have _ := @MultiscaleAverages.faceN_one
  have _ := @MultiscaleAverages.exists_faceN_mem_lieC
  have _ := @MultiscaleAverages.exists_norm_faceN_sub_le
  have _ := @MultiscaleAverages.norm_faceInv_le
  have _ := @MultiscaleAverages.faceInv_mem_lieC
  have _ := @MultiscaleAverages.straightLift_mem_lieC
  have _ := @MultiscaleAverages.Qstep_crossMask_restrictOn
  have _ := @MultiscaleAverages.Qstep_straightLift_eq
  have _ := @MultiscaleAverages.Qstep_straightLift_top
  have _ := @MultiscaleAverages.straightLift_eq_top
  trivial

/-- Supplement `prop:scalar-defect`, gauge and boundary cases for the first difference. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_scalar_defect_gauge : True := by
  have _ := @SequenceOperators.firstQ_D0L_on_bondsIn
  have _ := @MultiscaleAverages.scalarDefect1_gauge
  have _ := @MultiscaleAverages.scalarDefect1_apply_of_no_interior
  trivial

/-- S-lem:chart-source for S-prop:core-minimisers. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_chart_source : True := by
  have _ := @RetainedVariational.chart_source
  trivial

/-- S-lem:holder-landau (i') for the Landau induction in S-prop:core-minimisers. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_holder_landau : True := by
  have _ := @exists_holderLandauAprioriAt
  trivial

/-- Supplement `lem:two-lattice-products` for the local products in
`prop:two-run-gradients`, before applying `eq:tensor-form`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_two_lattice_products : True := by
  have _ := @straightLift_one_apply
  have _ := @isUnitStencil_straightLiftWeight
  have _ := @exists_isNearTranspose_straightLiftT
  have _ := @exists_localFormProduct_tensor.{0}
  trivial

/-- Supplement `lem:regular-averages`(i) for `lem:moved-families`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_regular_averages : True := by
  have _ := @MultiscaleAverages.IsRegularAverage.norm_QpStep_apply_le
  have _ := @MultiscaleAverages.IsRegularAverage.norm_Q2step_apply_le
  have _ := @MultiscaleAverages.IsRegularAverage.holderBoundOn_QpStep
  have _ := @MultiscaleAverages.IsRegularAverage.holderBoundOn_Q2step
  trivial

/-! ## Inputs to the inductive step -/

/-- Comparison of two runs for [WL] `thm:inductive-step` and Supplement `def:two-run-step`. -/
theorem dressedLoopStepInputs_two_runs : True := by
  have _ := @twoRunInputs_curvature_tests
  have _ := @twoRunInputs_moved_remainder
  have _ := @twoRunInputs_tensor_divergence
  have _ := @twoRunInputs_shell_reduction
  have _ := @twoRunInputs_block_kernels
  have _ := @twoRunInputs_cell_cancellation
  have _ := @twoRunInputs_data_operators
  have _ := @twoRunInputs_scalar_defect_bounds
  have _ := @twoRunInputs_localised_artefact
  have _ := @twoRunInputs_scalar_defect_sources
  have _ := @twoRunInputs_two_run_linearising
  have _ := @twoRunInputs_parameter_fields
  have _ := @twoRunInputs_two_run_remainder
  have _ := @twoRunInputs_two_run_integrals
  have _ := @twoRunInputs_affine_counterterms
  have _ := @twoRunInputs_straight_lift
  have _ := @twoRunInputs_change_of_base
  have _ := @twoRunInputs_stopped_word
  have _ := @twoRunInputs_loop_windows
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_run_calculus
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_curvature_term
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_moved_average
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scaled_activities
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_local_data_operators
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_form_lift
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_scalar_defect_gauge
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_chart_source
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_holder_landau
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_lattice_products
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regular_averages
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
