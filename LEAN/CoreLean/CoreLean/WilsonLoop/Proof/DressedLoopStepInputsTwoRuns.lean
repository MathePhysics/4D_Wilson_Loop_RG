module

import CoreLean.WilsonLoop.Cluster.ActivityDifference
import CoreLean.WilsonLoop.Cluster.ContactInteraction
import CoreLean.WilsonLoop.Core.AlignedPairBoxes
import CoreLean.WilsonLoop.Core.AffineLineMean
import CoreLean.WilsonLoop.Core.AffinePairRepresentative
import CoreLean.WilsonLoop.Core.AffinePairSchwarz
public import CoreLean.WilsonLoop.Core.ArtefactBracket
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.ArtefactIncrementSums
public import CoreLean.WilsonLoop.Core.CellCancellation
import CoreLean.WilsonLoop.Core.ChangeOfBase
import CoreLean.WilsonLoop.Core.ChangeOfBaseCommutator
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalComparison
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.ChartSourceSupported
public import CoreLean.WilsonLoop.Core.ChartSourceUniform
public import CoreLean.WilsonLoop.Core.CurvatureDefectReal
import CoreLean.WilsonLoop.Core.CurrentDataOscillation
import CoreLean.WilsonLoop.Core.CurvatureReader
import CoreLean.WilsonLoop.Core.DataOperatorKernels
import CoreLean.WilsonLoop.Core.DataOperatorTranspose
import CoreLean.WilsonLoop.Core.DataShellGeometry
import CoreLean.WilsonLoop.Core.DivergenceDefect
import CoreLean.WilsonLoop.Core.FormDefect
import CoreLean.WilsonLoop.Core.FormDefectCurvature
import CoreLean.WilsonLoop.Core.FormGalerkin
import CoreLean.WilsonLoop.Core.FormGalerkinSources
import CoreLean.WilsonLoop.Core.FirstAverageBounds
import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
import CoreLean.WilsonLoop.Core.DivergenceFormsAffine
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.DivergenceFormsOfGrid
import CoreLean.WilsonLoop.Core.GradientCoefficientDifference
import CoreLean.WilsonLoop.Core.GradientProducts
import CoreLean.WilsonLoop.Core.HessCoefficientDifference
import CoreLean.WilsonLoop.Core.GradientValueProducts
import CoreLean.WilsonLoop.Core.HolderLandau
import CoreLean.WilsonLoop.Core.HolderLandauApriori
import CoreLean.WilsonLoop.Core.LocalCubeMargin
import CoreLean.WilsonLoop.Core.MovedCurvatureCurl
import CoreLean.WilsonLoop.Core.MovedFamiliesTheorem
import CoreLean.WilsonLoop.Core.OneRunShellNorm
import CoreLean.WilsonLoop.Core.PairTermPullback
import CoreLean.WilsonLoop.Core.ParameterGradientCompression
import CoreLean.WilsonLoop.Core.ParameterGradientDivergence
import CoreLean.WilsonLoop.Core.ParameterGradientFormula
import CoreLean.WilsonLoop.Core.ParameterGradientLocal
import CoreLean.WilsonLoop.Core.ParameterLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.ParameterRemainderRows
import CoreLean.WilsonLoop.Core.ParameterResidualSolution
import CoreLean.WilsonLoop.Core.PenaltyIndependence
import CoreLean.WilsonLoop.Core.RealSecondEntry
import CoreLean.WilsonLoop.Core.MovedFamilyInterface
import CoreLean.WilsonLoop.Core.MovedFieldBounds
import CoreLean.WilsonLoop.Core.RegularAverageBackwardLinks
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.RegularAverages
import CoreLean.WilsonLoop.Core.RegularRealPoints
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
import CoreLean.WilsonLoop.Core.ScalarGalerkin
public import CoreLean.WilsonLoop.Core.ScaledActivities
import CoreLean.WilsonLoop.Core.ShellReduction
import CoreLean.WilsonLoop.Core.SmallOnCharts
import CoreLean.WilsonLoop.Core.SourceCutoff
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.SquareAverageRows
import CoreLean.WilsonLoop.Core.ThreeKernelShell
public import CoreLean.WilsonLoop.Core.StraightFaceLift
import CoreLean.WilsonLoop.Core.StraightLiftBounds
import CoreLean.WilsonLoop.Core.StraightLiftConfig
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds
import CoreLean.WilsonLoop.Core.StraightLiftLocality
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
import CoreLean.WilsonLoop.Core.TorusMeanDivergence
import CoreLean.WilsonLoop.Core.TwoLatticeCurrentLift
import CoreLean.WilsonLoop.Core.TwoLatticeLiftTranspose
import CoreLean.WilsonLoop.Core.TwoLatticeProducts
import CoreLean.WilsonLoop.Core.TwoRunCubeWeight
import CoreLean.WilsonLoop.Core.TwoRunCurlEstimate
import CoreLean.WilsonLoop.Core.TwoRunCurlHolder
import CoreLean.WilsonLoop.Core.TwoRunDataOperators
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunFixedPoint
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsFormLiftGradient
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsDataOperators
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsGradientDefect
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsOneRun
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTwoRunGradients
import CoreLean.WilsonLoop.Core.TwoRunGradientForce
import CoreLean.WilsonLoop.Core.TwoRunLineariseAnalytic
import CoreLean.WilsonLoop.Core.ParameterLineariseTranspose
import CoreLean.WilsonLoop.Core.TwoRunTransposeBounds
import CoreLean.WilsonLoop.Core.TwoRunLinearising
public import CoreLean.WilsonLoop.Core.TwoRunMovedAverage
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
import CoreLean.WilsonLoop.Core.TwoRunNeumann
import CoreLean.WilsonLoop.Core.TwoRunQuadraticPairing
import CoreLean.WilsonLoop.Core.TwoRunQuadraticResponse
import CoreLean.WilsonLoop.Core.TwoRunRemainderAbstract
import CoreLean.WilsonLoop.Core.TwoRunResidualData
import CoreLean.WilsonLoop.Core.TwoRunResidualBound
import CoreLean.WilsonLoop.Core.TwoRunResidualIdentification
import CoreLean.WilsonLoop.Core.TwoRunResidualTerms
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples
import CoreLean.WilsonLoop.Core.TwoRunScalarGalerkin
import CoreLean.WilsonLoop.Core.TwoRunRowRemainder
import CoreLean.WilsonLoop.Core.TwoRunShiftBounds
import CoreLean.WilsonLoop.Core.TwoRunShiftedArgument
import CoreLean.WilsonLoop.Core.TwoRunShiftedConditions
public import CoreLean.WilsonLoop.Core.TwoRunWalkProducts
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Ring.OrderedFailure
import CoreLean.WilsonLoop.ForMathlib.Analysis.BoxCoupling
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzMixed
import CoreLean.WilsonLoop.ForMathlib.Analysis.HolderInterpolation
import CoreLean.WilsonLoop.ForMathlib.Analysis.LatticeBoxMean
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.MulExpNeg
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Pow.LogAsymptotics
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DataOperatorDefect
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.ExpWeight
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.TestDifference
import CoreLean.WilsonLoop.GaugeGroup.LieSpaceShell
import CoreLean.WilsonLoop.Proof.AffineTwoRuns
import CoreLean.WilsonLoop.Proof.AffineTwoRunsSecond
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCells
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsLayerComparison
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsMovedImage
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsMatchedDescent
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsNearPairs
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCovariance
import CoreLean.WilsonLoop.Proof.RegularTermAgreement
import CoreLean.WilsonLoop.Proof.ConstructionGenealogy
import CoreLean.WilsonLoop.Proof.GenealogyBirth
import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
import CoreLean.WilsonLoop.Proof.TwinDescent
import CoreLean.WilsonLoop.Proof.YoungLoopRate
import CoreLean.WilsonLoop.Proof.LoopWindow
import CoreLean.WilsonLoop.Proof.BoxTestComparison
import CoreLean.WilsonLoop.Proof.BoxFluctuationShell
import CoreLean.WilsonLoop.Proof.ComponentMassExcess
import CoreLean.WilsonLoop.Proof.BoxExtensionComparison
import CoreLean.WilsonLoop.Proof.ExcessInterpolation
import CoreLean.WilsonLoop.Proof.CoupledStageExcess
import CoreLean.WilsonLoop.Proof.StageGaugeCoupling
import CoreLean.WilsonLoop.Proof.StageGaugeDensityComparison
import CoreLean.WilsonLoop.Proof.RelativeFailureMass
import CoreLean.WilsonLoop.Proof.StageGaugeVariation
import CoreLean.WilsonLoop.Proof.StageMeanComparison
import CoreLean.WilsonLoop.Proof.TwoRunArtefactIdentity
import CoreLean.WilsonLoop.Proof.TwoRunAverageReal
import CoreLean.WilsonLoop.Proof.TwoRunFineAction
import CoreLean.WilsonLoop.Proof.TwoRunGaugeWeight
import CoreLean.WilsonLoop.Proof.TwoRunSelection
import CoreLean.WilsonLoop.Proof.BoxIncrementSum
import CoreLean.WilsonLoop.Proof.OperationProductExcess
import CoreLean.WilsonLoop.Proof.StageDisplacement
import CoreLean.WilsonLoop.Proof.PairedBoxDiff
import CoreLean.WilsonLoop.Proof.StagePrefixChange
import CoreLean.WilsonLoop.Proof.StagePrefixDensity
import CoreLean.WilsonLoop.Proof.RegularFamilyGrid
import CoreLean.WilsonLoop.Proof.MarkedPrefixIntegral
import CoreLean.WilsonLoop.Proof.MarkedStageCoordinate
import CoreLean.WilsonLoop.Proof.MarkedStageSum
import CoreLean.WilsonLoop.Proof.MarkedStageOverwrite
import CoreLean.WilsonLoop.Proof.StagePrefixShell
import CoreLean.WilsonLoop.Proof.RelativeExcessMass
import CoreLean.WilsonLoop.Proof.RegularFamilyLocalData
import CoreLean.WilsonLoop.Proof.RegularFamilyCurrent
import CoreLean.WilsonLoop.Proof.RegularFamilyQuadruple
import CoreLean.WilsonLoop.Proof.RegularFamilyFirstGauge
import CoreLean.WilsonLoop.Proof.BoxHaarShell
import CoreLean.WilsonLoop.Proof.BoxGaugeShellIntegral
import CoreLean.WilsonLoop.Proof.ConditionalBoxHaarShell
import CoreLean.WilsonLoop.Proof.StageShellIntegral
import CoreLean.WilsonLoop.Proof.StageShellMeasure
public import CoreLean.WilsonLoop.Proof.FirstAverageArtefact
public import CoreLean.WilsonLoop.Proof.TermGapChoices
import CoreLean.WilsonLoop.Proof.StageAverageExcess
import CoreLean.WilsonLoop.Proof.StageLogPeak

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
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_curvature_tests : True := by
  -- The cube gauge and plaquettes for Supplement `lem:average-square`, `lem:curvature-term`
  -- and the averaging, curl and curvature estimates of `prop:form-defect`.
  have _ := @WalkLocal.SmallOn.exists_chartOnReadingBoxes
  have _ := @WalkLocal.SmallOn.plaqBoundHS
  have _ := @WalkLocal.SmallOn.plaqBoundHS_spacing
  have _ := @MultiscaleAverages.norm_valKernel_single_le
  have _ := @MultiscaleAverages.valDiff_eq_valKernel_add_valRem
  have _ := @MultiscaleAverages.exists_norm_valRem_le
  trivial

/-- Supplement `lem:moved-average`(iii), the differences, for `lem:two-run-linearising`
and `lem:artefact-increment`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_moved_remainder : True := by
  have _ := @MultiscaleAverages.exists_norm_grad_firstRemainder_le
  have _ := @MultiscaleAverages.exists_holder1_firstRemainder_le
  -- Supplement `lem:two-lattice-current`, the proof of (iii), Step 3: the data of `𝐀` near a site
  -- of `S`, for `exists_twoLatticeCurrent_data` and `exists_twoLatticeCurrent_bond`.
  have _ := @IsFieldOfSize.current_data_oscillation_le
  -- Supplement `lem:two-lattice-current`(ii) for `Q₁𝐀`, for `lem:difference-trivial-base`: the
  -- two suprema and the Hölder quotient, from the means of the field and its first differences.
  have _ := @IsFieldOfSize.firstQ_one_le
  have _ := @HolderBoundOn.gradU_firstQ_one
  -- Supplement `lem:two-lattice-current`, the proof of (iii), Step 3: the data of `Y(𝐀)` and `𝐀`.
  have _ := @IsFieldOfSize.firstMovedField_one_sub_le
  trivial

/-- S-lem:tensor-divergence for S-prop:two-run-gradients, with the divergence between the two
means of S-lem:two-lattice-products on the torus.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_tensor_divergence : True := by
  have _ := @exists_divergenceForms_of_bounded.{0}
  have _ := @TensorDivergence.exists_covariantForms_of_tensor
  have _ := @TensorDivergence.norm_pairing_le
  have _ := @TensorDivergence.exists_cellForms_of_tensorFrame
  have _ := @exists_forms_of_tensorDivergence
  have _ := @SecondEntryForms.IsFormFrom.isFormOf
  -- Supplement `prop:two-run-gradients`, the two local curvature products.
  have _ := @gradAction_sub_current_sub_hessOp
  have _ := @bondProduct_eq_localFormProduct
  have _ := @card_gradientIndex
  have _ := @gradientCoeff_mem_lie
  have _ := @norm_gradientCoeff_le
  have _ := @norm_gradientCoeff_expansion
  have _ := @GradientIndex.norm_gradientCoeff_sub_apply_le
  have _ := @hessOp'_eq_products_on
  have _ := @hessCommCoeff_mem_lie
  have _ := @norm_hessCommCoeff_le
  have _ := @norm_hessRealRemainder_le_on
  have _ := @norm_hessCommCoeff_sub_le
  have _ := @norm_hessCommCoeff_apply_sub_le
  -- Supplement `lem:two-lattice-products` (the two means), for `prop:two-run-gradients`.
  have _ := @exists_localFormProduct_tensor.{0}
  trivial

/-- P-lem:shell-reduction for S-prop:data-operators(i), S-prop:form-galerkin.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_shell_reduction : True := by
  have _ := @IsShellDist.sum_mul_defect_le.{0}
  -- Supplement `prop:form-galerkin` on the two local sequences.
  have _ := @Lattices.SeqDom.IsLocalShift.HasFormDefectSources.hasCompressedFormSources
  have _ := @exists_formGalerkin_inputs
  have _ := @exists_formGalerkin_bound
  trivial

/-- Supplement `prop:data-operators`(i) uses `P-lem:shell-reduction`.
Compose the lifted propagator with each source operator in the block estimate.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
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
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_cell_cancellation : True := by
  have _ := @RetainedNear.exists_cellJetCancellationBound.{0, 0}
  trivial

/-- S-prop:data-operators(i)–(iii).

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_data_operators : True := by
  have _ := @twoRunInputs_data_kernels
  have _ := @Lattices.SeqDom.IsLocalShift.HasScalarGalerkinEstimates.exists_estimates
  have _ := @Lattices.SeqDom.IsLocalShift.HasScalarGalerkinBound.pointwise
  have _ := @Lattices.SeqDom.IsLocalShift.scalarGalerkin_of_scalarDefect
  have _ := @Lattices.SeqDom.IsLocalShift.scalarGalerkin_of_scalarDefect_fullRate
  have _ := @LinearMap.comp_sq_sub_eq_defect.{0, 0, 0, 0}
  have _ := @LinearMap.fst_comp_inl_sub_eq.{0, 0, 0}
  have _ := @DataShell.data_defect_le.{0}
  -- Run B's domains as the local shift of run A's, and the one-run estimates of (i) on the
  -- cubes of `def:two-local-sequences`.
  have _ := @DomainSeq.exists_isLocalShift_shift
  have _ := @exists_shellNorm_Gp_le_of_regular
  have _ := @exists_scalarPropagator_bounds
  have _ := @twoRunInputs_one_run_bounds
  trivial

/-- S-prop:scalar-defect, the differences.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_scalar_defect_bounds : True := by
  have _ := @SequenceOperators.pairForm1_D0_indicator_firstQp_sub
  have _ := @SequenceOperators.norm_scalarBoundarySource_le
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_interior
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le
  have _ := @MultiscaleAverages.exists_norm_scalarDefect1_le_of_holder
  trivial

/-- S-lem:artefact-increment for S-prop:two-run-remainder.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_artefact_increment : True := by
  -- The change of one plaquette (`eq:plaquette-increment`), the forms of the two lattices
  -- (`eq:increment-forms`) and their squares.
  have _ := @exists_norm_actionTerm_expMul_sub_le
  have _ := @MultiscaleAverages.exists_norm_incrementForm_sub_le
  have _ := @sq_mul_abs_hs_sq_sub_hs_sq_le
  -- The two sums and the squares over the paired plaquettes.
  have _ := @MultiscaleAverages.artefact_increment_eq
  have _ := @MultiscaleAverages.exists_norm_weightedFormSquare_sub_le
  -- The weighted pairing with the curvature and the bound of the increment of the artefact.
  have _ := @MultiscaleAverages.norm_pair2_weighted_Q2step_sub_le
  have _ := @MultiscaleAverages.exists_abs_artefact_increment_le
  -- The artefact with the first average of run B and with the block average of the gauge field
  -- (`eq:localised-artefact`).
  have _ := @MultiscaleAverages.firstAverage_cast_eq_blockAverage_of_avgLoopsAt
  have _ := @MultiscaleAverages.weightedAction_firstAverage_sub_eq
  -- The common cube weight and its variation in `prop:two-run-remainder`(ii).
  have _ := @TwoRunStep.cubeZeta_fine_centre
  have _ := @StepCubes.exists_isLocalisedWeight_cubeZeta
  -- The weight cut off near `Z(σ)`, with the same actions of the fields of the two runs.
  have _ := @TwoRunStep.exists_weight_near_zB
  have _ := @TwoRunStep.phiBox_eq_of_eq_near_zB
  -- The two weighted actions at the parameter fields as an increment of the artefact
  -- (`prop:two-run-remainder`(ii)).
  have _ := @TwoRunStep.phiBox_sub_eq_artefact_increment
  have _ := @TwoRunStep.HasCloseFields.phiBox_sub_eq_artefact_increment
  trivial

/-- S-lem:localised-artefact for S-prop:two-run-remainder and S-prop:two-minima.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_localised_artefact : True := by
  have _ := @exists_norm_localised_artefact_le
  have _ := @exists_norm_action_average_sub_le_of_isMinimal
  trivial

/-- S-prop:scalar-defect and S-prop:form-defect for P-prop:local-defect.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_scalar_defect_sources : True := by
  have _ := @Lattices.SeqDom.IsLocalShift.averagingDefect_eq
  have _ := @SequenceOperators.norm_averagingSource_le
  have _ := @exists_scalarDefect_sources
  have _ := @WalkLocal.mem_tcube_of_dist_le
  have _ := @exists_scalarDefect_sources_of_onLocalCubes
  have _ := @Lattices.SeqDom.IsLocalShift.averagingPart_eq
  have _ := @exists_hasDivergenceDefect
  have _ := @exists_gaugeFixingPart_eq
  have _ := @twoRunInputs_one_run_residuals
  have _ := @exists_formDefect_sources
  have _ := @OnFormCubes.formDefect_mono_rate
  have _ := @exists_formDefect_sources_for_galerkin
  trivial

/-- Supplement `lem:two-run-linearising`, to apply after `lem:two-run-parameter-operators`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_linearising : True := by
  have _ := @Linearising.twoRunRadius_pos.{0, 0, 0}
  have _ := @Linearising.Data.twoRun_T_eq_and_fix_eq_of_norm_le.{0, 0, 0}
  have _ := @Linearising.norm_twoRunShift_le.{0, 0, 0}
  have _ := @Linearising.norm_fderiv_twoRunShift_le.{0, 0, 0}
  -- Read the data and transport the remainder equation to the retained rows of run A.
  have _ := @TwoRunStep.rowsA_rowsOf
  have _ := @TwoRunStep.shiftedLinearise_eq_remainder
  -- Use the same row bounds in both runs and test the Lie condition on the corrected rows.
  have _ := @ParameterFamilies.exists_remainder_rows_of_isDefinedAt
  have _ := @TwoRunNumbers.IsLinearising.exists_rowBounds
  have _ := @TwoRunStep.rowsOf_firstRemainderB_mem_lieC_iff
  -- The concrete identity: `𝖣^A(A'') = ν^B - Q^A r₁` and `T^A(A'') = Y(T^B(A'))`, and the averaged
  -- field as a form on `Z(σ)`, for the residual of `prop:two-run-parameter-fields`.
  have _ := @TwoRunStep.linearise_unshift_shiftedArgument_of_remainder
  have _ := @TwoRunStep.exists_val_eq_averagedField
  -- The bounds of `e_T(A')` and of `ν^B - Q^A r₁` by the norms of `ν^B`, `r₁` and `Q^A r₁`.
  have _ := @TwoRunStep.HasCloseOperators.normA_shiftError_le
  have _ := @TwoRunStep.layerNorm_shiftedLinearise_le
  -- At a field supported in `Z(σ)`: the bound of `r₁` with the factor `ε_n`, which `T^B` allows at
  -- `T^B(A')`, the average `Q^A` in the suprema, and the quadratic bound of `e_T(A')`.
  have _ := @TwoRunStep.exists_normA_firstRemainder_le_of_supported
  have _ := @TwoRunStep.unshift_mem_of_mem
  have _ := @TwoRunStep.exists_layerNorm_rowsOf_Qseq_le
  have _ := @TwoRunStep.exists_normA_shiftError_le_sq
  trivial

namespace ParameterConstants.TubeSetting

/-- Supplement `lem:two-run-calculus`(i),(ii) for `prop:two-run-families`. Telescope the
restricted products, include the outer multipliers and sum the defect numbers over all
orders of the Neumann series in the parametrix. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_two_run_calculus : True := by
  have _ := @chainComp_sub_eq_sum
  have _ := @chainComp_sub_le.{0}
  have _ := @HasFibreMajorant.mixedProduct.{0, 0, 0}
  have _ := @norm_kernel_commutator_le.{0, 0, 0, 0, 0}
  have _ := @HasFibreMajorant.sigma_mul_index.{0, 0}
  have _ := @hasSum_neumann_defect.{0, 0, 0}
  have _ := @norm_neumann_defect_le.{0, 0, 0}
  have _ := @norm_parametrix_defect_le.{0, 0, 0, 0, 0}
  trivial

end ParameterConstants.TubeSetting

/-- Supplement `prop:two-run-parameter-fields`: the residual, the shifted source, and the
Hölder bounds of the averaged source forms of `eq:divergence-source-map`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_parameter_fields : True := by
  -- `lem:two-run-parameter-operators` sums the defects of `prop:two-run-families-second`.
  have _ :=
    @ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop_inputs_two_run_calculus
  have _ := @parameterResidual_eq.{0, 0, 0, 0, 0, 0, 0}
  have _ := @fixedPoint_sub_source.{0, 0}
  have _ := @WalkLocal.RetainedTripleFixedPointsForAtD.response_le_of_residual
  -- `lem:two-run-parameter-operators`, the estimate of `G̃`: a source in divergence form, cut off
  -- without a jump inside the enlargement, has its block norms bounded by its norm there.
  have _ := @exists_cutoff_source
  have _ := @Lattices.SeqDom.IsLocalShift.exists_holder_sourceMap_le
  -- For `prop:two-run-parameter-fields`, every step admits the centre `Y` with no parameter
  -- cubes and gives the signs of the constants in the bounds for both fields.
  have _ := @TwoRunStep.isParameter_Y
  have _ := @TwoRunStep.a₅_pos
  have _ := @TwoRunStep.C₁₉_nonneg
  -- For `eq:two-run-linearising` at the solution of run B, `Y(𝓗^B)` is real and retained.
  have _ := @TwoRunStep.exists_averagedField_mem_lie
  -- The size of `𝓗^A`, for the functions `f^A_□` of `prop:two-run-remainder`(ii).
  have _ := @TwoRunStep.exists_normA_fieldA_le
  -- The fixed point of run A: `T^A(A'') = 𝓗^A(𝔟; 𝔣^A - R)` from the residual `R`.
  have _ := @ParameterFamilies.IsDefinedAt.exists_solutionAt_fixedPoint
  have _ := @ParameterFamilies.IsDefinedAt.unshift_eq_solutionAt_sub_of_residual
  -- At the field of run B: its fixed point with the linearising data, and the identification
  -- `Y(𝓗^B) = 𝓗^A(𝔟; 𝔣^A - R)`.
  have _ := @TwoRunStep.exists_fieldB_fixedPoint_linearise
  have _ := @TwoRunStep.exists_shiftedPoint_solutionAt_of_residual
  -- Its hypotheses at the fixed point of run B, and the same conditions in `Y(σ)` at every small
  -- argument, which give `eq:gradient-representation` there (`lem:two-run-linearising`).
  have _ := @TwoRunStep.exists_shiftedPoint_conditions
  have _ := @TwoRunStep.exists_hasGradientSources_of_isClosed
  -- Only the bounds of the shifted argument at a small `A'` (`HasShiftedBounds`), for every
  -- `α ≤ 1`, by `def:two-run-step`(ii); the two results above still need small `α`.
  have _ := @TwoRunStep.exists_hasShiftedBounds_of_hasSmallCubes
  -- Use the ambient gradient in each run's fixed-point map for `eq:parameter-residual`.
  have _ := @ParameterFamilies.gradient_eq_of_linearise
  have _ := @ParameterFamilies.tripleFixedMapCan_eq_force_sub
  -- The analyticity of `𝖣` on all forms, which these two assume, from bounds of the rows of `𝖢`.
  have _ := @ParameterFamilies.analyticAt_linearise_of_row_bounds
  -- `lem:two-run-linearising` uses the same row constants and linearising radius in both runs.
  have _ := @TwoRunStep.exists_twoRunNumbers_isLinearising
  -- The residual `R` as five differences of the two runs, in the verification of
  -- `eq:parameter-residual`, and the resulting bound of its norm.
  have _ := @TwoRunStep.residual_eq
  have _ := @TwoRunStep.normA_residual_le
  -- The real argument, both fixed-point balls and the terms of `eq:parameter-residual`.
  have _ := @TwoRunStep.IsRealData.fixedPoint_add_lift_mem_lie
  have _ := @TwoRunStep.IsRealData.norm_lift₀_le
  have _ := @TwoRunStep.exists_real_shiftedPoint
  have _ := @TwoRunStep.exists_landauFieldNorm_shiftedArgument_le
  have _ := @TwoRunStep.exists_normA_shiftError_le_of_shiftedLinearise
  have _ := twoRunInputs_quadratic
  have _ := @TwoRunStep.quadraticResponseCost_zero
  have _ := @TwoRunStep.HasCloseOperators.normA_residual_le_add_quadraticResponseCost
  have _ := @TwoRunStep.exists_averagedField_eq_solutionAt_of_quadratic
  have _ := @TwoRunStep.exists_averagedField_eq_solutionAt
  -- For `lem:two-run-parameter-operators`, use interpolation on each block in
  -- `lem:two-run-one-cube` (e). For (ii) use the box means of `eq:split-means`, the
  -- exponents of `eq:split-scale` and the metric estimate needed for `eq:split-bounds`.
  have _ := @norm_sub_le_rpow_mul_of_holder_of_bounded.{0, 0}
  have _ := @norm_discreteDeriv_le_interp.{0}
  have _ := @Real.split_scale_exponents
  have _ := @latticeBox_four
  have _ := @latticeBoxMean_latticeBoxMean_sub_eq.{0}
  have _ := @norm_latticeBoxMean_latticeBoxMean_sub_le.{0}
  have _ := @norm_sub_latticeBoxMean_latticeBoxMean_le.{0}
  have _ := @norm_fwdDiff_latticeBoxMean_latticeBoxMean_le.{0}
  have _ := @norm_fwdDiff_fwdDiff_latticeBoxMean_latticeBoxMean_le.{0}
  have _ := @norm_sub_le_of_holder_below_scale.{0, 0}
  -- Reduce Supplement `eq:gradient-representation` to Core `eq:potential-gradients` at each bond.
  have _ := @ParameterFamilies.source_gradientSource_eq
  have _ := @ParameterFamilies.isGradientSourceAt_iff
  -- Supplement `prop:two-run-gradients` at ambient forms where the linearising map is analytic.
  have _ := @ParameterFamilies.gradientForm_eq_of_analyticAt
  have _ := @ParameterFamilies.isGradientSourceAt_of_analyticAt
  -- The linearising map and, at interior bonds, the gradient read the data in `Y(σ)` only, where
  -- `Ũ` and `A''` are controlled.
  have _ := @ParameterFamilies.operators_congr
  have _ := @ParameterFamilies.remainder_congr
  have _ := @ParameterFamilies.linearise_congr
  have _ := @ParameterFamilies.analyticAt_linearise_congr
  have _ := @ParameterFamilies.gradientForm_congr_interior
  have _ := @ParameterFamilies.isGradientSourceAt_congr_interior
  have _ := @ParameterFamilies.isGradientSourceAt_of_analyticAt_of_interior
  -- `lem:two-run-linearising` at a step: `𝖣` is analytic in both runs below the radius `a₃`, and
  -- `eq:gradient-representation` holds at the arguments of both runs.
  have _ := @TwoRunStep.IsLinearising.exists_analyticAt_lineariseB
  have _ := @TwoRunStep.IsLinearising.exists_analyticAt_lineariseA
  have _ := @TwoRunStep.IsParameter.analyticAt_lineariseB_of_landauFieldNorm_lt
  have _ := @TwoRunStep.IsParameter.analyticAt_lineariseA_of_landauFieldNorm_lt
  have _ := @TwoRunStep.IsParameter.analyticAt_lineariseA_of_bondsOf
  have _ := @TwoRunStep.IsParameter.hasGradientSources_of_isLinearising
  have _ := @twoRunInputs_gradient_defect
  have _ := @twoRunInputs_two_run_gradients
  -- The two gradient terms of `eq:parameter-residual`: the response of run A to the defect of the
  -- gradients, and its sum with the defect of `G̃`.
  have _ := @TwoRunStep.HasGradientDefect.normA_force_sub_le
  have _ := @TwoRunStep.HasGradientDefect.normA_fieldMap_force_sub_le
  -- For `eq:two-run-gradients`, the component `K^B_{μμ'}` in the Hölder norm of run B: a part
  -- with a Hölder bound and a part which is small in the supremum, as in `eq:moved-curvature`.
  have _ := @WalkLocal.retainedTripleSetHolder_le_of_split
  have _ := @TwoRunStep.a0_fine_mul_pow
  have _ := @TwoRunStep.ef_mem_plaquettesB
  have _ := @TwoRunStep.holder_gradientSourceB_le_of_split
  -- The two parts for the previous bound: the curvature increment minus the curl of `A'`, split as
  -- in `eq:moved-curvature`, and the transport of its regular part along any shortest path.
  have _ := @MovedCurvature.Bounds.curl_split
  have _ := @MovedCurvature.norm_transport_regularIncrement_sub_D1_le
  -- For the value entry in `eq:two-run-gradients`, split off the transposes and bound
  -- the two curvature products of `prop:two-run-gradients` and the real remainder.
  have _ := @norm_bondProduct_apply_le
  have _ := @ParameterFamilies.gradientValue_eq_products
  have _ := @ParameterFamilies.norm_gradientValue_sub_transposes_le
  -- The two transposes `𝔇(A')ᵀ μ₁` and `𝔇₃(A')ᵀ μ₂` of the value entry in `eq:two-run-gradients`.
  -- They read the one-form at the bonds of `Z(σ)` only.
  have _ := @ParameterFamilies.liftTranspose_congr
  have _ := @TwoRunStep.exists_value_liftTranspose_le
  have _ := @TwoRunStep.exists_value_liftTranspose_le_A
  -- The terms of the data and of the current in `eq:parameter-residual`.
  have _ := @TwoRunStep.HasCloseOperators.normA_lift₀_data_sub_le
  have _ := @TwoRunStep.HasCloseOperators.normA_fieldMap_current_sub_le
  -- Field and gradient bounds at the common spacing for `eq:two-run-gradients` and
  -- `lem:artefact-increment` in `prop:two-run-remainder`(ii).
  have _ := @TwoRunStep.sample_le_normB
  have _ := @TwoRunStep.sample_le_normA
  have _ := @TwoRunStep.gradU_transport_le_normB
  -- The bound of `K^B` in `eq:two-run-gradients`, when `T^B(A')` has values in `𝔤` and is small.
  have _ := @TwoRunStep.exists_holder_gradientSourceB_le_of_unshift
  -- The quadratic term of `eq:parameter-residual`: the difference of the operators `Δ^{(2)}` of the
  -- two runs, paired with a `1`-form of run A, the symmetry of the forms `𝖢^{(2)}` which it uses,
  -- and the datum `ν_δ` on the layers of run B, which are those of run A.
  have _ := @TwoRunStep.pairForm1_firstFormLiftT
  have _ := @TwoRunStep.pairForm1_quadratic_defect_eq
  have _ := @TwoRunStep.exists_retainedTripleSetQuadratic_symm
  have _ := @Lattices.SeqDom.IsLocalShift.layerBond_bijective
  have _ := @TwoRunStep.rowEquiv
  have _ := @TwoRunStep.exists_layer_datum_eq
  have _ := @TwoRunStep.exists_rowsA_eq
  -- The quadratic terms of `eq:parameter-residual` and the commutation from `lem:form-lift`.
  have _ := @WalkLocal.RetainedTripleSetOperatorBounds.mono
  have _ := @WalkLocal.retainedLieProjection_spec
  have _ := @MultiscaleAverages.piProj_straightLiftT
  have _ := @TwoRunStep.IsParameter.retainedTripleCompress_firstFormLiftT_lieProjection
  have _ := @TwoRunStep.HasCloseOperators.normA_quadratic_response_sub_le
  have _ := @TwoRunStep.retainedLieProjection_quadratic
  have _ := @TwoRunStep.HasCloseOperators.normA_quadratic_response_sub_le_of_small
  trivial

/-- Supplement `prop:two-run-remainder`(iii)–(iv), continuation and parameter expansion.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_remainder : True := by
  have _ := @norm_sub_le_rpow_mul_rpow_of_prod_ball.{0, 0, 0}
  have _ := @parameter_expansion_sub.{0, 0}
  have _ := @norm_coeff_sub_le_of_prod_ball.{0, 0, 0}
  trivial

/-- Supplement `eq:coefficient-distance`, for `prop:two-run-density-step` and
`prop:two-run-loop-step`: the interpolation distance of box differences, with one admissible
approximant at every vertex.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_coefficient_distance : True := by
  have _ := @pairedDist_boxDiff_le.{0, 0, 0, 0}
  have _ := @pairedDist_pairedBoxDiff_le.{0, 0, 0, 0}
  have _ := @pairedDist_pairedBoxDiff_empty_le.{0, 0, 0, 0}
  have _ := @pairedBoxDiff_const.{0, 0, 0, 0}
  trivial

/-- Supplement `prop:two-run-fluctuation-integrals` and `prop:two-run-second-step`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_two_run_integrals : True := by
  have _ := @Complex.norm_sub_le_two_mul_min_inv.{0}
  have _ := @Complex.norm_sub_le_two_mul_div_of_norm_one_le.{0}
  have _ := @Complex.norm_mixedDiff_le.{0}
  have _ := @Complex.norm_sub_le_of_affine_bound.{0}
  -- Supplement `eq:common-integral`, for `prop:two-run-density-operation`: the change of the
  -- integral of a matched seed, with the differences of the exponents and of the factors bounded
  -- on the common support, by the two masses and the two excesses of `eq:excess-tests`.
  have _ := @MeasureTheory.norm_integral_ofReal_mul_exp_smul_sub_le_of_common_bounds.{0, 0}
  -- Supplement `sec:two-run-density-operation`, the outer box test before `eq:box-aligned`:
  -- one-sided comparison of the box cutoffs on the excess of `eq:excess-tests`. Every B
  -- extension below the upper cutoff is admissible in A through the common A collar test; the
  -- matching of the regions, of the exterior bonds and the curvature comparison of
  -- `cor:core-minimisers-support`, `cor:core-tested` are its remaining hypotheses (for shifted
  -- runs the corner condition from the block preimage).
  have _ := @CubeTestParams.posPart_boxTestFactor_sub_boxTestFactor_le
  have _ := @Scales.IsShift.plaqCornerSites_subset_blockPreimage_iff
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
  -- Supplement `eq:excess-tests`, the sharp box factor of Core `eq:operation-factors`.
  -- A change from failure to success marks a nontree bond of A in the logarithmic shell,
  -- with the radius margin given per partner or obtained from `δ'_n + d ≤ r`.
  have _ := @Label.IsSmallOld.exists_boxFluctuation_mem_shell_of_test_change
  have _ := @Label.IsSmallOld.exists_boxFluctuation_mem_shell_of_threshold_add_le
  -- Supplement `sec:two-run-density-operation`, the stages in a treated component: the gauge
  -- action at two axial references differs by `C (δ'_j)² ξ_n` per site (the cancellation before
  -- `eq:gauge-exp-change`, after `eq:stage-iteration`), the common part of the gauge fixing.
  have _ := @abs_gaugeAction_sub_le_of_transport.{0, 0}
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the excess part
  -- `E₀` of the tests, the volume estimate): the shell of a displaced sharp test at a maximising
  -- position, in the operator norm on `𝔤`, for `prop:two-run-density-operation` and
  -- `prop:two-run-stopping`.
  have _ := @GaugeGroup.LieSpace.volume_opClosedBall
  have _ := @GaugeGroup.LieSpace.volume_opBall
  have _ := @GaugeGroup.LieSpace.volumeReal_opClosedBall_sdiff_opBall_le
  have _ := @GaugeGroup.LieSpace.volumeReal_pi_exists_mem_opShell_le.{0}
  -- Supplement `eq:excess-tests`, the sharp box test of Core `def:box-fluctuation`(iv).
  -- With the exterior field and tree bonds fixed, sum the logarithmic shell bound over
  -- the possible marked nontree bonds under translated product Haar measure.
  have _ := @GaugeGroup.LieSpace.lintegral_haar_le_of_exists_log_mem_shell.{0}
  -- The same bound over all the bonds, with translations which read only the unmarked bonds,
  -- as the gauge of the box reads the tree: only the marked bonds are counted.
  have _ := @GaugeGroup.LieSpace.lintegral_haar_le_of_dependsOn_log_shell.{0}
  -- The same bound for the box fluctuation field in the tree gauge of Core
  -- `def:box-fluctuation`: at a fixed reference, and with the integrated bonds as coordinates
  -- for a box test which passes in B and fails in A. The reference data stay fixed when the
  -- outer bonds of the scale `n` are not integrated.
  have _ := @Label.IsSmallOld.lintegral_boxFluctuation_shell_le.{0}
  have _ := @Label.IsSmallOld.lintegral_pi_le_of_boxFluctuationTest_change
  have _ := @Label.IsSmallOld.boxReferenceData_ofBond_updateFinset
  -- `sec:two-run-density-operation`: the change of the coupling in the gauge fixing at common
  -- fields, that is the cost of `log z_j` before `eq:gauge-exp-change` and the gauge density
  -- contribution `D` to the excess in `eq:excess-tests`.
  have _ := @abs_log_gaugeNormalisation_sub_le
  have _ := @TransportRule.abs_gaugeFixingWeight_sub_le_two_mul
  -- Supplement `sec:two-run-density-operation`, the increment comparison before
  -- `eq:box-aligned` (again in `eq:centred-action`): on the common part, the free minimisers
  -- at a common extension, the geometric mean of the two endpoint errors summed over the
  -- layers of the box gives the rate `R_n⁴ L^{-κ n/2}`.
  have _ := @abs_sum_boxIncrements_le_rpow.{0}
  -- Supplement `prop:two-run-density-operation`, `eq:box-comparison`. Compare the
  -- minima in `eq:centred-action`, vary the coupling at fixed cutoff, then split
  -- the pair in `eq:interpolation-distance`.
  have _ := @UniformConvexOn.le_sub_of_isMinOn.{0}
  have _ := @mul_norm_sub_sq_le_of_strongConvexOn.{0}
  have _ := @scaledGaussianIntegral_bounds.{0}
  have _ := @hasDerivAt_integral_cexp_neg_mul.{0}
  have _ := @norm_log_integral_sub_le_of_ae.{0}
  have _ := @norm_log_scaledIntegral_sub_le.{0}
  have _ := @norm_neg_log_rpow_mul_sub_le
  have _ := @interpDist_pair_le_of_change_right.{0, 0, 0, 0}
  have _ := @interpDist_pair_le_of_exp.{0, 0, 0, 0}
  -- Supplement `sec:two-run-density-operation`, `eq:excess-tests`: the excess `(P_B - P_A)₊`
  -- of the tests after the allowance for the gauge densities, with the A prefix, and its bound
  -- by `1 - P_A`.
  have _ := @Finset.posPart_prod_sub_prod_sub_failure_le.{0, 0}
  have _ := @Finset.posPart_prod_sub_prod_sub_failure_le_one_sub.{0, 0}
  -- Supplement `sec:two-run-density-operation`, the stages of a treated component: descending
  -- from the box comparison, `eq:stage-iteration` keeps every stage displacement of
  -- `eq:stage-shift` inside the move radius; this gives the term `ξ_n^θ` of the common part
  -- `eq:gauge-exp-change`.
  have _ := @eventually_forall_stage_displacement_le_exp
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the volume
  -- estimate of the excess part `E₀`): the integral over the shell at the marked stage, where the
  -- factors `g_j ^ d` of Core `eq:stage-jacobian` cancel the volume of the unscaled coordinates
  -- and the Jacobian of `eq:stage-jac` is bounded, for `prop:two-run-density-operation` and
  -- `prop:two-run-stopping`.
  have _ := @GaugeGroup.LieSpace.lintegral_le_of_exists_mem_scaled_opShell.{0}
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the telescope
  -- with the A prefix), for the product `P_X` of Core `eq:operation-factors` with its cascade and
  -- its box, for `prop:two-run-density-operation` and `prop:two-run-stopping`.
  have _ := @Label.IsSmallOld.posPart_operationAverageProduct_sub_le
  -- Supplement `sec:two-run-density-operation`, the shells `δ'_j ≤ ‖P_j‖_∞ ≤ δ'_j + η` after
  -- `eq:excess-tests`: the stage average over the sharp set of the largest logarithm, its
  -- maximising bond, and the measurability of the integrand on the orbit of the stage group.
  have _ := @Label.IsSmallOld.stageGaugeAverage_eq_setIntegral
  have _ := @Label.IsSmallOld.exists_mem_norm_bondLog_eq_stageLogPeak
  have _ := @Label.IsSmallOld.measurable_stageLogPeak_stageGaugeTransform
  have _ := @Label.IsSmallOld.measurable_stageSoftFactor_stageGaugeTransform
  have _ := @Label.measurable_stageGaugeFixing_stageGaugeTransform
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests`: the excess of a
  -- stage average of one run over the other, on a common space of gauge variables, from the change
  -- of the gauge densities and the distance of the fields; the two-sided displacement estimate of
  -- the largest logarithm. For `prop:two-run-density-operation` and `prop:two-run-stopping`.
  have _ := @Label.IsSmallOld.posPart_stageGaugeAverage_sub_le_of_fieldsWithin.{0}
  have _ := @Label.IsSmallOld.abs_stageLogPeak_sub_le
  -- Supplement `sec:two-run-density-operation`, `eq:excess-tests`: the failure and shell bounds
  -- on the excess, combined for the factor `𝔗_n(X; ·)` of an untreated component, for
  -- `prop:two-run-density-operation` and `prop:two-run-stopping`.
  have _ := @CoreTerm.weightedMass_excess_le
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the first estimate
  -- of `E₀ ≤ 1 - P_A`): the relative factor of an untreated component before the costs of the
  -- orders are absorbed, the failure hypothesis of the combination above.
  have _ := @StepFrame.UntreatedChain.relative_failure_le
  -- Supplement `sec:two-run-density-operation`, the cancellation before `eq:gauge-exp-change`: the
  -- gauge action of a stage at two axial references with the same fluctuation, at the mean
  -- transports of a holomorphic chart, `C (δ'_j)² ξ_n` per site, for (K6).
  have _ := @Scales.abs_re_complexGaugeFixing_sub_le.{0, 0}
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the volume
  -- estimate of `E₀`): the shell at the marked stage inside the integral over all the variables
  -- of the stages, the other coordinates on their balls, for `prop:two-run-density-operation`
  -- and `prop:two-run-stopping`.
  have _ := @Label.lintegral_stageOther_le_of_exists_mem_shell
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the volume
  -- estimate of `E₀`, by `eq:stage-jac`): at every prefix of the stages the powers of the coupling
  -- in the density cancel the explicit volumes of the coordinates, for
  -- `prop:two-run-density-operation` and `prop:two-run-stopping`.
  have _ := @MinimiserConstants.IsStageNumbers.exists_stageStepWeight_mul_box_le
  -- Supplement `eq:excess-tests` applies Core `eq:stage-jacobian` through the marked stage,
  -- or through all stages for the box. The density and coordinate balls are those of this prefix.
  have _ := @MinimiserConstants.IsStageNumbers.isChangeOfVariables_stagePrefix
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests` (the volume
  -- estimate of `E₀`): the integral over the shell of the largest logarithm at the marked stage,
  -- where the change of variables stops, for `prop:two-run-density-operation` and
  -- `prop:two-run-stopping`.
  have _ := @MinimiserConstants.IsStageNumbers.lintegral_stageLogPeak_prefix_le
  -- Supplement `eq:excess-tests`. The logarithmic coordinate in the shell is the variable of
  -- integration at the marked stage even where its sharp test fails (Core `eq:stage-jacobian`).
  have _ := @MinimiserConstants.IsStageNumbers.stageCoordinate_eq_of_stageStep_mem
  -- Supplement `eq:excess-tests`, the volume estimate at a marked stage in the old Haar variables:
  -- the variables are changed through the marked stage only, at fixed exterior bonds, where the
  -- soft tests up to it do not vanish and its largest logarithm lies in the shell.
  have _ := @MinimiserConstants.IsStageNumbers.lintegral_stageLogPeak_old_le
  -- Supplement `eq:excess-tests` sums these integrals over the marks at a common lower
  -- threshold, counting the possible maximisers at each stage once.
  have _ := @MinimiserConstants.IsStageNumbers.lintegral_sum_stageLogPeak_old_le
  have _ := @MinimiserConstants.IsStageNumbers.lintegral_sum_stageLogPeak_overwrite_le
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests`: the stage
  -- averages of the two runs over the same Haar variables, with equal transports in the gauge
  -- fixings of Core `eq:preparatory-gauge` and the distance of the two gauge transformations, for
  have _ := @Label.measurePreserving_stageGaugeCoupling
  have _ := @Label.transport_stageGaugeCoupling
  have _ := @Label.norm_stageGaugeCoupling_sub
  have _ := @Label.stageGaugeCoupling_of_transport_eq
  have _ := @Label.stageGaugeCoupling_symm_stageGaugeCoupling
  -- Supplement `sec:two-run-density-operation`, the proof of `eq:excess-tests`: the bound
  -- `|g_B - g_A| ≤ C D_j g_A` of the normalised gauge densities of a stage on the two lattices,
  -- along a bijection of the gauge sites at which the transports agree, for
  have _ := @Label.gaugeFixingWeight_eq_of_transport_equiv
  have _ := @Label.abs_stageGaugeFixing_sub_le
  have _ := @TransportRule.abs_gaugeFixingWeight_sub_le_of_transport_equiv
  -- Supplement `sec:two-run-density-operation`, `eq:excess-tests`: the relative factor of an
  -- untreated component on the excess over the product `P_X` of Core `eq:operation-factors`, with
  -- a finite sum of soft, shell and box errors, for `prop:two-run-density-operation` and
  have _ := @CoreTerm.relative_operation_excess_le.{0}
  -- Supplement `eq:excess-tests` for the coupled gauge averages. The density change costs
  -- `2 D (1 - θ̄_A)`, leaving the soft error and the A shell for `prop:two-run-density-operation`.
  have _ := @Label.IsSmallOld.posPart_stageGaugeAverage_sub_le_of_coupling
  trivial

/-- Supplement `lem:cell-identity` and `lem:affine-two-runs` for the affine counterterms,
with the derivatives at the origin of `lem:difference-trivial-base` (iii) and
`prop:theorem-two-pullback` (i).

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_affine_counterterms : True := by
  have _ := @RegularFamily.exists_sum_norm_mixedAffineForm_le
  have _ := @affineActionHessian_eq
  -- [WL] `lem:infinite-volume`(ii) on consecutive covers, given matching steps.
  have _ := @ParameterConstants.TubeSetting.HistoryRun.MatchingStep.agreeOnSmallDomains
  have _ := @cellIdentity_infiniteVolume
  have _ := @RegularFamily.IsRegularAlong.sum_norm_mixedAffineForm_le
  have _ := @cellIdentity_infiniteVolume_of_isRegularAlong
  -- [WL] `lem:infinite-volume`(ii) for the second family: agreement on the open classes only.
  have _ := @cellIdentity_infiniteVolume_of_familiesAgree
  have _ := @twoRunInputs_cell_identity_runs
  have _ := @twoRunInputs_near_pairs
  have _ := @twoRunInputs_second_family_covariance
  have _ := @exists_unit_curvature
  have _ := @abs_beta_sub_le
  -- Supplement `lem:difference-trivial-base` (iii) and `prop:theorem-two-pullback` (i).
  have _ := @fderiv_sub_comp_eq_zero.{0, 0, 0, 0}
  have _ := @iteratedDeriv_two_comp_line_of_fderiv_eq_zero.{0, 0, 0, 0}
  have _ := @iteratedFDeriv_two_sub_comp_of_fderiv_eq_zero.{0, 0, 0, 0}
  have _ := @iteratedFDeriv_two_apply_eq_zero_of_invariant.{0, 0, 0}
  have _ := @RegularFamily.IsRegular.iteratedFDeriv_two_sub_pairTerm_comp.{0}
  have _ := @MultiscaleAverages.Qstep_one_constCurvatureForm
  have _ := @MultiscaleAverages.firstQ_one_constCurvatureForm
  trivial

/-- S-lem:form-lift for S-prop:form-galerkin, S-lem:two-lattice-products.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_straight_lift : True := by
  have _ := @MultiscaleAverages.exists_norm_faceN_sub_le_of_gauge
  have _ := @MultiscaleAverages.exists_straightLift_mem_lieC
  have _ := @MultiscaleAverages.pairForm1_straightLiftT
  have _ := @MultiscaleAverages.Qstep_straightStepT_one_apply
  have _ := @MultiscaleAverages.straightLift_gauge
  have _ := @MultiscaleAverages.straightLift_mem_supportedOn
  have _ := @MultiscaleAverages.straightLift_apply_congr_of_dinf
  have _ := @MultiscaleAverages.straightLift_eq_top_of_support
  have _ := @MultiscaleAverages.exists_norm_lift_defect_le
  have _ := @MultiscaleAverages.exists_norm_straightLiftT_le
  have _ := @twoRunInputs_form_lift_gradient
  trivial

/-- Supplement `lem:moved-families` and `lem:product-field` for the moved readings of
`lem:scale-constituents` and `prop:two-run-potentials`. -/
theorem twoRunInputs_moved_families : True := by
  have _ := @exists_moved_families
  -- Shared constants of Supplement `lem:regular-averages` and Core `prop:space-stability`(ii).
  have _ := @moved_families
  have _ := @Lattices.SeqDom.IsLocalShift.a0_fine_le_a0
  have _ := @exists_regularAverageConstants
  have _ := @RegularAverageConstants.mono
  have _ := @exists_spaceStabilityConstants
  have _ := @SpaceStabilityConstants.mono
  have _ := @BaseForms.second_curvatureMove_eq_add_remainder
  -- The five numbers of `𝔰^m - 𝔰`: the full current difference as the second entry
  -- `(D_𝐔 B, 0, p')` with the two-form `D_𝐔 B` of Core `prop:space-stability`, and the data
  -- which the numbers read on the domain.
  have _ := @BaseForms.hasCurvatureMoveBound_of_pairConditions
  have _ := @RetainedSmallField.PairConditions.divergenceFormsOn_D1
  have _ := @RetainedSmallField.DivergenceFormsOn.congr_on
  have _ := @RetainedSmallField.FieldBounds.congr_on
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.moved_pair
  have _ := @BaseForms.analyticAt_curvatureMove
  -- Holomorphy in `ϑ` and the real points of the moved forms.
  have _ := @formsAnalyticAt_curvatureMove
  have _ := @formsReal_curvatureMove
  have _ := @isProductDefect_psi
  have _ := @expU_psiField.{0}
  have _ := @psiField_mem_lieC.{0}
  have _ := @differentiableOn_psiField
  have _ := @scale_mul_norm_psiField_sub_sub_le.{0}
  have _ := @scale_sq_mul_norm_bondDiff_psiField_sub_sub_le.{0, 0}
  have _ := @scale_sq_mul_norm_bondDiff_psiField_sub_sub_sub_le.{0, 0}
  -- The Core interface of the moved pairs: the forms of the second entries, the
  -- representatives at a finer scale and with a new second entry, the exponent `β_b`.
  have _ := @RetainedSmallField.DivergenceFormsOn.add
  have _ := @RetainedSmallField.DivergenceFormsOn.restrict_scale
  have _ := @RetainedSmallField.DivergenceFormsOn.congr_interior
  have _ := @RetainedSmallField.PairSpaceRep.withSecond
  have _ := @RetainedSmallField.PairSpaceRep.restrict_finer
  have _ := @RetainedSmallField.PairConditions.withExponent
  have _ := @RetainedSmallField.PairSetting.withExponent_βd
  have _ := @RetainedSmallField.PairSetting.withExponent_Br
  have _ := @RetainedSmallField.restrictPairTo_restrictPair
  have _ := @Lattices.SeqDom.IsLocalShift.isCubeUnion_fine_of_isLocDomain
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.of_point
  -- `lem:regular-averages`(i) on the domains of a regular family: the gauge field of the collar and
  -- the four bounds of the averages of `ψ` and `K`, which `exists_regularAverageConstants` uses.
  have _ := @exists_regularAverageSourceBounds
  have _ := @IsRegularAverageSetting.exists_isRegularAverage
  have _ := @RetainedSmallField.holderBoundOn_offDiag_K_of_holder2On_le
  have _ := @RetainedSmallField.holderBoundOn_of_holder0On_le
  -- The forms `Π𝔰` of the pull-back on `DivergenceFormsOn`: their values in `𝔤ᶜ` and the five
  -- numbers.
  have _ := @divergenceFormsOn_pullForms
  have _ := @IsRegularAverageSetting.firstQp_mem_lieC
  have _ := @IsRegularAverageSetting.firstQ2_mem_lieC
  have _ := @IsRegularAverageSetting.firstQ2_swap
  have _ := @IsRegularAverageSetting.torusLiftT_mem_lieC
  -- The image under the first average: the numbers of `Y_U(A'') - Y_U(A')` and the inverse
  -- product field `𝐀^P`.
  have _ := @fieldBounds_firstMovedField_sub
  have _ := @exists_movedForm_eq
  have _ := @fieldBounds_movedForm_neg
  have _ := @fieldBounds_of_movedForm_eq
  -- `lem:regular-averages`(iii): the differences of the remainders on the domains of a regular
  -- family, which `exists_regularAverageConstants` uses, from the bounds at a site of `X`.
  have _ := @exists_regularAverageRemainderBounds
  have _ := @IsRegularAverageSetting.differentiableAt_firstRemainder
  have _ := @exists_norm_firstRemainder_le_of_setting
  have _ := @fieldBounds_of_norm_le
  -- The base on `X'⁺` satisfies the conditions (i)–(iii) of Core `def:pair-space`.
  have _ := @RetainedSmallField.PairBox.of_cthickening
  have _ := @RetainedSmallField.boxGauge_restrictSupport_of_finer
  have _ := @RetainedSmallField.hs_plaq_expMul_sub_one_le_of_plaqIn
  have _ := @Lattices.SeqDom.IsLocalShift.pairBox_of_plusDomain
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.pairConditions_plusDomain
  -- The correction `−D*_U Θ` to the last component in the proof of `lem:moved-families`.
  have _ := @BaseForms.curvatureMove_p_eq
  trivial

/-- Supplement `lem:change-of-base` at the real points of `lem:regular-real-points`.

Cited by `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_change_of_base : True := by
  have _ := @twoRunInputs_moved_families
  have _ := @twoRunInputs_moved_image
  -- Supply the data from the local bounds at a real point of the family.
  have _ := @ChangeOfBase.exists_data_of_local
  have _ := @exists_changeOfBase
  have _ := @exists_changeOfBase_forms
  -- `eq:change-of-base-commutator` with errors in both entries, for the estimate of `p_Δ` in (iii).
  have _ := @norm_Ds2_sub_Ds2_expMul_sub_commutator_le
  have _ := @norm_D0_sub_D0_expMul_add_commutator_le
  -- `lem:regular-real-points`: the local gauges, parts (i), (ii) and the Schwarz bound of (iv).
  have _ := @pow_three_mul_norm_Ds2_add_D0_sub_expMul_le
  have _ := @ChangeOfBase.exists_localGauge_boxR
  have _ := @Lattices.SeqDom.IsLocalShift.exists_localGauge_of_isRegularFamily
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.cfg_mem
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.hs_plaq_cfg_sub_one_le
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.pow_three_mul_norm_atCfg_p_sub_le
  have _ := @BaseForms.second_atCfg
  have _ := @RegularConditions.mul_le_half
  have _ := @RegularConditions.four_mul_le
  have _ := @RegularConditions.nonneg
  have _ := @norm_sub_le_of_differentiableOn_regularDisc.{0}
  have _ := @MultiscaleAverages.straightLift_congr_config
  have _ := @MultiscaleAverages.straightLiftT_congr_config
  -- `lem:change-of-base`(iii): the operators in a local gauge at one site, for `p_Δ`.
  have _ := @MultiscaleAverages.exists_norm_straightLiftT_sub_le_on_box
  have _ := @MultiscaleAverages.exists_norm_straightLiftT_sub_const_le_on_box
  have _ := @ChangeOfBase.grid_spacing_zero_seq
  have _ := @RetainedSmallField.DivergenceFormsOn.offDiag_on_finset
  -- `lem:regular-real-points`: the sites and the real boxes of the Hölder numbers within `6a₀` of
  -- the sites of `X` lie in `X⁺`.
  have _ := @Lattices.SeqDom.IsLocalShift.siteNbhd_blockCentres_subset_fineSet_plusDomain
  have _ := @Lattices.SeqDom.IsLocalShift.pairBox_subset_plusDomain
  -- `lem:regular-real-points`: the forms at a real point near the sites of `X`, with the exponents
  -- `β_d` and `β_b`.
  have _ := @Lattices.SeqDom.IsLocalShift.siteNbhd_blockCentres
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.offDiag_on_liftNbhd
  -- `lem:regular-real-points`: the data of `lem:change-of-base` at a real point.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_changeOfBase_data_of_isRegularFamily
  -- `lem:regular-real-points`: the averaged forms of these data are those of the family.
  have _ := @ChangeOfBase.Data.averageForms_eq_of_local
  -- `lem:regular-real-points`(iv), for functions on the space of pairs.
  have _ := @HolomorphicOnSet.norm_sub_le_of_affine_pair_regularDisc.{0}
  -- Supplement `lem:regular-real-points`(iii), the five bounds along the affine family.
  have _ := @RetainedSmallField.DivergenceFormsOn.comb_of_mul_norm_le_one
  -- `lem:regular-real-points`(iii)–(iv), representatives on the closed disc and the comparison.
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.pullBack_rep_comb_of_univ
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.norm_sub_le_of_pullBack_comb.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.norm_sub_le_of_defect_univ.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.exists_pullBack_rep_comb_of_univ
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.exists_norm_sub_le_of_defect_univ.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.real_changeConfig
  -- Split the current before estimating its three terms in `ChangeOfBase.exists_norm_defect_p_le`.
  have _ := @ChangeOfBase.Data.defect_p_eq_three_terms
  -- `lem:regular-real-points`: the site factors, the two first averages and the field of
  -- `eq:moved-average-field` of the data are those of any field and move which agree with the data
  -- on the bonds of `X`.
  have _ := @ChangeOfBase.Data.local_firstAverages_eq
  -- `lem:regular-real-points`(iii): the correction forms of `lem:change-of-base`(iii) on `X`, with
  -- the average of the field of the family: the five bounds and the values of the second entry.
  have _ := @SecondEntryForms.IsFormOf.divergenceFormsOn_of_subset
  have _ := @SecondEntryForms.IsOfSizeOn.divergenceFormsOn_of_eqOnBondsIn
  have _ := @ChangeOfBase.Data.secondEntry_avgU_eq
  have _ := @ChangeOfBase.Data.divergenceFormsOn_twoRunAverage
  have _ := @ChangeOfBase.Data.divergenceFormsOn_twoRunAverage_quarter
  have _ := @ChangeOfBase.Data.restrictForm_secondEntry_twoRunAverage_mem_lieC
  -- `lem:regular-real-points`(iii): the comparison of `lem:change-of-base`(iii) for the averages
  -- formed from the field, the move and the forms of the family.
  have _ := @ChangeOfBase.Data.comparison_of_local
  have _ := @SecondEntryForms.atConfig_eq
  have _ := @SecondEntryForms.secondEntry_atConfig
  -- `lem:regular-real-points`(iii) gives the five bounds of the correction and the bound of
  -- `v - 1`. The same site factors transform the first entry, current and quadruple at `w = 1`.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_current_defect_of_isRegularFamily
  -- `lem:regular-real-points`(iii)–(iv), the quadruples at zero and one, and the pair of
  -- the corresponding quadruple of run A.
  have _ := @BaseForms.norm_sub_le_of_pairQuad_comb.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.norm_sub_le_of_quadMap_pair.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.exists_quadruple_comparison_of_isRegularFamily.{0}
  -- `lem:regular-real-points`(iii): the first entry and the same site factors for the current.
  have _ := @ChangeOfBase.Data.V_eq_cfg_pullForms_linearMap
  have _ :=
    @Lattices.SeqDom.IsLocalShift.exists_gauge_twoRunAverage_cfg_eq_siteFactor_of_isRegularFamily
  have _ := @Lattices.SeqDom.IsLocalShift.exists_gauge_twoRunAverage_cfg_of_isRegularFamily
  -- Supplement `lem:change-of-base`(iii), the lift and fine commutator in one local gauge.
  have _ := @MultiscaleAverages.straightLiftT_gauge_of_near
  have _ := @ChangeOfBase.Data.norm_fineChange_sub_le
  have _ := @ChangeOfBase.exists_norm_defect_p_le
  trivial

/-- Supplement `prop:dressed-loops-two-runs`, the rooted differences of flat cluster weights
from `eq:production-distance` on the common graph of `lem:matched-intervals`, and the sum of
`eq:attached-distance` at a young birth. The rate `w` in these sums is that of
`lem:young-constants`, whose sums over the orders are cited here too.

Shared by `exists_regroupingCases` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_stopped_word : True := by
  have _ := @HardCoreGas.summable_and_tsum_rootNorm_sub_mul_exp_le.{0, 0}
  have _ := @HardCoreGas.summable_and_tsum_rootNorm_sub_mul_exp_le_of_pos.{0, 0}
  have _ := @ComparisonScales.eventually_sum_le_loopNumber
  have _ := @twoRunInputs_comparison_weights
  trivial

/-- Supplement `eq:loop-windows` for the constant exponents and the recent cross and wrapping
orders of `prop:dressed-loops-two-runs`: the terms `(1 + log K)^4` and `(K + 2)^{-2}` of
`eq:loop-numbers`.

Cited by `exists_isFullyDressedLoop_newLoop`; for the pair estimates
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_loop_windows : True := by
  have _ := @exists_loopWindow_bounds
  trivial

/-- Supplement `prop:dressed-loops-two-runs`, the interactions of the two runs for a fixed
compatible list, before the summation of the stopped word.

Cited by `exists_isFullyDressedLoop_newLoop`; an input of the pair estimates
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_contact_interaction : True := by
  have _ := @ClusterGas.norm_exp_contact_le.{0, 0}
  have _ := @ClusterGas.norm_exp_contact_sub_le.{0, 0}
  trivial

/-- Supplement `lem:matched-intervals` with the convention of [WL] `def:groups-of-step` at equal
lengths, for `def:matched-groups`: the choices of the arc of a marked polymer and of the arcs added
between two constituents, with their equal weights, correspond in the two runs.  Still to do: the
bonds in a component for the fine lattices of the two runs, and the merging rule for these choices.

For both `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. Add here only what both use. -/
theorem twoRunInputs_matched_gap_choices : True := by
  have _ := @Finset.sum_choiceGraphs_prod_one_div_card.{0, 0, 0}
  have _ := @CyclicArc.addedGaps_eq_singleton
  have _ := @CyclicArc.len_of_mem_addedGaps
  have _ := @CyclicArc.len_of_mem_hullArcs
  have _ := @CyclicArc.pos_pred_len_mem_of_mem_hullArcs
  have _ := @CyclicArc.eq_refineArc
  have _ := @CyclicArc.card_addedGaps_refineArc
  have _ := @CyclicArc.card_hullArcs_refineSet
  have _ := @CyclicArc.refineSet_union
  have _ := @CyclicArc.refineSet_bondsBetween
  have _ := @CyclicArc.arcGapChoices_nonempty.{0}
  have _ := @CyclicArc.arcGapChoices_comm.{0}
  have _ := @CyclicArc.arcGapChoices_refineLoopArc.{0}
  have _ := @CubeGrid.isCrossing_of_not_iff
  have _ := @CubeGrid.isBondIn_iff_of_not_isCrossing
  have _ := @MarkedConstituent.occupiedBonds_subset_occupied.{0}
  have _ := @MarkedConstituent.occupiedBonds_subset_of_mem_loopArcChoices.{0}
  have _ := @MarkedConstituent.loopArcChoices_nonempty.{0}
  have _ := @MarkedConstituent.loopArcChoices_refine.{0}
  trivial

/-- [WL] `eq:history-quantities` and `cor:unmatched-old`, Supplement `S-def:matched-terms`(iii):
the birth and the history volume of a component by descent through the relics, the count of the
orders since its birth, and the comparison of the label with this history.

For both `exists_isFullyDressedLoop_newLoop` and
`exists_eventually_hasHistoryPairEstimates_of_hasDensities`. -/
theorem twoRunInputs_history_descent : True := by
  have _ := @twoRunInputs_matched_descent
  have _ := @RegionHistory.sub_birthScale_le_historyVolume
  have _ := @RegionHistory.birthScale_le_of_dominates
  have _ := @RegionHistory.IsYoung.of_dominates
  have _ := @TermGenealogy.historyVolume_descentRegions.{0, 0}
  have _ := @TermGenealogy.birthScale_descentRegions_succ.{0, 0}
  have _ := @StepFrame.Run.descentRegions
  have _ := @StepFrame.Run.historyVolume_eq
  -- Group the run by surviving histories before comparing young pairs in [WL] sec:cauchy-proof.
  have _ := @ParameterConstants.TubeSetting.descentRegions_Z_last
  have _ := @ParameterConstants.TubeSetting.descentHistory
  have _ := @ParameterConstants.TubeSetting.historyCoarsening
  have _ := @ParameterConstants.TubeSetting.exists_isTrivialAtFirstStep_descentRegions_eq_of_isYoung
  have _ := @twoRunInputs_history_comparison
  have _ := @twoRunInputs_layer_comparison
  trivial

end CoreLean.WilsonLoop

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

/-! ## Fields and operators used only in the inductive step -/

/-- Supplement `lem:curvature-term` for the action part of `prop:form-defect`.
Split off the commutators and use the real plaquette sources on the enlarged cube. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_curvature_term : True := by
  have _ := @hessBil_eq_realPart_add
  have _ := @MultiscaleAverages.hessBil_realPart_defect_on_eq
  have _ := @MultiscaleAverages.exists_realSourceOn_shell_bound
  -- The curvature part as a difference of Hessian forms, and the source of the cut plaquettes.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pos_restrictQ_mem_lieC
  have _ := @Lattices.SeqDom.IsLocalShift.curvaturePart_eq_hessBil
  have _ := @Lattices.SeqDom.IsLocalShift.hessBil_restrictQ_sub_eq_sum
  have _ := @Lattices.SeqDom.IsLocalShift.curvaturePart_eq_add_cut
  have _ := @norm_cutHessianSource_le
  have _ := @cutHessianSource_eq_zero
  -- The sources of the curvature part for a field which is small on a region only.
  have _ := @hessBil_congr
  have _ := @MultiscaleAverages.exists_isUnitaryExtension
  have _ := @MultiscaleAverages.IsUnitaryExtension.hessBil_defect_eq
  have _ := @MultiscaleAverages.IsUnitaryExtension.exists_norm_cutSource_le
  have _ := @MultiscaleAverages.IsUnitaryExtension.exists_norm_add_mul_norm_le
  have _ := @Lattices.SeqDom.IsLocalShift.curvaturePart_eq_sources
  have _ := @Lattices.SeqDom.IsLocalShift.exists_curvatureSources_of_margin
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
  have _ := @HasBlockKernelBound.add_transpose_add.{0}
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
  have _ := @RetainedVariational.chart_source_supported
  trivial

/-- S-lem:holder-landau (i') for the Landau induction in S-prop:core-minimisers. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_holder_landau : True := by
  have _ := @exists_holderLandauAprioriAt
  -- S-lem:holder-landau for S-prop:core-minimisers
  have _ := @holder_landau
  trivial

/-- Supplement `lem:two-lattice-products` for the local products in
`prop:two-run-gradients`, before applying `eq:tensor-form`. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_two_lattice_products : True := by
  have _ := @straightLift_one_apply
  have _ := @isUnitStencil_straightLiftWeight
  have _ := @isNearTranspose_straightLiftT_one
  have _ := @exists_isNearTranspose_straightLiftT
  have _ := @exists_localFormProduct_tensor.{0}
  trivial

/-- Supplement `lem:two-lattice-current` for `lem:difference-trivial-base`: (i)–(iii), Steps 3
and 4 of (iii), and (iii) for the torus lift. -/
theorem exists_isFullyDressedLoop_newLoop_inputs_two_lattice_current : True := by
  have _ := @pow_three_mul_norm_currentRemainder_sub_currentRemainder_le_of_data
  have _ := @Finset.norm_sum_smul_sub_le_of_sum_eq_one.{0, 0, 0}
  have _ := @exists_twoLatticeCurrent
  have _ := @exists_twoLatticeCurrent_straightLiftT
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
  have _ := @twoRunInputs_artefact_increment
  have _ := @twoRunInputs_scalar_defect_sources
  have _ := @twoRunInputs_two_run_linearising
  have _ := @twoRunInputs_parameter_fields
  have _ := @twoRunInputs_two_run_remainder
  have _ := @twoRunInputs_coefficient_distance
  have _ := @twoRunInputs_two_run_integrals
  have _ := @twoRunInputs_affine_counterterms
  have _ := @twoRunInputs_straight_lift
  have _ := @twoRunInputs_change_of_base
  have _ := @twoRunInputs_stopped_word
  have _ := @twoRunInputs_loop_windows
  have _ := @twoRunInputs_contact_interaction
  have _ := @twoRunInputs_matched_gap_choices
  have _ := @twoRunInputs_history_descent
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
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_two_lattice_current
  have _ := @exists_isFullyDressedLoop_newLoop_inputs_regular_averages
  trivial

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
