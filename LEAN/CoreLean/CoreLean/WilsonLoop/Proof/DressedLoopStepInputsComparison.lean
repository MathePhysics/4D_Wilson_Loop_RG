module

import CoreLean.WilsonLoop.Proof.AlignedBoundaryReading
import CoreLean.WilsonLoop.Proof.AmbientCurvature
import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.Proof.BackwardCoupling
import CoreLean.WilsonLoop.Proof.BirthComparison
import CoreLean.WilsonLoop.Proof.BirthDecay
import CoreLean.WilsonLoop.Proof.BirthMaximum
import CoreLean.WilsonLoop.Proof.BranchPropagation
import CoreLean.WilsonLoop.Proof.BackwardCouplingFlow
import CoreLean.WilsonLoop.Core.BoundaryMoveChain
import CoreLean.WilsonLoop.Proof.ChangedMember
import CoreLean.WilsonLoop.Proof.CollectionVolume
import CoreLean.WilsonLoop.Proof.CutFieldExtension
import CoreLean.WilsonLoop.Proof.CutShiftSize
import CoreLean.WilsonLoop.Proof.CutStripDecay
import CoreLean.WilsonLoop.Proof.CutVariationDecay
import CoreLean.WilsonLoop.Proof.ComparisonKernel
import CoreLean.WilsonLoop.Proof.ComparisonStrip
import CoreLean.WilsonLoop.Proof.ComparisonTrial
import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
import CoreLean.WilsonLoop.Proof.DescentTestCount
import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsCutCurvature
import CoreLean.WilsonLoop.Proof.EarlyExponentBound
import CoreLean.WilsonLoop.Proof.EarlySecondFamily
import CoreLean.WilsonLoop.Proof.EarlyFirstFamily
import CoreLean.WilsonLoop.Proof.PairExponents
import CoreLean.WilsonLoop.Proof.PairPhysicalMeasure
import CoreLean.WilsonLoop.Proof.PairMixedShells
import CoreLean.WilsonLoop.Proof.PairSoftShells
import CoreLean.WilsonLoop.Proof.SoftShellHaar
import CoreLean.WilsonLoop.Proof.ChainLocalShift
import CoreLean.WilsonLoop.Proof.ComparableCoefficients
import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.BoundaryComparisonSum
import CoreLean.WilsonLoop.Proof.BoundaryFirstRate
import CoreLean.WilsonLoop.Proof.BoundaryCellRate
import CoreLean.WilsonLoop.Proof.BranchRadius
import CoreLean.WilsonLoop.Proof.BoundarySecondSum
import CoreLean.WilsonLoop.Proof.SecondPatchLayers
import CoreLean.WilsonLoop.Proof.ReadingCells
import CoreLean.WilsonLoop.Proof.EndpointMaximum
import CoreLean.WilsonLoop.Proof.FlowCoefficientDifference
import CoreLean.WilsonLoop.Proof.CouplingMargin
import CoreLean.WilsonLoop.Proof.FreshComparison
import CoreLean.WilsonLoop.Proof.CoreRunHistoryPresentation
import CoreLean.WilsonLoop.Proof.CoreRunPairPresentation
import CoreLean.WilsonLoop.Proof.CoreRunYoungMembers
import CoreLean.WilsonLoop.Proof.CoreRunYoungPartners
import CoreLean.WilsonLoop.Proof.HistoryExcess
import CoreLean.WilsonLoop.Proof.HistoryKeyLaw
import CoreLean.WilsonLoop.Proof.HistoryLabelWeight
import CoreLean.WilsonLoop.Proof.HistoryMatchingUnique
import CoreLean.WilsonLoop.Proof.HistoryPairRates
import CoreLean.WilsonLoop.Proof.HistoryPhysicalWord
import CoreLean.WilsonLoop.Proof.HistoryTermBound
import CoreLean.WilsonLoop.Proof.HistoryTrivialPair
import CoreLean.WilsonLoop.Proof.LateFirstDomains
import CoreLean.WilsonLoop.Proof.LayerTaylorGap
import CoreLean.WilsonLoop.Proof.LinearBianchi
import CoreLean.WilsonLoop.Proof.MarkedPairRates
import CoreLean.WilsonLoop.Proof.MarkedYoungCharges
import CoreLean.WilsonLoop.Proof.MatchedCollection
import CoreLean.WilsonLoop.Proof.MatchedLayerSums
import CoreLean.WilsonLoop.Proof.MixedShellIntegrals
import CoreLean.WilsonLoop.Proof.MixedShellProducts
import CoreLean.WilsonLoop.Proof.SharpFailureIntegrals
import CoreLean.WilsonLoop.Proof.RetainedEndpointScales
import CoreLean.WilsonLoop.Proof.RetainedEndpoints
import CoreLean.WilsonLoop.Proof.RetainedHistoryKey
import CoreLean.WilsonLoop.Proof.SecondEntryCurvature
import CoreLean.WilsonLoop.Proof.ShiftedCollection
import CoreLean.WilsonLoop.Proof.ShiftedLayerValues
import CoreLean.WilsonLoop.Proof.StoppedActionData
import CoreLean.WilsonLoop.Proof.StoppedActionRate
import CoreLean.WilsonLoop.Proof.MatchedActionRate
import CoreLean.WilsonLoop.Proof.StoppedComparison
import CoreLean.WilsonLoop.Proof.StoppedCounterterms
import CoreLean.WilsonLoop.Proof.StoppedBoundaryVolume
import CoreLean.WilsonLoop.Proof.StoppedConstantCoupling
import CoreLean.WilsonLoop.Proof.StepNumberPair
import CoreLean.WilsonLoop.Proof.BoxConstantPair
import CoreLean.WilsonLoop.Proof.StoppedCouplingSum
import CoreLean.WilsonLoop.Proof.StoppedDensityRate
import CoreLean.WilsonLoop.Proof.StoppedExponentSplit
import CoreLean.WilsonLoop.Proof.StoppedLayerAction
import CoreLean.WilsonLoop.Proof.StoppedLayers
import CoreLean.WilsonLoop.Proof.StoppedFirstSum
import CoreLean.WilsonLoop.Proof.StoppedRunAction
import CoreLean.WilsonLoop.Proof.StoppedPairEstimate
import CoreLean.WilsonLoop.Proof.StoppedWordSwap
import CoreLean.WilsonLoop.Proof.SummedEndpointHistory
import CoreLean.WilsonLoop.Proof.SummedEndpointNumerator
import CoreLean.WilsonLoop.Proof.SummedEndpointTermBound
import CoreLean.WilsonLoop.Proof.SummedHistoryIntegral
import CoreLean.WilsonLoop.Proof.SummedHistoryNumerator
import CoreLean.WilsonLoop.Proof.TheoremTwoClauses
import CoreLean.WilsonLoop.Proof.TrivialPairRates
import CoreLean.WilsonLoop.Proof.TrivialTestedMeasure
import CoreLean.WilsonLoop.Proof.TwistedBonds
import CoreLean.WilsonLoop.Proof.YoungFullBackground
import CoreLean.WilsonLoop.Proof.YoungRegionCharges
import CoreLean.WilsonLoop.Proof.YoungLayerMesh
import CoreLean.WilsonLoop.Proof.YoungTestCost
import CoreLean.WilsonLoop.Proof.TrivialValueBounds
import CoreLean.WilsonLoop.Proof.YoungCollection
import CoreLean.WilsonLoop.Proof.CollectionDepthLog
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.LayeredHolder

/-!
# Comparing two runs — sums over the orders, history keys, numerators, excesses and rates

Inputs of the pair estimates of [WL] `thm:lf-comparison` and of the inductive step
(have-attachments): the sums over the orders of Supplement `lem:young-constants`, cited by
`twoRunInputs_stopped_word`; the histories of Supplement `S-def:matched-terms`(iii) read from
the retained marks, the bound of the carried loops of the separate terms, the numerators of the
terms with a given history in [WL] `sec:cauchy-proof`, the density comparison and excesses of [WL]
`thm:lf-comparison`, and the rates of the trivial pair and the other young pairs of [WL]
`sec:cauchy-proof`, all cited by `twoRunInputs_history_descent`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `eq:comparison-scales` and `lem:young-constants`: the sums over the orders against
the weights `m_i = Λ (i + 1) t^i + ĝ_i w`, for the comparison of the densities in
`prop:two-run-stopping`, and the exponential weight for the recursion `eq:two-run-density-step`.
The bounds for the coupling difference use the backward sum `eq:coupling-backward`, which follows
from the comparison `eq:affine-two-runs` of the coefficients of the two runs, assumed in the cited
result.

Cited by `twoRunInputs_stopped_word`. -/
theorem twoRunInputs_comparison_weights : True := by
  -- Supplement `eq:coupling-backward` from the individual coefficient comparisons.
  have _ := @ZeroCouplingSetting.WLConstruction.abs_invSq_succ_sub_le_sum
  -- Supplement `eq:affine-two-runs` for both families, from the comparison of the coefficients
  -- `β^c` of the two runs.
  have _ := @ZeroCouplingSetting.WLConstruction.HasSecondCoeffComparison.abs_flowCoeff_succ_sub_le
  -- The same for large `K` at the rate `w` of `lem:young-constants`: the property of a construction
  -- which the comparison of the two runs needs besides the densities. It excludes constructions
  -- which alternate with the parity of the cutoff.
  have _ := @ZeroCouplingSetting.WLConstruction.HasComparableCoefficients
  have _ := @ZeroCouplingSetting.WLConstruction.HasCoefficientComparisonAt.abs_flowCoeff_succ_sub_le
  -- The constant of the second family goes into its weights, not into `eq:coupling-smallness`.
  have _ := @HasSecondComparisonBounds.const_mul
  have _ := @ZeroCouplingSetting.WLConstruction.HasComparableCoefficients.tendsto_last
  -- Supplement `def:two-local-sequences`(i) for the chains of two histories, and the first orders
  -- of `def:close-old-families` (the base case of `lem:two-run-recursion`).
  have _ := @ZeroCouplingSetting.exists_levelShift
  have _ := @Lattices.SeqDom.IsLocalShift.familiesClose_of_norm_le
  -- The numerical hypotheses of `uniform_comparison` from `eq:coupling-smallness`, at the
  -- reference couplings of a tube and at the rate `w`.
  have _ := @exists_comparisonWeight_strict_bound
  -- The constants `E`, `Z`, `η` and the bound on the couplings, before the two runs.
  have _ := @ComparisonScales.exists_strictBound_of_comparisonWeight
  have _ := @ParameterConstants.TubeSetting.isCouplingSlope_ref
  have _ := @ComparisonScales.logFactor_pos
  have _ := @ComparisonScales.rpow_le_comparisonRate
  -- The geometric error of `eq:first-comparison` and the lag of `lem:young-constants`.
  have _ := @ParameterConstants.TubeSetting.error_le_comparisonWeight
  have _ := @ParameterConstants.exists_collection_lag_le_log
  -- The lag of `lem:young-constants` for `j ∈ I_n`, from Core `lem:collection-depth`.
  have _ := @ParameterConstants.exists_collection_lag_le_log_of_pow_le
  have _ := @ParameterConstants.exists_depth_le_log
  -- The hypothesis `tail_le` of `EndpointComparison` over a retained interval.
  have _ := @ComparisonScales.eventually_mul_rpow_le_comparisonRate
  -- Decay of the initial polynomial from `b₁` to `l` in Supplement `lem:young-constants`.
  have _ := @ComparisonScales.eventually_le_of_contraction
  -- Include the maximum of `eq:two-run-density-step` in the row of `lem:young-constants`.
  have _ := @EndpointComparison.exists_recent_max
  have _ := @EndpointComparison.exists_of_max_le
  -- The fresh and post-operation birth maxima in Supplement `lem:young-constants`,
  -- assuming the first two bounds of `eq:two-run-density-operation`.
  have _ := @birthMaximum_succ_le
  -- The late birth maxima, the increment of `z_i` and the recursion at each birth in Supplement
  -- `lem:young-constants`, assuming also the bound of `F_i`, the initial polynomial at `b₁` and
  -- the smallness of `s_i`.
  have _ := @ComparisonScales.eventually_birth_bounds
  -- Both retained intervals of `def:close-densities` for the coverage in `lem:young-constants`.
  have _ := @exists_retained_endpoint_comparison
  -- In `lem:young-constants`, `H / d_K` dominates `log K`, so the tail after `H` orders
  -- is at most `w`. The lag uses the assumed numerical range of Core `lem:collection-depth`.
  have _ := @ComparisonScales.exists_retained_endpoint_comparison_eventually
  have _ := @ParameterConstants.exists_retained_endpoint_comparison_of_collection
  -- The same lag from the assumed power bound of Core `lem:collection-depth`.
  have _ := @ParameterConstants.exists_retained_endpoint_comparison_of_depth
  -- The two powers per determining point through `l = K - H` in `eq:stopped-density`.
  have _ := @IsCouplingSlope.sum_stopped_powers_le
  -- The first-family sum at the boundary in Supplement `lem:young-constants`.
  have _ := @sum_boundary_first_le_of_comparisonWeight
  have _ := @ComparisonScales.eventually_sum_boundary_cells_le.{0}
  have _ := @ComparisonScales.eventually_sum_boundary_first_le
  -- The strip below the first retained birth for the second family in `lem:young-constants`.
  have _ := @ComparisonScales.eventually_sum_strip_le
  -- The second-family and operation powers at the boundary in `lem:young-constants`.
  have _ := @ComparisonScales.eventually_sum_boundary_second_le
  -- The readings of the second family on small patches in `lem:young-constants`: two zeros cancel
  -- the cell count, given the vanishing first derivative and the size of the centred arguments.
  have _ := @norm_le_mul_sq_of_fderiv_eq_zero.{0, 0}
  have _ := @ComparisonScales.eventually_sum_patch_second_le
  have _ := @ComparisonScales.eventually_sum_patch_second_le_of_layer.{0}
  -- The count of the cells of order `j` in a cube of order `n` in `lem:young-constants`, and the
  -- boundary and patch sums for the cells or base points in one cube of the reading.
  have _ := @Scales.card_children_grid
  have _ := @CubeSystem.card_children_pi
  have _ := @CubeSystem.cells_side_mul_pow
  have _ := @ComparisonScales.eventually_sum_boundary_cells_le_of_children
  have _ := @ComparisonScales.exists_sum_patch_second_le_of_children
  have _ := @ComparisonScales.eventually_sum_patch_second_le_of_children
  have _ := @ComparisonScales.eventually_sum_patch_second_le_of_layer_of_children
  -- The full count of `prop:two-run-stopping` and the late terms of `lem:young-constants`.
  have _ := @ComparisonScales.eventually_full_count_le_comparisonRate
  have _ := @ComparisonScales.eventually_sum_logFactor_mul_succ_mul_pow_le_comparisonRate
  have _ := @ComparisonScales.eventually_logFactor_mul_succ_mul_pow_le_comparisonRate
  -- The late first family and the projection loss in Supplement `eq:stopped-density`.
  have _ := @ComparisonScales.eventually_sum_late_first_le
  -- The fresh error and the forward sum in `eq:two-run-density-step` at late orders.
  have _ := @IsCouplingSlope.of_slope_le
  have _ := @ComparisonScales.eventually_mul_rpow_mul_pow_le_comparisonRate_of_lag
  have _ := @ComparisonScales.eventually_logFactor_mul_succ_pow_le_comparisonRate
  have _ := @ComparisonScales.eventually_comparisonWeight_succ_le
  have _ := @ComparisonScales.eventually_fresh_error_le
  have _ := @ComparisonScales.eventually_sum_kernel_mul_le
  -- The two bounds for a sequence with the backward sum `eq:coupling-backward`.
  have _ := @exists_abs_coupling_sub_le
  -- The rate of the exponential weight for the recursion `eq:two-run-density-step`.
  have _ := @exists_exp_weighted_row_le
  -- [WL] `eq:recursion-solution` for the couplings of the two runs: the backward sum follows from
  -- the comparison `eq:affine-two-runs` of their coefficients.
  have _ := @ZeroCouplingSetting.WLConstruction.exists_abs_invSq_succ_sub_le_of_secondBounds
  have _ := @ZeroCouplingSetting.WLConstruction.exists_abs_invSq_succ_sub_le
  -- The relative coupling difference of the two runs is a priori within the fixed small margin of
  -- the proof of Supplement `prop:two-run-step`, for small `γ`.
  have _ := @ZeroCouplingSetting.WLConstruction.eventually_abs_invSq_div_sub_one_le
  trivial

/-- [WL] `eq:history-quantities`, `eq:young-old`, `lem:term-bound`, `lem:old-component` and
`sec:cauchy-proof`, Supplement `S-def:matched-terms`(iii), `S-prop:ensemble-operation`, Core
`eq:r-exponentiation`: the label of a term with its marks after the sum over the first class
determines the births and the history volumes by descent of its components; the numerator of the
terms with a given label, births and history volumes is bounded through a loop with the same sums
over these terms, the quotient of Supplement `S-prop:ensemble-operation`. The loop of a summed
endpoint family has these sums at every step of a run. The family is assumed here (expected from
`cor:dressed-every-step` and Supplement `S-prop:ensemble-operation`(ii)). At the stopping step,
the scale conditions of `lem:cross-total` and `eq:attached-condition` give the uniform bound
for every such family and hence for the numerators of the histories.

For the separate terms of the run, grouped by these histories, a bound of the form `eq:term-bound`
is equivalent to a pointwise bound of their carried loops with the total volumes by descent.
Nothing is claimed here on that pointwise bound.

[WL] `thm:lf-comparison`, `sec:cauchy-proof` and `eq:cauchy-sequence`, Supplement
`prop:two-run-stopping` and `prop:dressed-loops-two-runs`: the estimates of the nontrivial young
pairs with the history factor `e^{(C_w + 1) P}` and of the trivial pair with the shell bound of
[WL] `prop:stopping-shells`, both at the rate of `eq:cauchy-sequence`. Both theorems assume
presentations with bounds on the densities, words and excesses.

For a given presentation of either kind of pair, [WL] `eq:lf-comparison` follows a.e. from
the exponent bound on the common support, assumed here (expected from Supplement
`eq:stopped-density`). The excess of `eq:three-piece` is integrable if it is a.e. strongly
measurable, which follows from a.e. strong measurability of the tests and rests. The full
pair estimate assumes the word bounds, excess measurability and a bound on its integral.

[WL] `thm:lf-comparison`, Supplement `eq:excess-tests`: the sum of the excesses of the nontrivial
young pairs with the factor `e^{C_w P}`, from charges in the two runs. The bounds of the excesses by
the charges and of the sums of the charges are hypotheses of the general summation theorem.
When the charges are the masses, the assumed `prop:large-field-weight` bounds their weighted
sums over the nontrivial young terms.

Supplement `sec:composition-comparisons`: the discrepancy of the fields of the two runs stays
exponentially small along a retained history. The estimates inside each move, the bound for the
number of moves and the lower bound for the least index read are hypotheses.

For the all-small-field pair, [WL] `eq:three-piece`, `lem:soft-shells` and
`prop:stopping-shells` bound the two excesses before division. The comparison of the tested
quantities and the sharp mass bounds on each run are hypotheses of the soft product estimate.

Cited by `twoRunInputs_history_descent`. -/
theorem twoRunInputs_history_comparison : True := by
  -- Supplement `eq:frame-axial`, `eq:outer-two`, `eq:frame-error`: the bond variable of a boundary
  -- field at a step, at an operation and inside a component, its discrepancy between the runs at
  -- real arguments, and the sum along a branch.
  have _ := @boundaryBond_boundaryTransport
  have _ := @boundaryBond_boundaryValue
  have _ := @boundaryBond_Ad_eq_opTwist
  have _ := @KeptChange.IsSmall.boundaryBond_field_one
  -- Core `lem:boundary-covariance` for the restart inside a component, after `eq:data-error`.
  have _ := @boundaryBond_Ad_boundaryValue_one
  have _ := @opTwist_eq.{0}
  have _ := @norm_step_twist_sub.{0}
  have _ := @norm_opTwist_sub_le.{0}
  have _ := @norm_restart_twist_sub_le.{0}
  -- The same bounds for unitary matrices, which are the moves in `norm_sub_Ad_le_add_sum`.
  have _ := @norm_step_twist_sub_of_isU
  have _ := @norm_opTwist_sub_le_of_isU
  have _ := @norm_restart_twist_sub_le_of_isU
  have _ := @norm_sub_Ad_le_add_sum
  -- The bound of `‖κ_A s - s̄ κ_B‖` by the discrepancy of the averages on a block, for the
  -- transports of Core `eq:argument-gauge`, and the two estimates at an operation with it. The
  -- chart of the mean transports is assumed here for both runs.
  have _ := @RelativeAverage.norm_trans_mul_sub_le
  have _ := @RetainedGauge.isU_blockTransport
  have _ := @norm_opTwist_sub_le_of_blockTransport
  have _ := @norm_anchor_sub_le_of_blockTransport
  -- The estimates for unitary elements apply to the gauge group, also after an operation.
  have _ := @GaugeGroup.coe_toUnitary
  have _ := @map_opTwist.{0, 0}
  have _ := @coe_opTwist.{0}
  -- The boundary fields in the coordinates of the integration variables, before
  -- Supplement `eq:boundary-radius`.
  have _ := @norm_step_anchor_sub.{0}
  have _ := @norm_anchor_sub_le.{0}
  have _ := @norm_Ad_inv_sub_Ad_mul_inv_le
  -- Supplement `prop:two-run-stopping` uses the full early domains and the count
  -- `∑ᵢ #Γᵢ ≤ N_q⁴ + P` with the component histories of run A.
  have _ := @StoppingTerms.ComponentHistory.IsYoung.Ω_eq_univ
  have _ := @StoppingTerms.ComponentHistory.sum_card_layer_le_totalVolume
  -- For the early sums in Supplement `prop:two-run-stopping`, use the separate bounds
  -- on the physical readings to distribute their total signed difference over A's layers.
  have _ := @StoppingTerms.Matching.exists_sub_sum_of_layer_bounds
  -- The bound of `eq:stopped-density` from assumed costs per determining point of each layer, and
  -- its rate against `eq:cauchy-sequence`.
  have _ := @ComparisonScales.eventually_four_mul_le_intervalLength
  have _ := @StoppingTerms.ComponentHistory.abs_sub_le_stoppedDensityRate
  have _ := @ComparisonScales.stoppedDensityRate_le_cauchyRate
  -- In Supplement `prop:two-run-stopping`, cancel the counterterms above `l` in run A
  -- and above `l + 1` in run B before comparing the real parts of the actions.
  have _ := @DensityCouplings.neg_action_sub_counterterms
  -- In Supplement `prop:two-run-stopping`, apply Core `eq:theorem-two` to the tested
  -- background of each run, retaining the lag from its cut to each determining layer.
  have _ := @DensityCouplings.HasRegularValues.norm_sum_first_through_le.{0}
  -- For Supplement `eq:stopped-density`, take the real parts of the early errors at
  -- `l` and `l + 1` as the inputs to `exists_sub_sum_of_layer_bounds` above.
  have _ := @CoreTerm.exists_exponent_eq_late_add_error
  -- The cutoffs and running couplings for cancellation in Supplement `eq:stopped-density`.
  have _ := @Label.innerΛ_eq_univ_of_Z_eq_empty
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.couplingDefect_eq_zero
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.inv_coupling_sq_eq
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.couplingDefect_eq_historyCoeff
  have _ := @ZeroCouplingSetting.WLConstruction.IsCoreRun.stopped_action_data
  -- The early exponent of a term of a density in Supplement `prop:two-run-stopping`
  -- from the three clauses of Core `eq:theorem-two`.
  have _ := @CoreTerm.IsDensityTerm.exists_exponent_eq_late_add_error_of_theoremTwo
  have _ := @DensityCouplings.HasCollectedValues.norm_secondRegularPartAt_le.{0}
  have _ := @TermAction.HasRValues.norm_rPartAt_le.{0}
  -- Supplement `prop:two-run-stopping`: the young pair has empty regions at `l` and
  -- `l + 1`, so each representative's action reduces at the corresponding order.
  have _ := @StoppingTerms.Matching.PreservesHistory.empty_before_youngDepth
  have _ := @StoppingTerms.label_castStep
  have _ := @DensityCouplings.neg_action_sub_sum_eq_lateAction_sub_sum
  -- For the common tests in Supplement `eq:stopped-density`, split the two exponents at
  -- `l` and `l + 1` before reducing their action contributions and comparing real parts.
  have _ := @CoreTerm.exponent_eq_lateAction_add_sums
  -- Supplement `prop:two-run-stopping` on the terms of either selected Core run.
  have _ := @CoreTerm.IsDensityTerm.cutoff_eq_one_of_Z_eq_empty
  have _ := @CoreTerm.IsDensityTerm.lateAction_eq
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.lateAction_eq
  -- In Supplement `prop:two-run-stopping`, collection leaves no early operation domains,
  -- including at the extra order of run B, given the logarithmic depth bound.
  have _ := @ComparisonScales.eventually_rDomains_eq_empty.{0}
  -- The logarithmic depth bound there, from the depths of Core `lem:collection-depth`.
  have _ := @ComparisonScales.eventually_rDomains_eq_empty_of_pow_depth_le.{0}
  -- Supplement `prop:two-run-stopping`: given the two scale bounds, take real parts
  -- through `l` in A and `l + 1` in B for a constant cost per determining point.
  have _ := @TermAction.norm_sum_second_add_r_through_le.{0}
  -- In Supplement `prop:two-run-stopping`, use the same young constituent's background
  -- for the full minimum in `eq:two-minima` and for the layer plaquette bound.
  have _ := @StoppingTerms.ComponentHistory.IsYoung.background_bounds
  -- The action of the matched term of run B uses the same volume of run A
  -- in Supplement `eq:stopped-density`.
  have _ := @StoppingTerms.Matching.norm_action_apply_le
  -- Whole relic regions and two layers around the cubes of Zᵢ in `prop:two-run-stopping`.
  have _ := @Label.ConfinedRelics.inner_r_Z
  have _ := @StoppingTerms.ComponentHistory.boundary_volume_le
  -- For the first bound of Supplement `eq:two-minima`, sum the Taylor terms after
  -- stationarity to supply `hgap` below, given the identity and both site estimates.
  have _ := @Label.abs_re_action_sub_le_of_taylor
  -- For the action difference in Supplement `prop:two-run-stopping`, apply the two bounds
  -- of `eq:two-minima` once the matched minima and the average of run B are identified.
  have _ := @StoppingTerms.ComponentHistory.abs_action_sub_le_of_young
  -- For `hart` in Supplement `prop:two-run-stopping`, use the second bound of
  -- `eq:two-minima` at the given B minimum once the completed layer values agree.
  have _ := @Label.exists_norm_action_average_sub_le_of_layer_values
  -- The action term of Supplement `eq:stopped-density` at `l = K - H`.
  have _ := @ComparisonScales.eventually_abs_action_sub_le
  -- In Supplement `eq:stopped-density`, pair the uncollected domains at each shared
  -- positive order before subtracting the flat readings.
  have _ := @TermAction.mem_rDomains_succ_iff.{0, 0}
  have _ := @StoppingTerms.Matching.sum_rDomains_succ_sub.{0, 0, 0}
  -- The constants of Supplement `prop:two-run-stopping`: the cost `(ĝ_j² + ε_j²) |δ_j| ≤ C w` per
  -- position, the change of the constant of a bond in the step numbers and the box constants, and
  -- the normalisations of the gauge fixing summed over the late orders.
  have _ := @abs_haarBondConstant_sub_le
  have _ := @IsCouplingSlope.exists_sum_log_gaugeNormalisation_le
  have _ := @ComparisonScales.exists_eventually_sq_add_sq_mul_abs_le
  have _ := @ComparisonScales.exists_eventually_sum_log_gaugeNormalisation_le
  -- Supplement `prop:two-run-stopping` at common regions and thresholds. Sum the step
  -- numbers on the selected cubes and count only bonds off the tree in the box.
  have _ := @abs_sum_stepConstantAt_sub_le
  have _ := @ComparisonScales.exists_eventually_sum_stepConstantAt_le
  have _ := @Label.abs_boxGaussianLog_sub_le
  -- With the shift of [WL] `lem:shared-parameters`, read run B in its own cube system.
  have _ := @ComparisonScales.exists_eventually_sum_stepConstantAt_le_of_shift
  have _ := @Label.AgreeShifted.abs_boxGaussianLog_sub_le
  -- The box constants there, summed over the boxes and the late orders. The boxes present in
  -- only one run remain.
  have _ := @ComparisonScales.exists_eventually_sum_le_of_le_mul_positionCost
  have _ := @ComparisonScales.exists_eventually_sum_boxGaussianLog_le
  have _ := @ComparisonScales.exists_eventually_sum_boxGaussianLog_le_of_shift
  -- Match the collection orders and contracted domains in Supplement
  -- `prop:two-run-density-step` and `eq:stopped-density` given the shared radii.
  have _ := @ParameterConstants.TubeSetting.HasFixedRadii.collectionRadii_succ_eq_of_isShift
  -- The rotations and boundary fields of matched terms have the same radii in both runs
  -- (Core `thm:step-density`, [WL] `lem:shared-parameters`(i)).
  have _ := @ParameterConstants.TubeSetting.HasFixedRadii.rotationRadii_succ_eq_of_isShift
  have _ := @CubeSystem.IsShift.collectScale_succ
  have _ := @CubeSystem.IsShift.contractTo_map
  -- Charge the flat 𝐑-term difference in `eq:stopped-density` to `Z_j` or `Z_{m_j}`.
  have _ := @TermAction.norm_sum_rDomains_sub_le_local.{0, 0}
  have _ := @Label.collectionVolume_le_historyVolume
  -- Separate the late first family and compare its centred sums in Supplement
  -- `prop:two-run-stopping` on the two inner regions, given the pullback estimate, the
  -- projection loss and the coefficient comparison.
  have _ := @DensityCouplings.centeredRegularAt_eq_sum_add
  have _ := @StoppingTerms.Matching.norm_sum_centredFirstValue_sub_le
  -- Sum the missing flat operation values in Supplement `eq:stopped-density` at the
  -- source or collection scale, given the per-order bounds for the paired readings.
  have _ := @Label.norm_sum_le_historyVolume_of_collection.{0}
  -- The discrepancy through all moves of a retained history in Supplement
  -- `sec:composition-comparisons`, given the estimates inside each move, and the same count in the
  -- distance `D_θ` in the proof of `prop:two-run-density-step`.
  have _ := @ComparisonScales.eventually_forall_propagation_le_exp_of_triangular
  have _ := @ComparisonScales.eventually_exp_mul_exponent_le_rpow
  have _ := @le_mul_one_add_pow_of_triangular
  have _ := @triangular_conditional
  -- The derivative in the unit of the old layer and its extension by zero through the cut in
  -- Supplement `eq:cut-variation`, given the bounds with the decay over the layers.
  have _ := @Real.exp_neg_mul_sub_two_le_rpow
  have _ := @Scales.sq_spacing_mul_norm_le_of_layer_decay.{0}
  -- In Supplement `eq:cut-variation` the strip and the unchanged rows give the path condition
  -- at `h - 1`. The comparison move then bounds the field and derivative in the unit at `h`.
  have _ := @DomainSeq.rowPathsMeet_of_strip.{0}
  have _ := @IsComparisonMove.cut_sup_bounds
  -- The rate condition there at `R = 27`, from Core `eq:layer-condition`.
  have _ := @IsComparisonMove.cut_sup_bounds_of_layerCondition
  have _ := @Scales.rpow_spacing_mul_norm_indicator_sub_le.{0, 0}
  -- The pairs farther apart than a quarter of the larger spacing, away from the cut.
  have _ := @norm_sub_le_rpow_of_local.{0, 0}
  have _ := @holderWith_of_local_norm_sub_le.{0, 0}
  -- The field in the same unit, and the covariant difference of its extension by zero through the
  -- cut for a transported pair, given the bounds on the layers and the zero strip at the cut.
  have _ := @Scales.spacing_mul_norm_le_of_layer_decay.{0}
  have _ := @Scales.norm_Dfw_indicator_sub_Ad_le
  -- The data change at the cut as a shift at scale `h` (Core `eq:shift-domain`), in the frame of
  -- Supplement `eq:cut-holder`, and the sizes of the second entry of a pair moved by such a shift
  -- and of its change (`prop:space-stability`).
  have _ := @IsComparisonMove.isShiftOfSize_indicator_at_cut
  have _ := @IsShiftOfSize.gauge
  have _ := @IsPairSpaceRep.hasDivergenceSize_move_gauge
  have _ := @IsPairSpaceConfigRep.hasDivergenceSize_move_gauge_sub
  -- Divide each run by its own trivial-term constant before comparing the pair
  -- in `thm:lf-comparison` and `sec:cauchy-proof`.
  have _ := @StoppingTerms.WeightedPushforward.smulMeasure
  have _ := @StoppingTerms.PairPresentation.ofWeightedPushforward
  -- The excesses of `eq:three-piece` and the comparison on the common support.
  have _ := @StoppingTerms.PairPresentation.aestronglyMeasurable_excess
  have _ := @StoppingTerms.PairPresentation.integrable_excess_of_aestronglyMeasurable
  have _ := @StoppingTerms.PairPresentation.lf_comparison_of_exponents
  have _ := @StoppingTerms.PairPresentation.estimate_of_exponents
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_mixed_tests
  -- Apply `eq:soft-shell-bound` on each tested support. Combine the two marked mass
  -- bounds with the separate sharp charges of Supplement `eq:excess-tests` when available.
  have _ := @mixed_shell_side_of_products.{0, 0}
  -- Apply Supplement `eq:excess-tests` one mark at a time in each direction of
  -- [WL] `thm:lf-comparison`, keeping all other failures on that side.
  have _ := @lintegral_sharp_change_le_sum_marks.{0, 0}
  have _ := @mixed_shell_cost_le
  -- For `thm:lf-comparison`, use the four integral bounds for `HasLayerBounds.mixed`
  -- with twice the local constant and the same charges as in `HasYoungCharges`.
  have _ := @StoppingTerms.PairPresentation.hasMixedShell_of_lintegral.{0}
  -- On a presented young pair in `sec:cauchy-proof`, combine the assumed layer and word
  -- bounds of `prop:two-run-stopping` and `prop:dressed-loops-two-runs` with `eq:constant-swap`.
  have _ := @ComparisonScales.eventually_pair_estimate_of_layers_constSwap
  -- Each excess of the trivial pair uses the sharp bound of its own run.
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_majorants
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_softProduct.{0}
  -- For `prop:stopping-shells`, keep the test in the Haar bound for each trivial summand.
  -- Once the tested laws are identified in common coordinates (`lem:matched-terms`),
  -- use the rescaled lower bound of `eq:trivial-term-lower` separately for each run.
  have _ := @CoreTerm.IsDensityTerm.toMeasure_le_of_noLargeFields
  have _ := @exists_sharp_majorant_of_tested_measure_le.{0}
  -- For `prop:stopping-shells`, a fixed Haar ball gives one exponent before the cutoff
  -- for both sharp majorants of the trivial pair, given the rescaled bounds above.
  have _ := @StoppingTerms.exists_hasSoftShell_of_haar_ball
  have _ := @ComparisonScales.eventually_sum_test_cost_le.{0}
  -- For `thm:lf-comparison`, count the tests over the cubes of the history by descent and add
  -- those of the stopping order. The assignment of the tests to the cubes is a hypothesis.
  have _ := @ComparisonScales.eventually_sum_marked_test_cost_le.{0}
  have _ := @Density.stepSites_retainedMark
  have _ := @RunData.stepSites_retainedMarks
  have _ := @ParameterConstants.TubeSetting.descentRegions_eq_of_retainedMarks_eq
  have _ := @StepFrame.Run.descentRegions_Z_eq_stepSites_index
  have _ := @ParameterConstants.TubeSetting.historyKeyOf_factorsThrough_retainedKey
  have _ := @Density.norm_historyNumerator_le_of_summed
  have _ := @ParameterConstants.TubeSetting.norm_termNumerator_historyStoppingTerms_le_of_summed
  have _ := @ParameterConstants.TubeSetting.termNumerator_historyStoppingTerms_eq_integral_of_summed
  -- For `sec:cauchy-proof`, the masses and numerators of the history keys are read off a Core
  -- run with the same joint laws of the loop `1` and of the carried loop.
  have _ := @ParameterConstants.TubeSetting.mass_historyStoppingTerms_eq_of_hasJointLaws
  have _ := @ParameterConstants.TubeSetting.termNumerator_historyStoppingTerms_eq_of_sameJointLaw
  -- Present a raw history key by a Core run for the stopped comparison in `sec:cauchy-proof`,
  -- using the joint laws and the Core terms' own variables (`def:matched-terms`(ii)).
  have _ :=
    @ParameterConstants.TubeSetting.termPresentation_historyStoppingTerms_of_hasJointLaws.{0}
  have _ :=
    @ParameterConstants.TubeSetting.termPresentation_historyStoppingTerms_of_dressedLoop.{0, 0}
  -- For `lem:matched-terms`, pair a key of each run over the choices at the shared scales, which
  -- the marks of the two Core runs index. Read the local bounds and the excess off the members.
  have _ := @ParameterConstants.TubeSetting.hasLocalBounds_historyPairPresentation_iff
  have _ := @ParameterConstants.TubeSetting.integral_excess_historyPairPresentation_le
  have _ := @ParameterConstants.TubeSetting.IsShift.SharedChoice.existsUnique_left
  have _ := @ParameterConstants.TubeSetting.IsShift.SharedChoice.existsUnique_right
  have _ := @ParameterConstants.TubeSetting.IsShift.exists_sharedChoice_iff
  -- On keys which agree under the shift the extra step of run B is trivial, so the members with a
  -- common choice are the matched ones (`lem:matched-decomposition`).
  have _ := @ParameterConstants.TubeSetting.IsShift.exists_sharedChoice_iff_areMatched
  -- For `lem:matched-terms`, every choice has a term in each run when the extra step is trivial.
  have _ := @ParameterConstants.TubeSetting.IsShift.SharedChoice.exists_left_right_eq_some
  have _ := @ParameterConstants.TubeSetting.IsShift.operationsAgreeShifted_of_isHistoryCoreRun
  -- Condition on the physical variables of `def:matched-terms`(ii) in each run.
  -- The image density for `eq:three-piece` is assumed here.
  have _ := open ParameterConstants in
    @TubeSetting.exists_weightedPushforward_historyStoppingTerms_of_observables
  -- Transfer `lem:term-bound` at each key to this run's support in `sec:cauchy-proof`.
  have _ := @TermExpansion.IsSummedLoop.ae_norm_le_of_factorsThrough.{0, 0, 0, 0, 0}
  have _ := @ParameterConstants.TubeSetting.map_regroupInsertion_historyStoppingTerms
  have _ := open ParameterConstants in
    @TubeSetting.exists_weightedPushforward_historyStoppingTerms_of_termBound
  -- The sums of a summed endpoint family over the terms with one history.
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const
  -- Integrate the bound of the same summed loop for each history in `lem:old-component`.
  have _ := open ParameterConstants in
    @ChainRunSetting.IsSummedEndpointFamily.numeratorBoundWith_historyStoppingTerms
  -- The two cases of `lem:term-bound` use only the core clauses of `def:dressed-loop`.
  have _ := @DressedLoopForm.IsDressedCore.summable_and_tsum_not_isCross_le.{0}
  have _ := @DressedLoopForm.IsDressedCore.norm_familySum_le_of_noLargeFields.{0}
  have _ := @DressedLoopForm.IsDressedCore.summable_and_tsum_regular_le_ordinary.{0}
  have _ := @DressedLoopForm.IsDressedCore.norm_value_le_of_tsum_regularWeight_le.{0}
  -- The insertion total in `eq:term-bound` and the uniform estimates at the stopping step.
  have _ := @ParameterConstants.ChainRunSetting.IsReadingShape.norm_div_le_of_regular
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.norm_div_le_insertionTotal
  have _ := @ParameterConstants.ChainRunSetting.exists_norm_div_le_at_stopping
  have _ := @ParameterConstants.ChainRunSetting.exists_numeratorBoundWith_at_stopping
  -- The assumed history bound of `prop:large-field-weight` also bounds the labels.
  have _ := @ZeroCouplingSetting.WLConstruction.HasHistoryLargeFieldWeight.hasLargeFieldWeight
  -- A bound of the form `eq:term-bound` for the separate terms of the run.
  have _ := @ParameterConstants.TubeSetting.volume_descentHistory_of_historyKeyOf_eq
  have _ := @ParameterConstants.TubeSetting.dressedLoopBoundWith_historyStoppingTerms_iff
  -- For [WL] `thm:lf-comparison`, sum the charges in each rescaled run once the marked
  -- majorant, the payments on the physical keys and the mass comparison are available.
  have _ := @StoppingTerms.ComponentHistory.summable_and_tsum_charges_of_region_payments
  -- In [WL] `thm:lf-comparison`, charge the soft and sharp bounds to the same marked
  -- payment at each key, giving one `HasYoungCharges` estimate per rescaled run.
  have _ := @StoppingTerms.ComponentHistory.hasYoungCharges_max_of_marked
  -- The excesses of the young pairs, summed from charges in the two runs.
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le
  have _ := @StoppingTerms.ComponentHistory.summable_and_tsum_youngSet_historyWeight_mul_mass_le
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le_of_mass
  -- The nontrivial young pairs and the all-small-field pair at the common rate.
  have _ := @ComparisonScales.eventually_norm_sub_le_of_leadingWordRate
  have _ := @StoppingTerms.Matching.youngPairEstimateWith_of_rates
  have _ := @StoppingTerms.Matching.PreservesHistory.youngPairEstimateWith_of_marked
  have _ := @StoppingTerms.trivialPairEstimate_of_rates
  -- In [WL] `sec:cauchy-proof` use one rate for the trivial pair and all other young
  -- pairs of the rescaled runs, given the comparisons and the joint geometric bound.
  have _ := @StoppingTerms.Matching.HasStoppedComparison.estimates
  -- The density, word and excess estimates come with different constants.
  have _ := @StoppingTerms.Matching.HasStoppedComparison.mono
  have _ := @ZeroCouplingSetting.WLConstruction.trivialPairEstimate_historyTerms_iff
  have _ := @ZeroCouplingSetting.WLConstruction.hasHistoryPairEstimates_of_exists_matching
  have _ := @ZeroCouplingSetting.WLConstruction.hasHistoryPairEstimates_iff_exists_matching
  -- Supplement `eq:boundary-radius`: the boundary fields stay in a third of their balls along a
  -- branch, given that each map sends its ball to the next and is small at zero, and a change of
  -- these arguments by at most `4 D` times the radii costs `8 M D`.
  have _ := @Complex.norm_le_third_of_chain.{0}
  have _ := @Complex.norm_sub_le_eight_mul.{0, 0, 0}
  -- The same third of the ball for the transports of Core `lem:boundary-transport` along steps.
  have _ := @MoveConst.norm_le_third_of_steps
  -- Supplement `eq:boundary-radius` at a real paired reading, from `eq:frame-axial`: the cost of
  -- replacing the boundary fields of run A by the aligned fields of run B, given the aligned
  -- discrepancies, or those of the bond variables, of the averages and of the rotations.
  have _ := @norm_sub_le_of_aligned_boundary.{0, 0, 0}
  have _ := @norm_sub_le_of_aligned_boundary_bonds.{0, 0, 0}
  -- The equation `dF = O(η²)` in the proof of Supplement `eq:cut-holder`, given the bounds on the
  -- plaquettes and on the bonds in the gauge of coordinate paths, and the second-order expansions.
  have _ := @GField.norm_curv_exteriorDiff_le
  have _ := @List.norm_sum_sub_one_le_of_prod_eq_one.{0}
  -- That gauge, the equation of the current in it, and the flat Hölder estimate.
  have _ := @twoRunInputs_cut_curvature
  -- Supplement `eq:cut-holder` in the old unit (`exists_holder_curv_of_secondEntryForms`).
  -- Given the joined current, plaquettes and collar, refresh the strong B triple for
  -- `eq:cut-equal` on the receiving patch after `eq:data-error`.
  have _ := @exists_isOfSizeOn_curv_of_collar
  -- For `eq:cut-equal` after `eq:data-error`, keep the second site in the ambient domain
  -- when the tested collar has room and its old scales are at least the receiving scale.
  have _ := @exists_isOfSizeOn_curv_of_unit_collar
  -- The estimate `eq:cut-holder` on a cube of fixed small side, with the larger separations
  -- bounded by the supremum.
  have _ := @exists_isOfSizeOn_curv_on_ambient_of_cube
  have _ := @exists_isOfSizeOn_curv_of_collar_of_cube
  -- Supplement `eq:joint-mass`, `eq:attached-distance`: the larger product, the sum with one
  -- changed member and the distances of the tensors over the compatible families.
  have _ := @Finset.sum_max_prod_le.{0}
  have _ := @Finset.sum_sum_mul_prod_erase_le_mul_sum.{0, 0}
  have _ := @Finset.sum_norm_prod_sub_prod_le_of_max.{0, 0}
  have _ := @sum_pairedDist_multilinear_le.{0, 0, 0, 0, 0}
  -- The action term of Supplement `eq:stopped-density` for a matched term at the running
  -- couplings, given the comparison `eq:affine-two-runs` of the coefficients and the difference of
  -- the actions.
  have _ := @ComparisonScales.exists_eventually_abs_matched_action_sub_le_of_flowCoeff
  trivial

end CoreLean.WilsonLoop
