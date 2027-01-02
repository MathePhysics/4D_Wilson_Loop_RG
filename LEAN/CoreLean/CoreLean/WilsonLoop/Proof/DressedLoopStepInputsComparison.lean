module

import CoreLean.WilsonLoop.Proof.ComparisonDecay
import CoreLean.WilsonLoop.Proof.BackwardCoupling
import CoreLean.WilsonLoop.Proof.BirthDecay
import CoreLean.WilsonLoop.Proof.BirthMaximum
import CoreLean.WilsonLoop.Proof.ComparisonKernel
import CoreLean.WilsonLoop.Proof.ComparisonStrip
import CoreLean.WilsonLoop.Proof.ComparisonTrial
import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
import CoreLean.WilsonLoop.Proof.PairExponents
import CoreLean.WilsonLoop.Proof.PairSoftShells
import CoreLean.WilsonLoop.Proof.ComparisonWeights
import CoreLean.WilsonLoop.Proof.BoundaryComparisonSum
import CoreLean.WilsonLoop.Proof.BoundaryFirstRate
import CoreLean.WilsonLoop.Proof.EndpointMaximum
import CoreLean.WilsonLoop.Proof.FlowCoefficientDifference
import CoreLean.WilsonLoop.Proof.FreshComparison
import CoreLean.WilsonLoop.Proof.HistoryExcess
import CoreLean.WilsonLoop.Proof.HistoryLabelWeight
import CoreLean.WilsonLoop.Proof.HistoryPairRates
import CoreLean.WilsonLoop.Proof.HistoryTermBound
import CoreLean.WilsonLoop.Proof.RetainedEndpoints
import CoreLean.WilsonLoop.Proof.RetainedHistoryKey
import CoreLean.WilsonLoop.Proof.StoppedActionRate
import CoreLean.WilsonLoop.Proof.StoppedCouplingSum
import CoreLean.WilsonLoop.Proof.StoppedLayers
import CoreLean.WilsonLoop.Proof.SummedEndpointHistory
import CoreLean.WilsonLoop.Proof.SummedEndpointNumerator
import CoreLean.WilsonLoop.Proof.SummedEndpointTermBound
import CoreLean.WilsonLoop.Proof.SummedHistoryNumerator
import CoreLean.WilsonLoop.Proof.TrivialPairRates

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
The bounds for the coupling difference assume the backward sum `eq:coupling-backward`.

Cited by `twoRunInputs_stopped_word`. -/
theorem twoRunInputs_comparison_weights : True := by
  -- Supplement `eq:coupling-backward` from the individual coefficient comparisons.
  have _ := @ZeroCouplingSetting.WLConstruction.abs_invSq_succ_sub_le_sum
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
  -- Both retained intervals of `def:close-densities` for the coverage in `lem:young-constants`.
  have _ := @exists_retained_endpoint_comparison
  -- The two powers per determining point through `l = K - H` in `eq:stopped-density`.
  have _ := @IsCouplingSlope.sum_stopped_powers_le
  -- The first-family sum at the boundary in Supplement `lem:young-constants`.
  have _ := @sum_boundary_first_le_of_comparisonWeight
  have _ := @ComparisonScales.eventually_sum_boundary_first_le
  -- The strip below the first retained birth for the second family in `lem:young-constants`.
  have _ := @ComparisonScales.eventually_sum_strip_le
  -- The full count of `prop:two-run-stopping` and the late terms of `lem:young-constants`.
  have _ := @ComparisonScales.eventually_full_count_le_comparisonRate
  have _ := @ComparisonScales.eventually_sum_logFactor_mul_succ_mul_pow_le_comparisonRate
  have _ := @ComparisonScales.eventually_logFactor_mul_succ_mul_pow_le_comparisonRate
  -- The fresh error and the forward sum in `eq:two-run-density-step` at late orders.
  have _ := @IsCouplingSlope.mono_slope
  have _ := @ComparisonScales.eventually_logFactor_mul_succ_pow_le
  have _ := @ComparisonScales.eventually_comparisonWeight_succ_le
  have _ := @ComparisonScales.eventually_fresh_error_le
  have _ := @ComparisonScales.eventually_sum_kernel_mul_le
  -- The two bounds for the coupling difference, from the assumed backward sum
  -- `eq:coupling-backward`.
  have _ := @exists_abs_coupling_sub_le
  -- The rate of the exponential weight for the recursion `eq:two-run-density-step`.
  have _ := @exists_exp_weighted_row_le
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

For the all-small-field pair, [WL] `eq:three-piece`, `lem:soft-shells` and
`prop:stopping-shells` bound the two excesses before division. The comparison of the tested
quantities and the sharp mass bounds on each run are hypotheses of the soft product estimate.

Cited by `twoRunInputs_history_descent`. -/
theorem twoRunInputs_history_comparison : True := by
  -- Supplement `prop:two-run-stopping` uses the full early domains and the count
  -- `∑ᵢ #Γᵢ ≤ N_q⁴ + P` with the component histories of run A.
  have _ := @StoppingTerms.ComponentHistory.IsYoung.Ω_eq_univ
  have _ := @StoppingTerms.ComponentHistory.sum_card_layer_le_totalVolume
  -- The action term of Supplement `eq:stopped-density` at `l = K - H`.
  have _ := @ComparisonScales.eventually_abs_action_sub_le
  -- The excesses of `eq:three-piece` and the comparison on the common support.
  have _ := @StoppingTerms.PairPresentation.aestronglyMeasurable_excess
  have _ := @StoppingTerms.PairPresentation.integrable_excess_of_aestronglyMeasurable
  have _ := @StoppingTerms.PairPresentation.lf_comparison_of_exponents
  have _ := @StoppingTerms.PairPresentation.estimate_of_exponents
  -- Each excess of the trivial pair uses the sharp bound of its own run.
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_majorants
  have _ := @StoppingTerms.PairPresentation.integral_excess_le_of_softProduct.{0}
  have _ := @Density.stepSites_retainedMark
  have _ := @RunData.stepSites_retainedMarks
  have _ := @ParameterConstants.TubeSetting.descentRegions_eq_of_retainedMarks_eq
  have _ := @ParameterConstants.TubeSetting.historyKeyOf_factorsThrough_retainedKey
  have _ := @Density.norm_historyNumerator_le_of_summed
  have _ := @ParameterConstants.TubeSetting.norm_termNumerator_historyStoppingTerms_le_of_summed
  -- The sums of a summed endpoint family over the terms with one history.
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.isSummedLoop_history_const
  -- Integrate the bound of the same summed loop for each history in `lem:old-component`.
  have _ := open ParameterConstants in
    @ChainRunSetting.IsSummedEndpointFamily.numeratorBoundWith_historyStoppingTerms
  -- The insertion total in `eq:term-bound` and the uniform estimates at the stopping step.
  have _ := @ParameterConstants.ChainRunSetting.IsSummedEndpointFamily.norm_div_le_insertionTotal
  have _ := @ParameterConstants.ChainRunSetting.exists_norm_div_le_at_stopping
  have _ := @ParameterConstants.ChainRunSetting.exists_numeratorBoundWith_at_stopping
  -- The assumed history bound of `prop:large-field-weight` also bounds the labels.
  have _ := @ZeroCouplingSetting.WLConstruction.HasHistoryLargeFieldWeight.hasLargeFieldWeight
  -- A bound of the form `eq:term-bound` for the separate terms of the run.
  have _ := @ParameterConstants.TubeSetting.volume_descentHistory_of_historyKeyOf_eq
  have _ := @ParameterConstants.TubeSetting.dressedLoopBoundWith_historyStoppingTerms_iff
  -- The excesses of the young pairs, summed from charges in the two runs.
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le
  have _ := @StoppingTerms.ComponentHistory.summable_and_tsum_youngSet_historyWeight_mul_mass_le
  have _ := @StoppingTerms.Matching.PreservesHistory.summable_and_tsum_weight_mul_excess_le_of_mass
  -- The nontrivial young pairs and the all-small-field pair at the common rate.
  have _ := @StoppingTerms.Matching.youngPairEstimateWith_of_rates
  have _ := @StoppingTerms.trivialPairEstimate_of_rates
  trivial

end CoreLean.WilsonLoop
