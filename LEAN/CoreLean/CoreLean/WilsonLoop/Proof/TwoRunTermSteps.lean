module

import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTwoRuns
import CoreLean.WilsonLoop.Core.InterpolatedOperators
import CoreLean.WilsonLoop.Core.InterpolatedPotentials
import CoreLean.WilsonLoop.Core.InterpolatedActivities
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
public import CoreLean.WilsonLoop.Core.CellCancellation
public import CoreLean.WilsonLoop.Core.FreeFieldFormations
public import CoreLean.WilsonLoop.Core.TrivialFamilyJoin
public import CoreLean.WilsonLoop.Core.ArtefactIncrement
public import CoreLean.WilsonLoop.Core.CurvatureTerm
public import CoreLean.WilsonLoop.Core.HolderCurvatureGreen
import CoreLean.WilsonLoop.Core.CurrentAffinePart
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.WeightedCubic
import CoreLean.WilsonLoop.Proof.LoopRecursion

public import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.MovedCurvature
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
public import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
public import CoreLean.WilsonLoop.Core.ScalarDefect
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.HistoryCoarsening
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates
import CoreLean.WilsonLoop.Proof.TwoRunMultiplierTests
public import CoreLean.WilsonLoop.Proof.TwoRunPairEstimates
public import CoreLean.WilsonLoop.Proof.TwoRunTermEstimates
public import CoreLean.WilsonLoop.Proof.UnshiftedLabels
import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.TwoSlices
import CoreLean.WilsonLoop.Core.GaugeFixingDefect
import CoreLean.WilsonLoop.Core.ThreeKernelShell
import CoreLean.WilsonLoop.Proof.MatchedCyclicArcs
import CoreLean.WilsonLoop.Core.InterpolatedConditionedTerm
import CoreLean.WilsonLoop.Proof.TwoRunFreeData
public import CoreLean.WilsonLoop.Proof.TwoRunRemainder
public import CoreLean.WilsonLoop.Proof.TwoRunSelection

/-!
# The parts of the bounds on two runs which are not at the stopping step — [WL] §9–§11

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves the bounds on two runs
with the labelled terms (`RGConstruction.HasTwoRunTermBounds`) from the estimates at the stopping
step of each run (§8) and two statements about the two runs together, each for every construction
of [WL] with the densities of the Core, at constants beyond a threshold and a small bound `γ_♯`
(`ForallWLConstantsBeyond`, `ZeroCouplingSetting.ForallWLConstructionsBelow`):

* the matching of the terms of the two runs, `lem:matched-decomposition` with Supplement
  `S-lem:matched-terms` (`exists_eventually_hasMatchedTerms_of_hasDensities`), a statement about
  the labels of the two runs in two halves (`exists_eventually_hasShiftedLabels_of_hasDensities`,
  `exists_eventually_hasUnshiftedLabels_of_hasDensities`);
* the bounds of the young pairs, the all-small-field pair among them, by `a_K (Z_A + Z_B)`:
  `thm:lf-comparison` with `lem:soft-shells`, `cor:tested-quantities`, `prop:minimiser-distance`,
  `prop:stopping-shells` and Supplement `S-prop:dressed-loops-two-runs`, as the proof of
  `thm:cauchy` in `sec:cauchy-proof` combines them
  (`exists_eventually_hasPairBounds_of_hasDensities`), proved from the estimates of the pairs in
  common variables (`exists_eventually_hasPairEstimates_of_hasDensities`) and
  `prop:large-field-weight` (`exists_eventually_hasLargeFieldWeight_of_hasDensities`,
  `Proof/StoppingTermSteps.lean`).

`exists_eventually_hasTwoRunTermBounds_of_hasDensities` (`Proof/RGInduction.lean`) is proved from
them and the three parts of the estimates at the stopping step (`Proof/StoppingTermSteps.lean`) by
`ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds`; the grids of the two runs
at the shared scales (`lem:shared-parameters`(i)) are proved
(`ZeroCouplingSetting.WLConstruction.cubeSystem_isShift_stoppingTermsSucc`).

## Main statements

* `exists_eventually_hasMatchedTerms_of_hasDensities`: [WL] `lem:matched-decomposition`, from its
  two halves on the labels (`ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff`).
* `exists_eventually_hasShiftedLabels_of_hasDensities`: [WL] `lem:matched-decomposition`, first
  half; Supplement `S-lem:matched-terms` at the order `K'`, for every construction
  (`ZeroCouplingSetting.WLConstruction.hasShiftedLabels`, whose proof rests on Supplement
  `S-lem:matched-terms` at every order, `TubeSetting.IsShift.exists_agreeShifted_of_mem_labels`).
* `exists_eventually_hasUnshiftedLabels_of_hasDensities` gives the label version of [WL]
  `lem:matched-decomposition` at the scale `e = N + 1` of the unmatched terms
  (`ZeroCouplingSetting.WLConstruction.hasUnshiftedLabels`, whose proof rests on the twin labels,
  `TubeSetting.IsShift.exists_agreeShifted_of_mem_labels_succ`).
* `exists_eventually_hasPairBounds_of_hasDensities`: [WL] `thm:lf-comparison`,
  `prop:stopping-shells`, from the estimates of the pairs and `prop:large-field-weight`
  (`ZeroCouplingSetting.WLConstruction.HasPairEstimates.hasPairBounds`).

The other statement is not yet proved.  Its proof records the proved infrastructure built for it,
so that the dependency graph shows it until the steps that use it are stated.

* `exists_eventually_hasPairEstimates_of_hasDensities`: [WL] `thm:lf-comparison`,
  `prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs` on each young pair in common
  variables (any presentation; the physical one of Supplement `S-lem:matched-terms` is the witness
  in [WL]).

## Implementation notes

* **Why the matching and the pair bounds are apart.**  There is at most one matching of the terms
  of the two runs (`StoppingTerms.Matching.subsingleton_of_injective_label`, with
  `ZeroCouplingSetting.WLConstruction.label_stoppingTermsSucc_injective`: the terms of a density
  are indexed by their labels), so the bounds of the young pairs for every matching say what [WL]
  says of the matching of the choices.  The all-small-field pair and the other young pairs share
  the exponents of the comparison (`ComparisonScales`: the depth `m = ⌊H/2⌋` and the rate `a_K`),
  which [WL] chooses once (Supplement `S-def:close-densities`, `S-eq:comparison-scales`); they are
  one statement.
* **What the statements assert beyond [WL]** is as for
  `exists_eventually_hasTwoRunTermBounds_of_hasDensities` (`Proof/RGInduction.lean`): the
  conditions on the constants of the terms which are debts of `WLConstantConditions` are not
  assumed, and `HasDensities` does not state that the regular terms are independent of the torus
  (`thm:densities`(ii), `lem:infinite-volume`(ii)), which the matching of the two runs uses.  The
  terms are those of the runs as Lean defines them (`Proof/StoppingTermEstimates.lean`,
  implementation notes); the pair bounds divide each run by a constant and keep the constant of
  run B (`Proof/TwoRunTermEstimates.lean`, implementation notes).

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`, `lem:matched-decomposition`, `cor:unmatched-old`,
  `eq:young-old`, `lem:soft-shells`, `prop:minimiser-distance`, `cor:tested-quantities`,
  `thm:lf-comparison`, `prop:stopping-shells`, `eq:coupling-differences`, `sec:cauchy-proof`,
  `app:constants`.
* Supplement `S-lem:matched-terms`, `S-prop:dressed-loops-two-runs`, `S-lem:two-run-recursion`,
  `S-lem:scale-constituents`.
-/

@[expose] public section

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **[WL] `lem:matched-decomposition`, first half, for every construction with the densities of
the Core** (Supplement `S-lem:matched-terms` at the order `K'`).  For a simple group, every
`Λ_*` and every `L` there is a threshold of the constants such that every construction of [WL] at
constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a small `γ` and the densities
of the Core has the shifts of the labels of run A among those of run B
(`ZeroCouplingSetting.WLConstruction.HasShiftedLabels`): for every ensemble `𝒞` with admissible
loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, every label of run A at `K' = K - j_q` agrees
at the shared scales with a label of run B at `K' + 1` with no large field at the extra step.

The Supplement proves it by induction over the orders: the steps and the operations form the
labels from the choices by rules which read the grids, the depth and the widths of the shared scale.
The grids and the depth are those of run A (`lem:shared-parameters`(i)), and so are the widths,
which the Core derives from the scale (the remark before Core `prop:step-locality`), at the scales
where the operation of run A is active; and the trivial extra step of run B leaves `Ω = Λ = 𝕋` at
the scale `a_0`.  It holds for every construction
(`ZeroCouplingSetting.WLConstruction.hasShiftedLabels`), so that the conditions `Λ_* ≥ 2`, `L` odd
and `L ≥ L₀(Λ_*)` of [WL] are not needed. -/
theorem exists_eventually_hasShiftedLabels_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasShiftedLabels Λstar) :=
  haveI := hsimple.neZero
  ⟨fun _ ↦ default, .of_forall fun _ _ _ _ _ _ _ _ _ _ ↦
    .of_forall fun w _ ↦ w.hasShiftedLabels Λstar⟩

/-- **The label version of the last assertion of [WL] `lem:matched-decomposition` for every
construction with the densities of the Core** (`StoppingTerms.HasUnshiftedLabels`).
For a simple group, every `Λ_*` and every `L` there is a threshold of the constants such that every
construction of [WL] at constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a
small `γ` and the densities of the Core has every label of run B with no large field at a scale `e`
among the shifts of the labels of run A, with `2 e ≤ K' + 2`
(`ZeroCouplingSetting.WLConstruction.HasUnshiftedLabels`): for every ensemble `𝒞` with admissible
loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, every label of run B at `K' + 1` with `Z^B_e = ∅`
agrees at the shared scales with a label of run A at `K' = K - j_q`.

The claim at `e = 1` fails for labels when an operation of old order `1` leaves a relic in
run B (`StoppingTerms.Matching.Covers`). Take `e = N + 1` with `N` the largest depth of run B's
operations. Then `2 e ≤ K' + 2` for `K` large by [WL]
`lem:depth`(ii) (`ZeroCouplingSetting.WLConstruction.hasUnshiftedLabels`, whose proof rests on the
twin labels, `TubeSetting.IsShift.exists_agreeShifted_of_mem_labels_succ`).  It holds for every
construction, so that the conditions `Λ_* ≥ 2`, `L` odd and `L ≥ L₀(Λ_*)` of [WL] are not needed.
-/
theorem exists_eventually_hasUnshiftedLabels_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasUnshiftedLabels Λstar) :=
  haveI := hsimple.neZero
  ⟨fun _ ↦ default, .of_forall fun _ _ _ _ _ _ _ _ _ _ ↦
    .of_forall fun w _ ↦ w.hasUnshiftedLabels Λstar⟩

/-- **[WL] `lem:matched-decomposition` for the labelled terms of every construction with
the densities of the Core**, with the unmatched terms of run B at a scale `e`. For a
simple group, every `Λ_*` and every `L` there is a threshold of the constants such that every
construction of [WL] at constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a
small `γ` and the densities of the Core has matched terms on two runs
(`ZeroCouplingSetting.WLConstruction.HasMatchedTerms`): for every ensemble `𝒞` with admissible
loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, matching the choices at the shared scales is an
injection of the labelled terms of run A at `K' = K - j_q` into those of run B at `K' + 1` under
which matched terms have the same labels at the shared scales (Supplement `S-lem:matched-terms`),
which sends `ℓ₀` to `ℓ₀`. The labels in the range have `Z^B_1 = ∅`, and the range includes
every term of run B with `Z^B_e = ∅` at a scale `e` with `2 e ≤ K' + 2` (`StoppingTerms.Matching`,
`StoppingTerms.Matching.Covers`).

The matching is a statement about the labels of the two runs
(`ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff`), whose two halves are
`exists_eventually_hasShiftedLabels_of_hasDensities` and
`exists_eventually_hasUnshiftedLabels_of_hasDensities`. -/
theorem exists_eventually_hasMatchedTerms_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasMatchedTerms Λstar) :=
  haveI := hsimple.neZero
  ((exists_eventually_hasShiftedLabels_of_hasDensities G hsimple Λstar L).and
    (exists_eventually_hasUnshiftedLabels_of_hasDensities G hsimple Λstar L)).mono
    fun _ _ _ _ _ _ _ _ ⟨h, h'⟩ ↦ (h.and h').mono fun _ _ ⟨hs, hu⟩ ↦
      ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff.2 ⟨hs, hu⟩

/-- **[WL] `thm:lf-comparison`, `prop:stopping-shells` and Supplement
`S-prop:dressed-loops-two-runs` on the young pairs, for every construction with the densities of
the Core.**  For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold
of the constants such that for all constants with the conditions of [WL] beyond it there is a
coefficient `b ≥ 2` of the history factors (`b = C_w + 1` in [WL], with the constant `C_w ≥ 1` of
`eq:attached-weight`) such that every construction of [WL] with these constants, a small bound
`γ_♯`, a small `γ` and the densities of the Core has the estimates of the young pairs of its two
runs (`ZeroCouplingSetting.WLConstruction.HasPairEstimates`): for every ensemble `𝒞` with
admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)` there are exponents of the comparison and constants
`C`, `c > 0`, `0 ≤ ρ < 1` such that for `K` large, each run divided by a constant, the
all-small-field pair and every other young pair at the depth `⌊H/2⌋` have presentations in common
variables (`StoppingTerms.PairPresentation`; any presentation will do, the witness in [WL] being the
physical one of Supplement `S-lem:matched-terms`) with `eq:lf-comparison`, the bound of the words
(`lem:term-bound`), the bound of their difference (`S-prop:dressed-loops-two-runs`) and the
excesses of `eq:three-piece` (`thm:lf-comparison`; `prop:stopping-shells` with `lem:soft-shells`
for `ℓ₀`), at the rate `C a_K` relative to the history factors `e^{b P}`. As in `HasPairBounds`,
the estimates include any terms of run B merged into a matched term by equality of labels
in the first indexing of the Core (`lem:operation-gluing`).

[WL] bounds the geometric terms `λ_K` (`eq:leading-word-difference`) and `b^{(S)}_K`
(`eq:stopping-shells`) by `C ρ^K` (`Ensemble.leadingWordRate_add_stoppingShellRate_le`); with the
constant of run B kept, the difference of the constant exponents, at most `C x^W_K` (Supplement
`S-eq:loop-numbers`), enters the bound of the difference of the words
(`Proof/TwoRunTermEstimates.lean`). -/
theorem exists_eventually_hasPairEstimates_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∃ b : ℝ, 2 ≤ b ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasPairEstimates Λstar b) := by
  have := hsimple.neZero
  -- The geometric terms `λ_K` and `b^{(S)}_K` of [WL] eq:cauchy-sequence are at most `C ρ^K`.
  have _ := @Ensemble.leadingWordRate_add_stoppingShellRate_le
  -- The shell of the stopping tests of `ℓ₀` in each run (prop:stopping-shells): a uniform
  -- difference `q` of the tests costs `q` times the sharp mass bound.
  have _ := @TrivialTermPresentation.abs_mass_sub_and_norm_numerator_sub_le.{0}
  -- There is at most one matching of the two runs, so the bound of the young pairs for every
  -- matching is that of the matching of the choices.
  have _ := @StoppingTerms.Matching.subsingleton_of_injective_label
  have _ := @ZeroCouplingSetting.WLConstruction.label_stoppingTermsSucc_injective
  -- The young pairs of the two runs agree (eq:young-old, for both terms of a pair).
  have _ := @TwoRunTerms.isYoung_iff
  -- A region of a young pair born at a shared scale is born one scale later in run B than in run
  -- A: a nonempty preimage under the blocking.
  have _ := @Label.AgreeShifted.birthScale_blockPreimage
  -- For the young pairs, split the integrands by [WL] eq:three-piece and bound the shells of the
  -- ordinary and cascade tests by lem:soft-shells.
  have _ := @smul_sub_smul_eq_min_smul_add_posPart.{0, 0}
  have _ := @soft_shell_bound.{0}
  have _ := @cascade_softChi_shell_bounds
  have _ := @cascade_soft_shell_bound.{0}
  -- A failure in Core eq:cascade complements a whole product. Use its cost and support as one
  -- factor of [WL] eq:soft-shell-bound.
  have _ := @Finset.posPart_mul_prod_sub_mul_prod_le.{0, 0}
  have _ := @cascade_failure_shell.{0, 0}
  -- Integrate [WL] eq:lf-comparison on each matched label (sec:cauchy-proof) and exchange the tests
  -- of ℓ₀ in both quotients by prop:stopping-shells.
  have _ := @min_mul_abs_exp_sub_exp_le
  have _ := @matched_label_comparison.{0, 0}
  have _ := @stopping_shells.{0, 0}
  have _ := @summable_stoppingShellRate
  -- The coefficients of the two runs are those of the families of the construction on both tori
  -- (eq:coupling-differences, eq:beta-definition).
  have _ := @ZeroCouplingSetting.WLConstruction.HasDensities.tendsto_familyCoeff_βc
  -- Supplement `lem:cell-identity` and `lem:affine-two-runs` at a common physical scale.
  have _ := @twoRunInputs_affine_counterterms
  -- The recursion of the two runs contracts ([WL] `app:conditions`, stage 3; Supplement
  -- `lem:two-run-recursion`).
  have _ := @WLConstantConditions.exp_mul_twoRunDepth_le
  have _ := @inv_pow_twoRunDepth_le
  -- The radii of the regular terms are values of Core `thm:small-field-step`: the radius of the
  -- conditions of the Supplement is `𝗆 = ᾱ₀`, and `C_ct M ᾱ₀ ≤ θ_Δ / 4` (Supplement
  -- `lem:scale-constituents`) holds beyond a threshold of the block size, which is a part of `Θ`.
  have _ := @WLConstantConditions.min_ᾱ₀_ᾱ₁
  have _ := @WLConstantConditions.exp_mul_twoRunSum_ᾱ₀_le
  have _ := @WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le
  -- The count of cor:unmatched-old in each run, which the matching gives: a component born
  -- at the latest at the scale `j` has history volume at least `K' + 1 - j`, and a term which is
  -- not young at the scale `j` has a component of history volume at least `K' + 2 - j`; the bounds
  -- `m + 1` of the old pairs and `K' + 2 - e` of the unmatched terms follow, and
  -- `TwoRunTerms.abs_sub_add_norm_sub_le` uses them.
  have _ := @StoppingTerms.sub_le_historyVolume_of_birthScale_le
  have _ := @StoppingTerms.exists_le_historyVolume_of_not_isYoung
  have _ := @TwoRunTerms.exists_le_historyVolume_of_not_isYoung
  have _ := @TwoRunTerms.exists_le_historyVolume_of_notMem_range
  have _ := @Label.AgreeShifted.not_isYoung_succ
  -- The thresholds, the radii and the soft width of the two runs at a shared scale are the same
  -- ([WL] `lem:shared-parameters`(i)), which the comparison of the matched terms uses.
  have _ := @ParameterConstants.TubeSetting.IsShift.ε_succ
  have _ := @ParameterConstants.TubeSetting.IsShift.ϑ_succ
  have _ := @ParameterConstants.TubeSetting.IsShift.α₀_succ
  have _ := @ParameterConstants.TubeSetting.IsShift.α₁_succ
  have _ := @ParameterConstants.TubeSetting.IsShift.δ_succ
  have _ := @ParameterConstants.TubeSetting.IsShift.δ'_succ
  have _ := @ParameterConstants.TubeSetting.κs_eq_of_isRunData
  -- Supplement `lem:moved-average`(iii), the differences, for `lem:two-run-linearising`
  -- and `lem:artefact-increment`.
  have _ := @twoRunInputs_moved_remainder
  -- Supplement `lem:moved-curvature` for `prop:two-run-gradients` and `lem:artefact-increment`.
  have _ := @exists_moved_curvature_split
  have _ := @MovedCurvature.Bounds.norm_transport_regularIncrement_sub_le_of_ladderIn
  -- S-lem:tensor-divergence for S-prop:two-run-gradients
  have _ := @twoRunInputs_tensor_divergence
  -- P-lem:shell-reduction for S-prop:data-operators(i), S-prop:form-galerkin
  have _ := @twoRunInputs_shell_reduction
  -- Supplement `prop:data-operators`(i) uses `P-lem:shell-reduction`.
  -- Compose the lifted propagator with each source operator in the block estimate.
  have _ := @twoRunInputs_block_kernels
  -- Supplement `lem:localised-artefact`, for `prop:two-run-remainder`.
  have _ := @IsLocalisedWeight.norm_artefact_le_of_blockBracket_le
  have _ := @exists_isLocalisedWeight_stepZeta
  -- Supplement `lem:difference-near-function` (ii) uses (i) for jet cancellation.
  have _ := @twoRunInputs_cell_cancellation
  -- Supplement `lem:artefact-increment`, for `prop:two-run-remainder`: the change of one plaquette
  -- (`eq:plaquette-increment`), the forms of the two lattices (`eq:increment-forms`) and their
  -- squares.
  have _ := @exists_norm_actionTerm_expMul_sub_le
  have _ := @MultiscaleAverages.exists_norm_incrementForm_sub_le
  have _ := @sq_mul_abs_hs_sq_sub_hs_sq_le
  -- Supplement `S-lem:holder-landau`: the Hölder bound of the curvature of a field, its norm at the
  -- background `U₀`, and the bound of `G D^*_{U₀}` on it, for the a-priori estimate (i').
  have _ := @HolderCurvature.landauLocalHolderNorm_le
  have _ := @exists_landauFieldNorm_green_divergence_le
  -- S-prop:data-operators(ii), (iii)
  have _ := @twoRunInputs_data_operators
  -- S-lem:two-lattice-current Step 1
  have _ := @Complex.iteratedDeriv_comp_quadratic_eq_zero_of_isBigO.{0, 0, 0}
  have _ := @Complex.weightedCubic_eq_iteratedDeriv.{0, 0, 0}
  have _ := @Complex.weightedCubic_smul.{0, 0, 0}
  have _ := @Complex.norm_iteratedFDeriv_three_inl_le.{0, 0, 0}
  have _ := @Complex.norm_iteratedFDeriv_two_inl_inr_le.{0, 0, 0}
  have _ := @Complex.norm_weightedCubic_sub_le.{0, 0, 0}
  have _ := @Complex.norm_inv_pow_three_smul_sub_weightedCubic_le.{0, 0, 0}
  -- S-lem:two-lattice-current (iii): the remainder of the current at the trivial configuration is
  -- one function of the unit values on every lattice (Step 1), and that of a field is compared with
  -- that of its affine part (Step 2).
  have _ := @pow_three_smul_currentRemainder_one
  have _ := @differentiable_unitCurrentRemainder_star
  have _ := @analyticOnNhd_affineCurrentRemainder
  have _ := @norm_affineCurrentRemainder_le_const
  have _ := @affineCurrentRemainder_smul_isBigO
  have _ := @pow_three_smul_currentRemainder_affineForm
  have _ := @pow_three_mul_norm_currentRemainder_sub_affinePart_le_of_holderBoundOn
  -- S-prop:scalar-defect, the first difference on bonds.
  have _ := @SequenceOperators.firstQ_D0L_on_bondsIn_of_plaqBoundHS
  -- S-prop:scalar-defect, the differences
  have _ := @twoRunInputs_scalar_defect_bounds
  have _ := @boundaryDegree_eq_zero
  have _ := @SequenceOperators.scalarBoundarySource_eq_zero
  -- S-lem:localised-artefact for S-prop:two-run-remainder and S-prop:two-minima.
  have _ := @twoRunInputs_localised_artefact
  -- S-def:equal-data gives the global shift and the fine lattice for the cube comparison.
  have _ := @Lattices.SeqDom.exists_isLocalShift_univ
  have _ := @Lattices.SeqDom.IsLocalShift.N0_fine
  -- S-prop:scalar-defect for P-prop:local-defect
  have _ := @twoRunInputs_scalar_defect_sources
  -- Supplement `lem:two-run-linearising`, to apply after `lem:two-run-parameter-operators`.
  have _ := @twoRunInputs_two_run_linearising
  -- S-eq:pull-back, S-def:regular-families, S-def:close-old-families: the old terms of the two
  -- runs are compared at the points of the regular families and at their pull-backs
  -- (S-lem:difference-trivial-base, S-prop:theorem-two-pullback, S §11).
  have _ := @Lattices.SeqDom.IsLocalShift.analyticAt_pullBack.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.exists_analyticAt_pullBack
  have _ := @Lattices.SeqDom.IsLocalShift.twoRunAverage_cfg_apply
  have _ := @Lattices.SeqDom.IsLocalShift.pullBack_config
  have _ := @Lattices.SeqDom.IsLocalShift.pullBack_J
  have _ := @MultiscaleAverages.firstQ2_apply
  have _ := @CoreLean.Form2.cast_apply_eq
  have _ := @Lattices.SeqDom.IsLocalShift.isRegularFamily_zero
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.rep_point
  have _ := @Lattices.SeqDom.IsLocalShift.IsRegularFamily.pullBack_rep_point
  have _ := @Lattices.SeqDom.IsLocalShift.isTrivialFamily_zero
  have _ := @Lattices.SeqDom.IsLocalShift.OldFamiliesCloseOnTori.{0}
  have _ := @Lattices.SeqDom.IsLocalShift.OldFamiliesCloseAtTrivialOnTori.{0}
  -- S-lem:free-field-pairs: the pairs of a family over the trivial gauge field and their
  -- pull-backs lie in the pointwise class `deepRepOver` of `𝔓_j(X)` of their runs, and the free
  -- variations form holomorphic families, in coordinates and along a formation of the kind (i)
  -- relative to a supplied pool of roots, and along a given approach of the formation at a closed
  -- radius; Lean's joined class `derivedOver` lies in `deepRepOver`. Neither class is shown to be
  -- the source's set (#114).
  have _ := @Lattices.SeqDom.IsLocalShift.IsTrivialFamily.pairOn_mem_deepRepOver
  have _ := @Lattices.SeqDom.IsLocalShift.IsTrivialFamily.pullBack_mem_deepRepOver
  have _ := @freeField_family
  have _ := @IsKindOneFormation.freeField.{0}
  have _ := @IsKindOneFormation.freeField_prod.{0, 0}
  have _ := @isKindOneFormation_trivialRoot.{0}
  have _ := @IsKindOneFormation.freeField_approach.{0}
  have _ := @freeField_approach_trivialRoot_ball
  have _ := @IsFormationFamily.isFormationApproach.{0, 0, 0}
  have _ := @Lattices.SeqDom.IsLocalShift.IsTrivialFamily.point_mem_derivedOver
  have _ := @derivedOver_subset_deepRepOver
  -- the numbers: validity with any `Cα` gives `IsFreeFieldRadii`, `1 ≤ Kreg` and `0 ≤ reg`; the
  -- step supplies them (`ClassNums.valid_const`, from `ThresholdStage.one_le_Kreg`)
  have _ := @StepRadii.IsValid.isFreeFieldRadii
  have _ := @StepRadii.IsValid.one_le_Kreg
  have _ := @StepRadii.IsValid.reg_nonneg
  -- S-lem:form-lift for S-prop:form-galerkin, S-lem:two-lattice-products
  have _ := @twoRunInputs_straight_lift
  -- Supplement `lem:change-of-base` at the real points of `lem:regular-real-points`.
  have _ := @twoRunInputs_change_of_base
  -- Supplement `prop:two-run-parameter-fields`, the residual and the shifted source.
  have _ := @twoRunInputs_parameter_fields
  -- Supplement `prop:two-run-remainder`(iii)–(iv), continuation and parameter expansion.
  have _ := @twoRunInputs_two_run_remainder
  -- Supplement `lem:two-run-multipliers`, the comparison of the multipliers on the layers, for the
  -- tests at one bond of `lem:two-run-free-data`.
  have _ := @mul_norm_sub_le_of_layer_tests.{0, 0}
  have _ := @mul_norm_multiplier_sub_le_of_layer_tests
  -- Supplement `prop:two-run-fluctuation-integrals` and `prop:two-run-second-step`.
  have _ := @twoRunInputs_two_run_integrals
  -- Supplement `lem:loop-recursion` (with `eq:carried-differences` and the sums `f` of
  -- `prop:two-run-loop-step`), for `prop:dressed-loops-two-runs` on the young pairs.
  have _ := @exists_le_add_geometric_loop_recursion
  -- Supplement `lem:interpolated-activities`: the interpolated operators are conditioning
  -- operators on the doubled fibre, with the bounds of Core `lem:activity-term` on a disc, and the
  -- data with the interpolated potentials are in the setting of the lemma.
  have _ := @ConditioningOperators.condTerm_lineMap.{0, 0, 0, 0}
  have _ := @ConditioningOperators.condTerm_lineMap_zero.{0, 0, 0, 0}
  have _ := @ConditioningOperators.condTerm_lineMap_one.{0, 0, 0, 0}
  have _ := @ConditioningOperators.isCondIntegrable_lineMap_zero_iff.{0, 0, 0, 0}
  have _ := @ConditioningOperators.isCondIntegrable_lineMap_one_iff.{0, 0, 0, 0}
  have _ := @paramIntegral_lineMap_zero.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @paramIntegral_lineMap_one.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @ConditioningOperators.IsOpClose.of_isWalkBounded.{0, 0, 0}
  have _ := @ConditioningOperators.IsOpClose.mono.{0, 0, 0}
  have _ := @IsActivityOperators.lineMap.{0, 0, 0, 0, 0, 0}
  have _ := @IsActivitySetting.addSmulPotential_of_hasPotentialBounds.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @FluctuationData.IsData.addPotential_of_hasPotentialBounds.{0, 0, 0, 0, 0, 0}
  have _ := @DomainGeometry.HasPotentialBounds.of_isFurtherPotential.{0, 0, 0, 0}
  have _ := @DomainGeometry.HasPotentialBounds.comp.{0, 0, 0, 0, 0}
  -- Supplement `lem:interpolated-activities`: the bound of the terms of the interpolated data, of
  -- the terms of each run with the same constants, the endpoints `λ = 0, 1` (run A, run B), and
  -- the closeness of coincident or interchanged runs.
  have _ := @interpolatedActivityThreshold_pos
  have _ := @IsActivitySetting.isFactorTermBoundedOn_interpolated.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @IsActivitySetting.isFactorTermBoundedOn_pair_interpolated.{0, 0, 0, 0, 0, 0, 0, 0}
  have _ :=
    @IsActivitySetting.isFactorTermBoundedOn_of_le_interpolatedActivityThreshold.{0, 0, 0, 0, 0, 0,
      0, 0}
  have _ :=
    @FluctuationData.paramTerm_addSmulPotential_interpolatedOperators_zero.{0, 0, 0, 0, 0, 0, 0, 0,
      0, 0}
  have _ := @FluctuationData.activity_paramTerm_interpolatedOperators_one_scaled.{0, 0, 0, 0, 0, 0,
    0, 0}
  have _ := @ConditioningOperators.IsOpClose.refl.{0, 0, 0}
  have _ := @ConditioningOperators.IsOpClose.symm.{0, 0, 0}
  have _ := @ActivityConditions.double
  -- Supplement `lem:curvature-term`, for `prop:form-defect`: the identity and the estimate.
  have _ := @MultiscaleAverages.hessBil_defect_on_eq
  have _ := @MultiscaleAverages.hessBil_commPart_defect_on_eq
  have _ := @MultiscaleAverages.exists_curvatureTerm_sources
  -- Supplement `lem:curvature-term`, the gradient and value tests for the commutator sources.
  have _ := @twoRunInputs_curvature_tests
  -- Supplement `lem:carried-differences` (`eq:carried-differences`), for the old insertion in
  -- `prop:two-run-loop-step`: the adjusted carried deviation along the two slices of radii
  -- `(k_m L^{-m})^{-1}` and `(d_W k_m L^{-2m})^{-1}`, to second order in the constant part and to
  -- first order in the remainder and source.
  have _ := @le_interpDist_of_two_slices.{0, 0, 0, 0}
  have _ := @IsHolomorphicSlicing.pairedOsc_le_of_two_slices.{0, 0, 0}
  -- Supplement `prop:form-defect`, the gauge-fixing sources and the projection defect.
  have _ := @GaugeFixing.pairing_sub_pairing_eq_add.{0, 0, 0, 0}
  have _ := @GaugeFixing.lift_sub_eq_lift_sub_sub.{0, 0, 0}
  have _ := @GaugeFixing.residual_sub_map_residual_eq.{0, 0, 0, 0, 0}
  have _ := @GaugeFixing.data_sub_fst_eq.{0, 0, 0, 0, 0, 0}
  -- Supplement `lem:matched-intervals` for `def:matched-groups`, `eq:production-distance` and
  -- `prop:dressed-loops-two-runs`: the intervals of the two runs have the same incompatibilities;
  -- the gaps between them, and their strict order, which chooses the added arc.
  have _ := @CyclicArc.disjoint_refined_iff
  have _ := @CyclicArc.len_gapAfter_refined
  have _ := @CyclicArc.len_gapAfter_refined_lt
  -- Supplement `def:interpolated-data`: the scaled data of run B are data, with a mean too, and the
  -- interpolated terms with an interpolated mean are those of the two runs at the endpoints.
  have _ := @FluctuationData.IsData.scaled.{0, 0, 0, 0, 0, 0}
  have _ := @FluctuationData.IsMeanData.scaled.{0, 0, 0, 0, 0, 0}
  have _ := @FibrePairing.IsMean.smul.{0, 0, 0, 0}
  have _ := @FibrePairing.fieldIncl_interpolatedMean.{0, 0, 0}
  have _ := @map_interpolatedMean.{0, 0}
  have _ := @interpolatedCondTerm_zero.{0, 0, 0, 0}
  have _ := @ConditioningOperators.IsScaled.integral_interpolatedCondTerm_one.{0, 0, 0, 0}
  have _ := @differentiable_interpolatedSource.{0, 0}
  -- Supplement `lem:two-run-free-data`, for `prop:two-run-density-operation`: the comparison of the
  -- layers and of the free data, from the differences of the multipliers at single bonds.
  have _ := @norm_sub_le_of_single_gradient_tests.{0, 0}
  have _ := @CubeSystem.IsFreeDataRegion.norm_val_sub_le_of_single_gradient_tests
  -- S-prop:two-run-remainder(i), (iii) with (ii), S-prop:two-run-parameter-fields,
  -- S-prop:two-run-gradients: the fine action of a step of two runs.
  have _ := @RetainedUnit.restrictStarW_succ
  have _ := @RetainedUnit.DsetW_succ
  have _ := @RetainedUnit.hmapW_succ
  have _ := @RetainedUnit.CmapW_succ
  have _ := @TwoRunStep.UnitFrame.gaugeTerm_eq
  have _ := @TwoRunStep.UnitFrame.VJ_eq.{0}
  have _ := @TwoRunStep.exists_norm_cubeAction_data_sub_le
  have _ := @TwoRunStep.exists_norm_cubeAction_data_sub_le_complex
  -- The numbers and the walk families of a step of two runs.
  have _ := @TwoRunStep.exists_twoRunStep
  have _ := @IsWalkStep.isWalkGeometry
  sorry

/-- **[WL] `thm:lf-comparison` and `prop:stopping-shells` for every construction with the densities
of the Core.**  For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold
of the constants such that every construction of [WL] at constants with the conditions of [WL]
beyond it, a small bound `γ_♯`, a small `γ` and the densities of the Core has the bounds of the
young pairs of its two runs (`ZeroCouplingSetting.WLConstruction.HasPairBounds`): for every
ensemble `𝒞` with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)` there are exponents of the
comparison and constants `C`, `c > 0`, `0 ≤ ρ < 1` such that for `K` large, each run divided by a
constant (the scalar constant of its trivial label in [WL] `sec:cauchy-proof`), the masses and the
numerators of the all-small-field pair differ by at most `a_K (Z_A + Z_B)`, and those of the other
young pairs at the depth `⌊H/2⌋`, summed, by at most `a_K (Z_A + Z_B)`, with
`a_K = C (ρ^K + e^{-cH} + H^{2 - a_*} + x^W_K)` ([WL] `eq:cauchy-sequence`). The masses and
numerators include all contributions with the same label in the first indexing of the Core
(`lem:operation-gluing`, `ZeroCouplingSetting.WLConstruction.HasPairBounds`).

[WL] proves it in `sec:cauchy-proof` from the estimates of the pairs in common variables
(`exists_eventually_hasPairEstimates_of_hasDensities`) and `prop:large-field-weight`
(`exists_eventually_hasLargeFieldWeight_of_hasDensities`) at the coefficient `C_w + 1` of the
history factors (`ZeroCouplingSetting.WLConstruction.HasPairEstimates.hasPairBounds`). -/
theorem exists_eventually_hasPairBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasPairBounds Λstar) := by
  have := hsimple.neZero
  -- [WL] `sec:cauchy-proof` by descent: the young labelled pairs from the young
  -- pairs of the terms grouped by label and history, and `lem:old-component` for the old ones.
  have _ := @StoppingTerms.Matching.youngPairBound_of_coarsening
  refine ((exists_eventually_hasPairEstimates_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).mono ?_
  rintro P T C eMc O Hc K - ⟨⟨b, hb, h⟩, hLF⟩
  exact (h.and (hLF b hb)).mono fun _ _ hw ↦
    hw.1.hasPairBounds hw.2 (zero_le_two.trans hb) le_rfl

end WilsonLoop

end CoreLean
