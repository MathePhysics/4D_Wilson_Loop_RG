module

import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTwoRuns
import CoreLean.WilsonLoop.Proof.HistoryMatching
import CoreLean.WilsonLoop.Proof.HistoryNumeratorAtStopping
import CoreLean.WilsonLoop.Core.InterpolatedOperators
import CoreLean.WilsonLoop.Core.InterpolatedPotentials
import CoreLean.WilsonLoop.Core.InterpolatedActivities
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent
public import CoreLean.WilsonLoop.Core.CellCancellation
public import CoreLean.WilsonLoop.Core.FreeFieldFormations
public import CoreLean.WilsonLoop.Core.FreeFieldJoin
public import CoreLean.WilsonLoop.Core.TrivialFamilyJoin
public import CoreLean.WilsonLoop.Core.ArtefactIncrement
public import CoreLean.WilsonLoop.Core.CurvatureTerm
public import CoreLean.WilsonLoop.Core.HolderCurvatureGreen
import CoreLean.WilsonLoop.Core.CurrentAffinePart
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.WeightedCubic
import CoreLean.WilsonLoop.Proof.LoopEndAdjustment
import CoreLean.WilsonLoop.Proof.LoopRecursion
import CoreLean.WilsonLoop.Proof.RestoredBirthSum

public import CoreLean.WilsonLoop.Core.ArtefactBracket
public import CoreLean.WilsonLoop.Core.MovedCurvature
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
public import CoreLean.WilsonLoop.Core.LocalisedArtefactStepCube
public import CoreLean.WilsonLoop.Core.ScalarDefectDifferences
public import CoreLean.WilsonLoop.Core.ScalarDefect
import CoreLean.WilsonLoop.Core.LocalShiftUniv
public import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
public import CoreLean.WilsonLoop.Proof.ComparableCoefficients
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.HistoryCoarsening
import CoreLean.WilsonLoop.Proof.HistoryLargeFieldWeight
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppedComparisonsOfRun
public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates
import CoreLean.WilsonLoop.Proof.TwoRunMultiplierTests
public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates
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
  (`exists_eventually_hasPairBounds_of_hasDensities`), proved from four statements on the terms
  grouped by label and history, with the histories read by descent
  (`Proof/TwoRunHistoryEstimates.lean`): the estimates of the young pairs in common variables, the
  matching of these terms, `prop:large-field-weight` and the integrated form of `eq:term-bound`.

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
* `exists_eventually_hasHistoryMatching_of_hasDensities`: [WL] `lem:matched-decomposition` for the
  terms with histories (Supplement `S-def:matched-terms`(iii)), by
  `ZeroCouplingSetting.WLConstruction.hasHistoryMatching`.
* `exists_eventually_hasHistoryPairEstimates_of_hasDensities`: the estimates of the trivial and
  young pairs at the rate of [WL] `eq:cauchy-sequence`, from the open
  `exists_eventually_hasStoppedComparisons_of_hasDensities`
  (`ZeroCouplingSetting.WLConstruction.HasStoppedComparisons.hasHistoryPairEstimates`).
* `exists_eventually_hasPairBounds_of_hasDensities`: [WL] `thm:lf-comparison`,
  `prop:stopping-shells`, from the four statements on histories
  (`HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds`).
* `exists_eventually_hasHistoryLargeFieldWeight_of_hasDensities`: [WL] `prop:large-field-weight`
  with the history volumes by descent, from the history mass bound, which rests on the open
  estimates on the Core runs, `exists_eventually_hasRunMassInputs_of_hasDensities`.

Two statements remain open. Their proofs record the infrastructure built for them.

* `exists_eventually_hasStoppedComparisons_of_hasDensities`: [WL] `thm:lf-comparison`,
  `prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs` on each pair which is young by
  descent, in common variables (any presentation; the physical one of Supplement
  `S-lem:matched-terms` is the witness in [WL]), with separate rates for the leading words and
  the stopping shells.
* `exists_eventually_hasHistoryTermBounds_of_hasDensities`: a stronger pointwise version of
  [WL] `eq:term-bound` on separate terms, unused in the pair bounds.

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
  assumed, and the densities are those of a Core run (`TubeSetting.IsHistoryCoreRun`), which does
  not state that the regular terms are independent of the torus (`thm:densities`(ii),
  `lem:infinite-volume`(ii)). Of this the estimates of the pairs assume the comparison of the
  coefficients `β^c` of the two runs (`HasComparableCoefficients`, Supplement
  `eq:affine-two-runs`), which [WL] proves. The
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

open scoped NNReal Topology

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
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∃ F, w.HasDensities K F)
        (·.HasShiftedLabels Λstar) :=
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
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∃ F, w.HasDensities K F)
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
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∃ F, w.HasDensities K F)
        (·.HasMatchedTerms Λstar) :=
  haveI := hsimple.neZero
  ((exists_eventually_hasShiftedLabels_of_hasDensities G hsimple Λstar L).and
    (exists_eventually_hasUnshiftedLabels_of_hasDensities G hsimple Λstar L)).mono
    fun _ _ _ _ _ _ _ _ ⟨h, h'⟩ ↦ (h.and h').mono fun _ _ ⟨hs, hu⟩ ↦
      ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff.2 ⟨hs, hu⟩

/-- Supplement `eq:adjusted-insertion` and `lem:loop-pull-back` (`eq:end-adjustment`) for
`def:matched-groups`: the words of run B at its adjusted insertions, for the adjustment of a
matched group in `lem:carried-differences` and for the frames on the uncovered bonds in
`prop:dressed-loops-two-runs`.

Cited by `exists_eventually_hasStoppedComparisons_of_hasDensities` only. Add here only inputs of
the pair estimates; inputs shared with the inductive step go into the `twoRunInputs_*` groups. -/
theorem pairInputs_matched_groups : True := by
  have _ := @end_adjustment_eq.{0}
  have _ := @end_adjustment_reverse_eq.{0}
  have _ := @familyLoopsWord_adjusted.{0, 0, 0, 0}
  have _ := @familyLoopsWord_loop_pull_back.{0, 0, 0, 0}
  trivial

/-- **The estimates at the stopping step on the pairs which are young by descent, for every
construction with the densities of the Core** ([WL] `thm:lf-comparison`, `lem:term-bound`,
`prop:stopping-shells`, `eq:leading-word-difference`; Supplement `prop:two-run-stopping`,
`prop:dressed-loops-two-runs`). This is open. For a simple group, every `Λ_* ≥ 2` and every odd
`L ≥ L₀(Λ_*)`, beyond a threshold of the constants there is a coefficient `C_w ≥ 1` of the history
volumes (`eq:attached-weight`) such that every construction with these constants, a small bound
`γ_♯`, a small `γ`, the densities of the Core and the numbers and radii of `p` has the stopped
comparisons of its two runs (`ZeroCouplingSetting.WLConstruction.HasStoppedComparisons`).

For every ensemble with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)` the scales and all
constants are fixed before the cutoff. For all large cutoffs and every matching of the terms
with histories which keeps the histories, each run divided by a constant, it asks for

* the comparison of the densities and the two bounds of the words on every young pair, the
  trivial one included, in some common variables;
* the excess of the trivial pair at the rate `b^{(S)}_K`. In the proof of `prop:stopping-shells`
  the shell of each run is bounded relative to the trivial mass of that run, before taking
  quotients;
* the sum of the other excesses with weight `e^{C_w P}`.

The errors `λ_K` and `b^{(S)}_K` keep their own rates in the cutoff.
`exists_eventually_hasHistoryPairEstimates_of_hasDensities` compares them with one geometric
sequence and is proved from this statement.

A proof still needs the densities and the summed words as integrals over the physical variables of
Supplement `lem:matched-terms`, and the shells of the stopping test and of the earlier tests, all
with these constants. The densities are those of a Core run on each torus
(`TubeSetting.IsHistoryCoreRun`). The regular terms of the two runs are to be compared by induction
on the order (Supplement `prop:two-run-step`, `prop:two-run-density-operation`); `IsHistoryCoreRun`
does not state that they are independent of the torus (`thm:densities`(ii),
`lem:infinite-volume`(ii); module docstring).

The two runs have the same numbers and the same radii at the shared scales, assumed here in
`HasFixedRunNumbers` ([WL] `lem:shared-parameters`(i)): `K_m`, `a_⋆`, `s`, `M₀`, `f_R` and the
radii, which are functions of the reference couplings. For `f_R` and the three collection radii the
equality is `HasFixedRadii.collectionRadii_succ_eq_of_isShift`; for the rotation and boundary radii,
at the orders `i ≥ 1` of run A, it is `HasFixedRadii.rotationRadii_succ_eq_of_isShift`.

Their coefficients `β^c` are close at the rate of Supplement `eq:affine-two-runs`, for the second
family, and `lem:young-constants`: this is the premise
`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`, with any constants `cβ` fixed before
`γ_♯` and `γ`. The source proves it in the induction which compares the two runs; here it is
assumed of the construction, and `exists_isWLConstruction_hasDensities_of_window` has to supply it.
The densities and the fixed numbers do not give it by themselves, since they are conditions at each
cutoff separately (`exists_alternate`). -/
theorem exists_eventually_hasStoppedComparisons_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      ∀ cβ : CoefficientComparisonConstants T, P.ForallWLConstructionsBelow T C eMc O Hc
        (·.HasTwoRunPremise K p cβ)
        (·.HasStoppedComparisons Λstar Cw) := by
  have := hsimple.neZero
  -- The shell of the stopping tests of `ℓ₀` in each run (prop:stopping-shells): a uniform
  -- difference `q` of the tests costs `q` times the sharp mass bound.
  have _ := @TrivialTermPresentation.abs_mass_sub_and_norm_numerator_sub_le.{0}
  -- There is at most one matching of the two runs, so the bound of the young pairs for every
  -- matching is that of the matching of the choices.
  have _ := @StoppingTerms.Matching.subsingleton_of_injective_label
  have _ := @ZeroCouplingSetting.WLConstruction.label_stoppingTermsSucc_injective
  -- For [WL] `cor:unmatched-old`, count orders through the relics in `eq:history-quantities`.
  have _ := @twoRunInputs_history_descent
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
  -- S-lem:artefact-increment for S-prop:two-run-remainder.
  have _ := @twoRunInputs_artefact_increment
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
  have _ := @Lattices.SeqDom.IsLocalShift.univ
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
  -- pull-backs lie in the pointwise class `deepRepOver` of their runs, and the free variations
  -- form holomorphic families, in coordinates and along a formation of the kind (i) relative to a
  -- supplied pool of roots, and along a given approach of the formation at a closed radius. The
  -- set `𝔓_j(X)` of Core def:derived-terms is `derivedOver` (the join to real pairs is part of
  -- the formation), which lies in the larger class `deepRepOver`; the point `q_i` lies in
  -- `derivedOver`.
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
  -- the same in the joined class `derivedOver`, along a formation whose domain contains the
  -- vertical segments down to its real points, with roots holomorphic on all bonds
  have _ := @IsKindOneFormation.freeField_mem_derivedOver.{0}
  have _ := @IsKindOneFormation.freeField_derivedOver.{0}
  have _ := @IsKindOneFormation.freeField_prod_derivedOver.{0, 0}
  have _ := @FormationDomain.hasVerticalSegments_ball.{0}
  have _ := @IsHolomorphicRootFamily.of_config.{0}
  have _ := @IsHolomorphicRootFamily.trivialRoot.{0}
  have _ := @StepRadii.IsValid.thirteen_mul_le_of_theta_le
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
  have _ := @twoRunInputs_coefficient_distance
  -- Supplement `lem:two-run-multipliers`, the comparison of the multipliers on the layers, for the
  -- tests at one bond of `lem:two-run-free-data`.
  have _ := @mul_norm_sub_le_of_layer_tests.{0, 0}
  have _ := @mul_norm_multiplier_sub_le_of_layer_tests
  -- Supplement `prop:two-run-fluctuation-integrals` and `prop:two-run-second-step`.
  have _ := @twoRunInputs_two_run_integrals
  -- Supplement `lem:loop-recursion` (with `eq:carried-differences` and the sums `f` of
  -- `prop:two-run-loop-step`), for `prop:dressed-loops-two-runs` on the young pairs.
  have _ := @exists_le_add_geometric_loop_recursion
  have _ := @twoRunInputs_stopped_word
  -- Supplement `prop:dressed-loops-two-runs`, the interactions of the two runs for a fixed
  -- compatible list.
  have _ := @twoRunInputs_contact_interaction
  -- Supplement `prop:two-run-loop-step`, attached differences: the restored births with the
  -- reserved history exponential, summed over the birth (the maximum in the regular production) and
  -- at one birth.
  have _ := @exists_sum_restored_le
  have _ := @exists_exp_restored_le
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
  -- Supplement `lem:loop-pull-back` and `eq:adjusted-insertion` for `def:matched-groups`.
  have _ := @pairInputs_matched_groups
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
  have _ := @twoRunInputs_matched_gap_choices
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

/-- **[WL] `thm:lf-comparison`, `prop:stopping-shells` and Supplement
`S-prop:dressed-loops-two-runs` on the pairs which are young by descent, for every construction
with the densities of the Core.**  For a simple group, every `Λ_* ≥ 2` and every odd
`L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it there is a coefficient `b ≥ 2` of the history factors (`b = C_w + 1` in [WL], with
the constant `C_w ≥ 1` of `eq:attached-weight`) such that every construction of [WL] with these
constants, a small bound `γ_♯`, a small `γ` and the densities of the Core has the estimates of the
young pairs of its two runs
(`ZeroCouplingSetting.WLConstruction.HasHistoryPairEstimates`): for every ensemble `𝒞` with
admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)` there are exponents of the comparison and constants
`C`, `c > 0`, `0 ≤ ρ < 1` such that for `K` large, each run divided by a constant, the
all-small-field pair of the labelled terms and every other pair of the terms with histories which is
young at the depth `⌊H/2⌋`, for the matchings which keep the histories, have presentations in common
variables (`StoppingTerms.PairPresentation`; any presentation will do, the witness in [WL] being the
physical one of Supplement `S-lem:matched-terms`) with `eq:lf-comparison`, the bound of the words
(`lem:term-bound`), the bound of their difference (`S-prop:dressed-loops-two-runs`) and the
excesses of `eq:three-piece` (`thm:lf-comparison`; `prop:stopping-shells` with `lem:soft-shells`
for `ℓ₀`), at the rate `C a_K` relative to the history factors `e^{b P}`.

The births and the history volumes are read by descent, through the relics of the second class, as
in [WL] (the birth scale before `eq:young-old`).  More pairs are young by their labels, which
forget the relics; [WL] has no estimate of the additional ones, and none is asserted here.  They are
old pairs of `lem:old-component` (`exists_eventually_hasPairBounds_of_hasDensities`).

The run data of both runs are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`,
`M₀ > 0`, and the radii at the shared reference couplings
(`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`; [WL] `lem:shared-parameters`(i), Core
`def:step-regions`(vi), `eq:a-star`, `lem:collection-depth`, `sec:constants`), in the order of
`ForallFixedNumbersBeyond`.  The constant `b` may
depend on them, as `C_w` does, and Core `lem:inner-mean` uses `K_m` in the range of `γ`.  The
coefficients `β^c` of the two runs are assumed to be close
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`; Supplement `eq:affine-two-runs`),
with any constants fixed before `γ_♯`.

[WL] bounds the geometric terms `λ_K` (`eq:leading-word-difference`) and `b^{(S)}_K`
(`eq:stopping-shells`) by `C ρ^K` (`Ensemble.leadingWordRate_add_stoppingShellRate_le`); with the
constant of run B kept, the difference of the constant exponents, at most `C x^W_K` (Supplement
`S-eq:loop-numbers`), enters the bound of the difference of the words
(`Proof/TwoRunTermEstimates.lean`). -/
theorem exists_eventually_hasHistoryPairEstimates_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ b : ℝ, 2 ≤ b ∧
      ∀ cβ : CoefficientComparisonConstants T, P.ForallWLConstructionsBelow T C eMc O Hc
        (·.HasTwoRunPremise K p cβ)
        (·.HasHistoryPairEstimates Λstar b) := by
  have := hsimple.neZero
  have hL₁ : 1 < (L : ℝ) :=
    lt_of_lt_of_le (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
  refine (exists_eventually_hasStoppedComparisons_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL).mono fun _ _ _ _ _ _ _ _ _ ⟨Cw, hCw, h⟩ ↦
      ⟨Cw + 1, by linarith, fun cβ ↦ (h cβ).mono fun w _ hw ↦ ?_⟩
  exact hw.hasHistoryPairEstimates hL₁ (zero_le_one.trans hCw)
    (ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff.2
      ⟨w.hasShiftedLabels Λstar, w.hasUnshiftedLabels Λstar⟩)
    (w.hasHistoryMatching Λstar)

/-- **[WL] `lem:matched-decomposition` for the terms with histories, for every construction with the
densities of the Core** (Supplement `S-def:matched-terms`(iii), `S-lem:matched-terms`).  For a
simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such
that every construction of [WL] at constants with the conditions of [WL] beyond it, a small bound
`γ_♯`, a small `γ` and the densities of the Core has, for `K` large, over every matching of the
labelled terms of its two runs a matching of the terms grouped by label and history which keeps the
births and the history volumes by descent and reaches every term of run B which is young at a depth
`m` with `m + 1 ≤ K'` (`ZeroCouplingSetting.WLConstruction.HasHistoryMatching`).

The stage-chain room needed for this matching is `exists_isStageChainRoom_historyDensity`. The proof
does not use
`2 ≤ Λ_*`, oddness of `L` or the blocking threshold. -/
theorem exists_eventually_hasHistoryMatching_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (_hΛ : 2 ≤ Λstar) (_hOdd : Odd L)
    (_hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∃ F, w.HasDensities K F)
        (·.HasHistoryMatching Λstar) := by
  have := hsimple.neZero
  exact .of_forall fun _ _ _ _ _ _ _ _ ↦ .of_forall fun w _ ↦ w.hasHistoryMatching Λstar

/-- **[WL] `prop:large-field-weight` with the history volumes by descent, for every construction
with the densities of the Core.**  For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`
there is a threshold of the constants such that for all constants with the conditions of [WL] beyond
it and every coefficient `B_h ≥ C_P = 2`, every construction of [WL] with these constants, a small
bound `γ_♯` (depending on `B_h`), a small `γ` and the densities of the Core has the weight of the
large-field terms, grouped by label and history, with the history volumes of
`eq:history-quantities`, which continue through the relics of the second class
(`ZeroCouplingSetting.WLConstruction.HasHistoryLargeFieldWeight`).

`exists_eventually_hasLargeFieldWeight_of_hasDensities` has the smaller volumes read from the
labels, hence fewer admissible weights `ω(X) ≤ e^{B_h P(X)}`.

It is proved from the bounds of the masses with these volumes
(`exists_eventually_hasHistoryMassBound_of_hasDensities`), which rest on the summed runs with
the same masses for labels with histories
(`exists_eventually_hasHistorySummedRuns_of_hasDensities`).  These are the Core runs, and the
estimates on them (`exists_eventually_hasRunMassInputs_of_hasDensities`) are not proved.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`.  The bounds of the masses depend on
them (`exists_eventually_hasHistoryMassBound_of_hasDensities`). -/
theorem exists_eventually_hasHistoryLargeFieldWeight_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∀ Bh : ℝ, 2 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasHistoryLargeFieldWeight Bh) := by
  have := hsimple.neZero
  refine (exists_eventually_hasHistoryMassBound_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL).mono_of_isStageZero fun _ _ _ _ _ _ _ _ hC _ ⟨_, h⟩ Bh hBh ↦ ?_
  obtain ⟨γs, hγs⟩ := h Bh hBh
  exact ⟨γs, hγs.mono fun _ h w hw hγ hR ↦
    (h w hw hγ hR).hasHistoryLargeFieldWeight (hw.isStageZero hC).four_mul_r_add_one_lt⟩

/-- **A pointwise bound of the form of [WL] `eq:term-bound` on separate terms, for every
construction with the densities of the Core.**  For a simple group, every `Λ_* ≥ 2` and every
`L ≥ L₀(Λ_*)` there is a threshold of the constants such that for all constants with the conditions
of [WL] beyond it there is a constant `C_w ≥ 1` such that every construction of [WL] with these
constants, a small bound `γ_♯`, a small `γ` and the densities of the Core has
`|Ŵ_κ| ≤ e^{B(ḡ, 𝒞)} ∏_X e^{C_w P(X)}` on the support of every term `κ`, grouped by label and
history, with the history volumes `P(X)` by descent
(`ZeroCouplingSetting.WLConstruction.HasHistoryTermBounds`).

[WL] `lem:term-bound` bounds the quotient of sums after an operation (Supplement
`S-prop:ensemble-operation`(ii)). Here each field in a group still belongs to a separate term,
so this would bound its carried loop pointwise
(`TubeSetting.dressedLoopBoundWith_historyStoppingTerms_iff`). The labelled bound implies this
stronger statement by `HasStoppingTermBounds.hasHistoryTermBounds`. The pair proof uses only
the integrated bound from `exists_eventually_hasHistoryNumeratorBounds_of_hasDensities`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`; `C_w` may depend on them. -/
theorem exists_eventually_hasHistoryTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasHistoryTermBounds Λstar Cw) := by
  have := hsimple.neZero
  -- This route would require dressed loops on the separate terms at stopping.
  have _ := @ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop_beyond
  have _ := @ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds_of_step
  -- The bound of the labelled terms implies this one; it asks more than [WL].
  have _ := @ZeroCouplingSetting.WLConstruction.HasStoppingTermBounds.hasHistoryTermBounds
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

Following [WL] `sec:cauchy-proof`, match terms by history inside each pair of labels
(`exists_eventually_hasHistoryMatching_of_hasDensities`). The estimates on pairs young by
descent (`exists_eventually_hasHistoryPairEstimates_of_hasDensities`) rest on the open
`exists_eventually_hasStoppedComparisons_of_hasDensities`
(`thm:lf-comparison`, `prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs`).
To remove old histories by `lem:old-component`, combine two estimates.

* The history weight estimate `exists_eventually_hasHistoryLargeFieldWeight_of_hasDensities`
  (`prop:large-field-weight`) rests on the open estimates on the Core runs,
  `exists_eventually_hasRunMassInputs_of_hasDensities`.
* The integrated form of `eq:term-bound`
  (`exists_eventually_hasHistoryNumeratorBounds_of_hasDensities`) uses the summed families of
  `ParameterConstants.TubeSetting.exists_summedLoopFor` (`cor:dressed-every-step`, Supplement
  `S-prop:ensemble-operation`(ii)). Its proof rests on the open `exists_canonicalLoops`.

The coefficient of the history volumes is `B_h = max(b, C_w + 1)`
(`HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds`).

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`, and
the radii at the reference couplings which two runs share
(`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`; [WL] `lem:shared-parameters`(i), Core
`def:step-regions`(vi), `eq:a-star`, `lem:collection-depth`, `sec:constants`), in the order of
`ForallFixedNumbersBeyond`. Only the comparison of the two runs uses the radii, and the comparison
of the coefficients `β^c` at adjacent cutoffs
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`; Supplement `eq:affine-two-runs`),
which is assumed too, with any constants fixed before `γ_♯`. -/
theorem exists_eventually_hasPairBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∀ cβ : CoefficientComparisonConstants T, P.ForallWLConstructionsBelow T C eMc O Hc
        (·.HasTwoRunPremise K p cβ)
        (·.HasPairBounds Λstar) := by
  have := hsimple.neZero
  refine (((exists_eventually_hasHistoryPairEstimates_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL).and (exists_eventually_hasHistoryLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL)).and ((exists_eventually_hasHistoryMatching_of_hasDensities G hsimple Λstar L hΛ hOdd
    hL).forallFixedNumbersBeyond.and
    (exists_eventually_hasHistoryNumeratorBounds_of_hasDensities G hsimple Λstar L hΛ hL))).mono ?_
  rintro P T C eMc O Hc K _ - ⟨⟨⟨b, hb, hpairs⟩, hweight⟩, hmatch, Cw, -, hbound⟩ cβ
  -- the coefficient `B_h = max(b, C_w + 1)` of the history volumes
  have hBh : 2 ≤ max b (Cw + 1) := hb.trans (le_max_left _ _)
  -- the estimates of one run use neither the radii nor the comparison of the coefficients
  have hone := (hweight _ hBh).and ((hmatch.mono_left fun _ h ↦ ⟨_, h.1⟩).and hbound)
  exact ((hpairs cβ).and (hone.mono_left fun _ h ↦ h.hasDensities_hasFixedNumbers)).mono
    fun _ _ ⟨hP, hW, hM, hT⟩ ↦ hP.hasPairBounds_of_hasHistoryNumeratorBounds hT hM hW
      (zero_le_two.trans hb) (le_max_left _ _) hBh (le_max_right _ _)

end WilsonLoop

end CoreLean
