module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.MatchedHistoryLabels
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates
public import CoreLean.WilsonLoop.Proof.TwoRunPairEstimates
public import CoreLean.WilsonLoop.Proof.TwoRunTermEstimates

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
* `exists_eventually_hasPairBounds_of_hasDensities`: [WL] `thm:lf-comparison`,
  `prop:stopping-shells`, from the estimates of the pairs and `prop:large-field-weight`
  (`ZeroCouplingSetting.WLConstruction.HasPairEstimates.hasPairBounds`).

The other two statements are not yet proved.  Their proofs record the proved infrastructure
built for each, so that the dependency graph shows it until the steps that use it are stated.

* `exists_eventually_hasUnshiftedLabels_of_hasDensities`: [WL] `lem:matched-decomposition`, last
  sentence (**tentative**, Core `lem:relic-reach`(i)).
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

/-- **[WL] `lem:matched-decomposition`, last sentence, for every construction with the densities
of the Core**, **tentatively** (`StoppingTerms.HasUnshiftedLabels`).  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that every
construction of [WL] at constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a
small `γ` and the densities of the Core has every label of run B with no large field at the extra
step among the shifts of the labels of run A
(`ZeroCouplingSetting.WLConstruction.HasUnshiftedLabels`): for every ensemble `𝒞` with admissible
loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, every label of run B at `K' + 1` with `Z^B_1 = ∅`
agrees at the shared scales with a label of run A at `K' = K - j_q`.

[WL] proves the contrapositive: a term of run B whose choices at the extra step are not trivial has
a region of large fields born at the shared scale `0`, which a step keeps (`Z_n ⊆ Z_{n+1}`) and
which an operation changes only in the components it treats; the proof covers the terms which still
carry the region at the stopping step, and an operation sets `Λ_j ∪ 𝒵` at the scales `j < n`
(Core `lem:relic-reach`(i)), so that a treated region born at the extra step leaves `Z^B_1 = ∅`. -/
theorem exists_eventually_hasUnshiftedLabels_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasUnshiftedLabels Λstar) := by
  -- A region born at the extra step of run B is born at the shared scale `0`: a nonempty preimage
  -- under the blocking is born one scale later in run B than in run A.
  have _ := @Label.AgreeShifted.birthScale_blockPreimage
  sorry

/-- **[WL] `lem:matched-decomposition` for every construction with the densities of the Core.**
For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the
constants such that every construction of [WL] at constants with the conditions of [WL] beyond it,
a small bound `γ_♯`, a small `γ` and the densities of the Core has matched terms on two runs
(`ZeroCouplingSetting.WLConstruction.HasMatchedTerms`): for every ensemble `𝒞` with admissible
loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, matching the choices at the shared scales is an
injection of the labelled terms of run A at `K' = K - j_q` into those of run B at `K' + 1` under
which matched terms have the same labels at the shared scales (Supplement `S-lem:matched-terms`),
which sends `ℓ₀` to `ℓ₀`, whose range has the trivial choices at the extra step and,
**tentatively**, contains every term of run B with no large field there
(`StoppingTerms.Matching`).

The matching is a statement about the labels of the two runs
(`ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff`), whose two halves are
`exists_eventually_hasShiftedLabels_of_hasDensities` and
`exists_eventually_hasUnshiftedLabels_of_hasDensities`. -/
theorem exists_eventually_hasMatchedTerms_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasMatchedTerms Λstar) :=
  haveI := hsimple.neZero
  ((exists_eventually_hasShiftedLabels_of_hasDensities G hsimple Λstar L).and
    (exists_eventually_hasUnshiftedLabels_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).mono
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
for `ℓ₀`), at the rate `C a_K` relative to the history factors `e^{b P}`.  It is **tentative** where
`lem:relic-reach`(i) merges a term of run B into a matched term, as `HasPairBounds` is.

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
  -- `m + 1` of the old pairs and `K' + 1` of the unmatched terms follow, and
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
`a_K = C (ρ^K + e^{-cH} + H^{2 - a_*} + x^W_K)` ([WL] `eq:cauchy-sequence`).  It is **tentative**
where `lem:relic-reach`(i) merges a term of run B into a matched term
(`ZeroCouplingSetting.WLConstruction.HasPairBounds`).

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
  refine ((exists_eventually_hasPairEstimates_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).mono ?_
  rintro P T C eMc O Hc K - ⟨⟨b, hb, h⟩, hLF⟩
  exact (h.and (hLF b hb)).mono fun _ _ hw ↦
    hw.1.hasPairBounds hw.2 (zero_le_two.trans hb) le_rfl

end WilsonLoop

end CoreLean
