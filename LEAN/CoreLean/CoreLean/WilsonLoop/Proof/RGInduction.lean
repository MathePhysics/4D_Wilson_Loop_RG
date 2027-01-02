module

public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.TwoRunTermSteps

/-!
# The RG induction of [WL]: the construction with its labelled terms at the stopping step

This file holds the estimates of [WL] §5–§11 which are not yet formalised, as two statements about
every construction of [WL] with the densities of the Core, and proves from them and from the
existence of such a construction (`Proof/RGExistence.lean`) the form in which the rest of the proof
uses the part of [WL] §3.2–§11 which is not yet formalised:
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingTermEstimates_of_window`, the existence of the
construction of [WL] (`RGConstruction.IsWLConstruction`, `def:construction`) which has, at every
torus size and level, the labelled terms of its run at the stopping step with the estimates of
[WL] §8 (`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`: `thm:stopping-identity`,
`eq:two-integrals`, `lem:term-bound`,
`prop:large-field-weight`, the bound of the leading words of `prop:nonvanishing`,
`eq:nonvanishing-quantities`), and the matched labelled terms of two runs with the bounds of [WL]
§9–§11 (`RGConstruction.HasTwoRunTermBounds`: `lem:matched-decomposition`, `cor:unmatched-old`,
the matched pairs of `sec:cauchy-proof`, the bound of the constants).

**Not used by the main theorem.**  `CoreLean.WilsonLoop.boundAndLimit` rests on
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingEstimates_of_window`
(`Proof/Construction.lean`), which is proved with a summed loop in the place of the carried loop of
the run (`exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`,
`Proof/SummedStoppingEstimates.lean`).  The statements of this file are the same estimates with the
bounds of [WL] `lem:term-bound` for the carried loop itself.

`exists_isWLConstruction_stoppingEstimates_of_window` also follows from the theorem of this file by
`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates.hasStoppingEstimates`, which reads
off the convex
combination of the stopping identity (`StoppingTerms.toStoppingCombination`) and proves the lower
bound of the term `ℓ₀`, [WL] `eq:trivial-term-from-below`
(`StoppingTerms.le_norm_value_trivialTerm`), and by
`RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`, which proves `lem:old-component` and the
physical quotient of the proof of `thm:cauchy` (`TwoRunTerms.toPhysicalQuotient`).

## The three statements which remain

The statement is proved here from three.  The first is not yet proved; the second and the third
are proved from parts, which are not:

* `exists_isWLConstruction_hasDensities_of_window` (`Proof/RGExistence.lean`): the construction of
  [WL] exists, with the densities of the Core
  (`ZeroCouplingSetting.WLConstruction.HasDensities`), for every small bound `γ_♯`, with constants
  which satisfy the conditions of [WL] `app:conditions` (`WLConstantConditions`) and are beyond
  any given threshold (`WLThresholds`), and with the numbers `K_m` (beyond any given bound, fixed
  before the threshold), `a_⋆`, `s` and `M₀` of the run data fixed before `γ`, and with close
  coefficients `β^c` at adjacent cutoffs (`HasComparableCoefficients`): the branch (β) below,
  with the Core's §12–§17 and the recovery of the step factors of (F);
* `exists_eventually_hasStoppingTermEstimates_of_hasDensities`: there is a threshold such that
  every construction of [WL] with the densities of the Core, at constants with these conditions
  beyond it and with the numbers `K_m`, large, `a_⋆`, `s` and `M₀` of its run data fixed before `γ`
  (`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`, `ForallFixedNumbersBeyond`), has the
  estimates of [WL] §8 at the stopping step: the branches (D), (F) and (U).
  It is proved here from its three parts (`Proof/StoppingTermSteps.lean`), which are not:
  `eq:two-integrals` (`exists_eventually_hasStoppingValue_of_hasDensities`), `lem:term-bound` with
  `eq:nonvanishing-quantities` and the leading words
  (`exists_eventually_hasStoppingTermBounds_of_hasDensities`), and `prop:large-field-weight`
  (`exists_eventually_hasLargeFieldWeight_of_hasDensities`);
* `exists_eventually_hasTwoRunTermBounds_of_hasDensities`: there is a threshold such that every
  such construction whose run data also have the radii at the reference couplings
  (`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`, [WL] `lem:shared-parameters`(i)) and
  whose coefficients `β^c` at adjacent cutoffs are close
  (`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`, Supplement
  `eq:affine-two-runs`) has
  the bounds of [WL] §9–§11 on two runs: the branch (C).  It is proved here
  with the terms of the runs of the construction, from the three parts of the estimates at the
  stopping step and two parts on the two runs (`Proof/TwoRunTermSteps.lean`), which are not:
  `lem:matched-decomposition` (`exists_eventually_hasMatchedTerms_of_hasDensities`) and
  `thm:lf-comparison` with `prop:stopping-shells`
  (`exists_eventually_hasPairBounds_of_hasDensities`).

**Why the estimates can be stated of every construction.**  Of the construction, the estimates of
[WL] §5–§11 use its defining identities (`RGConstruction.IsWLConstruction`: `def:construction`,
`thm:coupling-flow`, `eq:recover-step`) and its densities: after §4 the coefficients `β^c` and
the densities enter through `thm:densities` (the positivity and the mass of (i) in
`sec:two-integrals`, proved for the run; the form (ii) throughout; the values of the regular sums
(iii) in `prop:large-field-weight`), through `lem:infinite-volume`(i) (the coefficients are the
same numbers on all tori and are coefficients of the families of each with the reference length
of half its side: `thm:flat-part`), and through `eq:beta-definition` in the flow of
`sec:cauchy-proof`.  `HasDensities` states `thm:densities`(ii) and `lem:infinite-volume`(i), for a
run of Core `thm:inductive` with the joint laws of the construction's run.  With them `β^c`, which
`IsWLConstruction` alone leaves free (ledger #2114), is a coefficient of the second families of the
Core runs on every torus, which determines it as far as these families are determined.  So the
estimates are stated of every construction with the two properties at constants with the
conditions of [WL], and no longer share an existential quantifier with the existence.

**The order of the constants.**  [WL] fixes the constants in stages, each constant beyond the
conditions of its stage, which are in terms of the earlier stages (`app:constants`): the
estimates impose lower bounds, and the construction is made with constants beyond them.
`ZeroCouplingSetting.ExistsWLConstruction` chooses the constants before `γ` existentially, and the
bound `γ_♯` of [WL] `sec:cauchy-proof` is the least of the requirements of the estimates.  So each
of the two statements of the estimates gives a threshold (`WLThresholds`: lower bounds of the rate
`κ`, of the block size in terms of `κ`, of the radii of the regular terms in terms of the block
size, and of `A₀`, `A₁`, `C^α_0` in terms of the stages 0 to 5, with an upper bound of
`A₁ / A₀`), and is for all constants `T`, `C` (with the stage 0 inequalities), `M_c`, `O`, `Hc`
and `K` which satisfy the conditions of [WL] `app:conditions` which are explicit
(`WLConstantConditions`) and are beyond the threshold: there is a bound `γ_♯¹` such that for every
small `γ > 0`, every construction with these constants at `γ`, a bound `γ_♯ ≤ γ_♯¹` and the
densities of the Core at `K` has the estimates.  The existence is for every
threshold and every bound `γ_♯` below one, with constants which satisfy the conditions and are
beyond the threshold (`ZeroCouplingSetting.ExistsWLConstructionBelow`); it is applied at the
supremum of the two thresholds (`ForallFixedNumbersBeyond.and`, by `WLThresholds.admits_sup`),
and `ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall` combines the three.  The
thresholds are chosen before the setting `P`, as functions of its log radius and its numbers of
`thm:minimiser`: the exponent of the block size of the constants of a construction is the number
`e` of `P` (`RGConstruction.IsWLConstruction.e_eq`), so a threshold of the block size chosen after
`P` could exceed it at every rate, and no constants would be beyond it.

The factor `K_m` of the second threshold comes before the thresholds: the estimates hold for every
`K_m` beyond a bound `K₀`, and the existence gives a `K_m` beyond any bound.  The constant `a_⋆` of
the operations comes after all the constants, where the sources fix it before `κ₀`, `E₀`, `A₀`,
`A₁`, `C^α_0` (`ForallFixedNumbersBeyond`).

**Where the two statements of the estimates assert more than [WL], each a debt.**  [WL] proves
the estimates for constants chosen in the order and with the conditions of `app:constants` and
`app:conditions`.  The statements assume the stage 0 inequalities
(`ConstructionExponents.IsStageZero`), the conditions of `WLConstantConditions`, which holds those
of the conditions that are explicit in the constants as Lean has them, and a threshold of their
choice for the lower bounds by numbers not yet defined.  The constants `E₀`, `ᾱ₀`, `ᾱ₁` of the
terms are values of Core `thm:small-field-step`, for numbers of the Core with their signs only
(`WLConstantConditions.exists_isSmallFieldStepValues`).  The conditions which are neither (the
upper bounds by numbers of the Supplement to which [WL] reduces the radii at stage 4, the lower
bound of `E^c_0`, the value of the number of the coefficients; they are listed in the docstring of
`Proof/ConstantConditions.lean`) are not assumed, and the statements are for all constants
without them.  And `HasDensities` does not yet state all of `thm:densities` (its module
docstring): the values of the regular sums (iii), which `prop:large-field-weight` uses in the
estimates at the stopping step, the independence of the regular terms of the torus
(`thm:densities`(ii), `lem:infinite-volume`(ii)), which the matching of the two runs of §9–§11
uses.  Of the latter, the comparison of the coefficients `β^c` at adjacent cutoffs (Supplement
`eq:affine-two-runs`) is assumed of the construction by the estimates on two runs
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`) and supplied by the existence.
The rest holds for the run of the construction if [WL] is
right, so the proofs of the estimates have to derive it from the run, or the property is to be
completed and it is to be proved with the existence.  The free numbers of the run data are as
before (`RGConstruction.IsWLConstruction`).

## The statements of [WL] which remain, by branch

The labelled terms at the stopping step are those of the run of the construction
(`ZeroCouplingSetting.WLConstruction.stoppingTerms`); the objects of the form of the loop on `ℓ₀`
(`TubeSetting.StoppingTermsData`) are still existential, and the terms of two runs are not tied
to the densities.  In the order of the target proof tree of `Proof/Construction.lean`:

* (β) `thm:densities`, `prop:construction-admissible`, `lem:infinite-volume`,
  `prop:coefficients`: the coefficients `β^c` and the run data of the construction
  (`exists_isWLConstruction_hasDensities_of_window`, through
  `FlowData.isWLConstruction_rgConstructionOfSteps`);
* (D) `thm:inductive-step`, `cor:dressed-every-step`, with `eq:numerator-integral`;
* (F) `lem:coefficients`, `def:step-factor`, `thm:flat-part`, `prop:r-flat-part`,
  `cor:remainder-sum`: the step factors recovered from the run (`eq:recover-step`, in the
  existence) and the bound `B_E(𝒞)`;
* (U) `thm:stopping-identity`, `eq:two-integrals`, `cor:background-stopping`, `lem:term-bound`,
  `prop:large-field-weight`, `eq:nonvanishing-quantities`: the value `W_K(𝒞)` of the identity of
  the run (proved, `ZeroCouplingSetting.WLConstruction.hasStoppingValue`), the form of the loop on
  `ℓ₀`, and the predicates `StoppingTerms.TermBound`, `StoppingTerms.LargeFieldWeight`,
  `StoppingTerms.LeadingWordBound` (the derivations of `thm:uniform-bound`,
  `eq:trivial-term-from-below` and `prop:nonvanishing` from them are proved);
* (C) `thm:walk-difference`, `lem:matched-decomposition`, `lem:old-component`,
  `cor:unmatched-old`, `lem:soft-shells`, `prop:minimiser-distance`, `cor:tested-quantities`,
  `thm:lf-comparison`, `prop:stopping-shells`, `eq:coupling-differences`,
  `eq:recursion-solution`, `sec:cauchy-proof`, and the Supplement's
  `S-prop:dressed-loops-two-runs`: the fields of `TwoRunTerms` and the predicates
  `StoppingTerms.TrivialPairBound`, `StoppingTerms.Matching.YoungPairBound`, with the bounds of
  `TwoRunTermBounds` (the derivations of `lem:old-component`, `cor:unmatched-old` from the history
  volumes, the physical quotient and `thm:cauchy` from them are proved,
  `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`,
  `RGConstruction.HasTwoRunBounds.cutoffComparison`).

Each becomes a separate theorem once the objects it speaks of are defined; the proofs of the three
statements record the proved infrastructure built for them.
-/

@[expose] public section

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **A construction of [WL] with the densities of the Core has the estimates at the stopping
step** ([WL] §5–§8: `thm:inductive-step`, `cor:dressed-every-step`, `cor:remainder-sum`,
`thm:stopping-identity`, `eq:two-integrals`, `lem:term-bound`, `prop:large-field-weight`, the
bound of the leading words of `prop:nonvanishing`, `eq:nonvanishing-quantities`).  For a simple
group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold `Θ` on the constants
(`WLThresholds`), a function of the log radius and the numbers of `thm:minimiser`, such that at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`), for all constants `T` of the
terms, `C` with the stage 0 inequalities, `M_c`, `O`, `Hc` and `K` of the construction which
satisfy the conditions of [WL] `app:conditions` (`WLConstantConditions`) and are beyond the
threshold of `P` (`WLThresholds.Admits`), there is a bound `γ_♯¹` such that for
every small `γ > 0`, every construction of [WL] at `P` with these constants at `γ`
(`ZeroCouplingSetting.WLConstruction.HasConstants`), with a bound `γ_♯ ≤ γ_♯¹` on the coupling of
the stopping scale and with the densities of the Core at `K`
(`ZeroCouplingSetting.WLConstruction.HasDensities`) has the estimates with the labelled terms of
its run at the stopping step, at every torus size and level
(`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`): for every ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q`, the renormalised expectation
`W_K(𝒞)` is the number `∫ N_{K'} / (Z_K ∏ᵢ κ)` of the run of the target on the torus of
Theorem 1.5 ([WL] `eq:two-integrals`), which is the convex combination `∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the
expectations of the normalised dressed loops on the labelled terms of the run ([WL]
`thm:stopping-identity`), with the bounds of `lem:term-bound` and `prop:large-field-weight` and,
for loops of small diameter, the bound of the leading words on `ℓ₀`, and the quantities `B_E(𝒞)`,
`I_*(𝒞)`, `δ̄_LF` have the bounds of `eq:nonvanishing-quantities`.

The order of the constants is that of [WL] `app:constants`: the threshold holds the lower bounds of
the estimates on the constants which are chosen large (the rate `κ`, the block size, and `A₀`, `A₁`,
`C^α_0` of stage 6) and, in terms of the block size, on the radii of the regular terms, by numbers
which are not yet defined in Lean; all the constants before `γ` are given beyond it, and `γ_♯¹` is
chosen after them (`sec:cauchy-proof`: `γ_♯(c)` is the least of the
requirements on the representations).  Why the statement can be made of every construction with the
two properties, and where it asserts more than [WL], is in the module docstring: the conditions on
the constants of the terms which are debts of `WLConstantConditions` are not assumed,
and `HasDensities` does not state the values of the regular sums (`thm:densities`(iii),
`eq:balaban-theorem-two`), which `prop:large-field-weight` uses: the proof has to derive them from
the run, until they are a clause of `HasDensities`.

The labelled terms are those of the run: their indices, masses, labels (Core `def:label`) and
normalised dressed loops are those of the densities of the run of the target
(`TubeSetting.stoppingTermsOfRun`).  Existential are the objects of the form of the loop on `ℓ₀`
which are not yet defined (`TubeSetting.StoppingTermsData`: `E_const`, the leading words and the sum
over the families).

Proved from its three parts (`Proof/StoppingTermSteps.lean`), with the constants `C_P = 2`, `C_w`
and `B_h = 2 C_w + 4` of the large-field weights (`LargeFieldConstants.ofWeightConstant`):
`eq:two-integrals`, `lem:term-bound` with the leading words, and `prop:large-field-weight`
(`ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasStoppingTermEstimates`).

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`.

The main theorem does not use this statement, but the form with a summed loop
(`exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`). -/
theorem exists_eventually_hasStoppingTermEstimates_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasStoppingTermEstimates Λstar) := by
  -- The three parts of the estimates (`Proof/StoppingTermSteps.lean`), beyond the supremum of their
  -- thresholds and below the least of their bounds `γ_♯`; the weight of the large-field terms with
  -- the coefficient `B_h = 2 C_w + 4` of the constant `C_w` of the bounds of the terms.
  have := hsimple.neZero
  have h := ((exists_eventually_hasStoppingValue_of_hasDensities G hsimple L
    ).forallFixedNumbersBeyond.and
    (exists_eventually_hasStoppingTermBounds_of_hasDensities G hsimple Λstar L hΛ hL)).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)
  exact h.mono fun P T C eMc O Hc K p _ ⟨⟨hv, Cw, hCw, hB⟩, hC⟩ ↦
    (((hv.mono_left fun _ h ↦ ⟨_, h.1⟩).and hB).and (hC (2 * Cw + 4) (by linarith))).mono
      fun _ _ ⟨⟨hv, hB⟩, hC⟩ ↦ hv.hasStoppingTermEstimates (.ofWeightConstant Cw hCw) hB hC

/-- **A construction of [WL] with the densities of the Core has the bounds on two runs** ([WL]
§9–§11: `thm:walk-difference`, `lem:matched-decomposition`, `cor:unmatched-old`,
`thm:lf-comparison`, `prop:stopping-shells`, `eq:coupling-differences`, the matched pairs and the
bound of the constants of `sec:cauchy-proof`).  For a simple group, every `Λ_* ≥ 2` and every odd
`L ≥ L₀(Λ_*)` there is a threshold `Θ` on the constants (`WLThresholds`), a function of the log
radius and the numbers of `thm:minimiser`, such that at the settings `P` of the construction
(`ZeroCouplingSetting.wlRegime`), for all constants `T` of the terms, `C` with the stage 0
inequalities, `M_c`, `O`, `Hc` and `K` of the construction which satisfy the conditions of [WL]
`app:conditions` (`WLConstantConditions`) and are beyond the threshold of `P`
(`WLThresholds.Admits`), there is a bound `γ_♯¹` such that for every small `γ > 0`, every
construction of [WL] at `P` with these constants at `γ`
(`ZeroCouplingSetting.WLConstruction.HasConstants`), with a bound `γ_♯ ≤ γ_♯¹` on the coupling of
the stopping scale and with the densities of the Core at `K`
(`ZeroCouplingSetting.WLConstruction.HasDensities`) has the matched labelled terms of the two runs
`W_K(𝒞)`, `W_{K+1}(𝒞)` for `K` large with the bounds of [WL] §9–§11 by the sequence `a_K` of
`eq:cauchy-sequence` (`RGConstruction.HasTwoRunTermBounds`).

The order of the constants and the relation to [WL] are as for
`exists_eventually_hasStoppingTermEstimates_of_hasDensities` (see the module docstring).  Of the
conditions of `app:conditions` for the comparison of two cutoffs, `e^{-2κ} S' ≤ 1/2` is a field of
`WLConstantConditions`, `κ ≥ κ_Δ` and the lower bounds on the block size belong to the threshold,
and so does `C₂₀ e^{-δ₆ M / 2} ≤ θ_Δ 𝗆` of the Supplement (`lem:scale-constituents`), as a lower
bound of the radii `𝗆 = min {ᾱ₀, ᾱ₁}` in terms of the block size; (T1) (`eq:t-one`) bounds `ε^f`,
which is met by the coupling.  The condition `C_ct M ᾱ₀ ≤ θ_Δ / 4` there is an upper bound of
the radius `ᾱ₀` of the terms in terms of the block size (the radius of the cubes of Core
`eq:localised-radii` is `2 ᾱ₀` at the pairs of the new terms, Core `thm:small-field-step`), by
numbers which are not defined in Lean; it holds beyond a threshold of the block size, since the
radii are values of Core `thm:small-field-step`
(`WLConstantConditions.exists_wlThresholds_mul_ᾱ₀_le`), and belongs to the threshold.  The upper
bounds to which [WL] reduces the radii at stage 4 are not yet stated and not assumed (a debt of
`WLConstantConditions`).  The densities are those of a Core run (`TubeSetting.IsHistoryCoreRun`),
which does not state that the regular terms are independent of the torus (`thm:densities`(ii),
`lem:infinite-volume`(ii)). Of this the statement assumes the comparison of the coefficients `β^c`
of the two runs (`HasComparableCoefficients`, below), which the source proves.

In the conclusion, the terms of two runs are not tied to the densities: the young pairs are defined
from the labels of run A (`TwoRunTerms.IsYoung`), but the labels and the matchings, tied to the
labels at the shared scales, are data.  For the odd `L ≥ 2^52` of this statement every pair of
numbers has a presentation by one term in each run (`TwoRunTerms`), so that the conclusion is
equivalent to `RGConstruction.HasTwoRunBounds` (eventually `|W_K| ≤ C` and
`|W_{K+1} - W_K| ≤ 2 C a_K`).

Proved with the terms of the runs of the construction
(`ZeroCouplingSetting.WLConstruction.stoppingTerms`, `stoppingTermsSucc`) from the three parts of
the estimates at the stopping step (`Proof/StoppingTermSteps.lean`: `eq:two-integrals`,
`lem:term-bound`, `prop:large-field-weight`) and two parts on the two runs
(`Proof/TwoRunTermSteps.lean`: `lem:matched-decomposition`, and `thm:lf-comparison` with
`prop:stopping-shells`), by
`ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`, and
the radii at the reference couplings which two runs share
(`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`; [WL] `lem:shared-parameters`(i), Core
`def:step-regions`(vi), `eq:a-star`, `lem:collection-depth`, `sec:constants`), in the order of
`ForallFixedNumbersBeyond`. Only the comparison of the two runs uses the radii, and the comparison
of the coefficients `β^c` at adjacent cutoffs
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`; Supplement `eq:affine-two-runs`),
which is assumed too, with any constants fixed before `γ_♯`.

The main theorem does not use this statement, but the form with a summed loop
(`exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`). -/
theorem exists_eventually_hasTwoRunTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∀ cβ : CoefficientComparisonConstants T, P.ForallWLConstructionsBelow T C eMc O Hc
        (·.HasTwoRunPremise K p cβ)
        (·.rg.HasTwoRunTermBounds Λstar) := by
  -- The three parts of the estimates at the stopping step (`Proof/StoppingTermSteps.lean`) and the
  -- two parts on the two runs (`Proof/TwoRunTermSteps.lean`), beyond the supremum of their
  -- thresholds and below the least of their bounds `γ_♯`; the weight of the large-field terms with
  -- the coefficient `B_h = 2 C_w + 4` of the constant `C_w` of the bounds of the terms.
  have := hsimple.neZero
  have h := ((((exists_eventually_hasStoppingValue_of_hasDensities G hsimple L).and
    (exists_eventually_hasMatchedTerms_of_hasDensities G hsimple Λstar L)
    ).forallFixedNumbersBeyond.and
    (exists_eventually_hasStoppingTermBounds_of_hasDensities G hsimple Λstar L hΛ hL)).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).and
    (exists_eventually_hasPairBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL)
  exact h.mono fun P T C eMc O Hc K p _ ⟨⟨⟨⟨hv, hM⟩, Cw, hCw, hB⟩, hC⟩, hP⟩ cβ ↦
    ((((hv.and hM).mono_left fun _ h ↦ ⟨_, h.1⟩).and hB).and (hC (2 * Cw + 4) (by linarith))
      |>.mono_left fun _ h ↦ h.hasDensities_hasFixedNumbers).and (hP cβ) |>.mono
      fun _ _ ⟨⟨⟨⟨hv, hM⟩, hB⟩, hC⟩, hP⟩ ↦
        hv.hasTwoRunTermBounds (.ofWeightConstant Cw hCw) hB hC hM hP

/-- **The construction of [WL] with its labelled terms at the stopping step and its two runs.** For
a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at the settings `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms (`TermConstants`, [WL]
Appendix A, stage 4) such that for every `C_W ≥ 0` of the one-loop window of the coefficients at
zero coupling of `P` one can fix `C` with this `C_W` and the stage 0 inequalities ([WL]
`app:constants`, stages 0 and 6). For every small `γ > 0` there are coefficients `β^c`, run data `𝔇`
and an RG construction of [WL] with these data (`RGConstruction.IsWLConstruction`,
`ZeroCouplingSetting.ExistsWLConstruction`) and the estimates below. Its existence alone is
`exists_isWLConstruction_of_window`.  This is the statement
`exists_isWLConstruction_stoppingEstimates_of_window` with, in the place of the estimates at the
stopping step (`RGConstruction.HasStoppingEstimates`), the estimates with the labelled terms of the
density `ϱ_{K'}` of the run of the construction, in the form of the source
(`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`,
`exists_eventually_hasStoppingTermEstimates_of_hasDensities`); and, in the place of the bounds on
two runs (`RGConstruction.HasTwoRunBounds`), the matched labelled terms of the two runs `W_K(𝒞)`,
`W_{K+1}(𝒞)` for `K` large with the bounds of [WL] §9–§11 by the sequence `a_K` of
`eq:cauchy-sequence` (`RGConstruction.HasTwoRunTermBounds`,
`exists_eventually_hasTwoRunTermBounds_of_hasDensities`).

Proved from the three statements of the module docstring: the two families of estimates hold for
`K_m` beyond a bound, and the existence gives a factor `K_m` beyond it; the construction
exists with the densities of the Core for every bound `γ_♯` below a bound `γ_♯⁰`, at constants with
the conditions of [WL] beyond the supremum of the two thresholds
(`exists_isWLConstruction_hasDensities_of_window`, `ForallFixedNumbersBeyond.and`), and so has the
two families of estimates for `γ_♯` below their bounds; the bound `γ_♯` of this statement is the
least of the three (`ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall`).

The main theorem does not use this statement (module docstring). -/
theorem exists_isWLConstruction_stoppingTermEstimates_of_window (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun w ↦
        w.HasStoppingTermEstimates Λstar ∧ w.rg.HasTwoRunTermBounds Λstar := by
  have := hsimple.neZero
  -- the two families of estimates for `K_m` large; the factor `K_m`, large enough for both, with
  -- the construction beyond every threshold; the threshold of the estimates at this `K_m`
  obtain ⟨K₀, hest⟩ :=
    (exists_eventually_hasStoppingTermEstimates_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
      (exists_eventually_hasTwoRunTermBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL)
  obtain ⟨Km, hKm, hex⟩ :=
    exists_isWLConstruction_hasDensities_of_window G hsimple Λstar L hΛ hOdd hL K₀
  obtain ⟨Θ, hΘ⟩ := hest Km hKm
  filter_upwards [hex Θ, hΘ] with P ⟨T, hex⟩ hest
  refine ⟨T, fun CW hCW hwin ↦ ?_⟩
  obtain ⟨K, p, cβ, hp, hK⟩ := hex CW hCW hwin
  -- the estimates at the stopping step, then the bounds on two runs, below the least of the bounds
  have h := (hK.and_of_forall fun C hC eMc O Hc hc ↦
    (hest T C hC eMc O Hc K hc.1 hc.2 p hp).1.mono_left fun _ h ↦
      h.hasDensities_hasFixedNumbers).and_of_forall fun C hC eMc O Hc hc ↦
      (hest T C hC eMc O Hc K hc.1 hc.2 p hp).2 cβ |>.mono_left fun _ ↦ And.left
  exact h.existsWLConstruction.mono fun _ h ↦ ⟨h.1.2, h.2⟩

end WilsonLoop

end CoreLean
