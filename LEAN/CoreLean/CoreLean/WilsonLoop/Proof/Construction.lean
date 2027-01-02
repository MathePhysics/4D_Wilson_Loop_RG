module

public import CoreLean.WilsonLoop.Core.OneLoopWindow
public import CoreLean.WilsonLoop.Proof.Reduction
public import CoreLean.WilsonLoop.Proof.FlowData
public import CoreLean.WilsonLoop.Core.MovedPairAnalytic
public import CoreLean.WilsonLoop.Core.StepMoveFieldLocality
public import CoreLean.WilsonLoop.Proof.ReferenceGas
public import CoreLean.WilsonLoop.Proof.StepFactor
public import CoreLean.WilsonLoop.Proof.FlatHolonomy
public import CoreLean.WilsonLoop.Proof.RGInduction
public import CoreLean.WilsonLoop.Proof.SummedStoppingEstimates

/-!
# The RG construction of [WL] and its results

The statement about the construction from which [WL] Theorem 1.5 and its Nonvanishing proposition
are derived is `CoreLean.WilsonLoop.exists_isWLConstruction_stoppingEstimates_of_window`: the
construction of [WL] (`CoreLean.WilsonLoop.RGConstruction.IsWLConstruction`, `def:construction`)
with the estimates at the stopping step ([WL] §8,
`CoreLean.WilsonLoop.RGConstruction.HasStoppingEstimates`) and the bounds on two runs from which
[WL] §11.2 proves the comparison of two cutoffs
(`CoreLean.WilsonLoop.RGConstruction.HasTwoRunBounds`).  It is proved here from the existence of the
construction and its estimates, which remain to be proved (below); the estimates read the labelled
terms of the run with a summed loop (`Proof/SummedStoppingEstimates.lean`).  This file derives from
it `CoreLean.WilsonLoop.exists_isWLConstruction_uniformBound_of_window`, the construction with the
uniform bound ([WL] `thm:uniform-bound`), the comparison of two cutoffs ([WL] `thm:cauchy`) and the
nonvanishing ([WL] `prop:nonvanishing`).  These are three of the four results of [WL] on which
Theorem 1.5 and the Nonvanishing proposition rest; the fourth, the coupling flow
([WL] `thm:coupling-flow`), is not part of the remaining statement: it is **proved** for every
construction of [WL] (`CoreLean.WilsonLoop.RGConstruction.IsWLConstruction.couplingFlow`) from its
defining identities (the running couplings are the flow of the coefficients
`β_{k+1} + β^c_{k+1}`, and their inverse squares form histories of the tube of the target).  The
statements are phrased with `CoreLean.WilsonLoop.ZeroCouplingSetting.ExistsWLConstruction`, so
that each follows from the previous one by `ZeroCouplingSetting.ExistsWLConstruction.mono`.

The coefficients `b_{k+1}` at zero coupling are the defined `CoreLean.WilsonLoop.zeroCouplingCoeff`
(`Core/ZeroCoupling.lean`), and their window ([WL] `thm:one-loop-window`) is the theorem
`CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le` about them
(`Core/OneLoopWindow.lean`), which gives the constant `C_W` with which the remaining statement is
applied.

`CoreLean.WilsonLoop.boundAndLimit` follows by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.

## The statements which remain

The statement has two parts of different kinds: the existence of the construction of [WL], and
its estimates.  `RGConstruction.IsWLConstruction` states the identities by which [WL] defines its
construction, but it does not determine the coefficients `β^c` of the second family: of them it
pins the causality, the continuity and the bound `C₉ C_δ E^c_0 ĝ^{κ₀-4}`, which `β^c ≡ 0`
satisfies (ledger #2114).  What the estimates of [WL] §5–§11 use of `β^c` and of the run beyond
these identities is that the densities are those of the Core, with the coefficients of
the construction ([WL] `thm:densities`, `lem:infinite-volume`(i)); this is the property
`ZeroCouplingSetting.WLConstruction.HasDensities` (`Proof/RunDensities.lean`): every history has a
run of Core `thm:inductive` with the joint laws of the construction's run.  It makes `β^c` a
coefficient of the second families of these Core runs.  With it, with the conditions of [WL]
`app:conditions` which are explicit in the constants (`WLConstantConditions`,
`Proof/ConstantConditions.lean`) and with thresholds for the lower bounds by numbers which are not
yet defined (`WLThresholds`, `Proof/ConstantThresholds.lean`), the two parts are stated apart, in
the order of [WL] `app:constants`:

* `exists_isWLConstruction_hasDensities_of_window` (`Proof/RGExistence.lean`): the construction of
  [WL] exists, with the densities of the Core, for every small bound `γ_♯`, at constants with the
  conditions beyond any given threshold, and with the numbers `K_m`, beyond any given bound, and
  `a_⋆` of the run data fixed before `γ`;
* `exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`
  (`Proof/SummedStoppingEstimates.lean`): there is a threshold such that every construction of [WL]
  with the densities of the Core, at constants with the conditions beyond it and with these two
  numbers fixed (`ForallFixedNumbersBeyond`), has the estimates of [WL] §8 at the stopping step and
  the bounds of [WL] §9–§11 on two runs.  It is proved from its parts: `eq:two-integrals` and
  `prop:large-field-weight` (`Proof/StoppingTermSteps.lean`); `lem:term-bound` with a summed loop in
  the place of the carried loop, from the summed loops of Supplement `S-prop:ensemble-operation`
  (`ParameterConstants.TubeSetting.exists_summedLoopFor`, `Proof/CanonicalLoops.lean`); and
  `lem:matched-decomposition` with the pair bounds of `thm:lf-comparison`, `prop:stopping-shells`
  and `sec:cauchy-proof` (`Proof/TwoRunTermSteps.lean`). To remove old components, the pair bounds
  use the integrated form of `lem:term-bound` for each history, from the same summed families
  (`exists_eventually_hasHistoryNumeratorBounds_of_hasDensities`).

The same estimates with the bounds of `lem:term-bound` for the carried loop itself are
`exists_eventually_hasStoppingTermEstimates_of_hasDensities` and
`exists_eventually_hasTwoRunTermBounds_of_hasDensities` (`Proof/RGInduction.lean`); the theorems
here do not use them.

The estimates are not stated for a construction chosen by `Classical.choice` from the existence,
of which nothing could be proved, but for every construction with the two properties; where this
asserts more than [WL] proves (the conditions of `app:conditions` which are not yet stated, the
clauses of `thm:densities` which `HasDensities` does not yet state, the free numbers of the run
data) is recorded in the module docstring of `Proof/RGInduction.lean`.

## Implementation notes: the target proof tree

In [WL] the statement `CoreLean.WilsonLoop.exists_isWLConstruction_uniformBound_of_window` is the
end of §3.2–§12; the part
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingEstimates_of_window` which remains is the
end of §3.2–§11, for the construction of `def:construction`.  The proof goes through the following
results, in this order.  Each becomes a named theorem about the defined
construction once the objects it speaks of are defined; the Lean which exists for it is named (in
`WilsonLoop/Core`, `WilsonLoop/Proof`, `WilsonLoop/Cluster`).

1. *The definitions*; no node below can be stated faithfully before them.
   * The densities `ϱ^h_n` of a history `h` of the tube (`def:construction`, `eq:history-factor`:
     `ϱ^h_{j+1} = 𝐑 F_{j+1} T ϱ^h_j` on the tori of `𝔗_∞`).  Lean: the class `Density`,
     `Density.IsDensity`; `ϱ₀` (`Density.initial`, `Density.isDensity_initial`); the operation `𝐑`
     (`Density.rOperation`, `Density.rCoreMeanOn`; Core `lem:r-integrals` at a term,
     `Label.sum_mass_rComponentsTerm`); the identity of the step
     (`HistoryTests.integral_labelTest_eq_sum_step`, Core `thm:step-identity`) and the new term of
     a region (`CoreTerm.stepTerm`, Core `lem:step-term`); the factor `F_{j+1}`
     (`CoreTerm.historyFactor`, `Density.mulFactor`).  Not yet defined: the step on a density with
     its two families of regular terms (Core `thm:step-density`), hence the densities of the
     histories.
   * `β_{k+1}(h)`, `β^c_{k+1}(h)` (`eq:beta-definition`, `eq:beta-split`): the limits along `𝔗_∞`
     of the polarisation coefficients of the two families of the step `k + 1`.  Lean:
     `polarisationBeta`, `Scales.torusChain`, and the part at zero coupling, `zeroCouplingCoeff`
     with its limit `exists_tendsto_zeroCouplingMoment`.  Not yet defined: the families of the
     step.
   * `μ`, `ζ` (`def:step-factor`, `eq:line-coefficient`, `eq:corner-coefficient`,
     `def:r-coefficients`): the sums of the cluster weights of the line and bent-path gases of the
     reference term, which do not depend on the torus or the term (`lem:coefficients`(iii)).
     Lean: the coefficients of a step and its step factor, `StepCoefficients` with
     `StepCoefficients.logStepFactor` (`eq:step-factor`), their normalisation
     (`RGConstruction.HasStepCoefficients.sum_logStepFactor_eq_logKappa`, `eq:mass-and-corner`),
     the step
     coefficients of the gases of a step, `StepCoefficients.ofGases`, and the `𝐑`-steps,
     `DepthConstants.IsRStep`; `ClusterGas`, the coefficients `ClusterGas.lineCoeff`,
     `ClusterGas.meanLineCoeff` (`def:r-coefficients`) and `ClusterGas.cornerCoeff`, with their
     bounds `ClusterGas.norm_lineCoeff_le`, `ClusterGas.norm_meanLineCoeff_le`
     (`lem:coefficients`(i)) and `ClusterGas.norm_cornerCoeff_le` (`lem:coefficients`(ii)); for
     the line and bent-path gases as limits along the tori,
     `StepReferenceGases.lineCoefficient_spec` and
     `StepReferenceGases.cornerCoefficient_spec_of_rootMatch` (`lem:coefficients`(i), (ii)).
     For gases agreeing on whole rays, `StepReferenceGases.cornerCoefficient_spec` gives
     the same corner bound. The groups of the step and their values `c_𝒢` at the reference
     data (`def:groups-of-step`, `def:dressed-loop`(iii)) remain to be defined.
2. `thm:densities` (Core `thm:inductive`), through `prop:construction-admissible`: the densities of
   every history are densities of the order `n` of the Core.  Lean: nothing beyond item 1.
3. `lem:infinite-volume` and `prop:coefficients`: the limits `β`, `β^c` exist and do not depend on
   the torus, `|β + β^c - b| ≤ δ'`, and `β + β^c` is continuous on `H_k`.  These are the fields
   `FlowData.abs_β_sub_le` and `FlowData.continuousOn_β` of the `FlowData` through which the
   construction is to be exhibited (`FlowData.isWLConstruction_rgConstructionOfSteps`); the
   coupling flow of the construction follows from its identities
   (`RGConstruction.IsWLConstruction.couplingFlow`, proved).  For the first family, (i) is Core
   `thm:fluctuation-integral` with Core `prop:polarisation`(i).  Lean: `FluctuationData`, the
   Mayer expansion and the activities `𝖧(Z)` (`Core/FluctuationActivities.lean`,
   `Core/ConditionedActivities.lean`),
   `IsActivitySetting.norm_activity_pairSum_le` (Core `lem:activity-sum`),
   `IsActivitySetting.norm_activity_pairSum_le_marked` (Core `lem:marked-activity`),
   `IsActivityTermConstants.norm_activity_paramTerm_le_marked_odd` (Core `lem:odd-factors`),
   `Cubes.polymerLog` with `CubeGrid.polymer_logarithm`, and `Core/VacuumBound.lean`
   (Core `lem:fluctuation-kp`).  For the second family, (i) is Core `thm:collected-step`(i).
4. `thm:inductive-step` and `cor:dressed-every-step`: the ensemble is dressed (`def:dressed-loop`)
   at every step `k ≤ K'`, and `eq:numerator-integral` holds.  Inside: `prop:step-identity`;
   `lem:word-expansion` (`sec:localisation-expansion`), with Lean
   `HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong` (the
   word at the configuration of integration; the moved pairs lie in the domains of the insertions
   by the hypothesis `CovariantInsertionFamily.MovedPairsMemDomains`),
   `CovariantInsertionFamily.word_eq_sum_of_move_eq_smul`, `familyLoopsWord_apply_one_eq_sum`, the
   groups `InsertionGroup` and their tensors `IsArcFamily.groupTensor`, and the locality of the
   field `B'(A)`, `HistoryTests.stepMoveField_apply_congr`; `prop:marked-polymers`, from Core
   `lem:marked-expansion` with tensor values
   (`IsFluctuationIdentitySetting.inv_vacuumIntegral_smul_integral_eq_sum_piTensorProduct`);
   `def:groups-of-step`, `prop:regrouping`, `thm:size-bound`, `sec:small-field-map`, and the
   large-field steps.  The two integrals `eq:two-integrals`, `eq:numerator-integral` as identities
   of measures are `expect_eq_numerator_div` and `expect_eq_renormPow_div`.
5. `thm:flat-part`, `prop:r-flat-part`, `cor:remainder-sum`: the flat part of a step and the
   normalisation by the step factors.
6. `thm:stopping-identity`: `W_K = Σ_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` over the terms at the stopping step `K'`, a
   convex combination (from items 2, 4 and 5).  Lean: the weights of an expansion of a measure into
   terms sum to one, `TermExpansion.hasSum_weight`, and the expectation is their convex
   combination of the term expectations, `TermExpansion.hasSum_weight_smul_expect` (**proved**;
   the route does not use it, `stoppingAttachments` cites it).  In the remaining statement the
   identity is the field `StoppingTerms.eq_tsum` of the labelled terms of the run, **proved** for
   them (`TubeSetting.stoppingTerms`, used in
   `ZeroCouplingSetting.WLConstruction.StoppingTermEstimates`), whose number is `W_K(𝒞)`
   (**proved**, `ZeroCouplingSetting.WLConstruction.hasStoppingValue`); the convex combination
   read off from them is `StoppingTerms.toStoppingCombination` (**proved**).
7. `thm:uniform-bound` with `eq:remainder-bound`, from `cor:background-stopping`, `lem:term-bound`
   and `prop:large-field-weight`.  Lean: its last step, `eq:uniform-bound-split`, is
   `TermExpansion.norm_tsum_weight_smul_le` (from `norm_tsum_weights_le`); `lem:term-bound` and
   `prop:large-field-weight` are the predicates `StoppingTerms.TermBound` and
   `StoppingTerms.LargeFieldWeight` of the remaining statement, from which the bound of the terms
   is `StoppingTerms.norm_le` (**proved**), and the theorem from the estimates of the stopping
   step is `RGConstruction.HasStoppingEstimates.uniformBound` (**proved**); the conclusion is
   `RGConstruction.UniformBound`.  The components of the terms, their history volumes
   (`eq:history-quantities`) and their attached weights (`eq:attached-weight`) are defined from
   the labels of the terms (`Label.historyVolume`, `StoppingTerms.attachedWeight`); costs of at most
   `w L⁴ (M R_n)⁴` per cube of side `M R_n` add at most `w V` to the exponent, with the total
   history volume `V = Σ_X P(X)`, `Label.attachedExponent_le_mul_historyVolume` (**proved**,
   `Proof/HistoryVolume.lean`), which gives the local terms of the exponent on the terms with
   large fields, `DressedLoopForm.IsDressed.re_exponent_le_add_mul_historyVolume` (**proved**,
   `Proof/LargeFieldTermBound.lean`).
8. `thm:cauchy` (`RGConstruction.CutoffComparison`; in the remaining statement, the matched
   labelled terms of two runs `RGConstruction.HasTwoRunTermBounds` from which it follows), by two
   runs on common lattices
   (`sec:two-runs`): `thm:walk-difference`; the matched decomposition of the terms of the two
   runs, `lem:matched-decomposition`, from which the unmatched terms and the old pairs are removed
   by `lem:old-component` and `cor:unmatched-old`; on the young pairs, the shells of the soft test
   functions, `lem:soft-shells` with `cor:tested-quantities` (from `prop:minimiser-distance`), the
   comparison of the densities, `thm:lf-comparison` (`eq:lf-comparison`, from Supplement
   `S-prop:two-run-stopping` at the scales of Supplement `S-def:close-densities`), and the
   stopping-scale shells, `prop:stopping-shells`; the differences of the couplings,
   `eq:coupling-differences` and `eq:recursion-solution` (Supplement `S-lem:affine-two-runs`,
   `S-lem:young-constants`); the leading and the stopped words, `eq:leading-word-difference` and
   Supplement `S-prop:dressed-loops-two-runs`; and the physical quotient of §11.2 with
   `eq:constant-swap`.  Lean: the two runs with their matching are `TwoRunTerms`, with the
   predicates `StoppingTerms.TrivialPairBound` and `StoppingTerms.Matching.YoungPairBound`
   separating the trivial pair from the other young pairs of `sec:cauchy-proof`. Their bounds
   `TwoRunTermBounds` are the conclusion of the remaining statement. The estimate
   `lem:old-component` is
   `StoppingTerms.summable_and_tsum_indicator_norm_le`, the count of `cor:unmatched-old` in each
   run (the history volume of a component is at least the number of the scales from its birth
   scale on) is `Label.sub_birthScale_le_historyVolume` with its forms
   `Label.sub_le_historyVolume_of_birthScale_le` and `Label.exists_add_two_le_historyVolume`, and
   with the matched labels at the shared scales (`Label.AgreeShifted`) it gives the bounds `m + 1`
   and `K' + 1` (`TwoRunTerms.exists_le_historyVolume_of_not_isYoung`,
   `TwoRunTerms.exists_le_historyVolume_of_notMem_range`); the two-run bound of §11.2 with
   `cor:unmatched-old` is `TwoRunTerms.abs_sub_add_norm_sub_le`, the physical quotient is
   `TwoRunTerms.toPhysicalQuotient`, the bounds on two runs follow by
   `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`, and the last step, the physical quotient
   with `eq:constant-swap` and the summability of `eq:cauchy-sequence`, is
   `RGConstruction.HasTwoRunBounds.cutoffComparison` (**all proved**, at the scales
   `ComparisonScales`); none of the other nodes.
9. `prop:nonvanishing` (`Nonvanishing`), from items 5–7, `eq:remainder-bound` and
   `lem:flat-holonomy` (`LatticeBox.norm_character_hol_sub_one_le`, proved).  The proof from the
   estimates of the stopping step, with `eq:trivial-term-from-below`
   (`StoppingTerms.le_norm_value_trivialTerm`, from `StoppingTerms.LeadingWordBound`),
   `eq:nonvanishing-lower` (`le_norm_tsum_weights`),
   `eq:nonvanishing-function` (`RGConstruction.StoppingEstimates.lengthBound`) and
   `eq:nonvanishing-number`, is `RGConstruction.HasStoppingEstimates.nonvanishing` (**proved**).

## The branches

The tree splits into the following sub-trees.

* **(β) The coefficients of the flow** ([WL] §3.2–§4: `def:construction`, `eq:history-factor`,
  `eq:beta-definition`, `eq:beta-split`, `thm:densities`, `prop:construction-admissible`,
  `lem:infinite-volume`, `prop:coefficients`).  There are two routes.
  - *The first family alone*: Core `thm:small-field-step` (Core `eq:step-family`) in the torus
    setting with trivial data, and Core `thm:fluctuation-integral`, whose family `𝖤` is the
    polymer logarithm of the activities (Core `lem:activity-sum`, Core `lem:marked-activity`,
    Core `lem:odd-factors`, Core `cor:step-kp`, Core `lem:fluctuation-kp`).  It is built on Core
    `def:old-terms` and the potentials of Core `prop:localised-action`; the part `𝖤^d` of the
    families of order zero (Core `lem:determinant-polymers`) uses the walk expansions of the unit
    lattice.
  - *Both families*: the step on a density (Core `thm:step-density`), with the action `𝒩` of a
    step (Core `def:component-weight`, `prop:inner-background`), the operation `𝐑`
    (Core `thm:r-operation`), the densities of the histories, then `β` and `β^c`
    (Core `thm:collected-step` for `β^c`).
* **(D) The dressed loops at every step** ([WL] §5–§6: `eq:numerator-integral`, `def:dressed-loop`,
  `thm:inductive-step`, `cor:dressed-every-step`; inside them `prop:step-identity`,
  `lem:word-expansion`, `prop:marked-polymers`, `def:groups-of-step`, `prop:regrouping`,
  `thm:size-bound`, `sec:small-field-map`, and the large-field steps of `sec:new-region` to
  `sec:large-field-step`).
* **(F) The flat part and the step factors** ([WL] §7: `sec:reference-gas`,
  `prop:torus-consistency`, `eq:line-coefficient`, `eq:corner-coefficient`, `lem:coefficients`,
  `def:r-coefficients`, `def:step-factor`, `thm:flat-part`, `prop:r-flat-part`,
  `cor:remainder-sum`).  The gases are generic; their instance needs the groups of (D).
* **(U) The stopping identity and the uniform bound** ([WL] §8: `thm:stopping-identity`,
  `cor:background-stopping`, `prop:large-field-weight`, `lem:term-bound`, `thm:uniform-bound`),
  on (β), (D) and (F).
* **(C) The comparison of two cutoffs** ([WL] §9–§11: `thm:walk-difference`,
  `lem:matched-decomposition`, `lem:old-component`, `cor:unmatched-old`, `lem:soft-shells`,
  `prop:minimiser-distance`, `cor:tested-quantities`, `thm:lf-comparison` (`eq:lf-comparison`),
  `prop:stopping-shells`, `eq:coupling-differences`, `eq:recursion-solution`,
  `eq:leading-word-difference`, `eq:constant-swap`, `thm:cauchy`; Supplement
  `S-def:close-densities`, `S-lem:affine-two-runs`, `S-lem:young-constants`,
  `S-prop:two-run-stopping`, `S-prop:dressed-loops-two-runs`), on (U) for two runs.  Its last
  steps, from the matched labelled terms to `thm:cauchy` through `lem:old-component`, are
  `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds` and
  `RGConstruction.HasTwoRunBounds.cutoffComparison`; the other nodes give the fields of
  `TwoRunTerms` and `TwoRunTermBounds`.
* **(N) The nonvanishing** ([WL] §12: `prop:nonvanishing`, from `thm:stopping-identity`,
  `eq:remainder-bound` and `lem:flat-holonomy`), on (U).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The estimates at the stopping step and the bounds on two runs.**  The statement
`exists_isWLConstruction_uniformBound_of_window` with, in the place of the uniform bound ([WL]
`thm:uniform-bound`) and the nonvanishing ([WL] `prop:nonvanishing`), the estimates at the
stopping step from which [WL] proves them (`RGConstruction.HasStoppingEstimates`): at every
torus size and level with `m_T + q ≥ 1`, the stopping identity `W_K(𝒞) = ∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ`
(`thm:stopping-identity`) with the bounds of `lem:term-bound` and `prop:large-field-weight`,
the lower bound `eq:trivial-term-from-below` of the term `ℓ₀`, and the bounds
`eq:nonvanishing-quantities` of `B_E(𝒞)` and `I_*(𝒞)` by rates which tend to zero with the
coupling; and, in the place of the comparison of two cutoffs ([WL] `thm:cauchy`), the bounds on
two runs of [WL] §11.2 (`RGConstruction.HasTwoRunBounds`), which carry the sequence `a_K` of
`eq:cauchy-sequence`.  The uniform bound, the comparison and the nonvanishing follow
(`RGConstruction.HasStoppingEstimates.uniformBound`,
`RGConstruction.HasTwoRunBounds.cutoffComparison`,
`RGConstruction.HasStoppingEstimates.nonvanishing`), which proves
`exists_isWLConstruction_uniformBound_of_window`.

It is proved from the existence of the construction with the densities of the Core
(`exists_isWLConstruction_hasDensities_of_window`) and the estimates of every such construction with
the labelled terms of its run and a summed loop on them ([WL] `thm:stopping-identity`,
`lem:term-bound`, `prop:large-field-weight`; Supplement `S-prop:ensemble-operation`;
`exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`,
`Proof/SummedStoppingEstimates.lean`), where
`ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasStoppingEstimates_of_summed` proves
`eq:trivial-term-from-below`; the matched labelled terms of two runs (`TwoRunTerms`) give the bounds
by `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`, which proves `lem:old-component`.  The
statement with the bounds of the carried loop itself,
`exists_isWLConstruction_stoppingTermEstimates_of_window` (`Proof/RGInduction.lean`), is not used.
The proof goes through [WL] §3.2–§11, along the target proof tree of the module docstring,
"Implementation notes: the target proof tree". -/
theorem exists_isWLConstruction_stoppingEstimates_of_window (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun w ↦
        w.rg.HasStoppingEstimates Λstar ∧ w.rg.HasTwoRunBounds Λstar := by
  have := hsimple.neZero
  -- the estimates for `K_m` beyond a bound `K₀`; the construction at such a `K_m`, beyond the
  -- threshold of the estimates at it
  obtain ⟨K₀, hest⟩ := exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities G
    hsimple Λstar L hΛ hOdd hL
  obtain ⟨Km, hKm, hex⟩ :=
    exists_isWLConstruction_hasDensities_of_window G hsimple Λstar L hΛ hOdd hL K₀
  obtain ⟨Θ, hΘ⟩ := hest Km hKm
  filter_upwards [hex Θ, hΘ] with P ⟨T, hex⟩ hest
  refine ⟨T, fun CW hCW hwin ↦ ?_⟩
  obtain ⟨K, p, cβ, hp, hK⟩ := hex CW hCW hwin
  -- the estimates with the summed loops, below the least of the bounds of `γ_♯`
  have h := hK.and_of_forall fun C hC eMc O Hc hc ↦ hest T C hC eMc O Hc K hc.1 hc.2 p hp cβ
  exact h.existsWLConstruction.mono fun _ h ↦ ⟨h.2.1, h.2.2.hasTwoRunBounds⟩

/-- **The construction of [WL] and its results** (named after the first of its three conclusions,
the uniform bound, the comparison of two cutoffs and the nonvanishing).  For a simple group,
`Λ_* ≥ 2` and every odd blocking factor `L ≥ L₀(Λ_*) = max(2^52, 4 Λ_*² L₀^×)` ([WL]
`eq:blocking-factor-condition`, `blockingThreshold`), at the settings `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms (`TermConstants`, [WL]
Appendix A, stage 4) such that for every number `C_W ≥ 0` of the one-loop window of the
coefficients `b_{k+1}` at zero coupling of `P` (`zeroCouplingCoeff`, [WL] `eq:beta-split`,
`thm:one-loop-window`), one can fix `C` with this `C_W` before choosing `γ` ([WL] `app:constants`,
stage 6, `eq:flow-gamma`). For every small `γ > 0` there are coefficients `β^c` of the second
family, run data `𝔇` of the tubes, and an RG construction which
is the construction of [WL] with these data (`RGConstruction.IsWLConstruction`) and has the
uniform bound ([WL] `thm:uniform-bound`), the comparison of two cutoffs ([WL] `thm:cauchy`), and
the nonvanishing ([WL] `prop:nonvanishing`).
The coupling flow [WL] `thm:coupling-flow` is not part of this statement: it is proved for every
construction of [WL] (`RGConstruction.IsWLConstruction.couplingFlow`).

**What the construction pins.**  Its constants, level threshold and stopping index are those of
[WL] (`def:stopping-index`, `eq:level-threshold`), with `A = 2 c ln L`; its running couplings are
the flow of `β_{k+1} + β^c_{k+1}` from the bare coupling and end at `ḡ`, with `β_{k+1}` defined
from `P` ([WL] `eq:beta-definition`, `ZeroCouplingSetting.historyStepBeta`); and its step factors
`κ_j(C, χ)` are those recovered from the conditional words of the run ([WL] `eq:recover-step`),
which determine the coefficients `μ`, `ζ` of the normalisation up to a gauge freedom which the
normalisation does not see, on every loop of the ensembles of `thm:main`
(`RGConstruction.IsWLConstruction.isLevelChainLoopAt`).  The bound and the limit are therefore about
the normalisation of [WL], not about free coefficients, for which the bound and the limit can be
trivial (`CoreLean.WilsonLoop.boundOnly_trivial`).  Not yet pinned, each a debt: `β^c`, of which
only the causality, the continuity and the bound `C₉ C_δ E^c_0 ĝ^{κ₀-4}` are pinned, for
constants `T` of the terms chosen before `γ` ([WL] `app:constants`) whose `C₉`, `δ₄` and lower
bound of `E^c_0` are not formalised (ledger #2114, gated by #113), and the numbers of the run
data beyond those of `ParameterConstants.RunFamily.IsWLRun` and
`ParameterConstants.RunFamily.HasTermBounds`.

It follows from `exists_isWLConstruction_stoppingEstimates_of_window`, the estimates at the
stopping step from which [WL] §8 and §12 prove the uniform bound and the nonvanishing.  Its target
proof tree is in the module docstring, "Implementation notes: the target proof tree". -/
theorem exists_isWLConstruction_uniformBound_of_window (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun w ↦
        w.rg.UniformBound Λstar ∧ w.rg.CutoffComparison Λstar ∧ Nonvanishing w.rg Λstar := by
  have := hsimple.neZero
  filter_upwards [exists_isWLConstruction_stoppingEstimates_of_window G hsimple Λstar L hΛ hOdd hL]
    with P ⟨T, hP⟩
  exact ⟨T, fun CW hCW hW ↦ (hP CW hCW hW).mono fun _ h ↦
    ⟨h.1.uniformBound, h.2.cutoffComparison, h.1.nonvanishing⟩⟩

end WilsonLoop

end CoreLean
