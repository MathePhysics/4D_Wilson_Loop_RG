module

public import CoreLean.WilsonLoop.Proof.RGInductionImports
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.TwoRunTerms
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# The RG induction of [WL]: the construction with its labelled terms at the stopping step

This file holds the part of [WL] §3.2–§11 which is not yet formalised, in the form in which the
rest of the proof uses it:
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingTermEstimates_of_window`, the existence of the
construction of [WL] (`RGConstruction.IsWLConstruction`, `def:construction`) which has, at every
torus size and level, the labelled terms of its run at the stopping step with the estimates of
[WL] §8 (`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`: `thm:stopping-identity`,
`eq:two-integrals`, `lem:term-bound`,
`prop:large-field-weight`, the bound of the leading words of `prop:nonvanishing`,
`eq:nonvanishing-quantities`), and the matched labelled terms of two runs with the bounds of [WL]
§9–§11 (`RGConstruction.HasTwoRunTermBounds`: `lem:matched-decomposition`, `cor:unmatched-old`,
the matched pairs of `sec:cauchy-proof`, the bound of the constants).

From it, `CoreLean.WilsonLoop.exists_isWLConstruction_stoppingEstimates_of_window`
(`Proof/Construction.lean`) follows by
`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates.hasStoppingEstimates`, which reads
off the convex
combination of the stopping identity (`StoppingTerms.toStoppingCombination`) and proves the lower
bound of the term `ℓ₀`, [WL] `eq:trivial-term-from-below`
(`StoppingTerms.le_norm_value_trivialTerm`), and by
`RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`, which proves `lem:old-component` and the
physical quotient of the proof of `thm:cauchy` (`TwoRunTerms.toPhysicalQuotient`).

## Implementation notes: what remains in the statement

The statement is one theorem, not several, for the reason given in `Proof/Construction.lean` ("Why
there is one remaining statement and not two"): the construction of [WL] is characterised by its
defining identities (`RGConstruction.IsWLConstruction`), which do not yet determine the
coefficients `β^c` of the second family nor all the numbers of the run data, and the terms of
two runs are not tied to the densities, so that the results of [WL] about them can only be
asserted together of one choice of these data.  The labelled terms at the stopping step are those
of the run of the construction (`ZeroCouplingSetting.WLConstruction.stoppingTerms`); the objects of
the form of the loop on `ℓ₀` (`TubeSetting.StoppingTermsData`) are still existential.  The
statements of [WL] which remain inside it are, in the order of the target proof tree of
`Proof/Construction.lean`:

* (β) `thm:densities`, `prop:construction-admissible`, `lem:infinite-volume`,
  `prop:coefficients`: the coefficients `β^c` and the run data of the construction
  (`exists_isWLConstruction_of_window`, through `FlowData.isWLConstruction_rgConstructionOfSteps`);
* (D) `thm:inductive-step`, `cor:dressed-every-step`, with `eq:numerator-integral`;
* (F) `lem:coefficients`, `def:step-factor`, `thm:flat-part`, `prop:r-flat-part`,
  `cor:remainder-sum`: the step factors recovered from the run (`eq:recover-step`) and the bound
  `B_E(𝒞)`;
* (U) `thm:stopping-identity`, `eq:two-integrals`, `cor:background-stopping`, `lem:term-bound`,
  `prop:large-field-weight`, `eq:nonvanishing-quantities`: the value `W_K(𝒞)` of the identity of
  the run (proved under the hypothesis `HasRIntegralsSteps` of the run,
  `ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect`), the form of the loop on
  `ℓ₀`, and the predicates `StoppingTerms.TermBound`, `StoppingTerms.LargeFieldWeight`,
  `StoppingTerms.LeadingWordBound` (the derivations of `thm:uniform-bound`,
  `eq:trivial-term-from-below` and `prop:nonvanishing` from them are proved);
* (C) `thm:walk-difference`, `lem:matched-decomposition`, `lem:old-component`,
  `cor:unmatched-old`, `lem:soft-shells`, `prop:minimiser-distance`, `cor:tested-quantities`,
  `thm:lf-comparison`, `prop:stopping-shells`, `eq:coupling-differences`,
  `eq:recursion-solution`, `sec:cauchy-proof`, and the Supplement's
  `S-prop:dressed-loops-two-runs`: the fields of `TwoRunTerms` and its predicates
  `TwoRunTerms.TrivialPairBound`, `TwoRunTerms.YoungPairBound`, with the bounds of
  `TwoRunTermBounds` (the derivations of `lem:old-component`, `cor:unmatched-old` from the history
  volumes, the physical quotient and `thm:cauchy` from them are proved,
  `RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`,
  `RGConstruction.HasTwoRunBounds.cutoffComparison`).

Each becomes a separate theorem once the objects it speaks of are defined; the proof of the
statement records the proved infrastructure built for them.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The construction of [WL] with its labelled terms at the stopping step and its two runs.**
For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at the settings `P` of the
construction (`ZeroCouplingSetting.wlRegime`) there are constants `T` of the terms
(`TermConstants`, [WL] Appendix A, stage 4) such that for every `C_W ≥ 0` of the one-loop window of
the coefficients at zero coupling of `P` one can fix `C` with this `C_W` and the stage 0
inequalities ([WL] `app:constants`, stages 0 and 6). For every small `γ > 0` there are
coefficients `β^c`, run data `𝔇` and an RG construction of [WL] with these data
(`RGConstruction.IsWLConstruction`, `ZeroCouplingSetting.ExistsWLConstruction`) and the estimates
below. Its existence alone is `exists_isWLConstruction_of_window`.  This is the statement
`exists_isWLConstruction_stoppingEstimates_of_window` with, in the place of the estimates at the
stopping step (`RGConstruction.HasStoppingEstimates`), the estimates with the labelled terms
of the density `ϱ_{K'}` of the run of the construction, in the form of the source
(`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`): at every torus size and level with
`m_T + q ≥ 1`, for every ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every
`K > j_q`, the renormalised expectation `W_K(𝒞)` is the number `∫ N_{K'} / (Z_K ∏ᵢ κ)` of the run
of the target on the torus of the theorem ([WL] `eq:two-integrals`), which is the convex
combination `∑_ℓ w_ℓ ⟨Ŵ_ℓ⟩_ℓ` of the expectations of the normalised dressed loops on the labelled
terms of the run (`ZeroCouplingSetting.WLConstruction.stoppingTerms`, [WL]
`thm:stopping-identity`), with the bounds of `lem:term-bound` and
`prop:large-field-weight` and, for loops of small diameter, the bound of the leading words on `ℓ₀`
(the proof of `prop:nonvanishing`), and the quantities `B_E(𝒞)`, `I_*(𝒞)`, `δ̄_LF` have the bounds
of `eq:nonvanishing-quantities`; and, in the place of the bounds on two runs
(`RGConstruction.HasTwoRunBounds`), the matched labelled terms of the two runs `W_K(𝒞)`,
`W_{K+1}(𝒞)` for `K` large with the bounds of [WL] §9–§11 by the sequence `a_K` of
`eq:cauchy-sequence` (`RGConstruction.HasTwoRunTermBounds`).

The statements of [WL] which remain in it, by branch of the target proof tree, are listed in the
module docstring.

The construction and its estimates share one existential quantifier, over the data which
`IsWLConstruction` does not yet determine: the coefficients `β^c` of the second family (ledger
#2114, gated by #113), of which only the causality, the continuity and the bound
`C₉ C_δ E^c_0 ĝ^{κ₀-4}` are pinned, for constants `T` of the terms chosen before `γ` ([WL]
`app:constants`) whose `C₉`, `δ₄` and lower bound of `E^c_0` are not formalised; and the free
numbers of the run data.  [WL] proves the estimates for its construction, not for every choice of
these data, so the statement for every construction with the property would assert more than the
source.

The labelled terms at the stopping step are those of the run: their indices, masses, labels
(Core `def:label`) and normalised dressed loops are those of the densities of the run of the target
(`TubeSetting.stoppingTermsOfRun`).  Existential are the objects of the form of the loop on `ℓ₀`
which are not yet defined (`TubeSetting.StoppingTermsData`: the costs `C_{A,n}` of the attached
weights, `E_const`, the leading words and the sum over the families).  The terms of two runs are not
tied to the densities: the young pairs are defined from the labels of run A
(`TwoRunTerms.IsYoung`), but the labels and the matchings, tied to the labels at the shared scales,
are data.  For the odd `L ≥ 2^52` of this statement every pair of numbers has a presentation by one
term in each run (`TwoRunTerms`), so that the two-run half of this statement is equivalent to the
old conclusion `HasTwoRunBounds` (eventually `|W_K| ≤ C` and `|W_{K+1} - W_K| ≤ 2 C a_K`).

**The stopping half is stated for the Lean run.**  Its value `W_K(𝒞) = ∫ N_{K'} / (Z_K ∏ᵢ κ)` and
its estimates are about the terms of the run as Lean defines it.  It is the Core's statement once
the step terms of the run are the Core's: the new term of a step (`CoreTerm.stepTerm`) takes its
action, its fluctuation variable and its pending data at the base point, where Core `lem:step-term`
adds the outer variable and the boundary field (the history sets of the terms are proved,
`CoreTerm.HasHistories`).  Until this is repaired, this statement may fail for the present
definitions. -/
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
  -- Proved infrastructure built for this statement, recorded here so that the dependency graph
  -- shows it until the steps that use it are stated (the items refer to the target proof tree of
  -- `Proof/Construction.lean`).
  -- Item 4: the expansion of the words of the dressed loop at the step ([WL] `lem:word-expansion`,
  -- with covariant insertions analytic along the moved pairs) and the locality of the field
  -- `B'(A)` of a fluctuation ([WL] `sec:localisation-expansion`), inputs of `thm:inductive-step`.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  -- Choose the analytic numbers before the minimiser constants. With O fixed as in
  -- the choice of the run, small γ puts the whole fluctuation domain inside both
  -- radii. Intersect this eventual statement with the other conditions of app:constants.
  have := hsimple.neZero
  have _ := fun (Z : ZeroCouplingSetting G L) (C : PreCouplingConstants L)
      (O : OldTestsConstants) (κ₁ : ℝ) ↦
    let h := exists_stepLocalisationField Z.isLogRadius G.lieInput_of_compactSpace
      Z.twentyEight_le_L
    LocalisationNumbers.Holds.eventually_word_oldBackground_fibreStep_eq_sum.{0, 0}
      h.choose_spec C O Z.K κ₁
  have _ := @HistoryTests.stepMoveField_apply_congr
  -- (D) The dressed loops of [WL] (`def:dressed-loop`, `IsDressedLoop`) along the run:
  -- `cor:dressed-every-step` (`exists_isEnsembleDressedAt`, structural part) is proved by
  -- induction from the step `0` and `thm:inductive-step` (`exists_isEnsembleDressedAt_succ`,
  -- sorried), with the normalisation of the step factors of the construction and the scalar
  -- bounds of `eq:step-remainder`, and the bound `|Q_k(𝔅)| ≤ Π e^{θ(W)}` of the interactions
  -- (clause (i)).  On the run of the target `(K, ḡ)` on the torus of the theorem at a level `q`
  -- (`WLConstruction.levelChainRunSetting`, a chain run of the construction with its `M_c` and `O`,
  -- whose torus admits the steps up to `K - j_q` by `TubeSetting.admits_of_add_stoppingIndex_le`,
  -- [WL] `lem:infinite-volume`), with the constants `C`, `M_c` and `O` which `ExistsWLConstruction`
  -- chooses before `γ` (as `PreCouplingConstants.eventually_exists_isWLRun` does).
  have _ := @ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting
  -- For the tube of the target, its hypothesis `γ_q ≤ γ_♯(c_𝒞)` holds at every level
  -- `q ≥ q_♯(c_𝒞, ḡ)` (`eq:level-threshold-consequence`), with the `b`, `C_W` of the statement,
  -- when the bound `γ_♯` of the construction (`WLConstruction.γsharp`, chosen after `C` and before
  -- `γ` in `ExistsWLConstruction`) is the one given there.
  have _ := @ConstructionConstants.zpow_γsharp_le_stoppingCouplingInvSq_tube
  have _ := @DressedLoopForm.IsDressed.norm_interaction_le.{0}
  -- Item 1: the bound of the corner coefficient of a gas, from which `ζ` is formed ([WL]
  -- `lem:coefficients`(ii)); the line coefficients are recorded below.
  have _ := @ClusterGas.norm_cornerCoeff_le.{0, 0, 0, 0}
  -- Item 6: the labelled terms of `ϱ_{K'}` form an expansion of a measure into terms, whose
  -- weights sum to one and whose expectation is the convex combination of the term expectations
  -- ([WL] `thm:stopping-identity`).  The labelled terms at the stopping step of the run of a
  -- history are defined (`TubeSetting.stoppingTerms`: the terms of `ϱ^h_{K'}` regrouped by their
  -- labels, the carried loops over `κ`), with `eq_tsum` proved for `∫ N_{K'} / (Z_{K'} κ)`, and
  -- `stoppingTermsOfRun` supplies their finite mass and bounded loop from the run.  Along a flow
  -- that number is `𝔼[W] / κ` (`stoppingValue_eq_expect_div_of_isFlow`: `eq:two-integrals`, the
  -- numerator `∫ N_{K'} = ∫ W ϱ₀`, the conservation of the total mass `∫ ϱ^h_{K'} = ∫ ϱ₀`, and
  -- `ϱ₀` the bare measure at `β = x₀`).  The run of the construction at `(ḡ, K, m_T, q)` is
  -- `WLConstruction.stoppingTubeSetting` (the order `K'` on the torus of `W_K(𝒞)`, which admits the
  -- steps for `m_T + q ≥ 1`), with the history `x = rg.invSq K ḡ` (a flow,
  -- `WLConstruction.historyCoeff_flowCoeff_eq_zero`), `W = W_𝒞` read on its fine lattice and
  -- `κ = ∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`; its number is `W_K(𝒞)` under `HasRIntegralsSteps`
  -- (`WLConstruction.stoppingValue_eq_renormExpect`).
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect
  -- The labelled terms of `HasStoppingTermEstimates` are those of that run
  -- (`WLConstruction.stoppingTerms`, `stoppingTermsOfRun`; the graph tools do not see them through
  -- the field of the structure).
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingTerms
  -- What remains for `WLConstruction.StoppingTermEstimates.stoppingTerms_estimates`:
  -- * the hypothesis `HasRIntegralsSteps` of that run, which gives the value `W_K(𝒞)`;
  -- * the form of the loop on `ℓ₀` (`TubeSetting.StoppingTermsData`): the leading words of
  --   `sec:coarse-loop`, `E_const`, `Q` (`def:dressed-loop`, `thm:inductive-step`), and the costs
  --   `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` of the attached weights (`eq:attached-weight`,
  --   `eq:attached-condition`);
  -- * the estimates `TermBound`, `LargeFieldWeight` and `LeadingWordBound` for these terms.
  have _ := @TermExpansion.hasSum_weight_smul_expect.{0, 0, 0, 0}
  have _ := @ParameterConstants.TubeSetting.stoppingTermsOfRun
  have _ := @ParameterConstants.TubeSetting.stoppingValue_eq_expect_div_of_isFlow
  have _ := @Density.IsDensity.toMeasure_step -- T ϱ = M_* ϱ (thm:step-density, eq:step-term)
  have _ := @Density.StepData.exists_isConstruction -- the step data of def:construction exist
  -- Item 9: the character of the holonomy of a nearly flat field ([WL] `lem:flat-holonomy`), the
  -- input of the bound of the leading words on `ℓ₀`, `StoppingTerms.LeadingWordBound`.
  have _ := @LatticeBox.norm_character_hol_sub_one_le
  -- Item 7: the history volumes and the attached weights of the components are defined from the
  -- labels of the terms, and `1 ≤ ω_A(X) ≤ e^{C_w P(X)}` follows from `C_{A,n} ≤ C_w L⁴ (M R_n)⁴`
  -- (eq:attached-weight, the end of the proof of lem:term-bound), so that `TermBound` keeps only
  -- the analytic bounds and this condition on the costs.
  -- (β) prop:construction-admissible: the cubes, thresholds, radii and depth of a tube form an
  -- admissible system of the Core for every history, the system on which the densities `ϱ^h_n` of
  -- def:construction (`Density.step`, the `𝐑`-operation, the history densities) are to be built.
  have _ := @ParameterConstants.TubeSetting.isAdmissible_parameterSystem
  have _ := @ParameterConstants.TubeSetting.depth_cubeSystem
  have _ := @Tube.IsHistory.abs_sub_le
  have _ := @StoppingTerms.one_le_attachedWeight
  have _ := @StoppingTerms.TermBound.attachedWeight_le
  -- Item 8: the count of cor:unmatched-old in each run: a component born at the latest at
  -- the scale `j` has history volume at least `K' + 1 - j`, and a term which is not young at the
  -- scale `j` has a component of history volume at least `K' + 2 - j`.  With the matching tied to
  -- the labels (lem:matched-decomposition, Supplement S-lem:matched-terms: matched terms have the
  -- same labels at the shared scales), the bounds `m + 1` of the old pairs and `K' + 1` of the
  -- unmatched terms follow; `TwoRunTerms.abs_sub_add_norm_sub_le` uses them.
  have _ := @StoppingTerms.sub_le_historyVolume_of_birthScale_le
  have _ := @StoppingTerms.exists_le_historyVolume_of_not_isYoung
  have _ := @TwoRunTerms.exists_le_historyVolume_of_not_isYoung
  have _ := @TwoRunTerms.exists_le_historyVolume_of_notMem_range
  have _ := @Label.AgreeShifted.not_isYoung_succ
  have _ := @Label.AgreeShifted.birthScale_blockPreimage
  -- The young pairs of the two runs agree (eq:young-old, for both terms of a pair), and the cube
  -- system with one more step is a cube system of run B (lem:shared-parameters(i)).
  have _ := @TwoRunTerms.isYoung_iff
  have _ := @CubeSystem.isShift_succ
  -- For TwoRunTerms.YoungPairBound, split the integrands by [WL] eq:three-piece and
  -- bound the shells of the ordinary and cascade tests by lem:soft-shells.
  have _ := @smul_sub_smul_eq_min_smul_add_posPart.{0, 0}
  have _ := @soft_shell_bound.{0}
  have _ := @cascade_softChi_shell_bounds
  have _ := @cascade_soft_shell_bound.{0}
  -- A failure in Core eq:cascade complements a whole product. Use its cost and
  -- support as one factor of [WL] eq:soft-shell-bound for TwoRunTerms.YoungPairBound.
  have _ := @Finset.posPart_mul_prod_sub_mul_prod_le.{0, 0}
  have _ := @cascade_failure_shell.{0, 0}
  -- For TwoRunTerms.YoungPairBound and TrivialPairBound, integrate [WL] eq:lf-comparison
  -- on each matched label (sec:cauchy-proof) and exchange the tests of ℓ₀
  -- in both quotients by prop:stopping-shells.
  have _ := @min_mul_abs_exp_sub_exp_le
  have _ := @matched_label_comparison.{0, 0}
  have _ := @stopping_shells.{0, 0}
  have _ := @summable_stoppingShellRate
  -- Planned: the step coefficients `c K ḡ j χ` defined from the reference gas of ℓ₀ ([WL]
  -- eq:line-coefficient, eq:corner-coefficient, def:r-coefficients) as
  -- `StepCoefficients.ofGases S R`, with the `𝐑`-gases `R` given exactly at the `𝐑`-steps
  -- (`DepthConstants.IsRStep`, once the depth constants are part of the data), through the line
  -- and bent-path gases of the step as limits along the tori: lem:coefficients(i) and (ii),
  -- eq:torus-limit, and the root bound on a torus.
  have _ := @StepCoefficients.ofGases.{0, 0, 0, 0, 0, 0, 0}
  -- The line term `κ_v / Π_j` does not depend on the multiple of a period of the line density
  -- over which it is taken, so the period of `ofGases` matters only through lem:coefficients(i).
  have _ := @ClusterGas.meanLineCoeff_mul.{0, 0}
  have _ := @StepCoefficients.norm_stepMass_ofGases_le.{0, 0, 0, 0, 0, 0, 0}
  have _ := @DepthConstants.IsRStep
  -- Every coefficient per traversal and per corner is one of step coefficients, so the witness
  -- may be sought as the RG construction of step coefficients of a `FlowData`.
  have _ := @FlowData.exists_rgConstructionOfSteps_eq
  -- (F) eq:recover-step: the step factors of the RG construction are to be characterised as those
  -- recovered from the conditional words of the run on the flat trivial label
  -- (`RGConstruction.HasRunRecoveredStepFactorsAt`, the ratios and units pinned to the run); this
  -- holds for the step coefficients with which the word ratios have the exact factorisation
  -- (eq:exact-factorisation, thm:flat-part, prop:r-flat-part), and the recovery itself is proved.
  -- The words are quotients by the positive value N_n[1](1; ℓ₀) (eq:flat-value-ratio).
  have _ := @FlowData.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps
  have _ := @ParameterConstants.TubeSetting.exists_hasLabelValue_historyDensity_top_pos
  -- Items 5 and 6: the normalisation of the RG construction of step coefficients is the product
  -- of the step factors of def:step-factor (the number divided out in thm:stopping-identity), and
  -- that product has the coefficients of eq:mass-and-corner, with their bounds
  -- (prop:normalisation-structure).
  have _ := @FlowData.hasStepCoefficients_rgConstructionOfSteps
  have _ := @RGConstruction.HasStepCoefficients.normalisation_eq_prod_exp_logStepFactor
  have _ := @RGConstruction.HasStepCoefficients.sum_logStepFactor_eq_logKappa
  have _ := @RGConstruction.HasStepCoefficients.prod_exp_logStepFactor_eq_kappa
  have _ := @RGConstruction.norm_coefficients_m_le
  have _ := @RGConstruction.norm_coefficients_z_le
  have _ := @StepReferenceGases.lineCoefficient_spec.{0, 0, 0, 0}
  have _ := @StepReferenceGases.cornerCoefficient_spec.{0, 0, 0, 0}
  -- lem:locality(i) on each torus gives the hypotheses `hIn`, `hOut` of `cornerCoefficient_spec`
  -- through `agreeOn_limitGas`; the condition of Kotecký and Preiss on each torus gives the root
  -- bounds through `rootBounded_of_KP`.
  have _ := @TorusGasSequence.agreeOn_limitGas.{0, 0, 0, 0, 0}
  have _ := @TorusGasSequence.rootBounded_of_KP.{0, 0, 0}
  have _ := @TorusGasSequence.summable_and_tsum_rootNorm_torusGas_mul_le.{0, 0, 0}
  have _ := @TorusGasSequence.TorusConsistent.summable_and_tsum_rootNorm_sub_le.{0, 0, 0}
  have _ := @Density.toMeasure_rCoreMeanOn_apply_univ
  have _ := @Label.rPrimeAt_apply_univ
  -- the gauge of the fluctuation field of the box exists, and the gauge transformations at the
  -- points of the layers do not change `χ'` (`def:box-fluctuation`(iv)): inputs of
  -- `lem:box-tree-values` and `lem:box-test-action`, not yet stated
  have _ := @Label.IsSmallOld.isBoxTreeGauge_boxTreeGauge
  have _ := @Label.IsSmallOld.boxFluctuationTest_gauge_reference
  -- (β) eq:beta-definition: the moment of the step functional on the tori of the chain, from which
  -- `β_{k+1}` is the limit (`Core/StepBeta.lean`, planned), splits as in eq:beta-split.
  have _ := @ZeroCouplingSetting.eventually_polarisationBeta_stepFunctional
  -- Its fluctuation integral is positive (it converges), and the old action read through the
  -- averages is the total of the old terms (the nesting of minimisers).
  have _ := @ZeroCouplingSetting.eventually_pos_stepFluctIntegral
  have _ := @ZeroCouplingSetting.eventually_torusBackground_fieldAverage_mem_orbit
  -- eq:beta-definition, lem:infinite-volume(iii): the coefficients `β_{k+1}` and their limits.
  have _ := @ZeroCouplingSetting.eventually_tendsto_stepMoment
  -- the densities `ϱ^h_n` and the numerator `N_n` ([WL] `def:construction`, `sec:two-integrals`),
  -- for the labelled terms of `StoppingTerms`: the step data exist along the run, the factor
  -- `F_{n+1}` reads the cut-off function of the new label, `N_{n+1} = 𝐑 F T N_n`
  -- (`eq:carried-step`) and `∫ N_n = ∫ W_𝒞 ϱ₀` along the flow (`eq:numerator-integral`)
  have _ := @ParameterConstants.TubeSetting.exists_isConstruction_historyDensity
  -- the numbers of the steps of a run can satisfy the Core's hypotheses
  have _ := @RunData.exists_isStepNumbers
  -- iterating the step needs the terms of `𝐑 F T ϱ` carried by their history sets (`StepTermHyp`),
  -- from those of `T ϱ` and the tests of `lem:box-tests` which the step leaves in them
  have _ := @RunData.hasHistorySupport_term_next
  -- the terms of `𝐑` are terms of a density (Core `def:density`(iv), `thm:r-operation`(i)): their
  -- data have a history on the history set, in which almost every field lies at which the test
  -- function does not vanish; for the first the state has to be local component by component
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.hasHistories_rCoreTerm
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.ae_history_rCoreTerm
  have _ := @ParameterConstants.TubeSetting.componentLocal_historyForm
  -- they have the complex measures of the parts which keep the old fields (`eq:r-term`)
  have _ := @DensityTerm.ComponentForm.ROperationData.IsConstruction.complexMeasure_rCoreTerm
  have _ := @Density.historyFactor_term_step
  have _ := @ParameterConstants.TubeSetting.complexIntegral_numeratorDensity_succ.{0}
  have _ := @ParameterConstants.TubeSetting.complexIntegral_numeratorDensity
  have _ := @CoreTerm.StepTermHyp.complexIntegral_mulIntegrand_eq_sum
  -- def:construction characterised by its defining identities (`RGConstruction.IsWLConstruction`):
  -- the construction of this statement exists (`exists_isWLConstruction_of_window`, to be
  -- exhibited through `FlowData.isWLConstruction_rgConstructionOfSteps`), and the proofs of its
  -- estimates use the identities: the coupling flow, the flow from the bare coupling, the recovery.
  have _ := @exists_isWLConstruction_of_window
  have _ := @exists_isWLConstruction
  have _ := @FlowData.isWLConstruction_rgConstructionOfSteps
  have _ := @RGConstruction.IsWLConstruction.couplingFlow
  have _ := @RGConstruction.IsWLConstruction.exists_eq_rgConstruction
  have _ := @RGConstruction.IsWLConstruction.invSq_zero_mem_flowSolutions
  have _ := @RGConstruction.IsWLConstruction.stepFactor_eq_of_runningCoupling_eq
  have _ := @RGConstruction.IsWLConstruction.stepFactor_eq_of_constants_eq_of_runningCoupling_eq
  have _ := @RGConstruction.IsWLConstruction.runningCoupling_eq_of_runningCoupling_zero_eq
  -- the run data of the construction and the bounds of its families (fields of the predicate,
  -- which the graph tools do not follow)
  have _ := @ParameterConstants.RunFamily.IsWLRun.r_eq
  have _ := @ParameterConstants.RunFamily.HasTermBounds.Ec_eq
  -- the bounds of the second family are at most `E₀` (Core `thm:collected-step`), by the condition
  -- `E^c_0 γ^{κ₀ - 4} ≤ E₀` on `γ` (Core `eq:collected-constant`)
  have _ := @RGConstruction.IsWLConstruction.Ec_le_E₀
  -- the construction forces the layer condition on the setting, so the statement is over the
  -- settings of `wlRegime` (which exist), not of `regime`, where it fails frequently
  have _ := @RGConstruction.IsWLConstruction.layerCondition
  have _ := @ZeroCouplingSetting.eventually_layerCondition
  have _ := @ZeroCouplingSetting.wlRegime_neBot
  have _ := @ZeroCouplingSetting.frequently_not_layerCondition_regime
  -- the layer condition is the one the constants of the densities need of a setting
  have _ := @ZeroCouplingSetting.LayerCondition.exists_eMc
  -- the step factors are the recovered ones on every loop of the ensembles of thm:main: these
  -- loops are loops of the chain (def:stopping-index, lem:tube-cubes(ii))
  have _ := @RGConstruction.IsWLConstruction.isChainLoopAt
  -- the coefficient `β^c` of the second family (ledger #2114): [WL] `eq:beta-definition` defines it
  -- as the limit of `β(𝐄^{(k+1)}_{c,m})` (`RegularFamily.torusMoment`) of the second family of the
  -- step (`CubeSystem.secondFamily`, Core `eq:collected-step`), whose collected part is the
  -- collected family of the `𝐑`-terms (`RTermFamily.collect`, `eq:collected-terms`) and has the
  -- coefficient of their sum over the domains (`lem:collected-terms`(iii)); the bound of
  -- `IsCollectedCoeff` is `norm_torusMoment_le` (the proof of `prop:coefficients`(i)), with the
  -- decay of the kernel of the second family which the constants `C₉`, `δ₄` of the terms give
  -- once they are those of Core `prop:polarisation`(i) (`TermConstants.HasPolarisationDecay`)
  have _ := @CubeSystem.secondFamily
  have _ := @RTermFamily.collect
  have _ := @CubeSystem.torusMoment_secondFamily.{0}
  have _ := @RTermFamily.torusMoment_collect.{0}
  have _ := @RegularFamily.norm_torusMoment_le.{0}
  have _ := @TermConstants.HasPolarisationDecay.hasKernelDecay.{0}
  have _ := @TermConstants.HasPolarisationDecay.norm_torusMoment_le.{0}
  have _ := @RegularFamily.minimalCoeff_eq_torusMoment_torusBackground
  -- the sets `𝔓` at which those constants are asked are formed from the pairs of the
  -- constructions of Core `def:evaluation-pairs`, which satisfy its explicit conditions (E1)–(E4)
  -- and so lie in the spaces of several scales, invariantly under the gauge transformations
  have _ := @IsLayerPairRep.mem_layerPairSpace_of_plusBounds
  have _ := @IsLayerPairRep.plusBounds_of_scaledBounds
  have _ := @IsLayerPairRep.gauge
  -- the pairs of the constructions: the moved pairs of `eq:moved-pair` with the numbers of
  -- `eq:shift-domain` (iii), the free-field pairs (iv), and the minimisers (i), which are gauge
  -- transforms of moved pairs over the base
  have _ := @PairOn.IsMovedPair
  have _ := @PairOn.IsMoveBy
  have _ := @IsShiftOfSize.of_scale_le
  have _ := @PairOn.IsFreeFieldPair
  have _ := @IsFieldOfSize.add
  -- the remainder of the current of a moved pair is bounded by upstream's `current_remainder`,
  -- whose moved pairs are ours
  have _ := @norm_currentRemainder_le
  have _ := @RetainedSmallField.movedSecond_eq
  -- the moved pairs of the pairs of the spaces lie in the spaces (`prop:space-stability`(i))
  have _ := @IsPairSpaceRep.exists_move
  -- and the moved pairs of the pairs of the spaces with half the constants lie in the spaces
  -- (`prop:space-stability`(ii))
  have _ := @exists_spaceStability_ii
  -- the sets `𝔈°_m(X̂; ρ̄)` of the pairs of the constructions with fixed radii (the sets before
  -- Core `prop:deep-membership`), at which `𝔓_m` and `𝒜_m` of `def:derived-terms` are formed: they
  -- lie in the spaces of several scales, grow with the radii, restrict to the finer scales
  -- (`prop:deep-membership`), and their moved pairs are moves to which `prop:space-stability`(ii)
  -- applies
  have _ := @evaluationPairs_subset_layerPairSpace
  have _ := @IsEvaluationPair.mono
  have _ := @IsEvaluationPair.exists_restrict
  -- the Core forms these sets along holomorphic families on connected domains meeting the real
  -- points (`def:evaluation-pairs`, "Continuation along a formation"): the pairs of the families
  -- lie in the pointwise sets, the families are holomorphic and real at real parameters, survive
  -- the substitutions of the parameters, and agree when they agree at the real parameters
  have _ := @evaluationFamilyPairs_subset_evaluationPairs
  have _ := @scaledEvaluationFamilyPairs_subset_scaledEvaluationPairs
  have _ := @IsEvaluationFamily.isFormationFamily.{0}
  have _ := @IsEvaluationFamily.comp.{0, 0}
  have _ := @IsFormationFamily.eqOn.{0, 0, 0}
  -- the restriction of a family of these pairs to a finer scale is a family of such pairs
  -- (`prop:deep-membership` for families)
  have _ := @IsEvaluationFamily.exists_restrict.{0}
  have _ := @exists_mem_scaledEvaluationFamilyPairs_restrict
  -- the Core forms these sets on the localisation domains `𝐃_j` (`def:localisation`(iv)), the
  -- family `C.domainSites` of the parameter `D`; a domain of `𝐃_m` is a domain of `𝐃_j` for
  -- `j ≤ m`, and a domain of `𝐃_j` lies in a domain of `𝐃_m`, so the restrictions to the domains
  -- of a finer scale stay in the sets (the `𝔈°` analogue of the geometric step of [WL]
  -- lem:space-inclusion(ii))
  have _ := @CubeSystem.domainSites
  have _ := @CubeSystem.antitone_domainSites
  have _ := @CubeSystem.mem_domainSites_iff_isLocDomain
  have _ := @exists_mem_scaledEvaluationFamilyPairs_self_of_lt
  have _ := @exists_mem_scaledEvaluationFamilyPairs_restrict_of_isUnion
  -- the full sets `𝔈_j(X; ρ)`, `𝔈_j(X; θρ)` of def:evaluation-pairs (the five kinds, with the
  -- field of the move of eq:anchor-move and the current of the base of lem:base-current), over the
  -- classes of the minimisers, the chain configurations and the twists; the restriction to a
  -- domain of a finer scale is a moved pair (the remark after prop:membership-step), whence the
  -- geometric step of [WL] lem:space-inclusion(ii) for the space of a step; the roots of the
  -- third form of the sets `𝔈°` are the restrictions of their pairs
  have _ := @IsConstructionPair
  have _ := @scaledConstructionPairs
  have _ := @IsConstructionPair.moveField_eq_zero
  have _ := @IsConstructionPair.restrict_of_le
  have _ := @restrict_mem_scaledConstructionPairs_of_isUnion
  -- the restrictions by the step with the zero field have the explicit conditions with the radii
  -- `θρ` (`prop:membership-step`), the labels are separated, and our pairs and moves are upstream's
  -- `PairData` and fields of a move; the open input is (E2), the gauges on the cubes of the
  -- restriction (`lem:layer-gauges`)
  have _ := @restrict_mem_scaledConstructionPairs_of_isUnion_of_stepRadii
  have _ := @Label.isStepSeparated
  have _ := @PairOn.isExplicit_toPairData_iff
  have _ := @PairOn.isSeparated_toPairData_iff
  have _ := @PairOn.IsMoveBy.isMoveField
  -- every pair of the sets 𝔈_j(X; ρ), 𝔈_j(X; θρ) agrees on X with an evaluation pair of
  -- upstream's (`EvalPair`, the input of lem:step-pairs(i)), over the roots of the kinds other
  -- than (iii); open: the invariance of upstream's conditions under the G-transforms
  have _ := @exists_evalPair_of_mem_constructionPairs
  have _ := @exists_evalPair_of_mem_scaledConstructionPairs
  have _ := @EvaluationRoots.withConstructionPairs
  have _ := @PairOn.IsMoveBy.isHalfRepMove
  -- the roots of the sets `𝔈°`: the first representatives of the minimisers over the trivial gauge
  -- field of upstream's charts (`ZoneChart`), with the weighted supremum of `eq:weighted-data`,
  -- which restrict to roots on the subsets at the lower scales
  have _ := @EvaluationRoots.ofZone
  have _ := @zoneRoots_restrict
  -- the roots of the first form satisfy the explicit conditions (E1)–(E4) of
  -- def:evaluation-pairs and are pairs of `𝔈°`, for data small against the radii
  have _ := @isEvaluationPair_ofZone_zoneE
  -- lem:space-pairs: a root of the first form which is a representative of `𝔘^c_m(X̂; α₀, α₁)`
  -- with the real part `1` is a pair of `𝔈°_m(X̂; θρ̄)`; the pairs of `W^Z_m(B'')` near `X̂` on the
  -- polydisc of prop:near-derivatives(iv) are roots of the first form under
  -- eq:space-pairs-weighted, and they form a holomorphic family
  have _ := @ofCurrent_zoneE_mem_scaledEvaluationPairs
  have _ := @ofCurrent_zoneE_mem_scaledEvaluationPairs_of_near
  have _ := @isHolomorphic_map_ofCurrent_zoneE
  have _ := @weightedSup_le.{0}
  have _ := @PairOn.move_ofCurrent_J
  have _ := @RetainedVariational.IsBackgroundFieldOn.ofCurrent_J
  have _ := @ofCurrent_zoneE_J
  -- the large-field factors of Core §14.6, from which `lem:step-component-factor` and
  -- `prop:large-field-factors` bound the factors of the components after a step: the factor of a
  -- large fluctuation (`lem:fluctuation-factor`), the action of a failed plaquette test
  -- (`lem:plaquette-test-action`, from `lem:coarse-plaquette-action`), two fields with the same
  -- average on a coarse bond (`lem:block-bond-comparison`, for `lem:deviation-test-action`), the
  -- step "the field of the layer `n` and the gauge fixing" of `lem:step-component-factor`, from
  -- both parts of `lem:gauge-fixing-weight`, with a radius `r_σ` of the Haar density, and the
  -- upper bound of `z(g, ε)` of `lem:gauge-fixing-weight`(i)
  have _ := @GaugeGroup.LieSpace.integral_prod_indicator_mul_exp_neg_le.{0}
  have _ := @HistoryTests.MinimiserSetting.plaquetteTestAction
  have _ := @exists_norm_mul_inv_sub_one_le_of_stepAverage_eq
  have _ := @TransportRule.lintegral_gaugeFixingWeight_mul_axialCutoff_le
  have _ := @exists_isHaarDensityRadius
  have _ := @gaugeNormalisation_le
  -- the action and the weight of the gauge fixing at a failed deviation test
  -- (`lem:deviation-test-action`), with the constant `a_𝖰` (`eq:deviation-a-star`) and the radius
  -- `r_𝖰` (`eq:deviation-radius`), for the numbers `Q` whose rate `Q.δ₂` is at most that of
  -- `thm:background-field`(iv)
  have _ := @HistoryTests.exists_mul_sq_le_regionAction_add_gaugeFixingFunction
  have _ := @DomainSeq.exists_d1_le_of_mem_deviationNbhd
  have _ := @exists_pos_deviationActionConstants
  -- the factor `e^{-a_Z}` of a component (`def:component-factor`), which the backgrounds of the
  -- later labels do not undercut (`lem:component-factor-monotone`(i)) and which a step does not
  -- increase (`lem:component-factor-monotone`(ii))
  have _ := @Label.componentFactorExponent_le_of_separated
  have _ := @Label.sum_componentFactorExponent_add_le_step
  -- lem:treated-coupling: the coupling function of a term in a treated component
  have _ := @Label.invCouplingSq_le_oldCouplingBound
  have _ := @Label.IsSmallOld.sum_card_oldLayerPoints_mul_le
  have _ := @Label.IsSmallOld.abs_invCouplingSq_sub_le
  -- lem:old-region-configuration: the configurations of a term in the old region
  -- (eq:old-region-field), and the action there (eq:old-region-action)
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_oldRegionAction
  -- numbers of lem:old-tests and prop:comparison at the rate of thm:background-field, for all
  -- numbers of thm:minimiser at once (the Core's single rate δ₂; for lem:join-plaquettes).  The
  -- construction meets the Core's single rate as an inequality: it chooses a rate `δ₂` after the
  -- numbers `K` of `thm:minimiser`, and the numbers `Q` of a step with `Q.O.δ₂ ≤ δ₂`
  -- (`ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le`); `lem:two-minimisers`
  -- (`MinimiserConstants.eventually_exists_twoMinimisersComparison`) and `lem:old-tests` use the
  -- rate monotonically, so a smaller rate of the step is no gap.
  have _ := @exists_isTorusBackgroundField_exists_isOldTestsConstants
  have _ := @ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le
  -- the terms which a treated component leaves behind are holomorphic functions of the pair
  -- (`prop:r-local-terms`(ii), and with it the analyticity of the new terms in `thm:r-operation`):
  -- the logarithm of the denominator of a box extends to the averages of the pairs
  -- (`prop:box-denominator`, the last clause)
  have _ := @box_denominator_extension
  -- (β) the exponentiation of an operation over its seeds (Core `prop:seed-exponentiation`): unions
  -- of connected pieces (`lem:piece-union`) and the sums over the connected sets of pieces which
  -- contain a given one (`lem:piece-sum`)
  have _ := @CubeGrid.linSize_union_le
  have _ := @Cubes.connected_pieceGraph_induce.{0}
  have _ := @CubeGrid.linSize_biUnion_le.{0}
  have _ := @Cubes.sum_connected_pieces_le.{0}
  -- the sum over the admissible families of seeds is the polymer sum of the activities
  -- (`prop:seed-exponentiation`(i))
  have _ := @Cubes.SeedSystem.IsLocalData.partitionFunction_eq_polymerSum.{0, 0}
  -- the bound of the activities, the logarithm of the sum over the seeds and its holomorphic
  -- dependence on parameters (`prop:seed-exponentiation`(ii)-(iv))
  have _ := @CubeGrid.seed_exponentiation.{0, 0}
  have _ := @CubeGrid.seed_exponentiation_holomorphic.{0, 0, 0}
  -- the terms of the lower scales read on domains of the scale `n` (`lem:lower-scale-domains`, with
  -- the sum `eq:lower-scale-sum`)
  have _ := @CubeSystem.scaleDomain_mem_domains
  have _ := @CubeSystem.unionSites_enlargeIter_three_subset_scaleDomain
  have _ := @CubeSystem.exists_dinf_le_of_mem_scaleDomain
  have _ := @CubeSystem.scaleRatio_inv_pow_mul_le
  have _ := @CubeSystem.sum_sum_exp_neg_linSize_scaleDomain_le
  -- the numbers of the cubes and of the components about a component (`lem:component-geometry`)
  have _ := @CubeGrid.card_refine_enlargeIter_le
  have _ := @CubeGrid.side_div_side_le_linSize_of_notMem_enlargeIter
  have _ := @CubeGrid.card_isSmall_mem_enlargeIter_le
  have _ := @CubeGrid.card_isBox_isSmall_mem_enlargeIter_le
  -- prop:step-locality: the region and the weight of a step component by component
  -- (lem:region-components, lem:step-weight-components), the gluing of the labels of a step
  -- (lem:step-gluing), the widths of the densities, and the constant of a step as a sum over the
  -- cubes (lem:step-constant-locality)
  have _ := @CubeSystem.cascadeRegion_eq_iff_touchComponents
  have _ := @CubeSystem.pieceRegion_eq_iff_of_agree
  -- the indicator of the region as a product over the components (lem:region-components)
  have _ := @CubeSystem.regionIndicator_eq_mul_prod_touchComponents
  have _ := @Label.AreSmallOld.regionIndicator_eq_mul_prod
  have _ := @Label.RegionsOfCubes.step
  have _ := @Label.RegionsOfCubes.rLabel
  have _ := @HistoryTests.stepZeta_eq_prod_touchComponents
  have _ := @Label.glue_mem_newRegions
  have _ := @Density.HistoryIndexing.glues_step_of_le
  have _ := @Density.HistoryIndexing.IsLocal.glues_and_labelsLocal_step
  have _ := @Density.HistoryIndexing.labelsLocal_initialIndexing
  have _ := @CubeSystem.stepWidth_le_of_R_eq
  have _ := @CubeSystem.stepWidth_of_R_eq_mul
  have _ := @sum_stepConstantAt
  have _ := @stepConstantAt_congr
  -- eq:step-numbers-bound, and the bound of the constants of the relic regions
  have _ := @exists_abs_stepConstantAt_sub_le
  have _ := @Label.IsSmallOld.abs_boxGaussianLog_le
  -- the terms of the scales `j < n` by cells (`def:lower-cells`): the cell term is a function of
  -- the pair on the cube `Q_*` of the cell, which contains the near domains, and the terms of one
  -- scale of the regular part are the cell terms, the far terms and those of the second family
  have _ := @Label.centre_notMem_Ω
  have _ := @Label.cellCube_subset_Λ
  have _ := @Label.cellCube_subset_unionSites_cellDomain
  have _ := @Label.isConn_cellDomain
  have _ := @TermAction.cellTerm_congr.{0}
  have _ := @TermAction.regularSummand_eq_sum_cellTerm.{0}
  have _ := @CubeSystem.hat_cells
  have _ := @CubeGrid.hat_nonneg
  have _ := @CubeGrid.hat_le_one
  -- the terms of the lower scales read in pieces (Core `def:term-pieces`, `lem:term-pieces`): the
  -- domains of a piece and its index domain, which is connected up to gaps of two layers
  have _ := @Cubes.enlarge_pieceDomain_subset.{0}
  have _ := @Cubes.subset_pieceDomain_of_nonempty_inter.{0}
  have _ := @Cubes.enlarge_pieceBase_subset.{0}
  have _ := @Cubes.pieceDomain_subset_enlargeIter_indexDomain.{0}
  -- the expansion of one stage in the outer parameters, the inner ones kept equal to one
  have _ := @ParamExp.apply_one_eq_sum_outerCoeff.{0, 0}
  have _ := @ParamExp.outerCoeff_one_eq_sum.{0, 0}
  have _ := @ParamExp.DependsOnReached.inter.{0, 0}
  have _ := @ParamExp.DependsOnReached.mono.{0, 0}
  have _ := @ParamExp.DependsOnReached.dependsOnTouching.{0, 0}
  -- the coefficients of all stages: what they read, their holomorphy, their bound
  -- `‖T‖ e^{-(κ₁ - 1) q}`, their vanishing, and the index domain
  have _ := @ParamExp.stagesCoeff_congr.{0, 0}
  have _ := @ParamExp.analyticOnNhd_stagesCoeff.{0, 0, 0}
  have _ := @ParamExp.norm_stagesCoeff_le_exp_joinNumber.{0, 0}
  have _ := @ParamExp.stagesCoeff_eq_zero.{0, 0}
  have _ := @ParamExp.exists_card_eq_joinNumber.{0}
  have _ := @ParamExp.joinNumber_empty.{0}
  have _ := @Cubes.connected_nearGraph_indexDomain_of_stagesCoeff_ne_zero.{0, 0}
  -- the sum of the pieces is the value at the parameters one, for one function and for the
  -- functions of the three expansions, each formed after those before it (`lem:term-pieces`(i))
  have _ := @ParamExp.sum_stagesCoeff.{0, 0}
  have _ := @ParamExp.sum_stagesCoeff_three.{0, 0}
  -- the clusters of a piece and the linkings of a finite set of connected sets
  -- (`lem:piece-domain`)
  have _ := @Cubes.IsMinimalJoin.sum_card_components.{0}
  have _ := @Cubes.IsMinimalJoin.lt_card.{0}
  have _ := @SimpleGraph.linkings_nonempty_and_card_le.{0}
  have _ := @SimpleGraph.map_mem_linkings_iff.{0, 0}
  -- the domains of the linkings of a piece (`lem:piece-domain`(i)–(iii))
  have _ := @Cubes.PieceGeometry.linkedUnion_spec.{0}
  have _ := @Cubes.PieceGeometry.inter_linkedUnion_nonempty.{0}
  have _ := @CubeGrid.linSize_linkedUnion_le.{0}
  have _ := @CubeGrid.lt_pieceCount.{0}
  -- and their covariance under the symmetries of the torus (`lem:piece-domain`(iv))
  have _ := @Cubes.isMinimalJoin_image_site_iff.{0}
  have _ := @Cubes.image_mem_pieceLinkings_iff.{0}
  -- Core §15.1, the chain from the old background to the new one (lem:chain-sequences): the
  -- cut sequence, made minimal on the two sides of `∂𝒲₂`, and its outer and inner parts with
  -- their supports `𝒴` and `𝒲₂`, on which the members `U_{1,2}`, `U_1`, `U_2` of
  -- def:chain-members are to be formed; the layer `0` next to `∂𝒲₂` separates the two parts
  have _ := @Label.AreSmallOld.chainInnerSupport
  have _ := @Label.AreSmallOld.chainOuterSeq_Ω
  have _ := @Label.AreSmallOld.chainInnerSeq_Ω
  have _ := @Label.AreSmallOld.mem_chainCutΩ_of_mem_chainNbhd_one
  have _ := @Label.AreSmallOld.mem_chainCutΩ_of_notMem_chainNbhd_three
  have _ := @Label.AreSmallOld.notMem_chainCutΩ_one_of_dinf_le
  have _ := @Label.AreSmallOld.mem_layerBonds_zero_chainCutSeq
  -- the inclusions `Ω^c ⊂ Ω'' ⊂ Ω^n`; `Ω ⊂ Ω''` is used in the regularity of `V''` below
  have _ := @Label.chainCutΩ_subset_chainOldΩ
  have _ := @Label.chainOldΩ_subset_chainNewΩ
  -- def:chain-members: the data `𝖵^c`, `𝖵^Λ` and the members `U_{1,2}`, `U_1`, `U_2`, `U_{n,Λ}`,
  -- `U_n` of the chain, and the remark after it: the data are meaningful (the other bonds are of
  -- the layers of the old sequence, and carry `V''`); `𝖵^Λ`, `V''` (lem:term-data) are regular
  -- the layers of the old sequence, and carry `V''`); `𝖵^c`, `𝖵^Λ` are regular (prop:chain-regular)
  have _ := @Label.AreSmallOld.chainCutMember
  have _ := @Label.AreSmallOld.chainOuterMember
  have _ := @Label.AreSmallOld.chainInnerMember
  have _ := @Label.AreSmallOld.chainBoxMember
  have _ := @Label.RChoice.chainNewMember
  have _ := @Label.AreSmallOld.isRegularData_chainCutData
  have _ := @Label.AreSmallOld.isRegularData_chainBoxData
  have _ := @Label.chainOldData_of_mem_layerBonds
  have _ := @Label.chainOldData_gauge
  have _ := @AdmissibleConstants.exists_isRegularData_chainOldData
  have _ := @Label.newData_self_eq_chainBoxData_self
  have _ := @Label.RChoice.treatedBoxBonds_eq_chainBoxBonds
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainCutSeq
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq_self
  have _ := @Label.AreSmallOld.mem_layerBonds_chainOldSeq_of_chainNewSeq_self_of_notMem
  -- the backgrounds of the labels, of which `U_n` is one, are regular in the layers, which the
  -- membership of the chain's pairs in their spaces reads (`prop:history-regular`(ii); its open
  -- step is `lem:join-plaquettes` over a block of orders, the leaf
  -- `MinimiserConstants.eventually_exists_blockLayerIncrement`; its hypotheses on the numbers hold
  -- along the runs for small `γ`)
  have _ := @MinimiserConstants.eventually_exists_isHistoryPlaquetteConstants
  have _ := @PreCouplingConstants.eventually_isHistoryPlaquetteNumbers
  -- prop:chain-identities: the hypotheses (H1)-(H3), under which the members are minimal
  -- configurations of their data, and part (iii): off `Λ_𝒳` the averages `𝖵^Λ_𝒴` of `U_{n,Λ}` are
  -- the data `𝖵^c`, so that `B_1` vanishes there
  have _ := @Label.RChoice.ChainHyp
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainCutMember
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainBoxMember
  have _ := @Label.RChoice.ChainHyp.isMinimal_chainNewMember
  have _ := @Label.AreSmallOld.chainOuterField_eq_zero
  -- prop:chain-identities (i), (ii): the background field `𝓗` of def:background-field on the
  -- supports `𝒴 ∩ W` and `W⁺ ∪ 𝒵` (thm:background-field with thm:support), with upstream's
  -- supported background as one, pinned on the polydisc by the uniqueness of thm:critical(ii),
  -- and whose moved configuration is minimal on the support
  have _ := @RetainedVariational.isLandauFamilyOn_retainedSupportedComparisonSolution
  have _ := @RetainedVariational.isLandauUniqueOn_of_retainedPlaquetteCriticalSupportedConclusion
  have _ := @RetainedVariational.IsLandauFamilyOn.supportedMinimalField
  have _ := @DomainSeq.supportMovedConfig_eq
  -- at one base the moved configuration at the rows `(1/i) log(V V₀⁻¹)` of two data is minimal
  -- for `V`
  have _ := @HasSupportBackgroundField.isSupportBackgroundBase
  -- a continuation with the bounds of lem:base-setting, by a field close to the base in the
  -- layer `0` (lem:support-continuation)
  have _ := @SupportField.restrict_extend_mem_regularFields_of_close
  have _ := @DomainSeq.IsSupportBackgroundBase.supportedMinimalField_dataRows
  -- the transformation `w_B` of the moved minimiser is real at the real rows
  -- (thm:background-field(iii)), from upstream's gauge chart on the blocks
  have _ := @RetainedVariational.exists_principalAdmissibleTransformation_moveC_mem_carrier
  -- the conditions of lem:base-setting on `R₁` (`RM ≥ 6LR₁M₁`) and of the chain's `W⁺` as a set
  -- `𝒩` (`20 + 5R₁ ≤ R₂`, `M_c ≥ 6R₁M₁`), from the numbers of `HasSupportBackgroundField`
  have _ := @PropagatorNumbers.six_mul_le_mul
  have _ := @PropagatorNumbers.twenty_add_five_mul_le_R₂
  have _ := @PropagatorNumbers.six_mul_le_of_mul_le
  -- the supports at which it is read: `W` (or `W⁺`) for the old and the cut sequence, `𝒴 ∩ W`
  -- (the support of (i)) for the outer part (the remark after def:chain-members)
  have _ := @Label.exists_support_toDomainSeq_eq_support
  have _ := @Label.AreSmallOld.chainOldSupport
  have _ := @Label.AreSmallOld.chainCutSupport
  have _ := @DomainSeq.dataRows_mem_rowPolydisc
  -- the rows of (i) and (ii) lie in the polydisc `‖B‖_∞ ≤ C_dε₁` of (H2); the members have the
  -- numbers of thm:minimiser (`BoundaryParams.IsOfMinimiser`), so that `a^v_1 ≤ r_G` and
  -- `C_dε₁ ≤ r_G`, and `ε₁ ≤ ε_⋆` of lem:two-minimisers gives `C'_dε₁ ≤ a^v_1`
  have _ := @BoundaryParams.IsOfMinimiser.a₁v_le_r
  have _ := @MinimiserConstants.le_εStar_iff
  have _ := @BoundaryParams.IsOfMinimiser.Cd'_mul_le_of_le_εStar
  have _ := @Label.RChoice.ChainHyp.norm_dataRows_chainBoxData_newData_le
  have _ := @Label.RChoice.ChainHyp.norm_dataRows_chainCutData_chainOuterAverages_le
  -- the base of (i) (the remark after def:chain-members): `W⁺` is a set `𝒩` for the Dirichlet
  -- domain `𝒴 ∩ W`, a continuation of `U_{n,Λ}` has the bounds eq:base-setting on it, and the
  -- restriction of `U_{n,Λ}` to `𝒴 ∩ W` is minimal for the outer part (prop:comparison(i))
  have _ := @Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainOuterSeq_supportPlus
  have _ := @Label.RChoice.ChainHyp.isMinimal_restrict_chainOuter
  have _ := @Label.RChoice.ChainHyp.isSupportBackgroundBase_chainOuter
  -- the base of (ii) (prop:chain-identities(ii) with the convention at the end of thm:support):
  -- `W⁺ ∪ 𝒵` is a set `𝒩` for the Dirichlet domain `W ∪ 𝒵`, a continuation of `U_n` has the
  -- bounds eq:base-setting on it, and the restriction of `U_n` to `W ∪ 𝒵` is minimal
  have _ := @Label.AreSmallOld.retainedBaseNeighbourhood_chainNewSeq_chainNewSupport
  have _ := @Label.RChoice.ChainHyp.retainedBaseFieldBounds_chainNewSeq_chainNewSupport
  have _ := @Label.RChoice.ChainHyp.isMinimal_restrict_chainNew
  have _ := @Label.RChoice.ChainHyp.isSupportBackgroundBase_chainNew
  -- the numbers of the members are those of thm:minimiser at a density
  have _ := @DensityConstants.isOfMinimiser_boundaryParams
  -- the identities (i) and (ii), and both under `HasSupportBackgroundField`
  have _ := @Label.RChoice.ChainHyp.exists_chainOuterMember_eq_of_hasSupportBackgroundField
  have _ := @Label.RChoice.ChainHyp.exists_chainOuterMember_eq
  have _ := @Label.RChoice.ChainHyp.exists_restrict_chainCutMember_eq_of_restrict_eq
  have _ := @Label.RChoice.ChainHyp.exists_chainBoxMember_eq_of_hasSupportBackgroundField
  have _ := @Label.RChoice.ChainHyp.exists_chainBoxMember_eq
  -- def:background-field: at a critical base the background field is the expansion field
  have _ := @RetainedVariational.backgroundFieldOn_eqOn_expansionFieldOn
  -- lem:cut-source in the chain (with lem:average-chain-rule), with functions of def:chain-fields;
  -- the pair data hold at every regular base, and its averages preserve the forms valued in `𝔤`
  have _ := @exists_hasPairData
  have _ := @Label.exists_isChainCut
  have _ := @exists_hasLieValuedAverages
  -- the lift of the data of the source (def:chain-fields), a right inverse of the averages
  have _ := @SequenceOperators.exists_hasBondLift
  have _ := @RelativeAverage.norm_inverse_faceMean_le_of_norm_sub_le
  have _ := @RelativeAverage.faceLift_gauge
  have _ := @RelativeAverage.faceLift_gauge_of_meanDomainAt
  have _ := @RelativeAverage.isTransCovariantAt_of_norm_Ad_le
  -- at `U = 1` it is the face spread, with bonds at which the averages do not vanish on the lift
  have _ := @MultiscaleAverages.spreadStep_single
  have _ := @SequenceOperators.bondLift_one
  have _ := @SequenceOperators.exists_Qseq_one_bondLift_ne_zero
  have _ := @SequenceOperators.transpose_bondLiftSum_apply_eq
  -- and it preserves the values in the complexified Lie algebra, so that the source is the current
  -- of the bilinear form, read by the lift
  have _ := @SequenceOperators.exists_hasLieValuedBondLift
  have _ := @SequenceOperators.bondLiftAdjoint_eq_of_eq_QseqStar
  -- lem:third-link-identity: `U_{1,2}` at the sequence of the label, and the support of the
  -- constraint field `𝔟^{(0)}_{1,2}`
  have _ := @Label.RChoice.ChainHyp.principalConstraintField_label_eq_zero
  -- the background of the term before the operation is a move of `U_{1,2}` by the expansion field;
  -- that it is the gauged move enters the chain at the new background below
  have _ := @Label.RChoice.ChainHyp.exists_background_eq_gauge
  -- def:gauged-move: the members of the chain at a pair are gauged moves (cor:chain-gauged,
  -- def:chain-pair): the axial gauge, the locality, the holomorphy, and the averages on the layers
  have _ := @DomainSeq.axialOnBlock_gaugedMove
  have _ := @RetainedVariational.inAxialGauge_constraintChartMove
  have _ := @RetainedVariational.principalAdmissibleTransformation_chain
  have _ := @DomainSeq.analyticAt_gaugedMove.{0}
  have _ := @DomainSeq.layerData_gaugedMove
  have _ := @RetainedVariational.principalRelativeRatio_eq_expU
  -- def:chain-pair(ii): the minimiser in the axial gauge at complex data, of which the
  -- configurations of the chain at a pair are formed; `U_{n,Λ}` and `U_1` are of this form, and the
  -- transformations of prop:chain-identities are those of the gauged moves (cor:chain-gauged)
  have _ := @DomainSeq.IsComplexAxialMinimiserDefined.analyticAt.{0}
  have _ := @Label.RChoice.ChainHyp.chainBoxMember_eq_gauge_moveGauge
  have _ := @Label.RChoice.ChainHyp.chainOuterMember_eq_gauge_moveGauge
  -- def:label-data, of which the third configuration of the chain at a pair is formed: the outer
  -- bonds of the localisation in (i), and the data of a stage at a complex reference field in (iii)
  have _ := @Scales.analyticAt_complexStraightData.{0}
  have _ := @Label.complexStageData_congr
  have _ := @Label.IsSmallOld.toComplex_stageFieldData
  -- the recursion of def:label-data, and its value at the real centre
  have _ := @Label.IsSmallOld.pairLabelData_apply_of_mem
  have _ := @Label.IsSmallOld.pairLabelData_apply_of_mem_layerBonds
  have _ := @Label.IsSmallOld.exists_pairLabelData_eq
  -- lem:label-data-background, from the data of the last stage: at the fields of a term the
  -- recursion gives the data and the configurations of the stages
  have _ := @MinimiserConstants.IsStageFieldConstant.realLabelData_eqOnLayers
  have _ := @MinimiserConstants.IsStageFieldConstant.realLabelConfig_eq
  -- the lemma, wherever the field `B'` is defined, and `B'` in the gauge of the box
  have _ := @Label.IsSmallOld.norm_bondRows_boxPairReferenceAt_lt
  have _ := @MinimiserConstants.IsStageFieldConstant.exists_labelData_newBackground
  -- the gauge of the box, reached by a transformation which does not change the factor `Π^Θ_X`
  have _ := @MinimiserConstants.IsStageFieldConstant.exists_gauge_labelData_newBackground
  -- the numbers of the chain at the new background, chosen together: thm:minimiser,
  -- thm:background-field on the supports, lem:critical-expansion with the smallness of
  -- lem:admissible-explicit(iv) and with its field as the function of def:background-field for the
  -- third field of the chain (lem:cut-source), and lem:label-data-background hold at them
  have _ := @MinimiserConstants.exists_isChainNumbers
  have _ := @MinimiserConstants.IsExpansionNumbers.exists_isSmall
  -- lem:label-data-complex, with lem:label-data-real(i) for its real centre: the data and the
  -- configurations of the label at a complex pair near a real one; and their holomorphy
  have _ := @HasSupportMovedMinimiser.exists_labelData_complex_of_isRealFields
  have _ := @Label.IsSmallOld.IsLabelDataDefined.analyticAt.{0}
  -- lem:label-data-complex: the data and the configurations of the label at a complex pair near a
  -- real centre, which exists wherever the data are regular; and their holomorphy
  have _ := @Label.IsSmallOld.exists_isRegularCentre
  have _ := @HasSupportMovedMinimiser.exists_labelData_complex_analytic.{0}
  -- the gauge of the boxes, reached in all components by a transformation which does not change the
  -- factors `Π^Θ_X` nor `U_n`, and moves the background of the term (prop:chain-regular, proof)
  have _ := @MinimiserConstants.IsStageFieldConstant.exists_gauge_boxes
  have _ := @Label.RChoice.chainNewMember_gauge
  have _ := @Label.backgroundField_gauge
  -- the hypotheses of the chain on `U_n`, `U_{n,Λ}` and `B_1` do not see this transformation, and
  -- the others are asked in the gauge of the boxes (prop:chain-regular)
  have _ := @Label.RChoice.chainInvariantHyp_gauge_iff
  -- lem:label-data-background, which the chain at the new background uses, holds for small numbers
  have _ := @MinimiserConstants.exists_isLabelPairConstant
  -- a link of the chain at a pair (def:chain-pair(iii)-(v)): its value at the centre, and at the
  -- averages of a minimal configuration (the step of prop:chain-real)
  have _ := @DomainSeq.exists_averagesAgree
  have _ := @DomainSeq.linkMinimiser_zero
  -- the chain at a pair (def:chain-pair): the data of the label on its bonds, and the three
  -- configurations at the centre and, for a pair on the torus, on the supports of the text
  have _ := @Label.AreSmallOld.thirdConfig_centre
  have _ := @Label.AreSmallOld.firstConfig_univ
  have _ := @Label.AreSmallOld.secondConfig_univ
  have _ := @Label.AreSmallOld.thirdConfig_univ
  -- there is one regular centre of the three links, at which the first two configurations at the
  -- new background are the members, and the third is the background of the term, with the data of
  -- lem:label-data-background (prop:chain-real); this uses lem:third-link-identity,
  -- cor:chain-gauged and thm:minimiser on the supports of the chain
  have _ := @Label.RChoice.ChainHyp.exists_chainConfig_eq
  -- the same with the hypotheses of the chain at the fields in the gauge of the boxes, as far as
  -- they depend on it, and the conclusion at the fields of the term
  have _ := @Label.RChoice.exists_chainConfig_gauge_eq
  -- the third field at the new background is that of lem:third-link-identity (the last sentence of
  -- lem:cut-source), with the source `𝔧` in the fixed point, and the fixed point exists
  have _ := @Label.RChoice.ChainHyp.thirdLinkForm_eq_solution_chainLiftSource
  have _ := @Label.RChoice.ChainHyp.exists_isFixedPointPair_chainCutField
  -- the numbers of the chain, small enough for one regular centre of its three links
  have _ := @MinimiserConstants.exists_isChainNumbers_centre
  -- the centres of the links of the chain (def:chain-pair(ii), prop:chain-real): data near the
  -- averages of a regular field and their minimal configuration, on a localised sequence
  have _ := @exists_isCentreFor_localisedSeq
  -- one centre for the first two links at the new background, at numbers with a large `C'_d`
  have _ := @Label.RChoice.ChainHyp.exists_isCentreFor_firstLink_secondLink
  have _ := @MinimiserConstants.exists_isChainNumbers_le_Cd'
  -- the data of the label at the new background are regular (lem:label-data-real(i)), third link
  have _ := @Label.IsSmallOld.exists_isRegularData_realLabelData
  -- the data of the label in the components are those of the recursion of def:label-data
  have _ := @Label.ChainCentre.HasLabelData.exists_arguments
  -- the members of the chain on a domain (prop:chain-domains): minimal for their averages, the data
  -- of the member on the inner bonds and the averages of the next one, moved, near the boundary
  have _ := @DomainSeq.bondsWithin_siteNbhd_of_notMem_layerBonds
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainCutField_of_notMem
  have _ := @Label.RChoice.ChainHyp.exists_averages_chainBoxField_of_notMem
  -- the comparison of the members of the chain (sec:chain-estimates): the setting of the text for a
  -- localised sequence, in which the spacing and the unit change slowly in the weighted distance,
  -- the weighted sums compose, a path of bonds of the length `r(d)` joins two sites, near the
  -- support for sites of the support, and the exponential pays for the ratio of the spacing and the
  -- unit (lem:collar-geometry), for lem:chain-link
  have _ := @DomainSeq.localisedSetting
  have _ := @LocalisedSetting.spacingAt_le_mul_exp
  have _ := @LocalisedSetting.unitAt_le_mul_exp
  have _ := @DomainSeq.sum_one_add_siteDist_pow_mul_exp_le
  have _ := @DomainSeq.weightedSum_weightedSum_le
  have _ := @LocalisedSetting.exists_bondPathIn_pathBound
  have _ := @LocalisedSetting.exists_bondPathIn_plusSites
  have _ := @LocalisedSetting.exp_neg_siteDist_le
  -- the gain across the layers (lem:layer-gain), for the comparison of the members next to the
  -- surface (eq:cut-trivial) and near the boundary of a domain, with the criteria for its paths
  have _ := @IsRestrictionComparison.exists_isComparisonMove_layerGain
  have _ := @DomainSeq.PathsMeet.of_mem
  have _ := @DomainSeq.PathsMeet.of_neighbours
  -- the configuration U_{1,2} next to the surface (eq:cut-trivial), and its numbers
  have _ := @Label.AreSmallOld.exists_chainCutMember_eq_spacingMove_one
  have _ := @MinimiserConstants.IsMinimalOrbit.exists_hasTrivialDataBound
  have _ := @ComparisonConstants.eventually_layerCondition
  -- prop:chain-regular: (H3), U_{1,2} ∈ 𝔘(C a) of the old sequence, and its numbers; (H2) for B_1
  have _ := @Label.AreSmallOld.chainCutMember_mem_regularFields
  have _ := @Label.AreSmallOld.restrict_chainCutMember_mem_regularFields
  have _ := @MinimiserConstants.exists_forall_eventually_isCutConstant
  have _ := @Label.RChoice.exists_chainRegular_outerField
  have _ := @Label.AreSmallOld.isNearBoxFields_of_boxPairProperty
  have _ := @MinimiserConstants.IsBoxPairConstants.boxPairProperty_of_mem_extensions
  -- def:component-measure: the measure of a treated component, the masses of its factors, its
  -- support, the integral over the disjoint union of the signed permutations, the integrals over
  -- the old fields which are formed with it, its outer variables in the new terms of a step, and
  -- its factors of the indicator of the region of a step
  have _ := @Label.IsSmallOld.boxVariableMeasure_univ_le_one
  have _ := @Label.stageVariableMeasure_univ
  have _ := @Label.cplVariableMeasure_le
  have _ := @Label.OldRegionFields.measure_le
  have _ := @Label.OldRegionFields.ofComponentForm
  have _ := @Label.extendsIn_step
  have _ := @Label.extendsIn_rLabel
  have _ := @Label.ExtendsIn.trans
  have _ := @Label.ExtendsIn.mono
  have _ := @Label.IsSmallOld.ae_treatedMeasure
  have _ := @DensityTerm.ComponentForm.ComponentIntegral.mass_ofTreatedMeasure
  have _ := @CoreTerm.stepVarComponent_outer_eq_iff_mem_componentOuterBonds
  have _ := @Label.AreSmallOld.regionIndicator_eq_mul_prod_extendByZero
  -- def:component-measure, lem:operation-seeds: the measure depends on the label in the component
  -- only, and the fields of the old region from one ancestor are the same for two labels
  have _ := @Label.IsSmallOld.measurePreserving_treatedVariablesEquivSigma
  have _ := @Label.IsSmallOld.treatedVariablesEquiv_apply
  have _ := @Label.OldRegionFields.sameFields_ofComponentForm
  have _ := @Label.ExtendsIn.symm
  have _ := @Label.regionsOfCubes_top
  -- lem:local-density-seeds: the admissible families of small and old components over a term of a
  -- local density are the seeds of the exponentiation of an operation (def:seed-data), and the
  -- indices of the terms of the families agree near the components and away from the bodies
  have _ := @Label.IsSmallOld.refine_cover
  have _ := @Density.HistoryIndexing.IsSeedTerm.unique
  have _ := @Density.HistoryIndexing.isSeedFamily_empty
  have _ := @Density.HistoryIndexing.isSeedFamily_union_iff
  have _ := @Density.HistoryIndexing.seedFamilies
  have _ := @Density.HistoryIndexing.IsSeedFamily.exists_map_eq
  have _ := @Density.HistoryIndexing.Seed.card_body_le
  have _ := @Density.HistoryIndexing.isSeedTerm_oldSeeds_iff
  have _ := @Label.isRemaining_operationIndex_iff_notMem_plain
  have _ := @CubeSystem.hasNoRemainingMarks_iff_plain
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_component
  have _ := @Density.HistoryIndexing.IsSeedTerm.nonempty_sameOn_base
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_rDomains_and_sameTermAt
  have _ := @Density.HistoryIndexing.IsSeedTerm.mem_boundaryDomains_and_support_eq
  have _ := @Density.HistoryIndexing.IsSeedTerm.exists_relicTerm_support_eq
  -- lem:operation-gluing: the small and old components are decided near them, and the labels which
  -- an operation forms agree where the old ones and the treated regions do
  have _ := @Label.AgreeIn.isSmallOld_iff_of_freeCollar
  have _ := @Label.AgreeIn.rLabel
  -- def:local-density, lem:operation-gluing: the index of one term after an operation determines
  -- the old index and the choice, and the treated regions are read from it
  have _ := @Label.eq_of_operationIndex_eq
  have _ := @Label.mem_region_iff_of_operationIndex_eq
  -- prop:operation-locality: the indices of the terms after an operation can be glued
  -- (lem:operation-gluing), and the sets of their labels are local; the density after a step has
  -- the hypothesis on the marks; the widths stay bounded
  have _ := @Density.HistoryIndexing.operation_locality
  have _ := @Density.HistoryIndexing.isFresh_step
  have _ := @Density.StepMarks.historyMark_mem_plain
  have _ := @CubeSystem.width_le
  have _ := @CubeSystem.stepWidth_le_stepWidth_succ
  -- lem:numbers-form: the numbers of a label after a step and after an operation, their values away
  -- from the large fields, and the term of small fields
  have _ := @Label.numberAt_eq_of_disjoint_Z
  have _ := @Label.numberAt_step_castSucc
  have _ := @Label.numberAt_step_last
  have _ := @Label.numberAt_rLabel
  have _ := @Label.sum_relicShare
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.initial
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.step
  have _ := @Density.HistoryIndexing.HasSmallFieldTerm.operation
  -- def:treated-components(iv) as a condition on the marks of the index of a term
  have _ := @Label.isRemaining_operationIndex_iff
  have _ := @Density.HistoryIndexing.IsSeedTerm.hasNoRemainingMarks
  have _ := @CubeSystem.HasNoRemainingMarks.congr
  -- and as the condition on the remaining components of the earlier orders
  have _ := @Label.mem_components_remainingCubes_operationIndex
  have _ := @Label.remainingMarksIn_operationIndex
  have _ := @Label.StepTermIndex.remainingMarksIn_index
  have _ := @CubeSystem.remainingMarksIn_zero
  have _ := @CubeSystem.RemainingMarksIn.hasNoRemainingMarks_iff
  -- the operations of the run act on the small and old components (i)-(v) of the terms, whose
  -- condition (iv) is that of the Core, and prop:operation-locality for the operation on them
  have _ := @RunData.hasRemainingMarksIn_run
  have _ := @ParameterConstants.TubeSetting.IsRunData.mem_oldComponents_historyDensity_iff
  have _ := @RunData.IsConstructionSetting.mem_oldComponents_run_iff
  have _ := @Density.HistoryIndexing.index_step_eq
  have _ := @Density.HistoryIndexing.index_operation_eq
  have _ := @Density.HistoryIndexing.operation_locality_markedOldComponents
  -- the box of a small and old component at a pair (`def:box-pair`), at a gauge field
  have _ := @CubeTestParams.isFreeDataFamily_freeDataFamily
  have _ := @CubeTestParams.IsFreeDataFamily.eq
  -- the background of the box in the Landau gauge (prop:box-general(iii)): for the
  -- numbers of the box, and the values in G of the gauge transformation of the move
  have _ := @HasSupportBackgroundField.exists_isBoxLandauConstants
  have _ := @CubeTestParams.IsLandauSetting.moveGauge_boxForm_mem
  have _ := @CubeTestParams.boxPairBackground_of_rows_eq
  have _ := @CubeTestParams.IsBoxPairCentre.boxPairConfig_eq
  have _ := @Label.IsSmallOld.exists_boxPairReference_eq_averages
  -- the box at a pair: its four objects are defined and near those of the box (prop:box-pair), with
  -- a centre which exists by lem:support-moved-minimiser
  have _ := @MinimiserConstants.eventually_exists_boxPairProperty
  -- the numbers of the box at a pair exist
  have _ := @MinimiserConstants.eventually_exists_isBoxPairConstants
  -- the four objects of the box at a pair are holomorphic
  have _ := @CubeTestParams.IsBoxPairDefined.analyticAt_boxPairReference.{0}
  sorry

end WilsonLoop

end CoreLean
