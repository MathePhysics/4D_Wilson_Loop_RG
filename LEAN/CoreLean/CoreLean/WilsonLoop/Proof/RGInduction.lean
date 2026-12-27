module

public import CoreLean.WilsonLoop.Proof.CoreAttachments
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
  -- the gauge transformations at the points of the layers of the box do not change `χ'`
  -- (`def:box-fluctuation`(iv)): input of `lem:box-tree-values` and `lem:box-test-action`, not yet
  -- stated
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
  -- The results on the terms of the densities, the `𝐑`-operation, the components and the chain
  -- (Core `sec:step-density`, `sec:r-operation`) which no stated step uses yet are recorded in
  -- `Proof/CoreAttachments.lean`.
  have _ := coreAttachments
  sorry

end WilsonLoop

end CoreLean
