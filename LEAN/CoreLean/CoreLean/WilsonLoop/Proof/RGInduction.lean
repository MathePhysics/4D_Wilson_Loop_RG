module

public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.TwoRunTerms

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

From it, `CoreLean.WilsonLoop.exists_isWLConstruction_stoppingEstimates_of_window`
(`Proof/Construction.lean`) follows by
`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates.hasStoppingEstimates`, which reads
off the convex
combination of the stopping identity (`StoppingTerms.toStoppingCombination`) and proves the lower
bound of the term `ℓ₀`, [WL] `eq:trivial-term-from-below`
(`StoppingTerms.le_norm_value_trivialTerm`), and by
`RGConstruction.HasTwoRunTermBounds.hasTwoRunBounds`, which proves `lem:old-component` and the
physical quotient of the proof of `thm:cauchy` (`TwoRunTerms.toPhysicalQuotient`).

## The three statements which remain

The statement is proved here from three, which are not yet proved:

* `exists_isWLConstruction_hasDensities_of_window` (`Proof/RGExistence.lean`): the construction of
  [WL] exists, with the densities of the Core
  (`ZeroCouplingSetting.WLConstruction.HasDensities`), for every small bound `γ_♯`, with constants
  which satisfy the conditions of [WL] `app:conditions` (`WLConstantConditions`) and are beyond
  any given threshold (`WLThresholds`): the branch (β) below, with the Core's §12–§17 and the
  recovery of the step factors of (F);
* `exists_eventually_hasStoppingTermEstimates_of_hasDensities`: there is a threshold such that
  every construction of [WL] with the densities of the Core, at constants with these conditions
  beyond it, has the estimates of [WL] §8 at the stopping step: the branches (D), (F) and (U);
* `exists_eventually_hasTwoRunTermBounds_of_hasDensities`: there is a threshold such that every
  such construction has the bounds of [WL] §9–§11 on two runs: the branch (C).

**Why the estimates can be stated of every construction.**  Of the construction, the estimates of
[WL] §5–§11 use its defining identities (`RGConstruction.IsWLConstruction`: `def:construction`,
`thm:coupling-flow`, `eq:recover-step`) and its densities: after §4 the coefficients `β^c` and
the densities enter through `thm:densities` (the positivity and the mass of (i) in
`sec:two-integrals`, proved for the run; the form (ii) throughout; the values of the regular sums
(iii) in `prop:large-field-weight`), through `lem:infinite-volume`(i) (the coefficients are the
same numbers on all tori and are coefficients of the families of each with the reference length
of half its side: `thm:flat-part`), and through `eq:beta-definition` in the flow of
`sec:cauchy-proof`.  `HasDensities` states `thm:densities`(ii) and `lem:infinite-volume`(i).  With
them `β^c`, which `IsWLConstruction` alone leaves free (ledger #2114), is a coefficient of second
families of the steps on every torus: this determines it up to the freedom of the second family of
a step (`Density.IsStepFamilies.add_ofPolymer`) within the bounds of its class.  So the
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
supremum of the two thresholds (`WLThresholds.admits_sup`), and
`ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall` combines the three.  The thresholds
are chosen before the setting `P`, as functions of its log radius and its numbers of
`thm:minimiser`: the exponent of the block size of the constants of a construction is the number
`e` of `P` (`RGConstruction.IsWLConstruction.e_eq`), so a threshold of the block size chosen after
`P` could exceed it at every rate, and no constants would be beyond it.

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
uses, and the parameters of the spaces.  These hold for the run of the construction if [WL] is
right, so the proofs of the estimates have to derive them from the run, or the property is to be
completed and they are to be proved with the existence.  The free numbers of the run data are as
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

Each becomes a separate theorem once the objects it speaks of are defined; the proofs of the three
statements record the proved infrastructure built for them.
-/

@[expose] public section

open scoped Topology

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
which are not yet defined (`TubeSetting.StoppingTermsData`: the costs `C_{A,n}` of the attached
weights, `E_const`, the leading words and the sum over the families). -/
theorem exists_eventually_hasStoppingTermEstimates_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∃ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
      ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L),
      C.toConstructionExponents.IsStageZero → ∀ (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (K : DensityConstructionConstants),
        WLConstantConditions T C eMc O K → (Θ ⟨P.r, P.K⟩).Admits C eMc O K →
        ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T,
          w.HasConstants C eMc O Hc γ → w.γsharp ≤ γs → w.HasDensities K →
            w.HasStoppingTermEstimates Λstar := by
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
  have _ := @Ensemble.norm_castObservable_sub_observable_averagePow_le -- cor:background-stopping
  -- lem:cross-total, under the conditions `ν_× a_{K'}/M ≥ 1`, `ν a_{K'}/(2 u_⋆ M) ≥ 1` on the scale
  -- of the stopping step, which hold for `γ_q` small; `A^×(𝒞)` at the least distance `a_{K'}`
  have _ := @DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds_of_one_le_scale.{0}
  have _ := @ParameterConstants.TubeSetting.exists_one_le_mul_pow_stoppingIndex_sub
  have _ := @ParameterConstants.TubeSetting.crossTotal_le_of_one_le
  -- lem:cross-total for a dressed loop of the class with bounds of the form of eq:cross-bound
  have _ := @DressedLoopForm.IsDressed.tsum_cross_le_of_crossBound_le.{0}
  -- eq:family-sum, the first inequality: |∏f + Σ Q w| ≤ ∏_W (1 + e^{θ(W)} ‖Y_W‖)
  have _ := @DressedLoopForm.IsDressed.norm_leadingWord_add_familySum_le_tprod.{0}
  -- lem:term-bound: the regular groups of every term are summed over the traversals of the step
  -- (eq:family-sum, eq:insertion-bound); on ℓ₀ the sum over the families is at most
  -- `e^{I_*(𝒞)} - 1` (eq:insertion-total), on a chain run with the bound `K_b ε̄_n` of the
  -- plaquettes of the background where [WL] has `2 c_σ (1 + 2κ_s) B₃ ε_n`
  have _ := @DressedLoopForm.IsDressed.summable_and_tsum_regular_le.{0}
  have _ :=
    @ParameterConstants.ChainRunSetting.TermField.norm_familySum_le_exp_insertionTotal_sub_one
  have _ := @DressedLoopForm.IsDressed.norm_value_le_exp_insertionTotal
  -- Item 7: the history volumes and the attached weights of the components are defined from the
  -- labels of the terms, and `1 ≤ ω_A(X) ≤ e^{C_w P(X)}` follows from `C_{A,n} ≤ C_w L⁴ (M R_n)⁴`
  -- (eq:attached-weight, the end of the proof of lem:term-bound), so that `TermBound` keeps only
  -- the analytic bounds and this condition on the costs.
  have _ := @StoppingTerms.one_le_attachedWeight
  have _ := @StoppingTerms.TermBound.attachedWeight_le
  -- the densities `ϱ^h_n` and the numerator `N_n` ([WL] `def:construction`, `sec:two-integrals`),
  -- for the labelled terms of `StoppingTerms`: the step data exist along the run, the factor
  -- `F_{n+1}` reads the cut-off function of the new label, `N_{n+1} = 𝐑 F T N_n`
  -- (`eq:carried-step`) and `∫ N_n = ∫ W_𝒞 ϱ₀` along the flow (`eq:numerator-integral`)
  have _ := @ParameterConstants.TubeSetting.exists_isConstruction_historyDensity
  -- The results on the terms of the densities, the `𝐑`-operation, the components and the chain
  -- (Core `sec:step-density`, `sec:r-operation`) which no stated step uses yet are recorded in
  -- `Proof/CoreAttachments.lean`.
  have _ := coreAttachments
  -- The densities of the run of the target on the torus of the theorem are densities of the Core,
  -- with the hypotheses of the step, and the coefficients of the flow are those of their families
  -- (`WLConstruction.HasDensities`), which is how the estimates read [WL] `thm:densities`.
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @ZeroCouplingSetting.WLConstruction.flowCoeff_eq_add
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.isConstructionDensity
  have _ := @ParameterConstants.TubeSetting.IsHistoryDensities.historyCoeff_eq_couplingDefect
  -- The conditions on the constants ([WL] `app:conditions`): the bounds of the rate `κ` of the
  -- Core and of `lem:group-weight`, the conditions of the Core on a step, and `b' + C_W ≤ b̄`
  -- on the tubes.
  have _ := @WLConstantConditions.max_le_κ
  have _ := @WLConstantConditions.seedLossRate_add_le
  have _ := @WLConstantConditions.add_le_ten_ninths_mul
  have _ := @WLConstantConditions.two_pow_nine_mul_le_κ
  have _ := @WLConstantConditions.fitsStepConstants
  have _ := @WLConstantConditions.A_add_δ_add_CW_le
  have _ := @ZeroCouplingSetting.WLConstruction.HasConstants.toPreCouplingConstants_eq
  -- The constants of the regular terms are values of Core `thm:small-field-step`
  -- (`WLConstantConditions.exists_isSmallFieldStepValues`): the relation of the two radii, their
  -- bounds by the block size and the lower bound of `E₀`.
  have _ := @WLConstantConditions.five_mul_pow_mul_ᾱ₀_le
  have _ := @WLConstantConditions.pow_mul_ᾱ₁_le
  have _ := @WLConstantConditions.pow_mul_ᾱ₀_le
  have _ := @WLConstantConditions.sixty_six_mul_le_E₀
  sorry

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
`WLConstantConditions`).  `HasDensities` does not state
that the regular terms are independent of the torus (`thm:densities`(ii),
`lem:infinite-volume`(ii)), which the matching of the two runs uses: the proof has to derive it from
the run, until it is a clause of `HasDensities`.

The terms of two runs are not tied to the densities: the young pairs are defined from the labels of
run A (`TwoRunTerms.IsYoung`), but the labels and the matchings, tied to the labels at the shared
scales, are data.  For the odd `L ≥ 2^52` of this statement every pair of numbers has a
presentation by one term in each run (`TwoRunTerms`), so that the conclusion is equivalent to
`RGConstruction.HasTwoRunBounds` (eventually `|W_K| ≤ C` and `|W_{K+1} - W_K| ≤ 2 C a_K`). -/
theorem exists_eventually_hasTwoRunTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∃ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
      ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L),
      C.toConstructionExponents.IsStageZero → ∀ (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (K : DensityConstructionConstants),
        WLConstantConditions T C eMc O K → (Θ ⟨P.r, P.K⟩).Admits C eMc O K →
        ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T,
          w.HasConstants C eMc O Hc γ → w.γsharp ≤ γs → w.HasDensities K →
            w.rg.HasTwoRunTermBounds Λstar := by
  have := hsimple.neZero
  -- Proved infrastructure built for this statement, recorded here so that the dependency graph
  -- shows it until the steps that use it are stated (the items refer to the target proof tree of
  -- `Proof/Construction.lean`).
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
  -- The two runs are runs of one construction, whose densities are densities of the Core with the
  -- same coefficients on both tori (`WLConstruction.HasDensities`; [WL] `lem:infinite-volume`).
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  have _ := @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_cover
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
  sorry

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

Proved from the three statements of the module docstring: each family of estimates holds for
the constants beyond a threshold; the construction exists with the densities of the Core for every
bound `γ_♯` below a bound `γ_♯⁰`, at constants with the conditions of [WL] beyond the supremum of
the two thresholds (`exists_isWLConstruction_hasDensities_of_window`, `WLThresholds.admits_sup`),
and so has the two families of estimates for `γ_♯` below their bounds; the bound `γ_♯` of this
statement is the least of the three
(`ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall`). -/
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
  -- the thresholds of the two families of estimates; the construction beyond their supremum
  obtain ⟨Θb, hΘb⟩ :=
    exists_eventually_hasStoppingTermEstimates_of_hasDensities G hsimple Λstar L hΛ hOdd hL
  obtain ⟨Θc, hΘc⟩ :=
    exists_eventually_hasTwoRunTermBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL
  filter_upwards [exists_isWLConstruction_hasDensities_of_window G hsimple Λstar L hΛ hOdd hL
    fun σ ↦ Θb σ ⊔ Θc σ, hΘb, hΘc] with P ⟨T, hex⟩ hstop htwo
  refine ⟨T, fun CW hCW hwin ↦ ?_⟩
  obtain ⟨K, hK⟩ := hex CW hCW hwin
  -- the estimates at the stopping step, then the bounds on two runs, below the least of the bounds
  have h := (hK.and_of_forall fun C hC eMc O Hc hc ↦
    hstop T C hC eMc O Hc K hc.1 hc.2.of_sup_left).and_of_forall
    fun C hC eMc O Hc hc ↦ (htwo T C hC eMc O Hc K hc.1 hc.2.of_sup_right).imp fun _ h ↦
      h.mono fun _ h w hw hγs hQ ↦ h w hw hγs hQ.1
  exact h.existsWLConstruction.mono fun _ h ↦ ⟨h.1.2, h.2⟩

end WilsonLoop

end CoreLean
