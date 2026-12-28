module

public import CoreLean.WilsonLoop.GaugeGroup.RepConstCharacter
public import CoreLean.WilsonLoop.Proof.ConfinedHistoryVolume
public import CoreLean.WilsonLoop.Core.ComponentCreditSum
public import CoreLean.WilsonLoop.Core.FieldBallVolume
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LargeFieldLimit
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesAdd
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates

/-!
# The three parts of the estimates at the stopping step — [WL] §5–§8

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves the estimates at the
stopping step with the labelled terms of the run of the target
(`ZeroCouplingSetting.WLConstruction.HasStoppingTermEstimates`) in three independent parts, each
for every construction of [WL] with the densities of the Core, at constants beyond a threshold
and a small bound `γ_♯` (`ForallWLConstantsBeyond`,
`ZeroCouplingSetting.ForallWLConstructionsBelow`):

* the value of the identity, `eq:two-integrals` with the conservation of the integrals along the
  run (`exists_eventually_hasStoppingValue_of_hasDensities`);
* the bounds of the normalised dressed loops on the terms, `lem:term-bound` with `B_E(𝒞)` of
  `cor:remainder-sum` and `I_*(𝒞)` of `eq:insertion-total`, the bounds
  `eq:nonvanishing-quantities` of these quantities, and the bound of the leading words on `ℓ₀`
  (`cor:background-stopping`, `lem:flat-holonomy`), with a constant `C_w = C_fam + 1` of the
  attached weights chosen with the constants
  (`exists_eventually_hasStoppingTermBounds_of_hasDensities`);
* the weight of the large-field terms, `prop:large-field-weight`, for every coefficient
  `B_h ≥ C_P = 2` of the history volumes (`exists_eventually_hasLargeFieldWeight_of_hasDensities`).

`exists_eventually_hasStoppingTermEstimates_of_hasDensities` (`Proof/RGInduction.lean`) is proved
from them, with the constants `C_P = 2`, `C_w` and `B_h = 2 C_w + 4` of [WL] `app:constants` and
`eq:attached-weight` (`LargeFieldConstants.ofWeightConstant`).

## Main statements

The third statement is proved from the bounds of the masses of the terms
(`exists_eventually_hasLargeFieldMassBound_of_hasDensities`, `Proof/LargeFieldMass.lean`), which
are not yet proved; nor are the first two.  The proofs of the open statements record the proved
infrastructure built for each, so that the dependency graph shows it until the steps that use it
are stated.

* `exists_eventually_hasStoppingValue_of_hasDensities`: [WL] `eq:two-integrals` at the stopping
  step.
* `exists_eventually_hasStoppingTermBounds_of_hasDensities`: [WL] `lem:term-bound`,
  `eq:nonvanishing-quantities` and the bound of the leading words of `prop:nonvanishing`.
* `exists_eventually_hasLargeFieldWeight_of_hasDensities`: [WL] `prop:large-field-weight`.

## Implementation notes

* **The order of the constants.**  `C_fam` is the constant `C_*` of Supplement `S-eq:carry-bound`,
  "independent of `t` and `n`": a constant of the construction.  [WL] uses
  `B_h ≥ C_P + C_w + C_fam + 3` in `prop:large-field-weight`, whose `γ_q` is small "depending also
  on `B_h`".  So `C_w` is chosen after the constants and before the bound `γ_♯`, and the weight of
  the large-field terms holds for every `B_h ≥ C_P` chosen there (`C_P = 2`, `app:constants`),
  below a bound `γ_♯` which depends on it.
* **What the statements assert beyond [WL]** is as for
  `exists_eventually_hasStoppingTermEstimates_of_hasDensities` (`Proof/RGInduction.lean`, module
  docstring): the conditions on the constants of the terms which are debts of
  `WLConstantConditions` are not assumed, and `HasDensities` does not state the values of the
  regular sums (`thm:densities`(iii)), which the upper bound of the masses in the proof of
  `prop:large-field-weight` uses; that debt is part of
  `exists_eventually_hasLargeFieldMassBound_of_hasDensities`.  The terms are those of the run as
  Lean defines it (`Proof/StoppingTermEstimates.lean`, implementation notes).

## References

* [WL] `sec:two-integrals`, `eq:two-integrals`, `thm:stopping-identity`, `cor:remainder-sum`,
  `eq:insertion-total`, `lem:term-bound`, `eq:attached-weight`, `prop:large-field-weight`,
  `cor:background-stopping`, `lem:flat-holonomy`, `prop:nonvanishing`,
  `eq:nonvanishing-quantities`, `app:constants`.
* Supplement `S-eq:carry-bound`.
-/

@[expose] public section

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **[WL] `eq:two-integrals` at the stopping step for every construction with the densities of
the Core** (the proof of `thm:stopping-identity`: "`Z_K(𝒞) = ∫ N_{K'}` … `∑_ℓ Z_ℓ = ∫ ϱ_{K'} = Z_K`
… using `eq:two-integrals` and `def:renormalised-expectation`").  For a simple group, every
`Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that every
construction of [WL] at constants with the conditions of [WL] beyond it, a small bound `γ_♯`, a
small `γ` and the densities of the Core has the value `W_K(𝒞)` of the identity at the stopping
step (`ZeroCouplingSetting.WLConstruction.HasStoppingValue`): at every torus size and level with
`m_T + q ≥ 1`, every `ḡ`, `K ≥ j_q` and ensemble `𝒞`, the number `∫ N_{K'} / (Z_K ∏ᵢ κ)` of the
run of the target is `W_K(𝒞)`.

`ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect` proves it under one hypothesis
on the run, `TubeSetting.HasRIntegralsSteps`: the hypotheses of Core `lem:r-integrals` for the
terms of the run (`thm:inductive`(i)), by which the `𝐑`-operation keeps the integrals.  That
hypothesis is not stated here as a sorried lemma, because its clause `𝒩^r_X ≠ 0` may assert more
than the Core where the product `Π_X` of Lean does not vanish (ledger #675, #2635). -/
theorem exists_eventually_hasStoppingValue_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) (·.HasStoppingValue) := by
  -- The number of the identity is `W_K(𝒞)` under the hypotheses of `lem:r-integrals` for the terms
  -- of the run (`HasRIntegralsSteps`, ledger #675): along the flow of the target the numerator is
  -- `∫ W_𝒞 ϱ₀` (`eq:numerator-integral`) and the total mass is `∫ ϱ₀`.
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingValue_eq_renormExpect
  have _ := @ParameterConstants.TubeSetting.stoppingValue_eq_expect_div_of_isFlow
  have _ := @ZeroCouplingSetting.WLConstruction.historyCoeff_flowCoeff_eq_zero
  -- The step data exist along the run, `T ϱ = M_* ϱ` (`thm:step-density`, `eq:step-term`), and the
  -- densities of the run of the target are densities of the Core (`HasDensities`).
  have _ := @Density.IsDensity.toMeasure_step
  have _ := @ParameterConstants.TubeSetting.exists_isConstruction_historyDensity
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.exists_isHistoryDensities_levelTubeSetting
  sorry

/-- **[WL] `lem:term-bound` with the quantities of `eq:nonvanishing-quantities` and the bound of
the leading words on `ℓ₀`, for every construction with the densities of the Core.**  For a simple
group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such that
for all constants with the conditions of [WL] beyond it there is a constant `C_w ≥ 1` of the
attached weights (`eq:attached-weight`: `C_w = C_fam + 1`, `C_fam` the constant of
`eq:carry-product`) such that every construction of [WL] with these constants, a small bound
`γ_♯`, a small `γ` and the densities of the Core has the bounds of the terms at the stopping step
with `C_w` (`ZeroCouplingSetting.WLConstruction.HasStoppingTermBounds`): at every torus size and
level with `m_T + q ≥ 1` there are quantities `B_E(𝒞)`, `I_*(𝒞)` with the bounds
`eq:nonvanishing-quantities`, and the rates `h_y`, `m_G` of the leading words, such that for every
ensemble `𝒞` at a level `q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q`, for some data
of the form of the loop on `ℓ₀`, the labelled terms of the run have
`|E_const| ≤ B_E(𝒞)`, `|Ŵ_ℓ| ≤ e^{B_E + I_*} ∏_X ω_A(X)`, `|∑_{𝔅 ≠ ∅} Q w| ≤ e^{I_*} - 1` on
`ℓ₀`, the costs `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` (`StoppingTerms.TermBound`), and, for loops of small
diameter with `h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, `|∏ᵢ f^{(i)} - 1| ≤ ∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` on `ℓ₀`
(`StoppingTerms.LeadingWordBound`, from `cor:background-stopping` and `lem:flat-holonomy`).

[WL] states `lem:term-bound` with `B_E(𝒞)`, `I_*(𝒞)` and bounds them in
`eq:nonvanishing-quantities`; the statement has both, with the quantities existential, as in
`RGConstruction.StoppingQuantities`. -/
theorem exists_eventually_hasStoppingTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasStoppingTermBounds Λstar Cw) := by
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
  -- `lem:coefficients`(ii)).
  have _ := @ClusterGas.norm_cornerCoeff_le.{0, 0, 0, 0}
  -- Item 6: the labelled terms of `ϱ_{K'}` form an expansion of a measure into terms, whose
  -- weights sum to one and whose expectation is the convex combination of the term expectations
  -- ([WL] `thm:stopping-identity`).  The labelled terms at the stopping step of the run of a
  -- history are defined (`TubeSetting.stoppingTerms`: the terms of `ϱ^h_{K'}` regrouped by their
  -- labels, the carried loops over `κ`), and `stoppingTermsOfRun` supplies their finite mass and
  -- bounded loop from the run; those of the construction are `WLConstruction.stoppingTerms`, the
  -- terms of `HasStoppingTermBounds` (the graph tools do not see them through the definition).
  have _ := @ZeroCouplingSetting.WLConstruction.stoppingTerms
  have _ := @TermExpansion.hasSum_weight_smul_expect.{0, 0, 0, 0}
  have _ := @ParameterConstants.TubeSetting.stoppingTermsOfRun
  -- What remains: the form of the loop on `ℓ₀` (`TubeSetting.StoppingTermsData`): the leading words
  -- of `sec:coarse-loop`, `E_const`, `Q` (`def:dressed-loop`, `thm:inductive-step`), and the costs
  -- `C_{A,n} ≤ C_w L⁴ (M R_n)⁴` of the attached weights (`eq:attached-weight`,
  -- `eq:attached-condition`); and the bounds `TermBound` and `LeadingWordBound` for these terms.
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
  -- For the costs `C_{A,n} = C_w L⁴ (M R_n)⁴` the attached weight is the weight `e^{C_w P(X)}` of
  -- eq:attached-weight, so that a bound of the terms with the weights of the source is a bound with
  -- those of `TermBound`.
  have _ := @Label.ConfinedRelics.attachedWeight_eq_exp_mul_historyVolume
  -- The bounds on `ℓ₀` and on the other terms are proved with quantities of their own, which are
  -- added; both depend on the ensemble through its data only, since `c_π` is a function of `χ_π`.
  have _ := @RGConstruction.StoppingQuantities.add
  have _ := @StoppingTerms.TermBound.mono
  have _ := @StoppingTerms.LeadingWordBound.mono
  have _ := @Irrep.repConst_eq_of_character_eq
  -- the densities `ϱ^h_n` and the numerator `N_n` ([WL] `def:construction`, `sec:two-integrals`),
  -- for the labelled terms of `StoppingTerms`: the step data exist along the run, the factor
  -- `F_{n+1}` reads the cut-off function of the new label, `N_{n+1} = 𝐑 F T N_n`
  -- (`eq:carried-step`)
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

/-- **[WL] `prop:large-field-weight` for every construction with the densities of the Core.**  For a
simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such
that for all constants with the conditions of [WL] beyond it and every coefficient `B_h ≥ C_P = 2`
of the history volumes (`app:constants`), every construction of [WL] with these constants, a small
bound `γ_♯` (depending on `B_h`: "let `γ_q` be small depending also on `B_h`"), a small `γ` and the
densities of the Core has the weight of the large-field terms at the stopping step with `B_h`
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldWeight`): at every torus size and level with
`m_T + q ≥ 1` there is `δ̄_LF(ḡ) ≥ 0`, tending to zero with `ḡ`, such that for every ensemble `𝒞` at
a level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q` the labelled terms of the run have `Z_{ℓ₀} > 0` and
`∑_{ℓ ≠ ℓ₀} Z_ℓ ∏_{X ∈ Z(ℓ)} ω(X) ≤ δ̄_LF(ḡ) Z_{ℓ₀}` for all numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}`
(`StoppingTerms.LargeFieldWeight`).

It is proved from `exists_eventually_hasLargeFieldMassBound_of_hasDensities`, the bounds of the
masses of the terms, which carries the debt: the values of the regular sums (`thm:densities`(iii),
Core `eq:theorem-two`), which `HasDensities` does not state, and the factors of the components.
The sum over the labels and the limit `ḡ → 0` are proved (`Proof/LargeFieldSum.lean`,
`Proof/LargeFieldLimit.lean`). -/
theorem exists_eventually_hasLargeFieldWeight_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∀ Bh : ℝ, 2 ≤ Bh →
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasLargeFieldWeight Bh) := by
  obtain ⟨Θ, hΘ⟩ :=
    exists_eventually_hasLargeFieldMassBound_of_hasDensities G hsimple Λstar L hΛ hOdd hL
  refine ⟨Θ, hΘ.mono fun P h T C hC eMc O Hc K hc hadm Bh hBh ↦ ?_⟩
  obtain ⟨cs, hcs, cB, hcB, Cf, hCf, h⟩ := h T C hC eMc O Hc K hc hadm
  obtain ⟨γs, hγs⟩ := h Bh hBh
  refine ⟨γs, hγs.mono fun γ h w hw hγ hR ↦
    haveI := hsimple.neZero
    (h w hw hγ hR).hasLargeFieldWeight hcs hcB hCf ?_⟩
  rw [hw.toPreCouplingConstants_eq]
  exact hC.four_mul_r_add_one_lt

end WilsonLoop

end CoreLean
