module

public import CoreLean.WilsonLoop.GaugeGroup.RepConstCharacter
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.LeadingWordStopping
public import CoreLean.WilsonLoop.Proof.RGExistence
public import CoreLean.WilsonLoop.Proof.RemainderSum
public import CoreLean.WilsonLoop.Proof.StoppingTermsDataDressed
public import CoreLean.WilsonLoop.Proof.StoppingTermSplit

/-!
# The bounds of the terms at the stopping step: the term `ℓ₀` and the terms with large fields

The two parts of [WL] `lem:term-bound` ("The term `ℓ₀`" and "The other terms" of its proof), each
for every construction of [WL] with the densities of the Core, at constants beyond a threshold and a
small bound `γ_♯` (`ForallWLConstantsBeyond`, `ZeroCouplingSetting.ForallWLConstructionsBelow`).
`exists_eventually_hasStoppingTermBounds_of_hasDensities` (`Proof/StoppingTermSteps.lean`) is proved
from them.

## Main statements

The two statements are not yet proved.  Their proofs record the proved infrastructure built for
them, so that the dependency graph shows it until the steps that use it are stated.

* `eventually_hasTrivialTermBounds_of_hasDensities`: the bounds on `ℓ₀` with the quantities of
  `eq:nonvanishing-quantities`, and the bound of the leading words of `prop:nonvanishing`.
* `exists_eventually_hasLargeFieldTermBounds_of_hasDensities`: `eq:term-bound` on the terms
  `ℓ ≠ ℓ₀`, with a constant `C_w` of the attached weights.

## Implementation notes

* **`C_w` does not depend on the ensemble.**  In `eq:attached-weight`, `C_w = C_fam + 1` with the
  constant `C_fam = C_*` of `eq:carry-product` (Supplement `S-eq:carry-bound`), which is built from
  the constants of the class of the dressed loops.  We read [WL] so that `C_*` does not depend on
  `c_𝒞`, which enters only through the smallness of `γ_q`: `C_w` is therefore chosen after the
  constants of the construction and before the bound `γ_♯(c_𝒞)`.
* Neither part asks more than `lem:term-bound` with `eq:nonvanishing-quantities`.  The bound on the
  terms with large fields follows from `HasStoppingTermBounds`, as the loops of the terms do not
  depend on the data of the form on `ℓ₀`; the costs of the data, which are arbitrary on `ℓ₀`, do not
  enter its bounds.

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:attached-weight`, `eq:attached-condition`,
  `eq:carry-product`, `cor:remainder-sum`, `eq:insertion-total`, `eq:nonvanishing-quantities`,
  `cor:background-stopping`, `lem:flat-holonomy`, `prop:nonvanishing`.
* Supplement `S-eq:carry-bound`, `S-prop:attached`.
-/

@[expose] public section

open scoped Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **[WL] `lem:term-bound` on the term `ℓ₀`, with the quantities of `eq:nonvanishing-quantities`
and the bound of the leading words, for every construction with the densities of the Core.** For a
simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the constants such
that every construction of [WL] at constants with the conditions of [WL] beyond it, a small bound
`γ_♯`, a small `γ` and the densities of the Core has the bounds on `ℓ₀` at the stopping step
(`ZeroCouplingSetting.WLConstruction.HasTrivialTermBounds`): `|E_const| ≤ B_E(𝒞)`, the sum over the
nonempty families at most `e^{I} - 1`, and, for loops of small diameter with `h_y(ḡ) P_q(Cᵢ)² ≤
m_G`, the leading words within `∑ᵢ c_{πᵢ} h_y(ḡ) P_q(Cᵢ)²` of one.

The number `I` is `I_*(𝒞) + 2 B_E(𝒞)` where [WL] has `I_*(𝒞)`, because several terms of the density
can carry the label of `ℓ₀`, each with a constant of its own (`HasTrivialTermBounds`). -/
theorem eventually_hasTrivialTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasTrivialTermBounds Λstar) := by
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
  -- The form of the loop on `ℓ₀` (`TubeSetting.StoppingTermsData`) from the dressed loops of the
  -- terms with the label of `ℓ₀`: one constant `E_const`, and a sum over the families at most
  -- `e^{I_* + 2 B_E} - 1`.
  have _ := @ParameterConstants.TubeSetting.exists_stoppingTermsData_of_isDressed.{0}
  -- `cor:remainder-sum`: the bound `B_E(𝒞)` of these constants tends to zero with `ḡ`, on the runs
  -- of the construction (`WLConstruction.levelChainRunSetting`)
  have _ := @ParameterConstants.TubeSetting.exists_constBound_runBounds_le
  have _ := @ParameterConstants.TubeSetting.exists_constBound_runBounds_le_sq_mul_log
  -- `eq:nonvanishing-quantities` for `I_*(𝒞)`: the sum over the families on `ℓ₀` is at most
  -- `e^{F(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)} - 1`, for `γ_q` at most a number which depends on
  -- the rates only
  have _ := @ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le
  -- Item 9: the leading words on `ℓ₀` (`StoppingTerms.LeadingWordBound`): by the character of the
  -- holonomy of a nearly flat field ([WL] `lem:flat-holonomy`) they are within
  -- `∑ᵢ c_{πᵢ} B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)²` of `1` for loops of small diameter
  -- (`eq:flat-loop-constant`)
  have _ := @ParameterConstants.ChainRunSetting.exists_norm_leadingWord_sub_one_stoppingIndex_le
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
  -- The bounds depend on the ensemble through its data only: `c_π` is a function of `χ_π`.
  have _ := @Irrep.repConst_eq_of_character_eq
  sorry

/-- **[WL] `lem:term-bound` on the terms with large fields, for every construction with the
densities of the Core** (`eq:term-bound` for `ℓ ≠ ℓ₀`, with the weights of `eq:attached-weight`).
For a simple group, every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)` there is a threshold of the
constants such that for all constants with the conditions of [WL] beyond it there is a constant `C_w
≥ 1` such that every construction of [WL] with these constants, a small bound `γ_♯`, a small `γ` and
the densities of the Core has `|Ŵ_ℓ| ≤ e^{B_E(𝒞) + I_*(𝒞)} ∏_{X ∈ Z(ℓ)} e^{C_w P(X)}` on the support
of every term `ℓ ≠ ℓ₀` at the stopping step
(`ZeroCouplingSetting.WLConstruction.HasLargeFieldTermBounds`).

In [WL], `C_w = C_fam + 1`. The sum over the compatible attached families is at most `e^{C_fam ∑_X
P(X)}` (`eq:carry-product`), and the local terms of the exponent cost at most `∑_X P(X)`
(`eq:attached-condition`), which is the `1`. `C_fam` is the constant `C_*` of Supplement
`S-eq:carry-bound`, built from the constants of the class; `c_𝒞` enters only through the smallness
of `γ_q`, so that `C_w` is chosen before `γ_♯(c_𝒞)` and is the same for all ensembles (module
docstring). The class of the dressed loops (`IsDressedLoop`) does not contain the bound
`eq:carry-product` yet; a proof has to supply it. -/
theorem exists_eventually_hasLargeFieldTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K)
        (·.HasLargeFieldTermBounds Λstar Cw) := by
  -- The loop of every term is the value of a dressed loop of the class, of which the regular groups
  -- are summed as on `ℓ₀` (eq:family-sum, eq:insertion-bound), with the cross species.
  have _ := @ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting
  have _ := @DressedLoopForm.IsDressed.norm_leadingWord_add_familySum_le_tprod.{0}
  have _ := @DressedLoopForm.IsDressed.summable_and_tsum_regular_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_cross_le_crossTotal_runBounds_of_one_le_scale.{0}
  -- The history volumes and the attached weights of the components are defined from the labels of
  -- the terms, and `1 ≤ ω_A(X) ≤ e^{C_w P(X)}` follows from `C_{A,n} ≤ C_w L⁴ (M R_n)⁴`
  -- (eq:attached-weight, the end of the proof of lem:term-bound).
  have _ := @StoppingTerms.one_le_attachedWeight
  have _ := @StoppingTerms.TermBound.attachedWeight_le
  -- The bounds depend on the ensemble through its data only: `c_π` is a function of `χ_π`.
  have _ := @Irrep.repConst_eq_of_character_eq
  sorry

end WilsonLoop

end CoreLean
